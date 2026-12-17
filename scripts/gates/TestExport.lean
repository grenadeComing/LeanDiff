import LeanStatDiff.Residual.Export

open Lean LeanStatDiff.Export
unsafe def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Mathlib}, {module := `Lean}] {} 0 (loadExts := true)
  let h ← IO.FS.Handle.mk args[1]! .write
  for line in (← IO.FS.readFile args[0]!).splitOn "\n" do
    if line.isEmpty then continue
    let .ok row := Json.parse line | throw (IO.userError "bad JSON")
    let .ok src := row.getObjValAs? String "source" | throw (IO.userError "source")
    let .ok hdr := row.getObjValAs? String "header" | throw (IO.userError "header")
    let result ← try
      let orig ← elaborate env (hdr ++ "\n" ++ src)
      let arms ← #[`ArmT,`ArmS,`ArmR].mapM fun n => do
        let some (.defnInfo d) := orig.find? n | throw (IO.userError "arm")
        pure d.value
      exportArms env orig hdr arms
    catch e => pure (Json.mkObj [("error",toJson (toString e))])
    h.putStrLn (Json.mkObj [("id",(row.getObjVal? "id").toOption.get!),("result", result)]).compress
    h.flush
