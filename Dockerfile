FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
ENV ELAN_HOME=/usr/local/elan
ENV PATH="/usr/local/elan/bin:/workspace:${PATH}"

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    git \
    python3 \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /workspace

COPY lean-toolchain lakefile.toml lake-manifest.json ./

RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$(cat lean-toolchain | tr -d '\n\r')"

COPY . .

RUN chmod +x /workspace/stat-diff \
    && lake exe cache get \
    && lake build stat-diff stat-diff-test

ENTRYPOINT ["/workspace/stat-diff"]
CMD ["--help"]
