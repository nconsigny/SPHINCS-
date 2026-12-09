# CLAUDE.md

SPHINCs- has moved to [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs), which holds the canonical
leanSPHINCS: a Lean specification and proofs, a reference EVM verifier and a Python signer.

The scheme is under audit, so its code is not vendored here. Link to that repository instead of copying files or
quoting its gas figures. The root README holds:

- a short account of SPHINCs- and the link to its ethresear.ch post;
- a link to the canonical scheme;
- the Sepolia address of a pre-audit build (upstream `43aca8f`, deployed from nconsigny/lean-account).

## `legacy/`: the SPHINCs- prototype, frozen

`legacy/` is the whole repository as it stood at `61b63f1`.

- **A separate Foundry project:** `legacy/lib` is a symlink to the root `lib/`, and `legacy/.env` is a local
  symlink to the root `.env`.
- **Where to work:** run every command from `legacy/`. `legacy/CLAUDE.md` is the full guide, and its paths are
  relative to `legacy/`.
- **The older frozen set:** it is in `legacy/legacy/`. Run its tests with `FOUNDRY_TEST=legacy/test`.
- **CI:** every job runs with `working-directory: legacy`.
- **Python:** the signers need pycryptodome and eth-abi. In this sandbox they are in the root `.venv`:
  `PATH=/projects/SPHINCs-/.venv/bin:$PATH`.

Only change `legacy/` to keep it building or reproducible.
