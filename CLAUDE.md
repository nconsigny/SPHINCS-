# CLAUDE.md

SPHINCs- has moved to [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs). This repository has two parts.

## Root: the canonical leanSphincs verifier

The root holds four files, byte-for-byte copies of upstream `evm/` at `43aca8f8c6ef488fd64a145f3f58e9a55833702d`:

- `src/LeanSphincs.sol` (the verifier);
- `test/LeanSphincs.t.sol` (its test);
- `script/sphincs.py` (upstream's Python signer);
- `gas.json` (gas measurements, and the SHA-256 of the verifier and of its test).

The parameters: 143 bits, n = 18, hypertree 18 + 5 + 5, FORS k = 16 a = 10, WOTS+C v = 36 w = 16 T = 340,
Keccak-256, a 5,646-byte signature and a 36-byte message (`m0`, `m1`).

- **Never edit the vendored files.** Change them upstream and copy them again. CI checks them against the hashes
  in `gas.json`.
- **`foundry.toml` is upstream's compiler settings plus lean-account's remappings**, with `auto_detect_remappings =
  false`. The remappings enter the metadata hash, and with them `forge build` reproduces the Sepolia deployment
  `0x04FA426Ffb1c0c99810E087dbc11d67BE7F3363d` byte for byte. Keep them unless the deployment changes.
- `forge test` runs 26 tests and needs no submodule.

## `legacy/`: the SPHINCs- prototype, frozen

`legacy/` is the whole repository as it stood at `61b63f1`. It is its own Foundry project: `legacy/lib` is a
symlink to the root `lib/`, and `legacy/.env` is a local symlink to the root `.env`. Run every command from
`legacy/`. `legacy/CLAUDE.md` is the full guide, and its paths are relative to `legacy/`. The inner
`legacy/legacy/` is the older frozen set (run it with `FOUNDRY_TEST=legacy/test`). CI runs every legacy job with
`working-directory: legacy`.

The Python signers need pycryptodome and eth-abi. In this sandbox they are in the root `.venv`:
`PATH=/projects/SPHINCs-/.venv/bin:$PATH`. Only change `legacy/` to keep it building or reproducible.
