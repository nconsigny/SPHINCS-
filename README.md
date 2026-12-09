# SPHINCs- → leanSphincs

> **SPHINCs- is now [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).** Development continues there.
> This repository keeps the canonical leanSphincs verifier, vendored unchanged, and the SPHINCs- research prototype
> it grew out of, frozen in [`legacy/`](legacy/).
>
> Not audited. Do not use with real funds.

## What SPHINCs- was

SPHINCs- was a family of EVM-optimised variants of SLH-DSA (FIPS 205, SPHINCS+), written up on ethresear.ch:
[SPHINCs-: Efficient Stateless Post-Quantum Signature Verification on the EVM](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165).
Every verifier ran in plain EVM code, with no new precompile. It relied on two main levers:

- **Native hashing:** the `keccak256` opcode replaced SHAKE256.
- **A smaller signature budget:** NIST's sets allow 2^64 signatures per key, and an Ethereum account signs far
  fewer.

Per-key lifetime was traded against verification gas and signing work, so that a hardware wallet could sign.

The prototype explored many variants:

- the C-series (WOTS+C / FORS+C with counter grinding, ePrint 2025/2203);
- plain SPHINCS+ (C12);
- SHA-256 and BLAKE2b twins;
- the NIST SP 800-230 SLH-DSA-128-24 set;
- several leanSphincs prototypes;
- ERC-4337 and EIP-8141 accounts, and post-quantum Safe owners.

That work converged on one scheme, leanSphincs, now specified, proved and maintained in
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).

## The canonical variant: leanSphincs

FORS under a three-layer hypertree of WOTS+C keys, with Keccak-256 and 18-byte hashes. Its security is proved in
Lean 4 upstream. Parameters as listed on [sphincs.art](https://sphincs.art/shipping-7d476705a2b6a3e8/):

| | |
|---|---|
| Security | 143 bits |
| Hypertree | h = 28 = 18 + 5 + 5 (top first) |
| FORS | k = 16, a = 10 |
| WOTS+C | v = 36 chains, w = 16, target sum T = 340 |
| Hash | Keccak-256, 18-byte values |
| Signature | 5,646 bytes |
| Message | 36 bytes (`m0` 32 bytes, `m1` 4 bytes) |
| Verification | 829 Keccak-f permutations; 84,719 execution gas (upstream `gas.json`) |

Lifetimes, from sphincs.art:

| | Standard users (Ledger Nano S+, Trezor Safe 3, phone) | Automated users (laptop) |
|---|---|---|
| Key | top tree pruned to 2^10 WOTS keys | all 2^18 top leaves |
| At 143 bits | 300K signatures | 32M signatures |
| At 128 bits | 1.9M signatures | 230M signatures |
| At 100 bits | 14M signatures | 2.2B signatures |
| Key generation | 40 s | 270 ms |
| Signing | 5.5 s | 143 µs |

### Files

All four are byte-for-byte copies from [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at
`43aca8f8c6ef488fd64a145f3f58e9a55833702d`, taken from its `evm/` directory:

| File | Upstream | |
|---|---|---|
| [`src/LeanSphincs.sol`](src/LeanSphincs.sol) | `evm/src/LeanSphincs.sol` | the verifier: `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig) → bool` |
| [`test/LeanSphincs.t.sol`](test/LeanSphincs.t.sol) | `evm/test/LeanSphincs.t.sol` | upstream's test: reference-signer vectors, every calldata bit flipped, gas |
| [`script/sphincs.py`](script/sphincs.py) | `evm/sphincs.py` | upstream's Python signer, used to generate the test vectors |
| [`gas.json`](gas.json) | `evm/gas.json` | gas measurements, plus the SHA-256 of the verifier and of its test |

Do not edit them here: change them upstream and copy them again. `foundry.toml` uses upstream's compiler settings
(solc 0.8.33, via-IR, 1,000,000 optimizer runs, Cancun).

```sh
forge test    # 26 tests, no dependencies
python3 -c "import hashlib,json; g=json.load(open('gas.json')); print(all(hashlib.sha256(open(f,'rb').read()).hexdigest()==g[k] for f,k in (('src/LeanSphincs.sol','verifier_sha256'),('test/LeanSphincs.t.sol','test_sha256'))))"
```

### Deployment (Sepolia)

| Contract | Address | Transaction |
|---|---|---|
| LeanSphincs | [`0x04FA426Ffb1c0c99810E087dbc11d67BE7F3363d`](https://sepolia.etherscan.io/address/0x04FA426Ffb1c0c99810E087dbc11d67BE7F3363d) | [`0x01fac0ef…2b0`](https://sepolia.etherscan.io/tx/0x01fac0ef37033080ee95095988d3de2133206e37042dd3b2701182bb623032b0) (block 12,299,289, 2026-12-09) |

- **Deployment:** deployed from [nconsigny/lean-account](https://github.com/nconsigny/lean-account) through the
  deterministic CREATE2 deployer.
- **Reproducibility:** `forge build` here reproduces the on-chain code byte for byte, metadata included.
  `foundry.toml` pins lean-account's remappings for that reason.
- **Use from an account:** lean-account holds an ERC-4337 account that verifies with it.

## legacy/

[`legacy/`](legacy/) is the whole SPHINCs- repository as it stood at `61b63f1`: verifiers, accounts, signers,
Verity models, docs, deployments and the JARDÍN write-up. It is a self-contained Foundry project, and
`legacy/lib` links to the root `lib/`:

```sh
git submodule update --init --recursive
cd legacy && forge build && forge test       # see legacy/README.md and legacy/CLAUDE.md
```

Paths in older links and in the ethresear.ch post (`src/keccak/…`, `signers/…`, `docs/…`) are now under `legacy/`.
The previously frozen verifiers (C6, C8, the JARDIN-layout originals, leanSphincs-23) are one level deeper, in
`legacy/legacy/`.

## License

MIT, see [LICENSE](LICENSE). The four files from ethereum/lean-sphincs are MIT OR Apache-2.0 (© Tom Wambsgans);
their notices are in [`licenses/`](licenses/).
