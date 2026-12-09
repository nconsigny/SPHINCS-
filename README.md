# SPHINCs- → leanSPHINCS

> **SPHINCs- is now [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).** Development continues there.
> This repository keeps the SPHINCs- research prototype that led to it, frozen in [`legacy/`](legacy/).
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

That work converged on one scheme, leanSPHINCS.

## The canonical variant: leanSPHINCS

[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) holds the scheme. Its specification is in Lean 4,
which also proves its security, and the repository has a reference EVM verifier and a Python signer. In short:

- FORS k = 16, a = 10;
- a hypertree of WOTS+C keys, h = 18 + 5 + 5, with v = 36, w = 16, T = 340;
- Keccak-256 with 18-byte hashes;
- 143-bit security;
- a 5,646-byte signature.

The scheme is under audit and the verifier may still change. Take parameters, gas and signature limits from that
repository, not from here.

A pre-audit build of the verifier (upstream `43aca8f`) is deployed on Sepolia at
[`0x04FA426Ffb1c0c99810E087dbc11d67BE7F3363d`](https://sepolia.etherscan.io/address/0x04FA426Ffb1c0c99810E087dbc11d67BE7F3363d),
from [nconsigny/lean-account](https://github.com/nconsigny/lean-account). Upstream has changed the verifier since.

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

MIT, see [LICENSE](LICENSE).
