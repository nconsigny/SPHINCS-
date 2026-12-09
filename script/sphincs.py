"""leanSphincs in Python, used by gen.py to make the EVM test vectors. It is not the specification: that is
formal/Scheme/Spec.lean, which this file follows definition by definition (Lean's signer also stops its two searches
after 2^32 attempts). `python3 evm/sphincs.py` signs and verifies one message, in a few minutes."""

N = 18                    # bytes of a hash value
LAYERS = (5, 5, 18)       # tree heights, bottom layer first: 28 in all
K, A = 16, 10             # FORS: K trees of height A
V, W, T = 36, 16, 340     # WOTS+C: V chains of W positions, digits of sum T
MSG_LEN = 36              # bytes of a message
STANDARD, AUTOMATED = 10, 18    # the two pruning profiles: the signer keeps the first 2^10 leaves of the top tree, or all 2^18
SIG = N + K * (A + 1) * N + sum(4 + V * N + h * N for h in LAYERS)
TAG = b"leanSPHINCS"
CONTEXT = b"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340"    # 40 bytes: the parameter set
FRAME = b"\x00\x28" + CONTEXT   # FIPS 205's framing of a message under a context: 0x00 || len(CONTEXT) || CONTEXT

# Address types. 0 to 6 are FIPS 205's.
CHAIN, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF, ENCODING, SURROGATE, KEYS = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9


# Keccak-f[1600] and the two sponges over it (rate 136 bytes): Keccak-256 (Ethereum's) and SHAKE256.

def tables():
    rc, r, rho, x, y = [], 1, [], 1, 0
    for t in range(24):
        c = 0
        for j in range(7):
            r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
            if r & 2:
                c ^= 1 << ((1 << j) - 1)
        rc.append(c)                                            # the round constant
        x, y = y, (2 * x + 3 * y) % 5
        rho.append((x + 5 * y, (t + 1) * (t + 2) // 2 % 64))    # where lane t of the cycle goes, and its rotation
    return rc, rho


RC, RHO = tables()
MASK = 2**64 - 1
CHI = [((i + 1) % 5 + i // 5 * 5, (i + 2) % 5 + i // 5 * 5) for i in range(25)]


def keccak_f(s):
    """The permutation, on 25 lanes of 64 bits: lane (x, y) is s[x + 5 y]."""
    for rc in RC:
        c = [s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20] for x in range(5)]
        d = [c[x - 1] ^ (c[x - 4] << 1 | c[x - 4] >> 63) & MASK for x in range(5)]
        s = [s[i] ^ d[i % 5] for i in range(25)]                              # theta
        lane = s[1]
        for to, r in RHO:
            lane, s[to] = s[to], (lane << r | lane >> (64 - r)) & MASK         # rho and pi
        s = [s[i] ^ ~s[j] & s[k] for i, (j, k) in enumerate(CHI)]             # chi
        s[0] ^= rc                                                            # iota
    return s


def sponge(data, suffix, length):
    data += bytes([suffix]) + bytes(-(len(data) + 1) % 136)
    data = data[:-1] + bytes([data[-1] | 0x80])
    s = [0] * 25
    for at in range(0, len(data), 136):
        for i in range(17):
            s[i] ^= int.from_bytes(data[at + 8 * i:at + 8 * i + 8], "little")
        s = keccak_f(s)
    out = b"".join(x.to_bytes(8, "little") for x in s[:17])
    while len(out) < length:        # an output longer than a block: one more permutation for each 136 bytes
        s = keccak_f(s)
        out += b"".join(x.to_bytes(8, "little") for x in s[:17])
    return out[:length]


def keccak256(data):
    return sponge(data, 0x01, 32)


def shake256(data, length):
    return sponge(data, 0x1F, length)


# Hashes

def be32(x):
    return x.to_bytes(4, "big")


def adrs(layer, tree, typ, keypair=0, word2=0, word3=0):
    """The 22-byte compressed address of FIPS 205 (ADRSc, Section 11.2): layer (1 byte), tree (8), type (1),
    then the key pair and the two words (4 each), big-endian."""
    return bytes([layer]) + tree.to_bytes(8, "big") + bytes([typ]) + be32(keypair) + be32(word2) + be32(word3)


def th(P, address, x):
    return keccak256(P + address + x)[:N]


def secrets(P, S, count, address):
    """`count` secrets from one SHAKE256 call, N bytes each, in order."""
    return chunks(shake256(P + address + S, count * N), N)


def merkle(leaves, node):
    """The levels of a tree, leaves first; `node(z, i, x)` hashes the two children x of node i at height z."""
    levels = [leaves]
    while len(levels[-1]) > 1:
        low, z = levels[-1], len(levels)
        levels.append([node(z, i, low[2 * i] + low[2 * i + 1]) for i in range(len(low) // 2)])
    return levels


def climb(value, index, path, node):
    """The root from a leaf and its siblings."""
    for z, sibling in enumerate(path, 1):
        value = node(z, index >> z, value + sibling if (index >> (z - 1)) & 1 == 0 else sibling + value)
    return value


def chunks(x, size):
    return [x[i:i + size] for i in range(0, len(x), size)]


# WOTS+C: a one-time key of V chains, at (layer, tree, leaf)

def chain(P, layer, tree, leaf, i, value, start, end):
    for j in range(start, end):
        value = th(P, adrs(layer, tree, CHAIN, leaf, i, j), value)
    return value


def digits(P, layer, tree, leaf, M, counter):
    """The V digits of what a one-time key signs, 4 bits each, most significant first."""
    h = int.from_bytes(keccak256(P + adrs(layer, tree, ENCODING, leaf) + M + counter), "big")
    return [(h >> (256 - 4 * (i + 1))) & 15 for i in range(V)]


def wots_secrets(P, S, layer, tree, leaf):
    return secrets(P, S, V, adrs(layer, tree, WOTS_PRF, leaf))


def wots_pk(P, S, layer, tree, leaf):
    ends = [chain(P, layer, tree, leaf, i, x, 0, W - 1) for i, x in enumerate(wots_secrets(P, S, layer, tree, leaf))]
    return th(P, adrs(layer, tree, WOTS_PK, leaf), b"".join(ends))


def wots_sign(P, S, layer, tree, leaf, M):
    c = 0
    while sum(x := digits(P, layer, tree, leaf, M, be32(c))) != T:      # the least counter whose digits sum to T
        c += 1
    starts = wots_secrets(P, S, layer, tree, leaf)
    return be32(c) + b"".join(chain(P, layer, tree, leaf, i, starts[i], 0, x[i]) for i in range(V))


def wots_pk_from_sig(P, layer, tree, leaf, M, sig):
    x = digits(P, layer, tree, leaf, M, sig[:4])
    if sum(x) != T:
        return None
    ends = [chain(P, layer, tree, leaf, i, value, x[i], W - 1) for i, value in enumerate(chunks(sig[4:], N))]
    return th(P, adrs(layer, tree, WOTS_PK, leaf), b"".join(ends))


def tree_node(P, layer, tree):
    return lambda z, i, x: th(P, adrs(layer, tree, TREE, 0, z, i), x)


# FORS: K trees of 2^A secrets under the leaf (tree, leaf) of the bottom layer; tree c opens its secret `indices[c]`

def fors_node(P, tree, leaf, c):
    return lambda z, i, x: th(P, adrs(0, tree, FORS_TREE, leaf, z, (c << (A - z)) + i), x)


def fors_sign(P, S, tree, leaf, indices):
    roots, sig = b"", b""
    for c, s in enumerate(indices):
        node = fors_node(P, tree, leaf, c)
        sk = secrets(P, S, 1 << A, adrs(0, tree, FORS_PRF, leaf, 0, c << A))      # the address of the tree's first leaf
        levels = merkle([node(0, j, x) for j, x in enumerate(sk)], node)
        roots += levels[A][0]
        sig += sk[s] + b"".join(levels[z][(s >> z) ^ 1] for z in range(A))
    return th(P, adrs(0, tree, FORS_ROOTS, leaf), roots), sig


def fors_pk_from_sig(P, tree, leaf, indices, sig):
    roots = b""
    for c, (s, opening) in enumerate(zip(indices, chunks(sig, (A + 1) * N))):
        node = fors_node(P, tree, leaf, c)
        roots += climb(node(0, s, opening[:N]), s, chunks(opening[N:], N), node)
    return th(P, adrs(0, tree, FORS_ROOTS, leaf), roots)


# The digest of a message: FIPS 205's H_msg. It picks the leaf of the hypertree and the K FORS secrets.

def digest(R, P, root, m):
    d = keccak256(R + P + root + FRAME + m)
    bits = int.from_bytes(d[:20], "big")                                    # the K FORS indices, A bits each (160 bits)
    index = (int.from_bytes(d[20:23], "big") % 2**23) << 5 | d[23] % 2**5   # 28 bits: the leaf, bottom layer lowest
    return index, [(bits >> (160 - A * (c + 1))) & (2**A - 1) for c in range(K)]


def position(index, layer):
    """(tree, leaf) of the index at a layer."""
    e = index >> sum(LAYERS[:layer])
    return e >> LAYERS[layer], e % 2**LAYERS[layer]


# Key generation, signing, verification

def keygen(S, b):
    """The key of the seed S whose signer keeps the first 2^b leaves of the top tree; the nodes of the rest
    of the top tree are replaced by surrogates, so b changes the public key."""
    assert b in (STANDARD, AUTOMATED)
    o = shake256(TAG + bytes(6) + bytes([b]) + adrs(0, 0, KEYS) + S, N + 32)    # the profile b in P's place: a key per profile
    P, prf = o[:N], o[N:]
    node = tree_node(P, 2, 0)
    kept = merkle([wots_pk(P, S, 2, 0, j) for j in range(2**b)], node)
    # the surrogates of the top tree, from height b up, are the blocks of one SHAKE256 call: S never enters Keccak-256
    surrogates = secrets(P, S, LAYERS[2] - b, adrs(2, 0, SURROGATE)) if b < LAYERS[2] else []
    root = kept[b][0]
    for z, surrogate in enumerate(surrogates, b + 1):
        root = node(z, 0, root + surrogate)
    return P + root, (S, P, prf, root, b, kept, surrogates)


def sign(sk, m):
    S, P, prf, root, b, kept, surrogates = sk
    assert len(m) == MSG_LEN
    # the randomizer: the first of R0, R0 + 1, R0 + 2, ... whose index lands in the kept leaves
    o = keccak256(prf + P + FRAME + m)
    R0, i = int.from_bytes(o[:N], "big"), 0
    while True:
        R = ((R0 + i) % 2**(8 * N)).to_bytes(N, "big")
        index, indices = digest(R, P, root, m)
        if position(index, 2)[1] < 2**b:
            break
        i += 1
    M, fors = fors_sign(P, S, *position(index, 0), indices)
    sig = R + fors
    for layer in range(3):
        tree, leaf = position(index, layer)
        sig += wots_sign(P, S, layer, tree, leaf, M)
        if layer < 2:       # a lower tree is rebuilt
            levels = merkle([wots_pk(P, S, layer, tree, j) for j in range(2**LAYERS[layer])], tree_node(P, layer, tree))
            path, M = [levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])], levels[-1][0]
        else:
            path = [kept[z][(leaf >> z) ^ 1] for z in range(b)] + surrogates
        sig += b"".join(path)
    return sig


def verify(pk, m, sig):
    if len(pk) != 2 * N or len(m) != MSG_LEN or len(sig) != SIG:
        return False
    P, root, at = pk[:N], pk[N:], N + K * (A + 1) * N
    index, indices = digest(sig[:N], P, root, m)
    M = fors_pk_from_sig(P, *position(index, 0), indices, sig[N:at])
    for layer, height in enumerate(LAYERS):
        tree, leaf = position(index, layer)
        M = wots_pk_from_sig(P, layer, tree, leaf, M, sig[at:at + 4 + V * N])
        if M is None:
            return False
        at += 4 + V * N
        M = climb(M, leaf, chunks(sig[at:at + height * N], N), tree_node(P, layer, tree))
        at += height * N
    return M == root


if __name__ == "__main__":
    assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    assert shake256(b"", 4).hex() == "46b9dd2b"
    pk, sk = keygen(bytes(32), STANDARD)
    m = bytes(range(MSG_LEN))
    sig = sign(sk, m)
    assert len(sig) == SIG == 5646 and verify(pk, m, sig)
    assert not verify(pk, m[::-1], sig) and not verify(pk, m, sig[:-1] + bytes([sig[-1] ^ 1]))
    print("ok: public key", pk.hex())
