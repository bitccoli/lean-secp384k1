# Lean 4 Formal Verification of `secp384k1`

Zero-dependency Lean 4 (`v4.36.0`, no Mathlib) formal verification of the arithmetic, curve parameters, primality certificates, elliptic-curve group laws, `safegcd` modular inversion, GLV scalar multiplication, and ECDSA/Schnorr protocol completeness of `libsecp384k1`, paired with a C90-to-Lean bit-for-bit differential test harness for both 64-bit and 32-bit backends.

All theorems are 100% kernel-checked with **zero `sorry`**, **zero `axiom`**, and **zero `native_decide`**.

## Module Inventory

| Module | What is Verified |
| --- | --- |
| `Secp384k1/Params.lean` | Field prime $P = 2^{384} - 25454517$, group order $N$, $N_C = 2^{384} - N$, $N_H = \lfloor N/2 \rfloor$, $B = 10$, $Q_{\text{twist}}$, $\beta$, $\lambda$, $G = (G_x, G_y)$, and exact limb decompositions. |
| `Secp384k1/Field8x52.lean` | 64-bit `field_8x52` (`src/field_8x52_impl.h`, `src/field_8x52_int128_impl.h`): `normalize_weak` tight bounds (`r.n7 ≤ M20 + 65`, no `uint64_t` overflow for `m ≤ 32`), canonical `normalize` (`< P`), `normalizes_to_zero`, `add`, `negate`, `half`, `mul_inner`/`sqr_inner` (every `VERIFY_BITS` / `VERIFY_BITS_128` assertion including `c5 < 2^118 - 2^104`, `c6 < 2^66`, `r7 < 2^21`), mod-$P$ equivalence, and `to_storage`/`from_storage` roundtrip. |
| `Secp384k1/FieldSqrt.lean` | `secp384k1_fe_sqrt` 384-bit addition chain (`src/field_impl.h:37-135`): exact exponent equals $(P+1)/4$, `feSqrtMod a = a^((P+1)/4) % P` for all $a$, and quadratic residue square-root identity. |
| `Secp384k1/Scalar6x64.lean` | 64-bit `scalar_6x64` (`src/scalar_6x64_impl.h`): `check_overflow`, `is_high`, `reduce`, `add` (with overflow bit), `negate`, `half`, and full 768-to-384 `mul` reduction mod $N$. |
| `Secp384k1/Modinv64.lean` | Bernstein–Yang `safegcd` (`src/modinv64_impl.h`): `secp384k1_const_modinfo_fe` and `secp384k1_const_modinfo_scalar` exactness, 384-bit iteration bound ($\lfloor(49 \cdot 384 + 57)/17\rfloor = 1110 \le 18 \cdot 62$), `fe_to/from_signed62` and `scalar_to/from_signed62` exact roundtrips, `divstep` loop invariant, batched 2×2 transition matrix `update_de_fg_62` invariant, and `int128` non-overflow bounds. |
| `Secp384k1/Limbs32.lean` | 32-bit `SECP384K1_WIDEMUL_INT64` backends (`src/field_15x26_impl.h`, `src/scalar_12x32_impl.h`, `src/modinv32_impl.h`): `field_15x26` `normalize_weak` & canonical `normalize` (`< P`, no `uint32_t` overflow for `m ≤ 32`), `mul_inner` `uint64_t` accumulator non-overflow + mod-$P$ reduction (`fe15_mul_reduce_mod_P`), `scalar_12x32` constants/reduce/add/negate/half (`negate12_correct`, `half12_correct`), and `modinv32` (`signed30`) modulus constants, exact `signed30_roundtrip`, and 37-batch bound ($37 \cdot 30 = 1110$). |
| `Secp384k1/CurveProofs.lean` | $P \equiv 7 \pmod{12}$, $\beta^3 \equiv 1 \pmod P$, $\lambda^3 \equiv 1 \pmod N$, $G$ on $y^2 = x^3 + 10$ with even $G_y$, $N + 3 Q_{\text{twist}} = 2(P + 1)$, cubic non-residuosity of $-10 \pmod P$ (`2Q = ∞ ↔ Q = ∞`), GLV lattice determinant/kernel/Eisenstein norm, and the universal Babai decomposition theorem (`splitLambda_correct`) proving `r1 + λ·r2 ≡ k (mod N)` and `min(r_i, N - r_i) < K_i_BOUND < 2^192` for **all** $0 \le k < N$. |
| `Secp384k1/ECPP.lean` | Standalone Goldwasser–Kilian ECPP verifier and embedded 20-step primality certificate chains for $P$, $N$, and $Q_{\text{twist}}$ (60 total steps terminating at base prime `0x54c8a7`). |
| `Secp384k1/GroupFormulas.lean` | Exact $\mathbb{Z}$-polynomial curve preservation ($Y_3^2 = X_3^3 + b Z_3^6$) and affine chord-and-tangent equivalence for `gej_double`, `gej_add_var`, `gej_add_ge_var`, `gej_add_zinv_var`, branchless Brier–Joye `gej_add_ge` (normal, doubling, degenerate `y1 = -y2`, and inverse cases), and GLV endomorphism $\phi(X, Y, Z) = (\beta X, Y, Z)$ homomorphism laws. |
| `Secp384k1/Protocol.lean` | Universal GLV scalar multiplication (`glv_ecmult_correct`) and 4-way GLV double-scalar multiplication (`glv_double_ecmult_correct`), ECDSA sign/verify completeness with Low-$S$ normalization (`ecdsa_sign_verify_complete`), and Schnorr sign/verify completeness (`schnorr_sign_verify_complete`). |
| `Secp384k1/Ecmult.lean` | wNAF recoding (`wnafStep_correct`, `wnafAux_correct`: exact reconstruction, odd digit bounds, sparsity), Montgomery's trick / batch inversion (`batchInv_correct`), constant-time `ecmult_gen` blinding (`ecmult_gen_blinding_correct`), Joye–Tunstall odd-window `ecmult_const` (`wnafConstStep_correct`, `wnafConstAux_correct`, `ecmult_const_skew_correct`), and binary double-and-add (`smulBinary_correct`). |
| `Secp384k1/Modules.lean` | All 7 optional modules (`src/modules/`): `ecdh` symmetry, `extrakeys` x-only tweaking, `recovery` ECDSA public key recovery (standard + Low-$S$), `schnorrsig` BIP-340 even-Y adjustment, `musig` $n$-signer MuSig2 key/nonce/signature aggregation, `silentpayments` sender/receiver agreement, and `ellswift` constants + fraction identities. |
| `Secp384k1/Encoding.lean` | Big-endian $n$-byte bijectivity, 48-byte (`b48`) field/scalar serialization roundtrips, 97-byte uncompressed (`0x04 || x || y`) and 49-byte compressed (`0x02/0x03 || x`) public key encoding roundtrips. |
| `Secp384k1/TablesDerHash.lean` | Precomputed `secp384k1_pre_g` (`1G..15G`), `secp384k1_pre_g_192` (`1·2^192·G..7·2^192·G` via 192 Jacobian doublings from $G$), and `ecmult_gen_prec_table[0][0]` verification; strict BIP-66 DER ECDSA roundtrip (`derSigParse (derSigEncode r s) = some (r, s)`); and pure-kernel SHA-384 `Ch`/`Maj` bitwise equivalences. |
| `Secp384k1/Sha384.lean` | Full 80-round FIPS 180-4 SHA-384, RFC 2104 HMAC-SHA-384, BIP-340 tagged SHA-384, and RFC 6979 HMAC-SHA-384 deterministic nonce generation (`src/hash_impl.h`), with NIST FIPS 180-4 & RFC 4231 test vectors kernel-checked by `decide`. |
| `Secp384k1/LlvmEquiv.lean` + `c_equiv/` | Automated C90 LLVM-IR → Lean 4 `BitVec 64` translator (`clang -O1 -S -emit-llvm`) and **universal (`∀`) bit-for-bit equivalence theorems** proving compiled C90 LLVM IR (`fe_normalize_weak`, `fe_negate_m1`, `fe_add`, `fe_half`, `fe_to_storage`, `fe_from_storage`) matches `Field8x52` across all 64-bit machine-word inputs. |
| `Secp384k1/DiffHarness.lean` | Compiled Lean executable that runs all 60 ECPP steps and emits edge-case, max-magnitude, `b48`, strict DER, `ecmult_gen` + `ecmult` + `ecmult_const`, `ecdsa_sig_sign`/`verify`, `sha384`/`hmac`/`tagged`/`rfc6979`, and optional module (`ecdh`, `recovery`, `schnorrsig`, `extrakeys`, `ellswift`) vectors for bit-for-bit C90 differential testing on both 64-bit and 32-bit backends. |
| `../lean-mathlib/Secp384k1Mathlib/WeierstrassBridge.lean` | Optional Mathlib `v4.36.0` bridge: concrete `WeierstrassCurve` (`Δ = -43200 ≠ 0`), concrete `PrimeOrderGroup` instances on `WeierstrassCurve.Affine.Point` & `WeierstrassCurve.Jacobian.Point` `N`-torsion subgroups, unconditional `feSqrtMod` via Fermat's Little Theorem, unconditional `Nat.Prime 0x54c8a7`, and full Goldwasser–Kilian ECPP chain induction (`P_prime_of_hasse`, `N_prime_of_hasse`, `Q_TWIST_prime_of_hasse`). |
| `../lean-mathlib/Secp384k1Mathlib/CryptoSecurity.lean` | Cryptographic security reductions over `ZMod N` & concrete `AffineNTorsion`: BIP-340 Schnorr special soundness (forking DL extractor), SHVZK simulator, ECDSA nonce-reuse key & nonce extractor, and $n$-signer MuSig2 aggregation soundness. |
| `c_diff/ct_test.c` | Valgrind (`ctgrind`) / MSan constant-time test harness exercising `fe_inv`, `scalar_inverse`, `scalar_split_lambda`, `gej_add_ge`, `ecmult_gen_ge`, and `ecdsa_sig_sign` with secret-tainted inputs on both 64-bit and 32-bit backends. |

## Reproducing Locally

```bash
# 1. Build and kernel-check all Lean 4 proofs + reference executable
cd lean
lake build

# 2. Run C90 differential verification on BOTH 64-bit (8x52/6x64) and 32-bit (15x26/12x32) backends
./c_diff/run_diff.sh

# On Linux (with both UBSan and ASan):
SANITIZERS=undefined,address ./c_diff/run_diff.sh

# 3. (Optional) Build the Mathlib v4.36.0 WeierstrassCurve & ECPP bridge
cd ../lean-mathlib
lake exe cache get
lake build

# 4. (Optional, Linux) Run Valgrind constant-time verification
cd ..
clang -O2 -Isrc -Iinclude -DVALGRIND -DSECP384K1_WIDEMUL_INT128 \
  lean/c_diff/ct_test.c src/precomputed_ecmult.c src/precomputed_ecmult_gen.c -o /tmp/ct_test_64
valgrind --error-exitcode=1 /tmp/ct_test_64
```
