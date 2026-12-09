"""
Adversarial Verification & Reproducibility Suite (Layer 3)
==========================================================
Paper: Complex John-Barthe Whitening, Partial-Transpose Bell Deflation for
       Fermionic Slater Entropy and SIC-POVMs, and Double-Hadamard QFT
       Optimality on Lambda^k(U(m))

Tests every theorem, numerical experiment, non-separable PPT state, QFT parity
law, complex coupled trace identity, manuscript Table value, Figure datum,
and Lean 4 source integrity.
"""

from __future__ import annotations

import math
import re
from itertools import combinations
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# Numerical helper utilities
# ---------------------------------------------------------------------------

def slater_ipr(U: np.ndarray) -> float:
    """Compute ||u_1 ^ ... ^ u_k||_4^4 = sum_{|I|=k} |det(U_I)|^4."""
    m, k = U.shape
    total = 0.0
    for idx in combinations(range(m), k):
        d = np.linalg.det(U[list(idx), :])
        total += (abs(d) ** 2) ** 2
    return float(total)


def lambda_k_l4(U: np.ndarray, k: int) -> float:
    """Compute ||Lambda^k(U)||_4^4 = sum_{|I|=|J|=k} |det(U_{I,J})|^4."""
    m = U.shape[0]
    combs = list(combinations(range(m), k))
    total = 0.0
    for r in combs:
        Ur = U[list(r), :]
        for c in combs:
            d = np.linalg.det(Ur[:, list(c)])
            total += (abs(d) ** 2) ** 2
    return float(total)


def random_haar_unitary(rng: np.random.Generator, m: int) -> np.ndarray:
    Z = (rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m))) / np.sqrt(2.0)
    Q, R = np.linalg.qr(Z)
    ph = np.diag(R) / np.abs(np.diag(R))
    return Q * ph[None, :]


def partial_transpose_3x3(M: np.ndarray) -> np.ndarray:
    """Partial transpose T_2 on C^3 x C^3 (9x9 matrix)."""
    return M.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)


def phi_c_from_M(M: np.ndarray) -> float:
    """Exact tensor contraction Phi_C(M) = sum_{i,j,k,a,b,c} eps_{ijk} eps_{abc}
       sum_{i',j',k',a',b',c'} eps_{i'j'k'} eps_{a'b'c'} M_{(i,i'),(a,a')} M_{(j,j'),(b,b')} M_{(k,k'),(c,c')}."""
    M4 = M.reshape(3, 3, 3, 3)
    # Build 3x3x3 Levi-Civita tensor
    eps = np.zeros((3, 3, 3), dtype=float)
    eps[0, 1, 2] = eps[1, 2, 0] = eps[2, 0, 1] = 1.0
    eps[0, 2, 1] = eps[2, 1, 0] = eps[1, 0, 2] = -1.0
    # Compute 3-fold contraction via einsum
    # Index order: M_{(i,i'),(a,a')} = M4[i, i', a, a']
    # Note: for separable M = 9 E[x x^dag \otimes x x^dag],
    # E[|det(x,y,z)|^4] = (1/729) sum eps_{ijk} eps_{i'j'k'} eps_{abc} eps_{a'b'c'}
    #   M4[i, i', a, a'] M4[j, j', b, b'] M4[k, k', c, c']
    # Wait: det(x,y,z)^2 * conj(det(x,y,z))^2 =
    #   sum eps_{ijk} x_i y_j z_k * eps_{i'j'k'} x_{i'} y_{j'} z_{k'}
    #     * eps_{abc} conj(x_a y_b z_c) * eps_{a'b'c'} conj(x_{a'} y_{b'} z_{c'})
    #   = sum eps_{ijk} eps_{i'j'k'} eps_{abc} eps_{a'b'c'}
    #     (x_i x_{i'} conj(x_a x_{a'})) * (y_j y_{j'} conj(y_b y_{b'})) * (z_k z_{k'} conj(z_c z_{c'}))
    # Yes! Exact!
    T1 = np.einsum("ijk,iab->jkab", eps, M4.reshape(3, 3, 9))
    # Easier and faster: factorize over permutations (6 perms for each eps)
    perms = [
        ((0, 1, 2), 1.0), ((1, 2, 0), 1.0), ((2, 0, 1), 1.0),
        ((0, 2, 1), -1.0), ((2, 1, 0), -1.0), ((1, 0, 2), -1.0),
    ]
    # Build P_sym-contracted tensor A_{i,a, j,b, k,c} = sum_{i',j',k',a',b',c'} ...
    # Even simpler: T[(i,a),(j,b),(k,c)] = M4[i, :, a, :] -> 9x9? No, sum over 4 perms:
    # Let's do two steps:
    # B[i,j,k, a,b,c] = sum_{p1, p2} sgn(p1) sgn(p2) M4[i, p1[0], a, p2[0]] M4[j, p1[1], b, p2[1]] M4[k, p1[2], c, p2[2]]
    val = 0.0 + 0.0j
    for p, sp in perms:
        for q, sq in perms:
            # sum_{p', q'} sp' sq' M4[p0, p'0, q0, q'0] M4[p1, p'1, q1, q'1] M4[p2, p'2, q2, q'2]
            # Notice for fixed (p, q), the 3x3 matrix W[r, c] = M4[p[r], ..., q[r], ...]?
            # Wait: p'[0], q'[0] both appear in factor 0, so sum_{p', q'} sp' sq' prod_r M4[p_r, p'_r, q_r, q'_r]
            # Let K_r[u, v] = M4[p[r], u, q[r], v] (3x3 matrices for r=0,1,2)
            # We need sum_{p', q'} sgn(p') sgn(q') K_0[p'0, q'0] K_1[p'1, q'1] K_2[p'2, q'2]
            # which is the mixed discriminant of (K_0, K_1, K_2) = det(K_0+K_1+K_2) - ...
            # Directly summing over 6*6 = 36 pairs (p', q') is tiny (36*36 = 1296 ops total)!
            K0 = M4[p[0], :, q[0], :]
            K1 = M4[p[1], :, q[1], :]
            K2 = M4[p[2], :, q[2], :]
            s = 0.0 + 0.0j
            for pp, spp in perms:
                for qp, sqp in perms:
                    s += (spp * sqp) * K0[pp[0], qp[0]] * K1[pp[1], qp[1]] * K2[pp[2], qp[2]]
            val += (sp * sq) * s
    return float(np.real(val))


# ---------------------------------------------------------------------------
# 1. Theorem 2.1: Complex John-Barthe SL(k, C) Whitening
# ---------------------------------------------------------------------------

def test_complex_john_barthe_whitening_random_frames():
    """Verify Theorem 2.1: SL(k, C) whitening reaches isotropy and lowers IPR."""
    rng = np.random.default_rng(202601)
    for k, m in [(2, 5), (3, 7), (3, 9), (4, 8)]:
        U = random_haar_unitary(rng, m)[:, :k]
        # Perturb rows non-equinormly
        D = np.diag(np.linspace(0.5, 1.8, m))
        Q, _ = np.linalg.qr(D @ U)
        r = Q  # m x k, Q^dag Q = I_k
        # Minimize F(A) = sum_i (r_i^dag A r_i)^2 over A = exp(H), Tr(H) = 0 (Hermitian)
        # Parameterize traceless Hermitian k x k matrix H with k^2 - 1 real params
        def unpack_H(theta: np.ndarray) -> np.ndarray:
            H = np.zeros((k, k), dtype=complex)
            idx = 0
            for i in range(k - 1):
                H[i, i] = theta[idx]
                idx += 1
            H[k - 1, k - 1] = -np.sum(np.diag(H)[: k - 1])
            for i in range(k):
                for j in range(i + 1, k):
                    H[i, j] = theta[idx] + 1j * theta[idx + 1]
                    H[j, i] = np.conj(H[i, j])
                    idx += 2
            return H

        def obj(theta: np.ndarray) -> float:
            H = unpack_H(theta)
            evals, evecs = np.linalg.eigh(H)
            A = (evecs * np.exp(evals)[None, :]) @ evecs.conj().T
            q = np.real(np.einsum("ij,jk,ik->i", r.conj(), A, r))
            return float(np.sum(q * q))

        res = minimize(obj, np.zeros(k * k - 1), method="BFGS", options={"gtol": 1e-10})
        H = unpack_H(res.x)
        evals, evecs = np.linalg.eigh(H)
        A = (evecs * np.exp(evals)[None, :]) @ evecs.conj().T
        A_half = (evecs * np.exp(0.5 * evals)[None, :]) @ evecs.conj().T
        # Verify det(A) = 1
        assert np.isclose(np.real(np.linalg.det(A)), 1.0, atol=1e-10)
        # Compute induced isotropic measure mu_U on CP^{k-1}
        # Note: r_i^dag A r_i = ||A^{1/2} r_i^T||^2, so row-wise z = r @ A_half.T
        z = r @ A_half.T
        norms_sq = np.real(np.sum(np.conj(z) * z, axis=1))
        w = norms_sq ** 2
        w /= np.sum(w)
        x = z / np.sqrt(norms_sq)[:, None]
        cov = sum(w[i] * np.outer(x[i], x[i].conj()) for i in range(m))
        assert np.allclose(cov, np.eye(k) / k, atol=1e-6)
        # Verify exact equality ||u1^...^uk||_4^4 >= (k^{2k}/(k! m^k)) E_mu[|det|^4]
        lhs = slater_ipr(r)
        # Compute E_mu[|det|^4] directly for k=2,3
        if k <= 3:
            # Using sum_{I} (prod_{i in I} w_i) |det(x_I)|^4 * k!
            e_det4 = 0.0
            for idx in combinations(range(m), k):
                pw = math.prod(w[i] for i in idx)
                d = np.linalg.det(x[list(idx), :])
                e_det4 += math.factorial(k) * pw * (abs(d) ** 4)
            rhs = (k ** (2 * k) / (math.factorial(k) * (m ** k))) * e_det4
            assert lhs >= rhs - 1e-11
            # Verify equality factor is (F(A) / (k^2/m))^k >= 1
            ratio = (np.sum(norms_sq ** 2) / (k * k / m)) ** k
            assert np.isclose(lhs, rhs * ratio, rtol=1e-9, atol=1e-11)


# ---------------------------------------------------------------------------
# 2. Theorem 3.1: Partial-Transpose Bell Deflation on Separable & General PPT
# ---------------------------------------------------------------------------

def test_ppt_cubic_identity_and_bell_deflation_separable():
    """Verify Phi_C(M) = 81 - 9 Tr(M^2) + 2 Tr(M^3) + 2 Tr((M^{T_2})^3) >= 243/4 + (5/9)(S-27/2)^2
       on random isotropic frames in C^3."""
    rng = np.random.default_rng(202602)
    omega_ket = np.zeros(9, dtype=complex)
    for i in range(3):
        omega_ket[3 * i + i] = 1.0 / np.sqrt(3.0)
    P_bell = np.outer(omega_ket, omega_ket.conj())

    for m in [3, 5, 7, 11]:
        U = random_haar_unitary(rng, m)[:, :3]
        # Construct isotropic measure from rows of U: w_i = ||r_i||^2 / 3
        norms_sq = np.real(np.sum(np.conj(U) * U, axis=1))
        w = norms_sq / 3.0
        x = U / np.sqrt(norms_sq)[:, None]
        M = np.zeros((9, 9), dtype=complex)
        for i in range(m):
            v = np.kron(x[i], x[i])
            M += 9.0 * w[i] * np.outer(v, v.conj())
        M_pt = partial_transpose_3x3(M)
        # 1. Exact Bell eigenvector M^{T_2}|Omega> = 3|Omega>
        assert np.allclose(M_pt @ omega_ket, 3.0 * omega_ket, atol=1e-12)
        # 2. N = M^{T_2} - 3|Omega><Omega| >= 0, Tr(N) = 6, Tr(N^2) = S - 9
        N = M_pt - 3.0 * P_bell
        evals_N = np.linalg.eigvalsh(N)
        assert np.min(evals_N) >= -1e-12
        S = float(np.real(np.trace(M @ M)))
        assert np.isclose(np.real(np.trace(N)), 6.0, atol=1e-12)
        assert np.isclose(np.real(np.trace(N @ N)), S - 9.0, atol=1e-12)
        # 3. Direct E[|det|^4] * 729 vs closed cubic trace formula
        e_det4 = 0.0
        for i1, i2, i3 in combinations(range(m), 3):
            d = np.linalg.det(np.vstack([x[i1], x[i2], x[i3]]))
            e_det4 += 6.0 * w[i1] * w[i2] * w[i3] * (abs(d) ** 4)
        phi_direct = 729.0 * e_det4
        phi_formula = float(
            81.0 - 9.0 * S + 2.0 * np.real(np.trace(M @ M @ M))
            + 2.0 * np.real(np.trace(M_pt @ M_pt @ M_pt))
        )
        assert np.isclose(phi_direct, phi_formula, rtol=1e-11, atol=1e-11)
        assert np.isclose(phi_c_from_M(M), phi_formula, rtol=1e-11, atol=1e-11)
        # 4. Bell-deflated quadratic lower bound
        parabola = 243.0 / 4.0 + (5.0 / 9.0) * (S - 13.5) ** 2
        assert phi_formula >= parabola - 1e-11
        assert phi_formula >= 243.0 / 4.0 - 1e-11


def test_ppt_cubic_identity_on_general_nonseparable_symmetric_matrices():
    """Verify Theorem 3.1 identity and Bell lower bound on general (including non-separable)
       PPT symmetric operators M in Herm(Sym^2(C^3)) with Tr_2(M) = 3 I_3."""
    rng = np.random.default_rng(202603)
    # Build orthonormal basis of Sym^2(C^3) (dim 6 inside C^9)
    B = np.zeros((9, 6), dtype=complex)
    B[0, 0] = 1.0  # |00>
    B[4, 1] = 1.0  # |11>
    B[8, 2] = 1.0  # |22>
    B[1, 3] = B[3, 3] = 1.0 / np.sqrt(2.0)  # (|01>+|10>)/sqrt(2)
    B[2, 4] = B[6, 4] = 1.0 / np.sqrt(2.0)  # (|02>+|20>)/sqrt(2)
    B[5, 5] = B[7, 5] = 1.0 / np.sqrt(2.0)  # (|12>+|21>)/sqrt(2)
    P_sym = B @ B.conj().T
    M_iso = 1.5 * P_sym

    # Build a basis of traceless-partial-trace Hermitian traceless perturbations in Sym^2(C^3)
    def partial_tr2(X: np.ndarray) -> np.ndarray:
        return np.einsum("ijik->jk", X.reshape(3, 3, 3, 3))

    for _ in range(8):
        G = rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6))
        H6 = G + G.conj().T
        H9 = B @ H6 @ B.conj().T
        # Project out partial trace: for X in Sym^2, Tr_2(P_sym (A \otimes I) P_sym) = (5/4) A + (1/4) Tr(A) I
        # Exact projection to ker(Tr_2) inside Sym^2(C^3):
        R = partial_tr2(H9)
        trR = np.trace(R)
        # Solve (5/4) A + (1/4) Tr(A) I = R => Tr(A) = (1/2) Tr(R), A = (4/5)(R - (1/8) Tr(R) I)
        A = 0.8 * (R - 0.125 * trR * np.eye(3))
        corr = P_sym @ (np.kron(A, np.eye(3)) + np.kron(np.eye(3), A)) @ P_sym * 0.5
        # Verify Tr_2(corr) == R
        assert np.allclose(partial_tr2(corr), R, atol=1e-12)
        D = H9 - corr
        assert np.allclose(partial_tr2(D), 0.0, atol=1e-12)
        # Scale D so M = M_iso + eps * D is strictly PPT (and generically non-separable)
        lam_min = min(np.min(np.linalg.eigvalsh(B.conj().T @ D @ B)),
                      np.min(np.linalg.eigvalsh(partial_transpose_3x3(D))))
        eps = 0.5 / (abs(lam_min) + 1.0)
        M = M_iso + eps * D
        M_pt = partial_transpose_3x3(M)
        assert np.min(np.linalg.eigvalsh(B.conj().T @ M @ B)) > 0
        assert np.min(np.linalg.eigvalsh(M_pt)) > 0
        S = float(np.real(np.trace(M @ M)))
        phi_tensor = phi_c_from_M(M)
        phi_trace = float(
            81.0 - 9.0 * S + 2.0 * np.real(np.trace(M @ M @ M))
            + 2.0 * np.real(np.trace(M_pt @ M_pt @ M_pt))
        )
        assert np.isclose(phi_tensor, phi_trace, rtol=1e-11, atol=1e-11)
        assert phi_trace >= 243.0 / 4.0 + (5.0 / 9.0) * (S - 13.5) ** 2 - 1e-11


# ---------------------------------------------------------------------------
# 3. Exact Extremizers: SIC-POVMs, MUBs, Gaussian Cuboctahedron, Hodge Duality
# ---------------------------------------------------------------------------

def test_hesse_sic_four_mubs_and_gaussian_cuboctahedron():
    """Verify exact saturation by Hesse SIC (m=9), 4 MUBs (m=12), C^2 SIC (m=4),
       3 MUBs (m=6), and exact U_{6,3}^{(i)} (7/128) in Gr(3, C^6)."""
    w = np.exp(2j * np.pi / 3.0)
    # 1. Hesse SIC-POVM in C^3 (9 fiducial rays)
    hesse = np.array([
        [0, 1, -1], [0, 1, -w], [0, 1, -w**2],
        [-1, 0, 1], [-w, 0, 1], [-w**2, 0, 1],
        [1, -1, 0], [1, -w, 0], [1, -w**2, 0],
    ], dtype=complex) / np.sqrt(6.0)
    assert np.allclose(hesse.conj().T @ hesse, np.eye(3), atol=1e-13)
    assert np.isclose(slater_ipr(hesse), 1.0 / 72.0, rtol=1e-13, atol=1e-14)
    assert np.isclose(-np.log2(slater_ipr(hesse)), np.log2(72.0), atol=1e-13)

    # 2. Complete 4 MUBs in C^3 (12 rays)
    mubs4 = np.vstack([
        np.eye(3, dtype=complex),
        np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / np.sqrt(3.0),
        np.array([[1, w, w], [1, w**2, 1], [1, 1, w**2]], dtype=complex) / np.sqrt(3.0),
        np.array([[1, w**2, w**2], [1, w, 1], [1, 1, w]], dtype=complex) / np.sqrt(3.0),
    ]) / 2.0
    assert np.allclose(mubs4.conj().T @ mubs4, np.eye(3), atol=1e-13)
    assert np.isclose(slater_ipr(mubs4), 3.0 / 512.0, rtol=1e-13, atol=1e-14)

    # 3. C^2 Tetrahedral SIC-POVM (m=4) and 3 MUBs (m=6)
    t_sic = np.array([
        [1, 0],
        [1 / np.sqrt(3), np.sqrt(2 / 3)],
        [1 / np.sqrt(3), np.sqrt(2 / 3) * w],
        [1 / np.sqrt(3), np.sqrt(2 / 3) * w**2],
    ], dtype=complex) / np.sqrt(2.0)
    assert np.allclose(t_sic.conj().T @ t_sic, np.eye(2), atol=1e-13)
    assert np.isclose(slater_ipr(t_sic), 1.0 / 6.0, rtol=1e-13)

    mubs3 = np.array([
        [1, 0], [0, 1],
        [1 / np.sqrt(2), 1 / np.sqrt(2)], [1 / np.sqrt(2), -1 / np.sqrt(2)],
        [1 / np.sqrt(2), 1j / np.sqrt(2)], [1 / np.sqrt(2), -1j / np.sqrt(2)],
    ], dtype=complex) / np.sqrt(3.0)
    assert np.allclose(mubs3.conj().T @ mubs3, np.eye(2), atol=1e-13)
    assert np.isclose(slater_ipr(mubs3), 2.0 / 27.0, rtol=1e-13)

    # 4. Phase-twisted Gaussian cuboctahedron U_{6,3}^{(i)} in Gr(3, C^6)
    U63 = np.array([
        [1, 1, 0], [1, -1, 0],
        [1, 0, 1j], [1, 0, -1j],
        [0, 1, 1], [0, 1, -1],
    ], dtype=complex) / 2.0
    assert np.allclose(U63.conj().T @ U63, np.eye(3), atol=1e-13)
    assert np.isclose(slater_ipr(U63), 7.0 / 128.0, rtol=1e-14)
    assert 3.0 / 64.0 < slater_ipr(U63) < 3.0 / 50.0


def test_complex_hodge_duality_and_random_gr3_universal_floor():
    """Verify complex Hodge duality ||Lambda^k(U)||_4^4 = ||Lambda^{m-k}(U_perp)||_4^4
       and unconditional 81/(8 m^3) floor across 60 random complex frames."""
    rng = np.random.default_rng(202604)
    for m in [4, 5, 6]:
        Q = random_haar_unitary(rng, m)
        assert np.isclose(slater_ipr(Q[:, :2]), slater_ipr(Q[:, 2:]), rtol=1e-12, atol=1e-13)
    for m in [5, 6, 7, 8, 9, 10]:
        floor = 81.0 / (8.0 * (m ** 3))
        for _ in range(10):
            U = random_haar_unitary(rng, m)[:, :3]
            assert slater_ipr(U) >= floor - 1e-12


# ---------------------------------------------------------------------------
# 4. Theorem 4.1 & 5.1: Non-Complex-Hadamard Ceilings, Trace Identity & QFT
# ---------------------------------------------------------------------------

def test_complex_coupled_trace_identity_arbitrary_matrices():
    """Verify Theorem 5.1 on arbitrary non-unitary complex matrices m=3..7."""
    rng = np.random.default_rng(202605)
    for m in [3, 4, 5, 6, 7]:
        U = rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m))
        lhs = 2.0 * lambda_k_l4(U, 2)
        abs2 = np.abs(U) ** 2
        s4 = float(np.sum(abs2 ** 2))
        A = (U * abs2) @ U.conj().T
        re_tr_a2 = float(np.real(np.trace(A @ A)))
        B = abs2 @ abs2.T
        frob_b2 = float(np.sum(B ** 2))
        C = (U ** 2) @ (U ** 2).conj().T
        frob_c2 = float(np.sum(np.abs(C) ** 2))
        rhs = s4 ** 2 - 4.0 * re_tr_a2 + 2.0 * frob_b2 + frob_c2
        assert np.isclose(lhs, rhs, rtol=1e-11, atol=1e-11)


def test_qft_parity_law_and_double_hadamard_optimality():
    """Verify Corollary 5.2 exact QFT formula for m=2..12 and unconditional floors."""
    for m in range(2, 13):
        j = np.arange(m)
        F = np.exp(2j * np.pi * np.outer(j, j) / m) / np.sqrt(m)
        val = lambda_k_l4(F, 2)
        pred = 1.5 * (1.0 - 1.0 / m) if (m % 2 == 1) else (1.5 - 1.0 / m)
        assert np.isclose(val, pred, rtol=1e-12, atol=1e-12)
        # Strictly above U(m) design floor (4/3)(1 - 1/m)
        u_floor = (4.0 / 3.0) * (1.0 - 1.0 / m)
        assert val > u_floor - 1e-12
    # Check random Haar unitaries satisfy Lambda^2(U(m)) >= (4/3)(1-1/m) and Lambda^3(U(m)) >= (27/16)(1-1/m)(1-2/m)
    rng = np.random.default_rng(202606)
    for m in [5, 6, 7]:
        for _ in range(5):
            U = random_haar_unitary(rng, m)
            assert lambda_k_l4(U, 2) >= (4.0 / 3.0) * (1.0 - 1.0 / m) - 1e-12
            if m <= 7:
                assert lambda_k_l4(U, 3) >= (27.0 / 16.0) * (1.0 - 1.0 / m) * (1.0 - 2.0 / m) - 1e-12


def test_manuscript_table_and_figure_decimals():
    """Cross-check every reported decimal rounding in Tables 1-3 and Figures 1-3."""
    # Table 1: E_k^C, C_k^C / k!, and C_k^R / k!
    from fractions import Fraction
    expected_ek = {
        1: Fraction(1, 1), 2: Fraction(1, 3), 3: Fraction(1, 12),
        4: Fraction(9, 500), 5: Fraction(4, 1125), 6: Fraction(100, 151263),
    }
    for k, ek_ref in expected_ek.items():
        ek_val = Fraction(math.factorial(k) * math.factorial(k + 1), (k ** k) * ((k + 1) ** k))
        assert ek_val == ek_ref, f"E_{k}^C mismatch: {ek_val} vs {ek_ref}"
    expected_c = {1: 1.0, 2: 4 / 3, 3: 27 / 16, 4: 256 / 125, 5: 3125 / 1296, 6: 46656 / 16807}
    for k, val in expected_c.items():
        ck_over_fact = ((k ** k) * (k + 1)) / ((k + 1) ** k)
        assert np.isclose(ck_over_fact, val, rtol=1e-14)
    assert f"{4/3:.4f}" == "1.3333"
    assert f"{27/16:.4f}" == "1.6875"
    assert f"{256/125:.4f}" == "2.0480"
    assert f"{3125/1296:.4f}" == "2.4113"
    assert f"{46656/16807:.4f}" == "2.7760"
    # Verify real comparison column C_k^R / k! = k^k (k+1)(k+2) / (2 (k+2)^k) for k=1..6
    expected_r = {
        1: Fraction(1, 1), 2: Fraction(3, 2), 3: Fraction(54, 25),
        4: Fraction(80, 27), 5: Fraction(9375, 2401), 6: Fraction(5103, 1024),
    }
    for k, r_ref in expected_r.items():
        r_val = Fraction((k ** k) * (k + 1) * (k + 2), 2 * ((k + 2) ** k))
        assert r_val == r_ref, f"C_{k}^R/k! mismatch: {r_val} vs {r_ref}"
    assert f"{float(expected_r[4]):.4f}" == "2.9630"
    assert f"{float(expected_r[5]):.4f}" == "3.9046"
    assert f"{float(expected_r[6]):.4f}" == "4.9834"
    assert f"{16/15:.4f}" == "1.0667"
    assert f"{405/392:.4f}" == "1.0332"

    # Table 2 / Fig 1a & 3b: Gr(3, C^m) values & 2-Renyi entropies
    assert f"{81/8:.4f}" == "10.1250"
    assert f"{7/128:.7f}" == "0.0546875"
    assert f"{6**3 * 7/128:.4f}" == "11.8125"
    assert f"{math.log2(72):.4f}" == "6.1699"
    assert f"{math.log2(512/3):.4f}" == "7.4150"
    assert f"{math.log2(128/7):.4f}" == "4.1926"
    assert f"{math.log2(50/3):.4f}" == "4.0589"

    # Table 3 / Fig 3a: QFT values
    assert f"{9/7:.4f}" == "1.2857"
    assert f"{11/8:.4f}" == "1.3750"
    assert f"{4/3 * 4/5:.4f}" == "1.0667"


def test_lean_source_integrity_and_theorem_count():
    """Verify Lean 4 source has zero imports, zero sorry/admit/axiom, and 36 audited theorems."""
    lean_path = ROOT / "lean" / "ComplexGrassmannianPPT.lean"
    text = lean_path.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for line in code_only.splitlines():
        assert not line.lstrip().startswith("import "), f"Unexpected import: {line}"
    assert "sorry" not in code_only
    assert "admit" not in code_only
    assert not re.search(r"^\s*axiom\s+", code_only, re.MULTILINE)
    thms = re.findall(r"^theorem\s+(t\d+_\w+)", text, re.MULTILINE)
    prints = re.findall(r"^#print axioms ComplexGrassmannianPPT\.(t\d+_\w+)", text, re.MULTILINE)
    assert len(thms) == 36, f"Expected 36 theorems, found {len(thms)}"
    assert thms == prints, "Mismatch between declared t01..t36 theorems and #print axioms list"
