"""Checks for D01. Usage: python -X utf8 papers/D01/verify.py   (needs numpy)"""
import numpy as np
rng = np.random.default_rng(0)
hs2 = lambda X: float(np.sum(np.abs(X)**2))
op = lambda X: float(np.linalg.norm(X, 2))
print("1. Planted bound ||C_j|| <= ||A_j|| + eps_j^(1/2): H=C, A=B=0, frame ((1-s^2)^(1/2), s), labels (0, 2^(-j/2)/s), s=4^-j")
for j in (1, 3, 5, 8):
    s = 4.0**-j
    J = np.array([[(1-s*s)**.5], [s]]); C = np.diag([0, 2**(-j/2)/s])
    eps = hs2(C@J)
    print(f"   j={j}: |J|={op(J):.6f} eps={eps:.3e} (allowed 2^-j={2.0**-j:.3e})  ||C||={op(C):.3e}  claimed bound {eps**.5:.3e}")
def shifts(L):
    n = L*L; idx = lambda p, q: (p % L)*L + q % L
    U = np.zeros((n, n)); V = np.zeros((n, n))
    for p in range(L):
        for q in range(L):
            U[idx(p+1, q), idx(p, q)] = -1 if p == 0 and 1 <= q <= L//2 else 1
            V[idx(p, q+1), idx(p, q)] = 1
    W = np.zeros(n)
    for r in range(L//8):
        vs = {idx(a, b) for a in range(-r, r+2) for b in range(-r, r+2) if a in (-r, r+1) or b in (-r, r+1)}
        assert len(vs) == 4*(2*r+1)
        for v in vs:
            assert W[v] == 0; W[v] = 4/(4*(2*r+1))**2
    return U, V, np.diag(W)
print("2. Shifts: commutator norms and the loop inequality")
for L in (8, 16):
    U, V, W = shifts(L); D = U@V - V@U; A, B = (U+U.T)/2, (V+V.T)/2
    mins = []
    for z, e in np.exp(2j*np.pi*rng.random((12 if L == 8 else 4, 2))):
        X, Y = U-z*np.eye(L*L), V-e*np.eye(L*L)
        mins.append(np.linalg.eigvalsh(X.conj().T@X + Y.conj().T@Y - W)[0])
    print(f"   L={L}: ||[U,V]||_2^2={hs2(D):.3f}  ||[A,B]||_1={np.linalg.svd(A@B-B@A, compute_uv=False).sum():.3f} (<=4)"
          f"  Tr W={np.trace(W):.4f} (>= {0.5*np.log(L/4):.4f})  min eig of loop inequality {min(mins):.4f} (>=0)")
print("3. Test operator Y_L <= (A-x)^2+(B-y)^2 with a smooth cutoff, L=16")
f = lambda z: np.where(z.imag > .5, np.exp(1 - 1/np.maximum(1e-300, 1-((1-z.imag)/.5)**2*0.999999)), 0)
def fun(R):
    w, Q = np.linalg.eig(R + 0j); w = w/abs(w)
    # U is normal: use the Hermitian pair (Re, Im) through a generic combination for an orthonormal eigenbasis
    H = (R+R.conj().T)/2 + 0.7321*(R-R.conj().T)/2j; _, Q = np.linalg.eigh(H); w = np.einsum('ij,ij->j', Q.conj(), R@Q)
    assert np.abs(R@Q-Q*w).max() < 1e-8
    return (Q*f(w))@Q.conj().T
fU, fV = fun(U), fun(V); F = fU@fV; K1 = A@fV-fV@A; K2 = (V@fU-fU@V)@fV
Yt = F.conj().T@W@F/32 - K1.conj().T@K1 - K2.conj().T@K2/16
m = min(np.linalg.eigvalsh((A-x*np.eye(256))@(A-x*np.eye(256))+(B-y*np.eye(256))@(B-y*np.eye(256))-Yt)[0] for x, y in rng.uniform(-1.3, 1.3, (25, 2)))
print(f"   min eigenvalue of the difference over 25 random (x,y): {m:.5f} (>=0)")
print("4. Upper bound of part (a) on a random pair and frame: distance^2 vs 2*eps, and the matrix (3.4)")
for _ in range(3):
    n, N = 4, 9
    H = lambda: (lambda X: (X+X.conj().T)/2)(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
    A, B = H(), H(); J = np.linalg.qr(rng.normal(size=(N, n))+1j*rng.normal(size=(N, n)))[0]
    psi = J.conj().T
    x = [(psi[:, k].conj()@A@psi[:, k]).real/np.linalg.norm(psi[:, k])**2 for k in range(N)]
    y = [(psi[:, k].conj()@B@psi[:, k]).real/np.linalg.norm(psi[:, k])**2 for k in range(N)]
    eps = sum(np.linalg.norm((A-x[k]*np.eye(n))@psi[:, k])**2+np.linalg.norm((B-y[k]*np.eye(n))@psi[:, k])**2 for k in range(N))
    M0 = np.diag(np.array(x)+1j*np.array(y)); T = A+1j*B
    Q = np.linalg.svd(J, full_matrices=True)[0][:, n:]; WW = np.hstack([J, Q]); M = WW.conj().T@M0@WW
    TS = np.block([[T, np.zeros((n, N-n))], [np.zeros((N-n, n)), Q.conj().T@M0@Q]])
    print(f"   eps={eps:.4f} intertwining cost={hs2(np.diag(x)@J-J@A)+hs2(np.diag(y)@J-J@B):.4f}  dist^2={hs2(TS-M):.4f} <= {2*eps:.4f}")
