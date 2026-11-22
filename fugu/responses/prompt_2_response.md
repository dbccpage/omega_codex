The exact optima are
\[
\boxed{P_{\rm ports}^*=\frac34,\qquad
P_{\rm fixed\ POVM}^*=\frac{2+\sqrt2}{4}
=\cos^2\frac{\pi}{8},\qquad
P_{\rm cut\ known}^*=1.}
\]

Let \(P\) denote the probe, and let eigenvalue \((-1)^b\) represent bit \(b\). The prescribed \(X/Z\) port readouts measure
\[
K_X=X_B\otimes X_P,\qquad K_Z=Z_B\otimes X_P,
\]
respectively—for example, probe-controlled \(X_B\) or \(Z_B\), followed by an \(X_P\) measurement. The fixed-port restriction means choosing between these readouts, possibly randomly, rather than adding an unrestricted quantum measurement afterward.

Since \(A,C\) are always in the same product state, any POVM using them reduces to an effective POVM on \(BP\).

## 1. Fixed \(X/Z\) ports

At cut 5,
\[
K_X|s_X\rangle|q_X\rangle
=(-1)^{s\oplus q}|s_X\rangle|q_X\rangle,
\]
so the \(X\) port returns the desired parity perfectly. At cut 7, however, measuring \(X_B\) on \(|s\rangle\) gives a fair outcome, independent of \(s\). Its parity output therefore contains no information about \(s\oplus q\).

The \(Z\) port behaves symmetrically:

| Fixed port | Success at cut 5 | Success at cut 7 | Average |
|---|---:|---:|---:|
| \(X\) | \(1\) | \(1/2\) | \(3/4\) |
| \(Z\) | \(1/2\) | \(1\) | \(3/4\) |

This supplies both attainment and a matching upper bound: a prescribed port succeeds at most perfectly at its matched cut and at most randomly at its mismatched cut. No classical post-processing improves the latter, and cut-independent randomization between ports cannot improve a linear average. Hence
\[
\boxed{P_{\rm ports}^*=\frac34.}
\]

## 2. Arbitrary fixed joint POVM

### Upper bound

For an upper bound, give the decoder \(q\) for free—but not the cut. Guessing \(s\oplus q\) is then equivalent to guessing \(s\). The known probe is only an independent ancilla, so every joint strategy is bounded by the optimal discrimination of the hidden-cut states on \(B\):
\[
\rho_s
=\frac12|s_X\rangle\langle s_X|
+\frac12|s\rangle\langle s|
=\frac{I}{2}+\frac{(-1)^s}{4}(X+Z).
\]

Their difference is
\[
\Delta=\rho_0-\rho_1=\frac{X+Z}{2}.
\]
Since \((X+Z)^2=2I\), the eigenvalues of \(\Delta\) are \(\pm1/\sqrt2\), giving
\[
\|\Delta\|_1=\sqrt2.
\]
The equal-prior Helstrom bound therefore yields
\[
P_{\rm fixed\ POVM}
\le \frac12+\frac14\|\Delta\|_1
=\boxed{\frac{2+\sqrt2}{4}}.
\]
This covers arbitrary joint measurements, ancillas, randomness, and classical post-processing.

### Attaining measurement

Define the halfway observable
\[
N_B=\frac{X_B+Z_B}{\sqrt2}.
\]
Measure \(N_B\) on \(B\), measure \(X_P\) on the probe, and XOR the resulting bits. Equivalently, use the binary POVM
\[
M_r=\frac12\left[I+(-1)^rN_B\otimes X_P\right],
\qquad r\in\{0,1\}.
\]

This is the **Breidbart-basis measurement** on \(B\). At either cut,
\[
\langle s_X|N_B|s_X\rangle
=\langle s|N_B|s\rangle
=\frac{(-1)^s}{\sqrt2}.
\]
Thus it guesses \(s\) correctly with probability
\[
\frac12\left(1+\frac1{\sqrt2}\right)
=\cos^2\frac{\pi}{8}.
\]
The probe reveals \(q\) exactly, so the parity has the same success probability. Consequently the upper bound is attained **at each cut**, not merely on average. An entangling measurement is unnecessary.

## 3. Reveal the cut

If the cut is revealed **before choosing the quantum readout**, use the \(X\) port at cut 5 and the \(Z\) port at cut 7. Both then succeed perfectly:
\[
\boxed{P_{\rm cut\ known}^*=1.}
\]

The clock supplies the missing **basis label**, not the bit \(s\).

## What “the same subsystem retained the correction” means

There are two different claims:

- **Same physical support, cut-dependent recovery**
  \[
  \forall t\;\exists D_t.
  \]
  This is true: \(B\) supports perfect recovery at either cut, but \(D_5\) reads \(X_B\) while \(D_7\) reads \(Z_B\).

- **One clock-independent recovery on that support**
  \[
  \exists D\;\forall t.
  \]
  This is false: even an arbitrary fixed joint POVM cannot exceed \((2+\sqrt2)/4<1\).

The clock makes the first, cut-indexed claim operational. It does **not** establish one time-independent logical readout. The information need not have moved out of \(B\); its encoding basis changed. Perfect uniform recovery is available from **\(B\) together with the clock record**, not from hidden-clock \(B\) alone.