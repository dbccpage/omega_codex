**Yes.** Add at lab \(A\) the binary projective observable
\[
D=\frac{X+Z}{\sqrt2},
\]
whose outcomes are \(\pm1\). No new settings are needed at \(B\) or \(C\).

### Bell inequality
Consider
\[
\boxed{
S=\langle A_D B_Z\rangle
+\langle A_D B_XC_X\rangle
+\langle A_ZB_Z\rangle
-\langle A_ZB_XC_X\rangle
\le 2.}
\]
We can have \(C\) measure \(X\) throughout this test. The two-body correlators average over **both** outcomes at \(C\); they are not conditioned on its result.

### Classical bound
For a deterministic local strategy, let the predetermined outputs be
\(a_D,a_Z,b_Z,b_X,c_X\in\{\pm1\}\). Then
\[
S_\lambda
=a_D(b_Z+b_Xc_X)+a_Z(b_Z-b_Xc_X).
\]
Since \(b_Z\) and \(b_Xc_X\) are each \(\pm1\), one bracket is zero and the other is \(\pm2\). Therefore \(S_\lambda\le2\), and averaging over shared randomness preserves the bound. It is tight: all outputs \(+1\) give \(S=2\).

### Exact quantum value
For \(\lvert\mathrm{GHZ}\rangle=(|000\rangle+|111\rangle)/\sqrt2\),
\[
\langle ZZI\rangle=\langle XXX\rangle=1,
\qquad
\langle XZI\rangle=\langle ZXX\rangle=0.
\]
Thus
\[
\langle A_D B_Z\rangle
=\langle A_D B_XC_X\rangle=\frac1{\sqrt2},
\qquad
\langle A_ZB_Z\rangle=1,
\qquad
\langle A_ZB_XC_X\rangle=0.
\]
Consequently,
\[
\boxed{S_{\rm GHZ}=1+\sqrt2>2.}
\]

### Every trial counts
An explicit protocol chooses \(A\in\{D,Z\}\) and \(B\in\{Z,X\}\) independently and uniformly, with \(C=X\). Assign every trial a score:
\[
\begin{array}{c|cc}
 & B=Z & B=X\\ \hline
A=D & ab & abc\\
A=Z & ab & -abc
\end{array}
\]
The mean score is \(S/4\). Every trial receives a score of \(\pm1\); no outcome is discarded, and the records are combined only afterward. The other available settings need not be used in this test.