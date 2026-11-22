For each oriented edge \(e:i\to j\), with the two slots ordered by copy label, define
\[
|0\rangle_e=|00\rangle_i|11\rangle_j,\qquad
|1\rangle_e=
\underbrace{\frac{|10\rangle_i|01\rangle_j+|01\rangle_i|10\rangle_j}{\sqrt2}}_{\text{copy-label Bell state}},
\qquad
|2\rangle_e=|11\rangle_i|00\rangle_j.
\]
Write
\[
|xyz\rangle=|x\rangle_{AB}|y\rangle_{BC}|z\rangle_{CA},
\qquad
N(x,y,z)=(2+x-z,\;2+y-x,\;2+z-y).
\]
For each sector \(\mathbf n\), let \(\mathbf k\in\{0,1,2\}^3\) be the unique solution of \(N(\mathbf k)=\mathbf n\) with \(\min_i k_i=0\). Set
\[
\mathbf1=(1,1,1),\qquad s=k_1+k_2+k_3,\qquad
\alpha=2^{s/2},\qquad \beta=2^{(3-s)/2}.
\]
Here \(\operatorname{Perm}\) means distinct permutations; \(p\) is the probability under either hypothesis.

| Local-number sectors \(\mathbf n=(n_A,n_B,n_C)\) | Multiplicity \(m\) | Probability per sector \(p\) | Normalized \(|\psi_0\rangle\) | Normalized \(|\psi_\pi\rangle\) | Joint equal-prior \(P_{\rm H}\) | Weighted success \(mpP_{\rm H}\) |
|---|---:|---:|---|---|---:|---:|
| \((2,2,2)\) | \(1\) | \(\frac{10}{64}\) | \(\frac{|000\rangle+2\sqrt2|111\rangle+|222\rangle}{\sqrt{10}}\) | \(\frac{|000\rangle-2\sqrt2|111\rangle+|222\rangle}{\sqrt{10}}\) | \(\frac9{10}\) | \(\frac9{64}\) |
| \(\operatorname{Perm}(1,2,3)\) | \(6\) | \(\frac6{64}\) | \(\frac{\alpha|\mathbf k\rangle+\beta|\mathbf k+\mathbf1\rangle}{\sqrt6}\) | \(\frac{(-1)^{k_3}\bigl(\alpha|\mathbf k\rangle-\beta|\mathbf k+\mathbf1\rangle\bigr)}{\sqrt6}\) | \(\frac12+\frac{\sqrt2}{3}\) | \(\frac{18+12\sqrt2}{64}\) |
| \(\operatorname{Perm}(0,3,3)\,\cup\,\operatorname{Perm}(1,1,4)\) | \(6\) | \(\frac2{64}\) | \(|\mathbf k\rangle\) | \((-1)^{k_3}|\mathbf k\rangle\) | \(\frac12\) | \(\frac6{64}\) |
| \(\operatorname{Perm}(0,2,4)\) | \(6\) | \(\frac1{64}\) | \(|\mathbf k\rangle\) | \(|\mathbf k\rangle\) | \(\frac12\) | \(\frac3{64}\) |

\[
\boxed{\displaystyle
P_{\rm success}
=\frac9{64}+\frac{18+12\sqrt2}{64}+\frac6{64}+\frac3{64}
=\frac{9+3\sqrt2}{16}
\approx0.827665.}
\]