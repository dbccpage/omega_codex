I cannot give a proof or countermodel settling any of the five unrestricted cases. There are, however, useful **choice-free reductions** that clarify how they fit together.

Write \(E,W,B,U_B,U\) for statements 1–5. Then
\[
\boxed{B\;\longleftrightarrow\;(E\land U_B)},\qquad
\boxed{U\longrightarrow U_B},\qquad
\boxed{E\longrightarrow W}.
\]
These implications require neither `propext` nor `Quot.sound`.

### Boolean comprehension implies excluded middle

Given \(P:\mathrm{Prop}\), apply comprehension to the constant predicate on `Unit`. This gives \(f:\mathrm{Unit}\to\mathrm{Bool}\) such that
\[
P\leftrightarrow f()=\mathrm{true}.
\]
Case analysis on `f ()` proves \(P\lor\neg P\). The case analysis has a proposition-valued conclusion, so no forbidden large elimination is involved.

### Boolean comprehension implies Boolean unique choice

Given \(R:X\to\mathrm{Bool}\to\mathrm{Prop}\), apply comprehension to
\[
p(x):=R(x,\mathrm{true}).
\]
Obtain \(f\) with \(R(x,\mathrm{true})\leftrightarrow f(x)=\mathrm{true}\).

For each \(x\):
- If \(f(x)=\mathrm{true}\), the equivalence gives the required relation.
- If \(f(x)=\mathrm{false}\), totality supplies a related Boolean. That Boolean cannot be `true`, by the equivalence, and therefore must be `false`.

In fact, this direction uses only **totality**, not uniqueness.

### Excluded middle and Boolean unique choice imply comprehension

For a predicate \(p:X\to\mathrm{Prop}\), define
\[
S(x,b):=\bigl(p(x)\leftrightarrow b=\mathrm{true}\bigr).
\]
Excluded middle proves, for each \(x\), that exactly one Boolean satisfies \(S(x,b)\): `true` when \(p(x)\), and `false` otherwise. Boolean unique choice then supplies the characteristic function.

The remaining implications follow by specializing \(Y:=\mathrm{Bool}\), and by applying excluded middle to \(P\), respectively.

### A useful universal instance

Because `Prop : Type 0`, Boolean comprehension is also equivalent to the single statement
\[
\exists d:\mathrm{Prop}\to\mathrm{Bool},\quad
\forall P:\mathrm{Prop},\;P\leftrightarrow d(P)=\mathrm{true}.
\]
One direction takes \(X:=\mathrm{Prop}\) and \(p:=\mathrm{id}\); the other uses \(f:=d\circ p\).

### Why these reductions do not settle the questions

With a supplied `[DecidablePred p]`, comprehension has the witness
```lean
fun x => decide (p x)
```
But a proof of `P ∨ ¬P` in `Prop` is not itself a `Decidable P` value in `Type`. Thus this construction does not establish unrestricted comprehension from excluded middle alone.

Likewise, uniqueness does not automatically change the elimination rule for `Exists`. **That observation is not a nonderivability proof**, especially since the requested existence conclusions themselves lie in `Prop`.

Consequently, the reductions above are genuine partial results, but they justify neither unconditional derivability nor an “all five are independent” verdict. The five unrestricted cases remain unresolved here.