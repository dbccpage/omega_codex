import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphismAction

noncomputable section

open FontaineMazurTheory.Traces

namespace FontaineMazurTheory.DeRham.Algebraic

def rankOn {P : Points} (β : P.Pairing) {A G B : Type} [AddCommGroup A] [Finite A] [AddCommGroup G] [Finite G]
    (Z : P.Point G) (j : A → G) (e : A → B) : ℝ :=
  β.pair (P.info fun x : G × A × G => x.1 - x.2.2) (P.sum Z (P.graphOf j)) -
    β.pair (P.info fun x : G × A × G => (x.1 - x.2.2, e x.2.1)) (P.sum Z (P.graphOf j))

@[simps!] def evalAt (m D N : ℕ) (y : ℤ) : (Fin m → Fin D → ZMod N) →+ Fin m → ZMod N :=
  .mk' (fun f i => ∑ a, f i a * y ^ (a : ℕ)) fun f g => by ext; simp [add_mul, Finset.sum_add_distrib]

end FontaineMazurTheory.DeRham.Algebraic
