import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.ImageClosureStatement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CharactersSeparateClasses
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open Transfer (Grp)
open Transfer.Global (mem)

namespace FrobeniusConjugacy₂
variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} (B : Base D) (ρ : Rep D k n) {v : RamanujanSelberg.Pl k}

theorem weil_one {p x σ m} (w : D.Weil (inc k) v p x σ m) : D.Weil (inc k) v p x 1 0 := ⟨w.1, fun _ => rfl, 0, 0, by simp, fun _ => by simp⟩

include B

theorem inertia {a} (u : D.Unr (inc k) (mat ρ) v a) {p x τ} (w : D.Weil (inc k) v p x τ 0) (c) : mat ρ (D.loc p x τ c) = 1 := by
  have R := isRep_mat ρ B
  refine (B.reps k).ker n _ _ R ((B.weil.inW k _ v p x τ _ w).2 c) ((u p x τ 0 c w).trans ((u p x 1 0 1 (weil_one w)).symm.trans ?_))
  rw [B.weil.one, R.one, trace_one, Fintype.card_fin]

theorem character (t : ∀ p x τ c, D.Weil (inc k) v p x τ 0 → mat ρ (D.loc p x τ c) = 1) : ∃ s, ∀ z, IsFrobenius v z → (ρ z).val.trace = s := by
  have R := isRep_mat ρ B
  obtain ⟨b, -, -, -, -, -, h, -⟩ := (B.laws k (inc k)).equation n _ R
  refine ⟨_, fun z ⟨p, x, σ, c, w, e⟩ => .trans ?_ ((h v).2 p x 1 conjTranspose_one (one_mul _)
    (fun X => iff_of_true (one_mul X) fun τ w => by rw [t p x τ 1 w, one_mul]) σ 0 1 1 w (by rw [map_one]; exact one_fin_two))⟩
  have i := B.weil.inW k _ v p x _ _ w
  have o := B.weil.inW k _ v p x _ _ (weil_one w)
  have := B.weil.mul p x σ 1 1 c i.1 o.1
  rw [mul_one, one_mul] at this
  rw [← mat_coe, e, this, R.mul _ _ (i.2 1) (o.2 c), t p x 1 c (weil_one w)]

end FrobeniusConjugacy₂

theorem s_classes (G : GlobalCorrespondence) : ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], FrobeniusClasses D k := fun D h k _ J _ n A ρ v z z' a f f' => by
  have B := Pairs.base h
  refine FrobeniusConjugacy₂.isConj_closure _ fun d r => ?_
  obtain ⟨s, hs⟩ := FrobeniusConjugacy₂.character B (ContinuousMonoidHom.comp r (toImage (family ρ))) (v := v) fun p x τ c w => by
    have m := (mem B _).1 ((B.weil.inW k _ v p x τ _ w).2 c)
    have e : toImage (family ρ) ⟨_, m⟩ = 1 := Subtype.ext (funext fun i => Subtype.ext ((mat_coe (ρ i) ⟨_, m⟩).symm.trans
      (FrobeniusConjugacy₂.inertia B (ρ i) ((B.lawsA k).good _ _ _ ((((G.2.2 D h k).bijection _).characters _ _).2.1 (a i).1) v (a i).2) w c)))
    exact (mat_coe _ ⟨_, m⟩).trans (congrArg Subtype.val ((congrArg r e).trans (map_one r)))
  exact (hs z f).trans (hs z' f').symm

end MainClauses.ArithmeticGeometry.Joint
