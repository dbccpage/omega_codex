import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Factors
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.WeilNumber

namespace SteinbergForms.Abelian.Formal
open NumberField
open scoped Classical ComplexOrder

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] (α : A.Power κ M) {P : QPlace} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] (X : Model A Λ P)

theorem exists_isFrobenius {b} (fr : α.Frame Λ P.p b) : ∃ π s, α.IsFrobenius X π s := by
  have := α.nonempty
  obtain ⟨π, s, h⟩ := X.exists_weil α.toAction fun i j => by
    intro e
    exact (α.conj_mem (α.type j)).1 ⟨i, RingHom.ext fun x => toC.injective ((RingHom.congr_fun e x).trans (IsCMField.complexEmbedding_complexConj M (toC.comp (α.type j)) x).symm)⟩ ⟨j, rfl⟩
  obtain ⟨k, c, m⟩ := fr.exists_conductor
  exact ⟨π, s, h.isFrobenius fun a l => mk_mem_tame.2 ⟨k, c, by simpa using show α.act (k * π) a ∈ Λ from m ⟨π, h.integral⟩ a l⟩⟩

theorem length_le {x : M} (z : x ≠ 0) (h : ∀ a ∈ Λ, α.act x a ∈ Λ) {ψ} (l : X.Lifts X (.diagonal (α.type · x)) ψ) :
    (ψ.map P.res).length ≤ ∏ i, ‖toC (α.type i x)‖ ^ 2 := by
  obtain ⟨χ, e⟩ := X.exists_extends X (α.scalar x) h
  obtain rfl := l.unique e.log
  obtain ⟨H, a⟩ := A.exists_ample Λ
  have i := e.is.isogeny (α.scalar x⁻¹) (fun a => by simp [← Module.End.mul_apply, ← map_mul, z]) fun a => by simp [← Module.End.mul_apply, ← map_mul, z]
  have b : A.Ample Λ ((α.scalar x).cls H) :=
    ⟨a.posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (by simp [Pi.isUnit_iff, z])),
      fun u m w n => by rw [Torus.Hom.form_cls]; exact a.divisible _ (h u m) _ (h w n)⟩
  have v : A.vol Λ ((α.scalar x).cls H) = (∏ i, ‖toC (α.type i x)‖ ^ 2) * A.vol Λ H := by
    rw [Torus.vol, Torus.vol, mul_left_comm, ← Complex.re_ofReal_mul (∏ _, _)]; congr 2
    simp [Torus.Hom.cls, mul_right_comm _ H.det, ← Finset.prod_mul_distrib, Complex.conj_mul']
  have := i.finite
  exact le_trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ Nat.card_pos)) (le_of_mul_le_mul_right
    (((i.degree rfl).mul_vol_le rfl b a fun d => by rw [e.is.state a, d.Θ_eq b]).trans_eq v) (A.vol_pos a.posDef))

end SteinbergForms.Abelian.Formal
