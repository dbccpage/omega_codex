import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions

open scoped Matrix Pointwise Classical

noncomputable section
namespace DeRhamReciprocity
namespace TensorSwap

theorem multisetSumset_map {A B : Type} [Add A] [Add B] (s t : Multiset A) (f g h : A → B)
    (hfg : ∀ x y, f x + g y = h (x + y)) : RegularReciprocity.pairwiseSums (s.map f) (t.map g) = (RegularReciprocity.pairwiseSums s t).map h := by
  simp only [RegularReciprocity.pairwiseSums, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, hfg]

theorem multisetSumset_comm {A : Type} [AddCommMagma A] (s t : Multiset A) : RegularReciprocity.pairwiseSums s t = RegularReciprocity.pairwiseSums t s := by
  unfold RegularReciprocity.pairwiseSums
  rw [Multiset.bind_map_comm s t (f := fun a b => a + b)]
  congr 1; funext b; congr 1; funext a; exact add_comm _ _

variable {p : ℕ} [Fact p.Prime]

theorem irr_congr {N : ℕ} {L : DworkFamily.St.Fld} {τ σ : DworkFamily.St.Rep p N} (h : ∀ g ∈ DworkFamily.St.Gal L, τ g = σ g)
    (hσ : RegularReciprocity.St.Irr L σ) : RegularReciprocity.St.Irr L τ := by
  intro V hV
  apply hσ V
  intro g hg v hv
  rw [← h g hg]
  exact hV g hg v hv

theorem irr_perm {N M : ℕ} {L : DworkFamily.St.Fld} {τ : DworkFamily.St.Rep p N} {σ : DworkFamily.St.Rep p M} (e : Fin N ≃ Fin M)
    (h : ∀ g ∈ DworkFamily.St.Gal L, (τ g).val = (σ g).val.submatrix e e) (hσ : RegularReciprocity.St.Irr L σ) : RegularReciprocity.St.Irr L τ := by
  intro V hV
  have key : ∀ g ∈ DworkFamily.St.Gal L, ∀ w : Fin M → DworkFamily.St.Ql p, (τ g).val *ᵥ (w ∘ e) = ((σ g).val *ᵥ w) ∘ e := by
    intro g hg w
    rw [h g hg]
    have := Matrix.submatrix_mulVec_equiv (σ g).val (w ∘ e) e e
    rw [this]
    congr 2
    funext x; simp
  let φ : (Fin M → DworkFamily.St.Ql p) →ₗ[DworkFamily.St.Ql p] (Fin N → DworkFamily.St.Ql p) := LinearMap.funLeft _ _ e
  have hφ : ∀ w, φ w = w ∘ e := fun w => rfl
  rcases hσ (V.comap φ) (by
    intro g hg w hw
    simp only [Submodule.mem_comap, hφ] at hw ⊢
    rw [← key g hg]
    exact hV g hg _ hw) with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have hm : v ∘ e.symm ∈ V.comap φ := by
      simp only [Submodule.mem_comap, hφ]
      convert hv using 1
      funext x; simp
    rw [h0] at hm
    have : v ∘ e.symm = 0 := (Submodule.mem_bot _).1 hm
    rw [Submodule.mem_bot]
    funext x
    have := congrFun this (e x)
    simpa using this
  · right
    rw [eq_top_iff]
    intro v _
    have hm : v ∘ e.symm ∈ V.comap φ := by rw [h1]; trivial
    simp only [Submodule.mem_comap, hφ] at hm
    convert hm using 1
    funext x; simp

def swp (a b : ℕ) : Fin (a * b) ≃ Fin (b * a) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem swap_tens {a b : ℕ} {L : DworkFamily.St.Fld} {X : DworkFamily.St.Rep p a} {Y : DworkFamily.St.Rep p b} {τ : DworkFamily.St.Rep p (a * b)}
    {σ : DworkFamily.St.Rep p (b * a)} (hτ : RegularReciprocity.IsTens (DworkFamily.St.Gal L) X Y τ) (hσ : RegularReciprocity.IsTens (DworkFamily.St.Gal L) Y X σ)
    (hi : RegularReciprocity.St.Irr L σ) : RegularReciprocity.St.Irr L τ := by
  refine irr_perm (swp a b) (fun g hg => ?_) hi
  rw [hτ g hg, hσ g hg]
  ext i j
  simp [swp, Matrix.kroneckerMap_apply, mul_comm]

end TensorSwap
end DeRhamReciprocity
