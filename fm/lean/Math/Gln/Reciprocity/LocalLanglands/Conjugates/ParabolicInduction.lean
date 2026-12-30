import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PiTensorProduct
open scoped TensorProduct

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AutomorphicRepresentationsGL (IsAutC)

def Through (_ : ℂ ≃+* ℂ) (M : Type) : Type := M
instance (γ : ℂ ≃+* ℂ) (M : Type) [h : AddCommGroup M] : AddCommGroup (Through γ M) := h
instance (γ : ℂ ≃+* ℂ) (M : Type) [AddCommGroup M] [Module ℂ M] : Module ℂ (Through γ M) := Module.compHom M γ.toRingHom

section
variable (γ : ℂ ≃+* ℂ) {ι : Type} {Y Y' : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [∀ i, AddCommGroup (Y' i)] [∀ i, Module ℂ (Y' i)]
  (e : ∀ i, Y i ≃+ Y' i) (h : ∀ i (c : ℂ) y, e i (c • y) = γ c • e i y)
include h

theorem tensor_hom : ∃ E : (⨂[ℂ] i, Y i) →+ ⨂[ℂ] i, Y' i, ∀ (c : ℂ) y, E (c • PiTensorProduct.tprod ℂ y) = γ c • tprod ℂ fun i => e i (y i) := by
  let m : MultilinearMap ℂ Y (Through γ (⨂[ℂ] i, Y' i)) :=
    { toFun := fun y => (tprod ℂ fun i => e i (y i) : ⨂[ℂ] i, Y' i)
      map_update_add' := fun y i a b => by
        simp only [Function.apply_update fun i => ⇑(e i), map_add]; exact (PiTensorProduct.tprod ℂ).map_update_add _ i _ _
      map_update_smul' := fun y i c a => by
        simp only [Function.apply_update fun i => ⇑(e i), h]; exact (PiTensorProduct.tprod ℂ).map_update_smul _ i _ _ }
  exact ⟨(lift m).toAddMonoidHom, fun c y => ((lift m).map_smul c _).trans (congrArg (c • ·) (lift.tprod y))⟩

theorem tensor : ∃ E : (⨂[ℂ] i, Y i) ≃+ ⨂[ℂ] i, Y' i, (∀ (c : ℂ) y, E (c • y) = γ c • E y) ∧
    ∀ (A : ∀ i, Y i →ₗ[ℂ] Y i) (A' : ∀ i, Y' i →ₗ[ℂ] Y' i), (∀ i y, e i (A i y) = A' i (e i y)) → ∀ y, E (map A y) = map A' (E y) := by
  obtain ⟨E, hE⟩ := tensor_hom γ e h
  obtain ⟨D, hD⟩ := tensor_hom γ.symm (fun i => (e i).symm) fun i c y => (e i).injective (by simp [h])
  refine ⟨⟨⟨E, D, fun y => ?_, fun y => ?_⟩, E.map_add⟩, fun c y => (?_ : E _ = _ • E _), fun A A' hA y => (?_ : E _ = map A' (E _))⟩ <;>
    induction y using PiTensorProduct.induction_on <;> simp [smul_smul, *]
end

section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F}

theorem aut_tw_sub {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ℂ ≃+* ℂ} {ρ ρ' : Rp (GLv ι v)} {z z' : ℂ} (m : ℕ) :
    IsAutC γ (ρ.tw z) (ρ'.tw z') → ∃ e : ρ.Y ≃+ ρ'.Y, (∀ (c : ℂ) y, e (c • y) = γ c • e y) ∧ ∀ (g : GLv ι v) y,
      e (((‖g.val.det‖ : ℂ) ^ (z - m) • ρ.π g) y) = ((‖g.val.det‖ : ℂ) ^ (z' - m) • ρ'.π g) (e y) := fun ⟨e, h1, h2⟩ => ⟨e, h1, fun g y => by
  have a (σ : Rp (GLv ι v)) (w : ℂ) (u : σ.Y) : (σ.tw (w - m)).π g u = ((‖g.val.det‖ : ℂ) ^ m)⁻¹ • (σ.tw w).π g u := by
    show (_ : ℂ) • σ.π g u = (_ : ℂ) • (_ : ℂ) • σ.π g u
    rw [Complex.cpow_sub _ _ (AutomorphicRepresentationsGL.Lc.norm_det_ne_zero g), Complex.cpow_natCast, smul_smul, div_eq_inv_mul]
  have b : γ (‖g.val.det‖ : ℝ) = (‖g.val.det‖ : ℝ) := by
    obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow g.det_ne_zero
    simp [hk, SymplecticTransfer.residueCard_eq_card_quotient₂]
  refine (congrArg e (a ρ z y)).trans ((h1 _ _).trans (Eq.trans ?_ (a ρ' z' (e y)).symm))
  rw [h2, map_inv₀, map_pow, b]⟩
end

theorem rho_eq {n : ℕ} (β : SymplecticTransfer.Blocks n) (i : Fin β.r) (z : ℂ) :
    z + β.rho i = z + ((n : ℂ) - Fintype.card (β.B i)) / 2 - (Finset.univ.filter fun a => β.blk a < i).card := by
  have : (Finset.univ.filter fun a => i < β.blk a).card + (Finset.univ.filter fun a => β.blk a < i).card + Fintype.card (β.B i) = n := by
    simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (by simp : ∑ _ : Fin n, 1 = n)
    rcases lt_trichotomy (β.blk a) i with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have := congrArg (Nat.cast : ℕ → ℂ) this
  push_cast at this
  rw [SymplecticTransfer.Blocks.rho]
  linear_combination this / 2

theorem quo_aut {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X'] {γ : ℂ ≃+* ℂ} {A : Submodule ℂ (H → X)} {A' : Submodule ℂ (H → X')}
    {ρ ρ' : Rp H} (E : X ≃+ X') (E1 : ∀ (c : ℂ) y, E (c • y) = γ c • E y) (mem : ∀ f, E ∘ f ∈ A' ↔ f ∈ A) : IsAutC γ ρ ρ' → AutomorphicComparison.Quo A ρ → AutomorphicComparison.Quo A' ρ' :=
    fun ⟨d, d1, d2⟩ ⟨T, T1, T2⟩ => by
  have inv (f : H → X) : E.symm ∘ E ∘ f = f := funext fun g => E.symm_apply_apply _
  refine ⟨⟨⟨fun f => d (T (E.symm ∘ f)), fun f g => ?_⟩, fun c f => ?_⟩, top_unique fun y _ => ?_, fun g f hf => ?_⟩
  · rw [← map_add, ← map_add]; exact congrArg (d <| T ·) (funext fun _ => E.symm.map_add _ _)
  · obtain ⟨c, rfl⟩ := γ.surjective c
    refine Eq.trans (congrArg d ?_) (d1 _ _)
    rw [← map_smul]; exact congrArg T (funext fun _ => E.injective (by simp [E1]))
  · obtain ⟨y, rfl⟩ := d.surjective y
    obtain ⟨f, hf, rfl⟩ : y ∈ A.map T := T1 ▸ Submodule.mem_top
    exact ⟨E ∘ f, (mem f).2 hf, congrArg (d <| T ·) (inv f)⟩
  · obtain ⟨f, rfl⟩ := E.surjective.comp_left f
    exact (congrArg d (T2 g (E.symm ∘ E ∘ f) (by rw [inv]; exact (mem f).1 hf))).trans (d2 _ _)

theorem induction : St_induction := fun x γ n β π π' z z' ρ ρ' h => by
  choose e e1 e2 using fun i => aut_tw_sub (Finset.univ.filter fun a => β.blk a < i).card (h i)
  simp only [← rho_eq] at e2
  obtain ⟨E, E1, E2⟩ := tensor γ e e1
  have act l y : AutomorphicRepresentationsGL.Lc.act β π' z' l (E y) = E (AutomorphicRepresentationsGL.Lc.act β π z l y) := by
    rw [AutomorphicRepresentationsGL.Lc.act, AutomorphicRepresentationsGL.Lc.act, ← AutomorphicRepresentationsGL.Lc.map_smul', ← AutomorphicRepresentationsGL.Lc.map_smul']
    exact (E2 _ _ (fun i => e2 i (l i)) y).symm
  refine quo_aut E E1 fun f => ?_
  simp only [AutomorphicRepresentationsGL.Lc.mem_I, SymplecticTransfer.FSmooth, SymplecticTransfer.rt, funext_iff, Function.comp_apply, act, E.apply_eq_iff_eq]

end LocalLanglandsTheory.ConjugatesUnderAutComplex
