import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.EntireConjugates
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Automorphisms
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module Filter
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem overNumberField_of_double {α : Type} [Fintype α] {F : α → MvPowerSeries ι Qbar}
    (h : ∀ i, ∃ G ∈ Algebra.adjoin Qbar (Set.range F), ∀ d, coeff d G = 2 ^ d.degree * coeff d (F i)) (i) : OverNumberField (F i) := by
  classical
  have k {G} (m : G ∈ Algebra.adjoin Qbar (Set.range F)) : ∃ J : α → Qbar, ∀ᶠ s : Finset Qbar in atTop, ∀ σ : Qbar →+* Qbar, (∀ x ∈ s, σ x = x) →
      ∀ n, (∀ i, (F i).map σ - F i ∈ deep ι Qbar n) → G.map σ - G - ∑ i, J i • ((F i).map σ - F i) ∈ deep ι Qbar (n + 1) := by
    induction m using Algebra.adjoin_induction with
    | mem G m => obtain ⟨i, rfl⟩ := m; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
    | algebraMap c => exact ⟨0, (eventually_ge_atTop {c}).mono fun s l σ e => by simp [MvPowerSeries.algebraMap_apply, e c (l (by simp))]⟩
    | add _ _ _ _ u v =>
      obtain ⟨J, u⟩ := u; obtain ⟨K, v⟩ := v
      refine ⟨J + K, (u.and v).mono fun s ⟨u, v⟩ σ e n h => ?_⟩
      convert add_mem (u σ e n h) (v σ e n h) using 1; simp [add_smul, Finset.sum_add_distrib]; ring
    | mul G G' _ _ u v =>
      obtain ⟨J, u⟩ := u; obtain ⟨K, v⟩ := v
      refine ⟨constantCoeff G' • J + constantCoeff G • K, ((u.and v).and (eventually_ge_atTop {constantCoeff G'})).mono fun s ⟨⟨u, v⟩, l⟩ σ e n h => ?_⟩
      have t (J : α → Qbar) {G} (z : constantCoeff G = 0) :=
        mul_mem_deep (Ideal.sum_mem _ (t := .univ) fun i _ => Submodule.smul_of_tower_mem _ (J i) (h i)) (mem_deep_one.2 z)
      convert add_mem (add_mem (Ideal.mul_mem_left _ (G'.map σ) (u σ e n h)) (Ideal.mul_mem_left _ G (v σ e n h)))
        (add_mem (t J (G := G'.map σ - C (constantCoeff G')) (by simp [e _ (l (Finset.mem_singleton_self _))])) (t K (G := G - C (constantCoeff G)) (by simp))) using 1
      simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum, map_mul]
      simp only [smul_eq_C_mul]; ring
  choose G m e using h
  choose J k using fun i => k (m i)
  obtain ⟨n, b⟩ := ((Matrix.toLin' (of J) |> End.finite_hasEigenvalue).preimage (f := fun n : ℕ => 2 ^ n) fun a _ b _ e =>
    Nat.pow_right_injective le_rfl (Nat.cast_injective (R := Qbar) (by simpa using e))).bddAbove
  obtain ⟨s, k, l⟩ := ((eventually_all.2 k).and (eventually_ge_atTop (Finset.image₂ (fun d i => coeff d (F i)) (Majorant.low n) .univ))).exists
  refine ⟨s, fun d => mem_closure_of_fixed fun σ f => congr(coeff d $(eq_of_deep (f := (F i).map σ) (g := F i) fun j => ?_))⟩
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    refine mem_deep.2 fun d p => by_contra fun z => z ?_
    suffices d.degree ≤ n by simp [f _ (l (Finset.mem_image₂_of_mem (Majorant.mem_low.2 this) (Finset.mem_univ i)))]
    refine b (End.hasEigenvalue_of_hasEigenvector (x := fun i => coeff d ((F i).map σ - F i)) ⟨End.mem_eigenspace_iff.2 (funext fun i => ?_), fun e => z (congrFun e i)⟩)
    have := mem_deep.1 (k i σ f j ih) d p
    rw [map_sub, sub_eq_zero] at this
    simpa [e, mulVec, dotProduct, map_ofNat, mul_sub] using this.symm

theorem scalar_mulVec (q : ℚ) (z) : (Hom.scalar A q).mat.map toC *ᵥ z = (q : ℝ) • z := by classical ext; simp [smul_one_eq_diagonal]

theorem scalar_cls (q : ℚ) : (Hom.scalar A q).cls H = (q : ℝ) ^ 2 • H := herm_ext fun x y => by
  simp only [Hom.cls, herm_conj_mul, scalar_mulVec, herm_real_left, herm_real_right, sq, mul_smul, real_herm]

theorem _root_.SteinbergForms.Abelian.Torus.overNumberField {F} [Λ.IsLattice ℚ] [A.Algebraic] (a : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (b) : OverNumberField (F b) := by
  classical
  wlog z : b = 0 generalizing Λ F b
  · obtain ⟨L, l, _, h⟩ := exists_level a.rational Λ b
    obtain ⟨f, m, j⟩ := exists_hasJet m
    have k := j.translate a.rational b
    exact series_map_injective toC (k.origin.taylor_eq.symm.trans (j b).taylor_eq) ▸ this (a.mono l) (k.mem (h f m)) 0 rfl
  obtain ⟨s, e, n⟩ : ∃ s : Finset _, .span Qbar s = A.Θ Λ H ∧ F ∈ s :=
    let ⟨s, e⟩ := Module.Finite.iff_fg.1 (finite_Θ a.1 a.even); ⟨insert F s, by rw [Finset.coe_insert, Submodule.span_insert_eq_span (e ▸ m), e], by simp⟩
  refine z ▸ overNumberField_of_double (F := fun F : s => F.1 0) (fun G => ?_) ⟨F, n⟩
  let R := (Algebra.adjoin Qbar (Set.range fun F : s => F.1 0)).comap (Pi.evalAlgHom Qbar (fun _ => MvPowerSeries ι Qbar) (0 : V))
  have k {H} (a : A.Ample Λ H) (l : A.Θ Λ H ≤ R.toSubmodule) : A.Θ Λ (2 • H) ≤ R.toSubmodule := a.Θ_sq ▸ Submodule.mul_le.2 fun _ m _ n => R.mul_mem (l m) (l n)
  obtain ⟨g, m, j⟩ := exists_hasJet (e.le (Submodule.subset_span G.2))
  have t : A.HasJet (2 • 2 • H) (fun z => g (2 • z)) ((Hom.scalar A 2).pull G) := by
    simpa only [scalar_cls, scalar_mulVec, Rat.cast_ofNat, sq, mul_smul, two_smul] using j.pull (.scalar A 2)
  refine ⟨_, k (a.nsmul two_pos) (k a (e ▸ Submodule.span_le.2 fun g m => Algebra.subset_adjoin ⟨⟨g, m⟩, rfl⟩)) (t.mem (double_mem m)), fun d => toC.injective ?_⟩
  simpa [map_ofNat] using j.origin.coeff_double t.origin d

end Galois
end SteinbergForms.Abelian
