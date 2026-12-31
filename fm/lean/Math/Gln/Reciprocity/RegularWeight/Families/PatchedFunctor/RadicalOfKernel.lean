import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwoSidedIdealTransitions
section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def tauOf {N N' : ProfiniteCoefficientModule A Δ} (f : N.X →ₗ[A] N'.X) (hc : ∀ i, ∃ k, ∀ v ∈ N.F k, f v ∈ N'.F i) (i : ℕ) : ℕ :=
  max i (Nat.find (hc i))
theorem tauOf_mono {N N' : ProfiniteCoefficientModule A Δ} (f : N.X →ₗ[A] N'.X) (hc : ∀ i, ∃ k, ∀ v ∈ N.F k, f v ∈ N'.F i) :
    Monotone (tauOf f hc) := fun i i' hi =>
  max_le_max hi (Nat.find_min' _ fun v hv => N'.anti hi (Nat.find_spec (hc i') v hv))
theorem tauOf_le {N N' : ProfiniteCoefficientModule A Δ} (f : N.X →ₗ[A] N'.X) (hc : ∀ i, ∃ k, ∀ v ∈ N.F k, f v ∈ N'.F i) (i : ℕ) :
    i ≤ tauOf f hc i := le_max_left _ _
theorem tauOf_mem {N N' : ProfiniteCoefficientModule A Δ} (f : N.X →ₗ[A] N'.X) (hc : ∀ i, ∃ k, ∀ v ∈ N.F k, f v ∈ N'.F i) (i : ℕ) :
    ∀ v ∈ N.F (tauOf f hc i), f v ∈ N'.F i := fun v hv =>
  Nat.find_spec (hc i) v (N.anti (le_max_right _ _) hv)
variable (t : Δ) (M M₀ : ProfiniteCoefficientModule A Δ) (ψ : M₀.X →ₗ[A] M.X)
def principalTwoSidedIdealSet : Set Δ := {x | ∃ d : Δ × Δ, d.1 * t * d.2 = x}
def twoSidedActionKernel (x : Δ) : M₀.X →ₗ[A] M.X :=
  if h : x ∈ principalTwoSidedIdealSet t then M.act (Classical.choose h).1 ∘ₗ ψ ∘ₗ M₀.act (Classical.choose h).2 else 0
variable {t M M₀ ψ}
theorem twoSidedActionKernel_mul_mul_apply (hw : ∀ δ₁ δ₂ δ₃ δ₄ : Δ, δ₁ * t * δ₂ = δ₃ * t * δ₄ → ∀ v, M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v)))
    (d₁ d₂ : Δ) (v : M₀.X) : twoSidedActionKernel t M M₀ ψ (d₁ * t * d₂) v = M.act d₁ (ψ (M₀.act d₂ v)) := by
  have h : d₁ * t * d₂ ∈ principalTwoSidedIdealSet t := ⟨(d₁, d₂), rfl⟩
  unfold twoSidedActionKernel
  rw [dif_pos h]
  exact hw _ _ _ _ (Classical.choose_spec h) v
theorem le_comap_twoSidedActionKernel {i k : ℕ} (hc : ∀ v ∈ M₀.F k, ψ v ∈ M.F i) (x : Δ) : M₀.F k ≤ (M.F i).comap (twoSidedActionKernel t M M₀ ψ x) := by
  intro v hv
  show twoSidedActionKernel t M M₀ ψ x v ∈ M.F i
  unfold twoSidedActionKernel
  split_ifs with h
  · exact M.stab _ _ _ (hc _ (M₀.stab _ _ _ hv))
  · exact zero_mem _
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M M₀ : ProfiniteCoefficientModule A P.Δ) (ψ : M₀.X →ₗ[A] M.X) (b : σ)
theorem kern (hw : ∀ δ₁ δ₂ δ₃ δ₄ : P.Δ, δ₁ * P.t b * δ₂ = δ₃ * P.t b * δ₄ → ∀ v,
      M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v)))
    (i k : ℕ) (h : ∀ x, M₀.F k ≤ (M.F i).comap (twoSidedActionKernel (P.t b) M M₀ ψ x)) :
    PermutationSumKernel.Kern P b (M₀.q k) (M.q i) (principalTwoSidedIdealSet (P.t b)) fun x => Submodule.mapQ _ _ (twoSidedActionKernel (P.t b) M M₀ ψ x) (h x) := by
  refine ⟨fun x hx => ?_, fun x hx δ => ?_, fun x hx δ => ?_, fun x hx δ => ?_⟩
  · obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc b x hx
    exact ⟨(⟨k₁, P.le _ h₁⟩, ⟨k₂, P.le _ h₂⟩), (Subtype.ext e).symm⟩
  · obtain ⟨⟨d₁, d₂⟩, rfl⟩ := hx
    exact ⟨(d₁, d₂ * δ), by simp only [mul_assoc]⟩
  · obtain ⟨⟨d₁, d₂⟩, rfl⟩ := hx
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk ?_)
    show M.act δ (twoSidedActionKernel (P.t b) M M₀ ψ (d₁ * P.t b * d₂) v) = twoSidedActionKernel (P.t b) M M₀ ψ (δ * (d₁ * P.t b * d₂)) v
    rw [show δ * (d₁ * P.t b * d₂) = δ * d₁ * P.t b * d₂ by simp only [mul_assoc], twoSidedActionKernel_mul_mul_apply hw, twoSidedActionKernel_mul_mul_apply hw, map_mul]
    rfl
  · obtain ⟨⟨d₁, d₂⟩, rfl⟩ := hx
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk ?_)
    show twoSidedActionKernel (P.t b) M M₀ ψ (d₁ * P.t b * d₂) (M₀.act δ v) = twoSidedActionKernel (P.t b) M M₀ ψ (d₁ * P.t b * d₂ * δ) v
    rw [show d₁ * P.t b * d₂ * δ = d₁ * P.t b * (d₂ * δ) by simp only [mul_assoc], twoSidedActionKernel_mul_mul_apply hw, twoSidedActionKernel_mul_mul_apply hw, map_mul]
    rfl
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M M₀ : ProfiniteCoefficientModule A P.Δ} {ψ : M₀.X →ₗ[A] M.X} {b : σ}
  (hw : ∀ δ₁ δ₂ δ₃ δ₄ : P.Δ, δ₁ * P.t b * δ₂ = δ₃ * P.t b * δ₄ → ∀ v, M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v)))
  (hc : ∀ i, ∃ k, ∀ v ∈ M₀.F k, ψ v ∈ M.F i)
def psiTower : (𝒳.cy P 𝒜 ℬ M₀).Hom (𝒳.cy P 𝒜 ℬ M) where
  σ := tauOf ψ hc
  mono := tauOf_mono ψ hc
  f n i := coefficientChangeMap 𝒜 ℬ ((kern P M M₀ ψ b hw i (tauOf ψ hc i) fun x => le_comap_twoSidedActionKernel (tauOf_mem ψ hc i) x).hom (𝒳.F n))
  comm n i i' hi j v := Subtype.ext (funext fun y => by
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
      refine (congrArg _ (if_pos hy)).trans (Eq.trans ?_ (congrArg _ (if_pos hy)).symm)
      refine Subtype.ext (funext fun g => ?_)
      refine Eq.trans ?_ (map_sum (fm (𝒳.F n) (quotientTransition M hi).1) _ (P.rep b)).symm
      refine Finset.sum_congr rfl fun x _ => (functorMap_comp₂ _ _ _ _).trans (Eq.trans ?_ (functorMap_comp₂ _ _ _ _).symm)
      congr 2
      exact Submodule.linearMap_qext _ rfl
    · exact (if_neg hy).trans (if_neg hy).symm)
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M M₀ : ProfiniteCoefficientModule A P.Δ} {ψ : M₀.X →ₗ[A] M.X} {b : σ}
  (hw : ∀ δ₁ δ₂ δ₃ δ₄ : P.Δ, δ₁ * P.t b * δ₂ = δ₃ * P.t b * δ₄ → ∀ v, M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v)))
  (hc : ∀ i, ∃ k, ∀ v ∈ M₀.F k, ψ v ∈ M.F i) (ι : ProfiniteCoefficientModule.Hom M M₀)
theorem coefficientChangeMap_comp_eq_smul {T : Type} [CommRing T] {N N₁ N' : Rep.{0} T Γ} (v : N ⟶ N₁) (u : N₁ ⟶ N') (u' : N ⟶ N') (c : T)
    (h : ∀ f, u.hom (v.hom f) = c • u'.hom f) (j x) :
    (coefficientChangeMap 𝒜 ℬ u).f j ((coefficientChangeMap 𝒜 ℬ v).f j x) = c • (coefficientChangeMap 𝒜 ℬ u').f j x := by
  refine Subtype.ext (funext fun y => ?_)
  show (if 𝒜.fr.mem (Set.range y) then u.hom (if 𝒜.fr.mem (Set.range y) then v.hom (x.1 y) else 0) else 0) =
    c • (if 𝒜.fr.mem (Set.range y) then u'.hom (x.1 y) else 0)
  split_ifs
  · exact h _
  · rw [smul_zero]
def Iota : (𝒳.cy P 𝒜 ℬ M).Hom (𝒳.cy P 𝒜 ℬ M₀) :=
  𝒳.hom P 𝒜 ℬ ι.1 ι.2.1 (tauOf ι.1 ι.2.2) (tauOf_mono ι.1 ι.2.2) fun i => tauOf_mem ι.1 ι.2.2 i
theorem twoSidedActionKernel_apply_eq_act (hw : ∀ δ₁ δ₂ δ₃ δ₄ : P.Δ, δ₁ * P.t b * δ₂ = δ₃ * P.t b * δ₄ → ∀ v, M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v)))
    (ι : ProfiniteCoefficientModule.Hom M M₀) (hψι : ∀ v, ψ (ι.1 v) = M.act (P.t b) v) (x : P.Δ) (hx : x ∈ P.rep b) (v : M.X) : twoSidedActionKernel (P.t b) M M₀ ψ x (ι.1 v) = M.act x v := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc b x hx
  have ex : x = ⟨k₁, P.le _ h₁⟩ * P.t b * ⟨k₂, P.le _ h₂⟩ := Subtype.ext e
  rw [ex, twoSidedActionKernel_mul_mul_apply hw, ← ι.2.1, hψι, map_mul, map_mul]
  rfl
theorem comp_eq (hψι : ∀ v, ψ (ι.1 v) = M.act (P.t b) v) (n i j : ℕ) (h : i ≤ tauOf ι.1 ι.2.2 (tauOf ψ hc i)) (w) :
    ((psiTower 𝒳 P 𝒜 ℬ hw hc).f n i).f j (((Iota 𝒳 P 𝒜 ℬ ι).f n (tauOf ψ hc i)).f j w) =
      (MvPolynomial.X b : MvPolynomial σ (R n)) • ((𝒳.cy P 𝒜 ℬ M).tr n h).f j w := by
  refine coefficientChangeMap_comp_eq_smul 𝒜 ℬ _ _ _ _ (fun f => Subtype.ext (funext fun g => ?_)) j w
  refine Eq.trans ?_ (PermutationSumKernel.X_smul _ _ _ _).symm
  refine Finset.sum_congr rfl fun x hx => (functorMap_comp₂ _ _ _ _).trans (Eq.trans ?_ (functorMap_comp₂ _ _ _ _).symm)
  congr 2
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk ?_)
  exact twoSidedActionKernel_apply_eq_act P hw ι hψι x hx v
end
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def scalarHom (T : ComplexTower₂ R) (c : ∀ n, R n) : T.Hom T where
  σ := id
  mono := monotone_id
  f n i := mulC _ (c n)
  comm n i i' h j v := (((T.tr n h).f j).map_smul (c n) v).symm
theorem hm_mulC_apply {S : Type} [CommRing S] (C : NonnegCochainComplex S) (c : S) (j : ℕ) (x : ComplexCohomology C j) : hm (mulC C c) j x = c • x := by
  induction x using Submodule.Quotient.induction_on with
  | H w => rfl
theorem hm_tr_refl (T : ComplexTower₂ R) (n i j : ℕ) (x : ComplexCohomology (T.X n i) j) : hm (T.tr n (le_refl i)) j x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (T.tr_id n i j w.1))
theorem pow_smul_eq {S L : Type} [CommRing S] [AddCommGroup L] [Module S L] (p q : S) (x : L) (h : p • x = q • x) (e : ℕ) :
    p ^ e • x = q ^ e • x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, mul_smul, h, smul_comm, ih, ← mul_smul, ← pow_succ']
end
end TwoSidedIdealTransitions
open TwoSidedIdealTransitions in
theorem radicalOfKernel_holds : T.VanishingTransferOfFactorisation := by
  intro _ hLaw A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D _ M M₀ a b e u z _ hu hRad hX j hz
  obtain ⟨ι, ψ, hc, hψι, hw⟩ := hRad
  obtain ⟨L1, L2, -, L4, L5, -⟩ := hLaw (fun n => MvPolynomial σ (R n)) U
  let Ψ := (psiTower 𝒳 P 𝒜 ℬ hw hc).cone (𝒳.th a u)
  let I := (Iota 𝒳 P 𝒜 ℬ ι).cone (𝒳.th a u)
  let c : ∀ n, MvPolynomial σ (R n) := (fun _ => MvPolynomial.X a) ^ e
  let S := TwoSidedIdealTransitions.scalarHom ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)) c
  have hXe : ∀ n i j (w : ((𝒳.cy P 𝒜 ℬ M).X n i).X j), (MvPolynomial.X b : MvPolynomial σ (R n)) • w = c n • w :=
    fun n i j w => Subtype.ext (funext fun y => hX n (M.q i) (w.1 y))
  have chain : ∀ n i (h₂ : i ≤ tauOf ι.1 ι.2.2 (tauOf ψ hc i)) j
      (w : (((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).X n (tauOf ι.1 ι.2.2 (tauOf ψ hc i))).X j),
      (Ψ.f n i).f j ((I.f n (tauOf ψ hc i)).f j w) = c n • (((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).tr n h₂).f j w := by
    intro n i h₂ j w
    obtain ⟨p, q⟩ := w
    refine Prod.ext ((comp_eq 𝒳 P 𝒜 ℬ hw hc ι hψι n i j h₂ p).trans (hXe _ _ _ _)) ?_
    cases j with
    | zero => rfl
    | succ k => exact (comp_eq 𝒳 P 𝒜 ℬ hw hc ι hψι n i k h₂ q).trans (hXe _ _ _ _)
  have key : ∀ x, Ψ.lm U j (I.lm U j x) = S.lm U j x := L1 _ _ _ I Ψ S (fun i =>
    ⟨_, le_refl _, (tauOf_le ψ hc i).trans (tauOf_le ι.1 ι.2.2 _), Eventually.of_forall fun n j v => by
      rw [TwoSidedIdealTransitions.hm_tr_refl, cohomologyMap_comp₅, cohomologyMap_comp₅]
      exact cohomologyMap_congr₃ _ _ j (chain n i _ j) v⟩) j
  have hS : ∀ x, S.lm U j x = c • x := L2 _ S c (fun i =>
    ⟨le_refl i, Eventually.of_forall fun n j v => (TwoSidedIdealTransitions.hm_mulC_apply _ _ j v).trans (congrArg _ (TwoSidedIdealTransitions.hm_tr_refl _ n i j v).symm)⟩) j
  have hθx : ∀ x : ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).L U j, ((fun _ => MvPolynomial.X a) - 𝒳.al σ u) • x = 0 :=
    L4 _ j _ ((L5 _ (𝒳.th a u)).2.2.2.2.1 j)
  have hpow : ∀ x : ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).L U j, c • x = 𝒳.al σ u ^ e • x := fun x =>
    TwoSidedIdealTransitions.pow_smul_eq _ _ x (by have := hθx x; rwa [sub_smul, sub_eq_zero] at this) e
  intro x
  obtain ⟨d, hd, hdx⟩ := hz (I.lm U j x)
  refine ⟨d * 𝒳.al σ u ^ e, fun hm' => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹_› hm' with h | h
    · exact hd h
    · exact hu (Ideal.IsPrime.mem_of_pow_mem ‹_› e h)
  · rw [mul_smul, ← hpow, ← hS, ← key, ← map_smul, hdx, map_zero]
end Classicality
end
