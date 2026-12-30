import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial Pre Module
open AppellHumbert₂ (E Period Principal)
open scoped Real

namespace MulFormsAux
variable {g : ℕ} {Ω : Period g}

theorem finrank_lifts {K W ι κ : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ]
    (ev : (κ → K) →ₗ[K] W) (t : ι → W) (ht : t ≠ 0) (hr : ∀ i, t i ∈ LinearMap.range ev) (S : Submodule K (ι × κ → K))
    (hS : ∀ q, q ∈ S ↔ ∃ c : K, ∀ i, ev (fun b => q (i, b)) = c • t i) :
    finrank K S + Fintype.card ι * finrank K (LinearMap.range ev) = Fintype.card (ι × κ) + 1 := by
  let Φ : (ι × κ → K) →ₗ[K] (ι → LinearMap.range ev) :=
    LinearMap.pi fun i => ev.rangeRestrict ∘ₗ LinearMap.funLeft K K fun b => (i, b)
  let t' : ι → LinearMap.range ev := fun i => ⟨t i, hr i⟩
  have ht' : t' ≠ 0 := fun h => ht (funext fun i => congrArg Subtype.val (congrFun h i))
  have hΦ : Function.Surjective Φ := fun w => by
    choose q hq using fun i => (w i).2
    exact ⟨fun x => q x.1 x.2, funext fun i => Subtype.ext (hq i)⟩
  have hk : LinearMap.ker ((K ∙ t').mkQ ∘ₗ Φ) = S := by
    ext q
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.mem_comap, Submodule.mem_span_singleton, hS]
    exact exists_congr fun c => ⟨fun h i => (congrArg Subtype.val (congrFun h i)).symm,
      fun h => funext fun i => Subtype.ext (h i).symm⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ((K ∙ t').mkQ ∘ₗ Φ)
  have hs : Function.Surjective ((K ∙ t').mkQ ∘ₗ Φ) := (K ∙ t').mkQ_surjective.comp hΦ
  rw [hk, LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := (K ∙ t').finrank_quotient_add_finrank
  rw [finrank_span_singleton ht', Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

theorem isTheta_nsmul {θ : E g → ℂ} (h : IsTheta Ω 1 1 θ) (N : ℕ) : IsTheta Ω 1 (N ^ 2) fun z => θ (N • z) where
  differentiable := h.differentiable.comp (differentiable_id.const_smul N)
  shift a z := by
    have e : (Ω fun i => ((1 : ℕ) : ℝ) * ((N • a) i : ℤ)) = (N : ℂ) • Ω fun i => ((1 : ℕ) : ℝ) * a i := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      congr 1
      funext i
      simp
    have := h.shift (N • a) (N • z)
    simp only [e] at this
    intro w
    show θ (N • (z + w)) = _
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℂ N w, this, ← Nat.cast_smul_eq_nsmul ℂ N z, inner_smul_left, inner_smul_right,
      norm_smul]
    congr 2
    simp only [w, map_natCast, Complex.norm_natCast]
    push_cast
    ring

theorem isTheta_sum {ι κ : Type} [Fintype ι] [Fintype κ] {θ : ι → E g → ℂ} (h : ∀ i, IsTheta Ω 1 1 (θ i)) {k : ℕ}
    (d : κ → ι → ℕ) (hd : ∀ b, ∑ i, d b i = k) (q : κ → ℂ) : IsTheta Ω 1 k fun z => ∑ b, q b * ∏ i, θ i z ^ d b i where
  differentiable := by
    have := fun i => (h i).differentiable
    fun_prop
  shift a z := by
    intro w
    have := fun i => (h i).shift a z
    simp only [Nat.cast_one, one_mul] at this
    simp only [w, Nat.cast_one, one_mul, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd,
      Complex.exp_nat_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

theorem exists_const (hL : AppellHumbert₂.StLiouville) {ι : Type} {k : ℕ} {Q T : ι → E g → ℂ} (hQ : ∀ i, IsTheta Ω 1 k (Q i))
    (hT : ∀ i, IsTheta Ω 1 k (T i)) (h0 : ∀ z, ∃ i, T i z ≠ 0) (h : ∀ i j z, Q i z * T j z = Q j z * T i z) :
    ∃ c : ℂ, ∀ i, Q i = c • T i := by
  choose j hj using h0
  let B : E g → ℂ := fun z => Q (j z) z / T (j z) z
  have hB : ∀ i z, Q i z = B z * T i z := fun i z => by
    rw [div_mul_eq_mul_div, eq_div_iff (hj z), h]
  have hd : Differentiable ℂ B := fun z => by
    refine (((hQ (j z)).differentiable z).mul (((hT (j z)).differentiable z).inv (hj z))).congr_of_eventuallyEq ?_
    filter_upwards [(hT (j z)).differentiable.continuous.continuousAt.eventually_ne (hj z)] with y hy
    rw [Pi.mul_apply, Pi.inv_apply, hB, mul_inv_cancel_right₀ hy]
  have hp : ∀ a v, B (v + AppellHumbert₂.lat Ω a) = B v := fun a v => by
    have h1 := (hQ (j v)).shift a v
    have h2 := (hT (j v)).shift a v
    simp only [Nat.cast_one, one_mul] at h1 h2
    rw [hB, h2, hB, mul_left_comm] at h1
    exact mul_right_cancel₀ (hj v) (mul_left_cancel₀ (Complex.exp_ne_zero _) h1)
  exact ⟨B 0, fun i => funext fun z => by rw [hB, hL g Ω B hd (fun a v => by rw [hp]) z 0]; rfl⟩

abbrev Mon (n k : ℕ) : Type := (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag k

variable {n k : ℕ}

theorem Mon.sum (b : Mon n k) : ∑ i, b.1 i = k := (Finset.mem_finsuppAntidiag.1 b.2).1

theorem eval₂_mon {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : V n S) (d : Fin (n + 1) →₀ ℕ) :
    eval₂ φ p (monomial d 1) = ∏ i, p i ^ d i := by
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]

theorem mon_homog {R : Type} [CommRing R] (b : Mon n k) : (monomial b.1 (1 : R)).IsHomogeneous k :=
  isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum]; exact b.sum)

def ev (θ : Fin (n + 1) → E g → ℂ) (k : ℕ) : (Mon n k → ℂ) →ₗ[ℂ] E g → ℂ where
  toFun q z := ∑ b, q b * ∏ i, θ i z ^ b.1 i
  map_add' q q' := by funext z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c q := by funext z; simp [Finset.mul_sum, mul_assoc]

variable {θ : Fin (n + 1) → E g → ℂ}

theorem mem_range_ev (hN : KNormal) (hΩ : Principal Ω) (hθ : Spans Ω θ) (hk : 0 < k) (ψ : E g → ℂ) :
    ψ ∈ LinearMap.range (ev θ k) ↔ IsTheta Ω 1 k ψ := by
  constructor
  · rintro ⟨q, rfl⟩
    exact isTheta_sum hθ.1 (fun (b : Mon n k) i => b.1 i) Mon.sum q
  · intro h
    obtain ⟨F, hF, e⟩ := hN g Ω _ θ hΩ hθ k ψ hk h
    refine ⟨fun b => F.coeff b.1, funext fun z => ?_⟩
    rw [e, eval_eq']
    refine (Finset.sum_coe_sort _ fun d => F.coeff d * ∏ i, θ i z ^ d i).trans (Finset.sum_subset ?_ ?_).symm
    · intro d hd
      refine Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩
      rw [← hF (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    · intro d _ hd
      rw [notMem_support_iff.1 hd, zero_mul]

theorem finrank_range_ev (hN : KNormal) (hD : FrobeniusThetaDimensionFormula) (hΩ : Principal Ω) (hθ : Spans Ω θ) (hk : 0 < k) :
    finrank ℂ (LinearMap.range (ev θ k)) = (6 * k) ^ g := by
  obtain ⟨b, h1, h2, h3⟩ := hD g k Ω hΩ hk
  have : LinearMap.range (ev θ k) = Submodule.span ℂ (Set.range b) :=
    le_antisymm (fun ψ h => h3 ψ ((mem_range_ev hN hΩ hθ hk ψ).1 h))
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (mem_range_ev hN hΩ hθ hk _).2 (h1 i)))
  rw [this, finrank_span_eq_card h2, Fintype.card_fin]

end MulFormsAux
open MulFormsAux

theorem mulForms_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} (hM : M.IsModel g) (hL : AppellHumbert₂.StLiouville) (hN : KNormal)
    (hD : FrobeniusThetaDimensionFormula) (hC : LCramer) (hS : MulSystem M g) : MulForms M g := by
  intro s Ω u φ₀ N hN0 hn
  have hk : 0 < N ^ 2 := pow_pos hN0 2
  obtain ⟨f₁, ι, a, hf₁, H⟩ := hS s φ₀ N (Mon n (N ^ 2)) (fun b => monomial b.1 1) (N ^ 2) hN0 mon_homog
  let T := fun (φ : R →+* ℂ) i (z : E g) => (u φ).θ i (N • z)
  have hT : ∀ φ i, IsTheta (Ω φ) 1 (N ^ 2) (T φ i) := fun φ i => isTheta_nsmul ((u φ).spans.1 i) N
  have hr := fun φ => mem_range_ev hN (u φ).principal (u φ).spans hk
  have h0 : ∀ φ z, ∃ i, T φ i z ≠ 0 := fun φ z => by
    by_contra hz
    push Not at hz
    have := (hM.has_on ((u φ).has (N • z))).1
    rw [Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact hz i)] at this
    exact bot_ne_top this
  have hsol : ∀ φ : R →+* ℂ, φ f₁ ≠ 0 → ∀ q, (Matrix.of a).map φ *ᵥ q = 0 ↔
      ∃ c : ℂ, ∀ i, ev (u φ).θ (N ^ 2) (fun b => q (i, b)) = c • T φ i := fun φ hφ q => by
    have := H φ (Ω φ) (u φ) hφ q
    simp only [eval₂_mon] at this
    rw [this]
    constructor
    · exact exists_const hL (fun i => (hr φ _).1 ⟨fun b => q (i, b), rfl⟩) (hT φ) (h0 φ)
    · rintro ⟨c, hc⟩ i j z
      have h1 : _ = c * T φ i z := congrFun (hc i) z
      have h2 : _ = c * T φ j z := congrFun (hc j) z
      exact (congrArg (· * T φ j z) h1).trans (Eq.trans (by ring) (congrArg (· * T φ i z) h2).symm)
  have hdim : ∀ φ : R →+* ℂ, φ f₁ ≠ 0 → finrank ℂ (LinearMap.ker ((Matrix.of a).map φ).mulVecLin) +
      Fintype.card (Fin (n + 1)) * (6 * N ^ 2) ^ g = Fintype.card (Fin (n + 1) × Mon n (N ^ 2)) + 1 := fun φ hφ => by
    rw [← finrank_range_ev hN hD (u φ).principal (u φ).spans hk]
    refine finrank_lifts _ (T φ) (fun h => ?_) (fun i => (hr φ _).2 (hT φ i)) _ (hsol φ hφ)
    obtain ⟨i, hi⟩ := h0 φ 0
    exact hi (by rw [h]; rfl)
  let c : Fin (n + 1) × Mon n (N ^ 2) → R := fun x => s.σ x.1 * ∏ i, s.o i ^ x.2.1 i
  have hc : ∀ (φ : R →+* ℂ) (q : Fin (n + 1) × Mon n (N ^ 2) → ℂ) (l : ℂ),
      (∀ i, ev (u φ).θ (N ^ 2) (fun b => q (i, b)) = l • T φ i) → (φ ∘ c) ⬝ᵥ q = l := fun φ q l h => by
    have h1 : ∑ i, φ (s.σ i) * φ (s.o i) = 1 := (hM.origin_fits s φ).1.2.1
    rw [← mul_one l, ← h1, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ b, q (i, b) * ∏ j, (u φ).θ j 0 ^ b.1 j = l * (u φ).θ i (N • 0) := congrFun (h i) 0
    simp only [smul_zero, hn φ _] at h2
    rw [mul_left_comm, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [c, Function.comp, map_mul, map_prod, map_pow]
    ring
  obtain ⟨f₂, q, hf₂, hq, H'⟩ := hC R ℂ ι _ a c φ₀ (by
    choose q hq using fun i => (hr φ₀ _).2 (hT φ₀ i)
    have : ∀ i, ev (u φ₀).θ (N ^ 2) (q i) = (1 : ℂ) • T φ₀ i := fun i => by rw [hq, one_smul]
    exact ⟨fun x => q x.1 x.2, (hsol φ₀ hf₁ _).2 ⟨1, this⟩, (hc φ₀ (fun x => q x.1 x.2) 1 this).trans_ne one_ne_zero⟩)
  refine ⟨f₁ * f₂ * (c ⬝ᵥ q), fun i => C (f₁ * f₂) * ∑ b, C (q (i, b)) * monomial b.1 1, by simp [hf₁, hf₂, hq],
    fun i => (IsHomogeneous.sum _ _ _ fun b _ => (mon_homog b).C_mul _).C_mul _, fun φ hφ i z => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hφ
  obtain ⟨l, hl⟩ := (hsol φ hφ.1.1 _).1 (H' φ hφ.1.2 (by
    have h1 := hdim φ hφ.1.1
    have h2 := hdim φ₀ hf₁
    omega))
  have h2 : ∑ b, φ (q (i, b)) * ∏ j, (u φ).θ j z ^ b.1 j = l * (u φ).θ i (N • z) := congrFun (hl i) z
  rw [map_mul, RingHom.map_dotProduct, hc φ (φ ∘ q) l hl, eval₂_mul, eval₂_C, eval₂_sum, mul_assoc, ← h2]
  simp only [eval₂_mul, eval₂_C, eval₂_mon]

end AbelianMotives.ClassicalResults₂.Cv
