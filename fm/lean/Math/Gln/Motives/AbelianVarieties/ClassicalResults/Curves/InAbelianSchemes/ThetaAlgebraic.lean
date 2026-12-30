import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre
open AppellHumbert₂ (E Period)
open scoped LaurentSeries PowerSeries

namespace Algebraic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {g n : ℕ} {M : Pre R n}

theorem eval₂_smul {σ : Type} [Fintype σ] (ψ : R →+* S) {F : MvPolynomial σ R} {d : ℕ} (hF : F.IsHomogeneous d) (c : S)
    (p : σ → S) : eval₂ ψ (c • p) F = c ^ d * eval₂ ψ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd' : ∑ i, m i = d := by
    rw [← hF (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

def val (Q : V n (MvPolynomial (Fin (n + 1)) Qbar)) (ψ : Qbar →+* S) (q : V n S) : V n S := fun i => eval₂ ψ q (Q i)

variable {Q : V n (MvPolynomial (Fin (n + 1)) Qbar)} {d : ℕ}

theorem val_map (α : S →+* T) {ψ : Qbar →+* S} {ψ' : Qbar →+* T} (h : α.comp ψ = ψ') (q : V n S) :
    val Q ψ' (α ∘ q) = α ∘ val Q ψ q := by
  funext i; simp only [val, Function.comp_apply, eval₂_comp_left, h]

theorem val_smul (hQ : ∀ i, (Q i).IsHomogeneous d) (ψ : Qbar →+* S) (c : S) (q : V n S) :
    val Q ψ (c • q) = c ^ d • val Q ψ q := by
  funext i; simp only [val, eval₂_smul ψ (hQ i), Pi.smul_apply, smul_eq_mul]

def Mul (M : Pre R n) (φ : R →+* Qbar) (e : Qbar →+* ℂ) (N : ℕ) (Q : V n (MvPolynomial (Fin (n + 1)) Qbar)) : Prop :=
  ∀ (P : M.Pt (e.comp φ)) q, M.Has P q → M.Has (N • P) (val Q e q)

theorem mul_of (hM : M.IsModel g) {φ : R →+* Qbar} {e : Qbar →+* ℂ} {Ω : Period g} (u : M.Unif (e.comp φ) Ω) {N : ℕ}
    (hQ : ∀ i, (Q i).IsHomogeneous d) (h : ∀ i z, u.θ i (N • z) = eval₂ e (u.θ · z) (Q i)) : Mul M φ e N Q := by
  intro P q hq
  obtain ⟨z, rfl⟩ := u.surj P
  obtain ⟨c, rfl⟩ := (hM.has_iff (u.has z) hq).1 rfl
  have h1 : val Q e (u.θ · z) = (u.θ · (N • z)) := funext fun i => (h i z).symm
  rw [Units.smul_def, val_smul hQ, h1, ← map_nsmul]
  have := hM.has_smul (u.has (N • z)) (c ^ d)
  rwa [Units.smul_def, Units.val_pow_eq_pow_val] at this

theorem exists_point {D : Type} [CommRing D] [Algebra Qbar D] [Algebra.FiniteType Qbar D] (e : Qbar →+* ℂ) (m : Ideal D)
    (hm : m.IsMaximal) : ∃ χ : D →+* ℂ, χ.comp (algebraMap Qbar D) = e ∧ ∀ x, χ x = 0 ↔ x ∈ m := by
  let := Ideal.Quotient.field m
  have : Module.Finite Qbar (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing Qbar (D ⧸ m)
  let l : (D ⧸ m) →ₐ[Qbar] Qbar := IsAlgClosed.lift
  refine ⟨e.comp (l.comp (Ideal.Quotient.mkₐ Qbar m)).toRingHom, RingHom.ext fun c => ?_, fun x => ?_⟩
  · exact congrArg e ((l.comp (Ideal.Quotient.mkₐ Qbar m)).commutes c)
  · change e (l (Ideal.Quotient.mk m x)) = 0 ↔ _
    rw [map_eq_zero, map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

theorem isUnit_of_points {D : Type} [CommRing D] [Algebra Qbar D] [Algebra.FiniteType Qbar D] (e : Qbar →+* ℂ) {x : D}
    (h : ∀ χ : D →+* ℂ, χ.comp (algebraMap Qbar D) = e → χ x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx
  obtain ⟨χ, h1, h2⟩ := exists_point e m hm
  exact h χ h1 ((h2 x).2 hxm)

theorem eq_zero_of_points {D : Type} [CommRing D] [IsDomain D] [Algebra Qbar D] [Algebra.FiniteType Qbar D] (e : Qbar →+* ℂ)
    {x : D} (h : ∀ χ : D →+* ℂ, χ.comp (algebraMap Qbar D) = e → χ x = 0) : x = 0 := by
  have : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := Qbar)
  have h1 : (⊥ : Ideal D).jacobson = ⊥ := IsJacobsonRing.out ‹_› (Ideal.IsPrime.isRadical inferInstance)
  rw [← Ideal.mem_bot, ← h1, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨-, hm⟩
  obtain ⟨χ, h1, h2⟩ := exists_point e m hm
  exact (h2 x).1 (h χ h1)

section glue
variable {φ : R →+* Qbar} {e : Qbar →+* ℂ} {N : ℕ} {σ : V n R}

theorem mul_domain (hM : M.IsModel g) (hN : Mul M φ e N Q) {D : Type} [CommRing D] [IsDomain D] [Algebra Qbar D]
    [Algebra.FiniteType Qbar D] {P : M.Pt ((algebraMap Qbar D).comp φ)} {p q : V n D} (hq : M.Has P q) (hp : M.Has (N • P) p)
    (h1 : lin ((algebraMap Qbar D).comp φ) σ p = 1) : ∃ c : Dˣ, val Q (algebraMap Qbar D) q = (c : D) • p := by
  set c := lin ((algebraMap Qbar D).comp φ) σ (val Q (algebraMap Qbar D) q) with hc
  have key (χ : D →+* ℂ) (hχ : χ.comp (algebraMap Qbar D) = e) :
      χ c ≠ 0 ∧ χ ∘ val Q (algebraMap Qbar D) q = χ c • χ ∘ p := by
    have h0 : χ.comp ((algebraMap Qbar D).comp φ) = e.comp φ := by rw [← hχ]; rfl
    have hP := maps_map h0 P
    have h2 := hN _ _ (hM.has_map hP hq)
    rw [val_map χ hχ] at h2
    obtain ⟨c', hc'⟩ := (hM.has_iff (hM.has_map (hP.nsmul N) hp) h2).1 rfl
    have : χ c = c' := by
      rw [hc, map_lin h0, hc', Units.smul_def, lin_smul, ← map_lin h0, h1, map_one, mul_one]
    rw [this]
    exact ⟨c'.ne_zero, hc'⟩
  refine ⟨(isUnit_of_points e fun χ h => (key χ h).1).unit, funext fun i => ?_⟩
  rw [IsUnit.unit_spec, ← sub_eq_zero]
  refine eq_zero_of_points e fun χ h => ?_
  have := congrFun (key χ h).2 i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [map_sub, map_mul, this, sub_self]

variable {B : Type} [CommRing B] [Algebra Qbar B]

def IsQuot (Q : V n (MvPolynomial (Fin (n + 1)) Qbar)) (H : MvPolynomial (Fin (n + 1)) Qbar)
    (P : M.Pt ((algebraMap Qbar B).comp φ)) (p : V n B) (a b : B) : Prop :=
  ∀ (T : Type) [Field T] (γ : B →+* T) (ψ : Qbar →+* T) (χ : R →+* T) (P' : M.Pt χ) (q : V n T),
    γ.comp (algebraMap Qbar B) = ψ → γ b ≠ 0 → M.Maps γ P P' → M.Has P' q →
    ∃ c ≠ 0, val Q ψ q = c • γ ∘ p ∧ γ a * c = γ b * eval₂ ψ q H

variable [IsDomain B] [Algebra.FiniteType Qbar B] {H : MvPolynomial (Fin (n + 1)) Qbar}
  {P : M.Pt ((algebraMap Qbar B).comp φ)} {p : V n B}

theorem local_quot (hM : M.IsModel g) (hN : Mul M φ e N Q) (hQ : ∀ i, (Q i).IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hp : M.Has (N • P) p) (h1 : lin ((algebraMap Qbar B).comp φ) σ p = 1) (𝔭 : Ideal B) (h𝔭 : 𝔭.IsPrime) :
    ∃ a, ∃ b ∉ 𝔭, IsQuot Q H P p a b := by
  obtain ⟨h, hh, hc⟩ := hM.cover P 𝔭 h𝔭
  have h0 : h ≠ 0 := fun h0 => hh (h0 ▸ 𝔭.zero_mem)
  let D := Localization.Away h
  have : IsDomain D := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have : Algebra.FinitePresentation B D := IsLocalization.Away.finitePresentation h
  have : Algebra.FiniteType Qbar D := .trans (S := B) inferInstance inferInstance
  have e0 : (algebraMap B D).comp (algebraMap Qbar B) = algebraMap Qbar D := (IsScalarTower.algebraMap_eq Qbar B D).symm
  have e1 : (algebraMap B D).comp ((algebraMap Qbar B).comp φ) = (algebraMap Qbar D).comp φ := by rw [← e0]; rfl
  have hP := maps_map e1 P
  obtain ⟨q₀, hq₀⟩ := hc D _ _ _ (IsLocalization.Away.algebraMap_isUnit h) hP
  obtain ⟨c, hc⟩ := mul_domain (σ := σ) hM hN hq₀ (hM.has_map (hP.nsmul N) hp) (by rw [← map_lin e1, h1, map_one])
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj h (eval₂ (algebraMap Qbar D) q₀ H * (c⁻¹ : Dˣ))
  refine ⟨a * h, h ^ (k + 1), fun hk => hh (h𝔭.mem_of_pow_mem _ hk), fun T _ γ ψ χ P' q hψ hb hP' hq => ?_⟩
  have hu : IsUnit (γ h) := by
    refine IsUnit.mk0 _ fun h => hb ?_
    rw [map_pow, h, zero_pow k.succ_ne_zero]
  let γ' : D →+* T := IsLocalization.Away.lift h hu
  have e2 : γ'.comp (algebraMap B D) = γ := IsLocalization.Away.lift_comp h hu
  have e3 : γ'.comp (algebraMap Qbar D) = ψ := by rw [← hψ, ← e2, ← e0]; rfl
  have e4 (x) : γ' (algebraMap B D x) = γ x := RingHom.congr_fun e2 x
  obtain ⟨w, rfl⟩ := (hM.has_iff (hM.has_map (hP.of_comp (hP'.congr e2.symm)) hq₀) hq).1 rfl
  refine ⟨w ^ d * γ' c, mul_ne_zero (pow_ne_zero _ w.ne_zero) (c.isUnit.map γ').ne_zero, ?_, ?_⟩
  · rw [Units.smul_def, val_smul hQ, val_map γ' e3, hc]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, e4, mul_assoc]
  · have h2 := congrArg γ' ha
    have h3 : γ' (c⁻¹ : Dˣ) * γ' c = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rw [map_mul, map_mul, map_pow, e4, e4, eval₂_comp_left, e3] at h2
    rw [Units.smul_def, eval₂_smul ψ hH, map_mul, map_pow, ← h2]
    linear_combination (eval₂ ψ (γ' ∘ q₀) H * γ h ^ (k + 1) * w ^ d) * h3

theorem global_quot (hM : M.IsModel g) (hN : Mul M φ e N Q) (hQ : ∀ i, (Q i).IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hp : M.Has (N • P) p) (h1 : lin ((algebraMap Qbar B).comp φ) σ p = 1) : ∃ f, IsQuot Q H P p f 1 := by
  let K := FractionRing B
  let ι := algebraMap B K
  have hι : Function.Injective ι := IsFractionRing.injective B K
  have hP := maps_map (α := ι) rfl P
  obtain ⟨q, hq⟩ := hM.has_local (M.map ι rfl P)
  let x : K := eval₂ (ι.comp (algebraMap Qbar B)) q H /
    lin (ι.comp ((algebraMap Qbar B).comp φ)) σ (val Q (ι.comp (algebraMap Qbar B)) q)
  have key (a b : B) (hb : b ≠ 0) (h : IsQuot Q H P p a b) : ι a = ι b * x := by
    obtain ⟨c, hc, h2, h3⟩ := h K ι _ _ _ q rfl ((map_ne_zero_iff ι hι).2 hb) hP hq
    simp only [x]
    rw [h2, lin_smul, ← map_lin rfl, h1, map_one, mul_one, ← mul_div_assoc, ← h3, mul_div_cancel_right₀ _ hc]
  let I : Ideal B :=
    { carrier := {b | ∃ a, ι a = ι b * x}
      add_mem' := by
        rintro b b' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, map_add, ha, ha', add_mul]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := by
        rintro c b ⟨a, ha⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ha, mul_assoc]⟩ }
  have hI : I = ⊤ := by
    by_contra hI
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨a, b, hb, h⟩ := local_quot hM hN hQ hH hp h1 m hm.isPrime
    exact hb (hIm ⟨a, key a b (fun h0 => hb (h0 ▸ m.zero_mem)) h⟩)
  obtain ⟨f, hf⟩ : (1 : B) ∈ I := hI ▸ Submodule.mem_top
  rw [map_one, one_mul] at hf
  refine ⟨f, fun T _ γ ψ χ P' q' hψ _ hP' hq' => ?_⟩
  obtain ⟨a, b, hb, h⟩ := local_quot hM hN hQ hH hp h1 (RingHom.ker γ) (RingHom.ker_isPrime γ)
  have hab : a = b * f := hι (by rw [key a b (fun h0 => hb (h0 ▸ Ideal.zero_mem _)) h, map_mul, hf])
  obtain ⟨c, hc, h2, h3⟩ := h T γ ψ χ P' q' hψ hb hP' hq'
  refine ⟨c, hc, h2, ?_⟩
  rw [hab, map_mul, mul_assoc] at h3
  rw [mul_left_cancel₀ (show γ b ≠ 0 from hb) h3, map_one, one_mul]

end glue

theorem ne_zero_of_span [Nontrivial S] {q : V n S} (h : Ideal.span (Set.range q) = ⊤) : q ≠ 0 := by
  rintro rfl
  refine top_ne_bot (h.symm.trans (Ideal.span_eq_bot.2 ?_))
  rintro _ ⟨i, rfl⟩; rfl

theorem primitive (O K : Type) [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {q : V n K} (hq : q ≠ 0) : ∃ (c : Kˣ) (q₀ : V n O) (i : Fin (n + 1)), q₀ i = 1 ∧ algebraMap O K ∘ q₀ = c • q := by
  let v := ValuationRing.valuation O K
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (q i)
  have h0 : q i ≠ 0 := by
    intro h
    refine hq (funext fun k => ?_)
    have := hi k
    rw [h, map_zero, le_zero_iff, map_eq_zero] at this
    exact this
  have h1 (k) : ∃ a : O, algebraMap O K a = (q i)⁻¹ * q k := by
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hi k) zero_le
  choose a ha using h1
  refine ⟨(Units.mk0 _ h0)⁻¹, a, i, IsFractionRing.injective O K ?_, funext fun k => ?_⟩
  · rw [ha, map_one, inv_mul_cancel₀ h0]
  · simp [ha, Units.smul_def]

theorem pole (hM : M.IsModel g) {φ : R →+* Qbar} {e : Qbar →+* ℂ} {N : ℕ} (hN : Mul M φ e N Q) {σ τ : V n R}
    {υ : Fin (g - 1) → V n R} (hs : M.PencilAt φ σ τ υ) {B : Type} [CommRing B] [Algebra Qbar B]
    {H : MvPolynomial (Fin (n + 1)) Qbar} {P P₀ : M.Pt ((algebraMap Qbar B).comp φ)} {p : V n B} (hp : M.Fits σ υ P₀ p) {f : B}
    (hf : IsQuot Q H P p f 1) (γ : B →+* Qbar⸨X⸩) (hγ : ∀ c, γ (algebraMap Qbar B c) = HahnSeries.C c)
    (ht : γ (lin ((algebraMap Qbar B).comp φ) τ p) = .single (-1) 1) (k : ℤ) (hk : k < -1) : (γ f).coeff k = 0 := by
  let ι : Qbar⟦X⟧ →+* Qbar⸨X⸩ := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let κ : Qbar →+* Qbar⟦X⟧ := PowerSeries.C
  let ρ : Qbar⟦X⟧ →+* Qbar := PowerSeries.constantCoeff
  have e0 : γ.comp (algebraMap Qbar B) = ι.comp κ := RingHom.ext fun c => (hγ c).trans (HahnSeries.ofPowerSeries_C c).symm
  have e1 : γ.comp ((algebraMap Qbar B).comp φ) = ι.comp (κ.comp φ) := by rw [← RingHom.comp_assoc, e0]; rfl
  have e2 : ρ.comp κ = RingHom.id _ := RingHom.ext fun c => PowerSeries.constantCoeff_C c
  have e3 : ρ.comp (κ.comp φ) = φ := by rw [← RingHom.comp_assoc, e2]; rfl
  have hon (r : V n Qbar⟦X⟧) (h : M.IsOnCone (ι.comp (κ.comp φ)) (ι ∘ r)) : M.IsOnCone φ (ρ ∘ r) := by
    refine IsOnCone.map e3 fun a => hι ?_
    rw [eval₂_comp_left, h a, map_zero]
  have hP := maps_map e1 P
  obtain ⟨q, hq⟩ := hM.has_local (M.map γ e1 P)
  obtain ⟨c₀, q₀, i, hi, hq₀⟩ := primitive Qbar⟦X⟧ Qbar⸨X⸩ (ne_zero_of_span (hM.has_on hq).1)
  have hq' : M.Has (M.map γ e1 P) (ι ∘ q₀) := by
    have := hM.has_smul hq c₀
    rwa [← hq₀] at this
  obtain ⟨c, hc, h2, h3⟩ := hf _ γ _ _ _ _ e0 (by rw [map_one]; exact one_ne_zero) hP hq'
  rw [val_map ι rfl] at h2
  rw [map_one, one_mul, ← eval₂_comp_left] at h3
  set r := val Q κ q₀ with hr
  have hl (a : V n R) : ι (lin (κ.comp φ) a r) = c * γ (lin ((algebraMap Qbar B).comp φ) a p) := by
    rw [map_lin rfl, h2, lin_smul, map_lin e1]
  have hr0 : ρ ∘ r ≠ 0 := by
    obtain ⟨P₁, hP₁⟩ := hM.exists_has (e.comp φ) (p := e ∘ ρ ∘ q₀)
      ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨i, by simp only [Function.comp_apply, hi, map_one]⟩))
      (IsOnCone.map rfl (hon q₀ (hM.has_on hq').2))
    have h4 := ne_zero_of_span (hM.has_on (hN _ _ hP₁)).1
    rw [val_map e e.comp_id, val_map ρ e2, ← hr] at h4
    intro h
    rw [h] at h4
    exact h4 (funext fun k => map_zero e)
  have hσ : ι (lin (κ.comp φ) σ r) = c := by rw [hl, hp.2.1, map_one, mul_one]
  have hX : ι PowerSeries.X * HahnSeries.single (-1) 1 = 1 := by
    rw [show ι PowerSeries.X = HahnSeries.single 1 1 from HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp
  have hστ : lin (κ.comp φ) σ r = PowerSeries.X * lin (κ.comp φ) τ r := by
    apply hι
    rw [hσ, map_mul, hl, ht, mul_left_comm, hX, mul_one]
  have hτ : IsUnit (lin (κ.comp φ) τ r) := by
    have h5 := (hs (ρ ∘ r) hr0 (hon r (by rw [h2]; exact hM.on_smul c ((hM.has_on hp.1).2.map e1))) fun k => by
      rw [← map_lin e3, show lin (κ.comp φ) (υ k) r = 0 from hι (by rw [hl, hp.2.2 k, map_zero, map_zero, mul_zero]),
        map_zero]).1
    rw [← map_lin e3, ← map_lin e3, hστ, map_mul, show ρ PowerSeries.X = 0 from PowerSeries.constantCoeff_X, zero_mul] at h5
    exact PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ (h5.resolve_left fun h => h rfl))
  obtain ⟨w, hw⟩ := hτ.exists_right_inv
  have h6 : γ f = HahnSeries.single (-1) 1 * ι (eval₂ κ q₀ H * w) := by
    have h7 := congrArg ι hw
    rw [map_mul, map_one, hl, ht] at h7
    rw [map_mul, ← h3]
    linear_combination (-γ f) * h7
  rw [h6, HahnSeries.coeff_single_mul, one_mul]
  refine (PowerSeries.coeff_coe _ _).trans (ite_eq_left (by omega))

end Algebraic

open _root_.AbelianMotives.ClassicalResults₂.Cv.Algebraic in
theorem algebraic_of {R : Type} [CommRing R] {n : ℕ} {M : Pre R n} {g : ℕ} {ℓ : ℕ} [Fact ℓ.Prime] (hM : M.IsModel g)
    (hT : AppellHumbert₂.StIsTheta) (hK : KNormal) (hB : RepBasic M) (hF : PencilFinite M g) (hD : CurveDomain M g)
    (hL : RealLevel M g ℓ) : Algebraic M g ℓ := by
  intro s φ tor C c e Ω u point hpt hmul j ψ hψ
  have hℓ : 0 < ℓ ^ j := pow_pos (Fact.out : ℓ.Prime).pos j
  have hu : IsUnit ((ℓ ^ j : ℕ) : Qbar) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 hℓ.ne')
  obtain ⟨Q, hQ⟩ := hmul _ hℓ
  have hN := mul_of hM u (fun i => (hQ i).1) fun i => (hQ i).2
  have hψ' : IsTheta Ω 1 ((ℓ ^ j) ^ 2) fun v => ψ (ℓ ^ j • v) := by
    have := (hT g Ω _ _ ψ hℓ).1 hψ
    rw [hT g Ω 1 _ _ one_pos]
    simpa only [one_smul, one_pow, mul_one] using this
  obtain ⟨F, hF1, hF2⟩ := hK g Ω _ u.θ u.principal u.spans _ _ (pow_pos hℓ 2) hψ'
  obtain ⟨B⟩ := hB.nonempty φ s.σ s.υ _ hu
  have := hD s Qbar φ _ hu B
  have : Algebra.FiniteType Qbar B.B := by
    have h1 := ((hF _ _ _ s.pencil Qbar φ _ hu).2 B).1
    have h2 : (algebraMap Qbar (Polynomial Qbar)).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
    have h3 := h1.finiteType.comp h2
    rw [← RingHom.finiteType_algebraMap]
    convert h3 using 1
    exact RingHom.ext fun x => ((Polynomial.aeval (R := Qbar) (B.fn s.τ)).commutes x).symm
  have hj (j) : ℓ ^ j • c.Q j = c.Q 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_smul, c.lim.step, ih]
  have hfit : M.Fits s.σ s.υ (ℓ ^ j • c.Q j) c.p := by rw [hj]; exact c.lim.fits
  obtain ⟨α₀, ⟨hα₀, hα⟩, -⟩ := B.univ C.A (algebraMap Qbar C.A) _ (c.Q j) c.p rfl hfit
  let α : B.B →ₐ[Qbar] C.A := ⟨α₀, RingHom.congr_fun hα₀⟩
  have hmem (x) : α₀ x ∈ C.level j := by
    rw [← hL s φ tor C c j B α hα]; exact ⟨x, rfl⟩
  have hex (m : F.support) : ∃ f, IsQuot Q (monomial m.1 1) B.Q B.p f 1 :=
    global_quot hM hN (fun i => (hQ i).1) (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hF1 (mem_support_iff.1 m.2))) B.fits.1 B.fits.2.1
  choose f hf using hex
  refine ⟨_, fun i => F.coeff (F.support.equivFin.symm i).1, fun i => ⟨α₀ (f (F.support.equivFin.symm i)), hmem _⟩,
    fun i b hb k hk => ?_, fun z hz => ?_⟩
  · refine pole hM hN (s.pencil Qbar φ) B.fits (hf _) (b.comp α₀) (fun x => ?_) ?_ k (by simpa using hk)
    · exact (congrArg b (RingHom.congr_fun hα₀ x)).trans (hb.1 x)
    · rw [← hb.2, Tower.t, c.y]
      exact congrArg b (hM.rep_fn B hα hfit.1 hfit.2.1 s.τ)
  · obtain ⟨h1, h2⟩ := hpt z hz
    set w := ((ℓ : ℂ) ^ j)⁻¹ • z with hw
    have hz' : ℓ ^ j • w = z := by
      rw [hw, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, smul_inv_smul₀ (by exact_mod_cast hℓ.ne')]
    have h3 : val Q e (u.θ · w) = (u.θ · z) := funext fun i => by rw [← hz']; exact ((hQ i).2 w).symm
    have hmap := hα.comp (h2 j)
    have h4 (m) : point z (α₀ (f m)) * lin (e.comp φ) s.σ (u.θ · z) = ∏ i, u.θ i w ^ m.1 i := by
      obtain ⟨a, -, h5, h6⟩ := hf m ℂ ((point z).comp α₀) e _ _ _ (by rw [RingHom.comp_assoc, hα₀, h1])
        (by rw [map_one]; exact one_ne_zero) hmap (u.has w)
      rw [← h3, h5, lin_smul, ← map_lin hmap.1, B.fits.2.1, map_one, mul_one]
      refine h6.trans ?_
      rw [map_one, one_mul, eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    have h7 := hF2 w
    simp only [hz'] at h7
    rw [div_eq_iff hz.1, h7, eval_eq', Finset.sum_mul, ← Finset.sum_coe_sort, ← F.support.equivFin.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, h4]

end AbelianMotives.ClassicalResults₂.Cv
