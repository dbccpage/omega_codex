import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.EndomorphismsFieldOfDefinition

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame)
open CanonicalThetaHeight (shift val rat)
open CanonicalThetaHeight.LatticeAveraging
open scoped Real

namespace FieldAux
variable {g : ℕ}

theorem step (h : F1) (k : Fld) (hk : FiniteDimensional ℚ k) {κ T : Type} [Fintype κ] [Fintype T] (x : κ → ℂ) (s : T → κ → ℂ)
    (hs : ∀ σ, Fix k σ → ∃ t, ∀ i, σ (x i) = s t i) : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Fintype.card T * Module.finrank ℚ k ∧ ∀ i, x i ∈ k' := by
  classical
  obtain ⟨k', h1, h2, h3, h4⟩ := h k κ x (Finset.univ.image s) fun σ hσ => by
    obtain ⟨t, ht⟩ := hs σ hσ
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, (funext ht).symm⟩
  exact ⟨k', h1, h2, h3.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ Finset.card_image_le), h4⟩

theorem same_ratio {ι : Type} {P Q : ι → ℂ} (h : Same P Q) (i j : ι) : P i / P j = Q i / Q j := by
  obtain ⟨hP, c, rfl⟩ := h
  exact mul_div_mul_left _ _ (left_ne_zero_of_smul hP)

theorem same_of_ratio {ι : Type} {P Q : ι → ℂ} (hQ : Q ≠ 0) (h : ∀ i j, P i / P j = Q i / Q j) : Same P Q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hQ
  have hj' : Q j ≠ 0 := hj
  have hP : P j ≠ 0 := fun h0 => by
    have := h j j
    rw [h0, div_zero, div_self hj'] at this
    exact zero_ne_one this
  refine ⟨fun h0 => hP (congrFun h0 j), P j / Q j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, (div_eq_iff hP).1 (h i j)]
  ring

theorem fr_red (Ω : Period g) {N : ℕ} (hN : 0 < N) (a : HomologyBasisIndex g → ℤ) :
    ∃ (a' : HomologyBasisIndex g → Fin N) (b : HomologyBasisIndex g → ℤ), fr Ω N a = fr Ω N (up a') + lat Ω b := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun i => ⟨(a i % N).toNat, by have := Int.emod_lt_of_pos (a i) hN'; omega⟩, fun i => a i / N, ?_⟩
  rw [fr, fr, lat, ← map_add]
  congr 1
  funext i
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ((a i % N : ℤ) : ℝ) + N * (a i / N : ℤ) = a i := by exact_mod_cast Int.emod_add_mul_ediv (a i) N
  simp only [up, Pi.add_apply, Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')]
  rw [div_add' _ _ _ h0, mul_comm, h1]

theorem fr_add (Ω : Period g) (N : ℕ) (a b : HomologyBasisIndex g → ℤ) : fr Ω N (a + b) = fr Ω N a + fr Ω N b := by
  rw [CommAux.fr_eq, CommAux.fr_eq, CommAux.fr_eq, lat_add, smul_add]

theorem val_fr (Ω : Period g) (N : ℕ) (φ : E g → ℂ) (a : HomologyBasisIndex g → ℤ) : (val Ω 1 φ fun i => a i / N) = sh 1 (fr Ω N a) φ 0 := by
  rw [val_eq, rat_div, CommAux.fr_eq]

theorem un_half_eq_sh (Ω : Period g) (φ : E g → ℂ) (a : HomologyBasisIndex g → Fin 2) :
    (un Ω φ fun i => ((a i : ℕ) : ℝ) / 2) = sh 1 (fr Ω 2 (up a)) φ 0 := by
  rw [← val_fr]
  simp [un, val, rat]

theorem half {Ω : Period g} (hΩ : Principal Ω) {χ φ} (hφ : Even Ω χ φ) (a e : HomologyBasisIndex g → ℤ) : ∃ t : Fin 8 × (HomologyBasisIndex g → Fin 2),
    sh 1 (fr Ω 2 a) (sh 1 (fr Ω 2 e) φ) 0 = Complex.exp (2 * π * Complex.I / (8 : ℕ)) ^ (t.1 : ℕ) * sh 1 (fr Ω 2 (up t.2)) φ 0 := by
  obtain ⟨ψ, -, -, -, hψ⟩ := form hΩ
  obtain ⟨a', b, h⟩ := fr_red Ω two_pos (a + e)
  have h1 := congrFun (sh_sh 1 (fr Ω 2 (up a')) (lat Ω b) φ) 0
  rw [(theta_iff.1 (theta_one.1 hφ.theta)).2, map_smul, ← h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ee ((1 : ℕ) * B (fr Ω 2 (up a')) (lat Ω b)) ^ 8 = 1 := by
    rw [realExpChar_pow, CommAux.fr_eq, smul_B, hψ, ← ee_two_mul_eq_one (2 * (up a' ⬝ᵥ ψ *ᵥ b))]
    congr 1; push_cast; ring
  have h3 : ee ((1 : ℕ) * B (fr Ω 2 a) (fr Ω 2 e)) ^ 8 = 1 := by
    rw [realExpChar_pow, CommAux.fr_eq, CommAux.fr_eq, smul_B, B_smul, hψ, ← ee_two_mul_eq_one (a ⬝ᵥ ψ *ᵥ e)]
    congr 1; push_cast; ring
  have h4 : χ b ^ 8 = 1 := by rw [show 8 = 2 * 4 from rfl, pow_mul, hφ.sq, one_pow]
  obtain ⟨i, hi, h5⟩ := (Complex.isPrimitiveRoot_exp 8 (by norm_num)).eq_pow_of_pow_eq_one
    (ξ := ee ((1 : ℕ) * B (fr Ω 2 a) (fr Ω 2 e)) / ee ((1 : ℕ) * B (fr Ω 2 (up a')) (lat Ω b)) * χ b)
    (by rw [mul_pow, div_pow, h2, h3, h4]; simp)
  refine ⟨⟨⟨i, hi⟩, a'⟩, ?_⟩
  rw [sh_sh, ← fr_add, h5, mul_assoc, h1, ← mul_assoc, div_mul_cancel₀ _ (ee_ne_zero₅ _)]
  rfl

end FieldAux
open FieldAux

theorem field : F1 → TorsionTateModuleGaloisAction → LValues → CanonicalThetaHeight.LShift → LField := by
  intro h1 hA hV _ g
  refine ⟨Fintype.card Bool * (Fintype.card ((HomologyBasisIndex g → Fin 2) → Fin 8 × (HomologyBasisIndex g → Fin 2)) * Fintype.card ((HomologyBasisIndex g → Fin 4) → HomologyBasisIndex g → Fin 4)),
    fun n d k F χ φ hk hF hφ => ?_⟩
  obtain ⟨hs, hu, -⟩ := hA g n d k F hF
  have hr : ∀ a, ∃ a' : HomologyBasisIndex g → Fin 4, ∀ i j, F.θ (fr F.Ω 4 a) i / F.θ (fr F.Ω 4 a) j =
      F.θ (fr F.Ω 4 (up a')) i / F.θ (fr F.Ω 4 (up a')) j := fun a => by
    obtain ⟨a', h⟩ := fr_red F.Ω four_pos a
    exact ⟨a', same_ratio ((hs _ _).2 h)⟩
  obtain ⟨k₁, f₁, l₁, r₁, m₁⟩ := step h1 k hk
    (fun p : (HomologyBasisIndex g → Fin 4) × Fin (n + 1) × Fin (n + 1) => F.θ (fr F.Ω 4 (up p.1)) p.2.1 / F.θ (fr F.Ω 4 (up p.1)) p.2.2)
    (fun (t : (HomologyBasisIndex g → Fin 4) → HomologyBasisIndex g → Fin 4) p => F.θ (fr F.Ω 4 (up (t p.1))) p.2.1 / F.θ (fr F.Ω 4 (up (t p.1))) p.2.2)
    fun σ hσ => by
      obtain ⟨u, hu⟩ := hu σ 4 hσ four_pos
      choose t ht using fun a : HomologyBasisIndex g → Fin 4 => hr (u *ᵥ up a)
      exact ⟨t, fun p => by rw [map_div₀, ← ht]; exact same_ratio (hu (up p.1)) _ _⟩
  obtain ⟨k₂, f₂, l₂, r₂, m₂⟩ := step h1 k₁ f₁
    (fun p : (HomologyBasisIndex g → Fin 2) × (HomologyBasisIndex g → Fin 2) => sh 1 (fr F.Ω 2 (up p.1)) φ 0 / sh 1 (fr F.Ω 2 (up p.2)) φ 0)
    (fun (t : (HomologyBasisIndex g → Fin 2) → Fin 8 × (HomologyBasisIndex g → Fin 2)) p =>
      Complex.exp (2 * π * Complex.I / (8 : ℕ)) ^ ((t p.1).1 : ℕ) * sh 1 (fr F.Ω 2 (up (t p.1).2)) φ 0 /
        (Complex.exp (2 * π * Complex.I / (8 : ℕ)) ^ ((t p.2).1 : ℕ) * sh 1 (fr F.Ω 2 (up (t p.2).2)) φ 0))
    fun σ hσ => by
      obtain ⟨u, -, ⟨c, e, h⟩, -⟩ := hV g n d k F hF χ φ σ 2 hφ.sq hφ.ne hφ.theta (fun a ha => hσ a (l₁ ha)) two_pos
      simp only [val_fr] at h
      choose t ht using fun a : HomologyBasisIndex g → Fin 2 => half F.principal hφ (u *ᵥ up a) e
      refine ⟨t, fun p => ?_⟩
      by_cases hc : c = 0
      · have h0 : ∀ a, sh 1 (fr F.Ω 2 a) φ 0 = 0 := fun a => σ.map_eq_zero_iff.1 (by rw [h, hc, zero_mul])
        simp only [h0, mul_zero, div_zero, map_zero]
      · rw [map_div₀, h, h, mul_div_mul_left _ _ hc, ← ht, ← ht]
        rfl
  obtain ⟨k₃, f₃, l₃, r₃, m₃⟩ := step h1 k₂ f₂ (fun _ : Unit => Complex.I) (fun (t : Bool) _ => cond t Complex.I (-Complex.I))
    fun σ _ => by
      have h : σ Complex.I ^ 2 = Complex.I ^ 2 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      exacts [⟨true, fun _ => h⟩, ⟨false, fun _ => h⟩]
  refine ⟨k₃, l₁.trans (l₂.trans l₃), f₃, ?_, m₃ (), fun σ hσ a => ?_, fun a a' => ?_⟩
  · rw [mul_assoc, mul_assoc]
    exact r₃.trans (Nat.mul_le_mul_left _ (r₂.trans (Nat.mul_le_mul_left _ r₁)))
  · rw [one_mulVec]
    refine same_of_ratio (F.ne _) fun i j => ?_
    obtain ⟨a', h⟩ := hr a
    rw [Function.comp_apply, Function.comp_apply, ← map_div₀, h]
    exact hσ _ (l₃ (l₂ (m₁ (a', i, j))))
  · rw [un_half_eq_sh, un_half_eq_sh]
    exact l₃ (m₂ (a, a'))

end AbelianMotives.ClassicalResults₂.PeriodTheorem
