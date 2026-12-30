import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex LatticeAveraging
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame)
open scoped Real

namespace SmallAux
variable {g n d : ℕ} {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ}

theorem root_mul {a b : ℂ} (ha : Root a) (hb : Root b) : Root (a * b) := by
  rcases ha with rfl | ⟨r, hr, ha⟩
  · exact .inl (zero_mul _)
  rcases hb with rfl | ⟨s, hs, hb⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨r * s, Nat.mul_pos hr hs, by rw [mul_pow, pow_mul, ha, mul_comm r, pow_mul, hb, one_pow, one_pow, one_mul]⟩

theorem root_one : Root (1 : ℂ) := .inr ⟨1, one_pos, one_pow _⟩

theorem ht_comb (H : LHt) {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {x : ι → ℂ} {b : ℝ} (h : HasProjectiveHeightLe x b)
    (ζ : κ → α → ℂ) (s : κ → α → ι) (hζ : ∀ j a, Root (ζ j a)) :
    HasProjectiveHeightLe (fun j => ∑ a, ζ j a * x (s j a)) (b + Real.log (Fintype.card α)) :=
  (H _ κ _ b ((H ι (κ × α) x b h).2.2.1 1 (fun p => ζ p.1 p.2 * x (s p.1 p.2))
    fun p => ⟨_, _, hζ p.1 p.2, by rw [one_mul]⟩)).2.2.2.2.2.1 α id

theorem ht_cramer (H : LHt) {r : ℕ} {x : Fin r × Option (Fin r) → ℂ} {b : ℝ} (h : HasProjectiveHeightLe x b) :
    HasProjectiveHeightLe (cramer (of fun i j => x (i, some j)) fun i => x (i, none)) (r * b + Real.log r.factorial) := by
  have h1 := ht_comb H ((H _ Unit x b h).2.2.2.2.1 r) (fun (_ : Fin r) (σ : Equiv.Perm (Fin r)) => ((σ.sign : ℤ) : ℂ))
    (fun l σ j => (σ j, if j = l then none else some j)) fun _ σ => .inr ⟨2, two_pos, by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]⟩
  rw [Fintype.card_perm, Fintype.card_fin] at h1
  convert h1 using 1
  funext l
  rw [cramer_apply, det_apply']
  refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [updateCol_apply]
  split_ifs <;> rfl

theorem val_pow (φ : E g → ℂ) (a) : val Ω d (φ ^ d) a = val Ω 1 φ a ^ d := by
  rw [val, val, mul_pow, ← ofReal_pow, ← Real.exp_nat_mul, Pi.pow_apply]
  congr 3
  push_cast
  ring

theorem ht_pow (H : LHt) {φ : E g → ℂ} {b : ℝ} (h : HasThetaValuesHeightLe Ω 1 (fun _ : Unit => φ) b) {ι : Type} [Fintype ι] (y : ι → ℂ)
    (hy : ∀ j, ∃ ζ t, Root ζ ∧ y j = ζ * val Ω d (φ ^ d) t) : HasProjectiveHeightLe y (d * b) := by
  choose ζ t hζ hy using hy
  let e := Fintype.equivFin ι
  refine (H _ ι _ _ ((H _ Unit _ b (h _ (fun _ => ()) fun j => t (e.symm j))).2.2.2.2.1 d)).2.2.1 1 y fun j =>
    ⟨ζ j, fun _ => e j, hζ j, ?_⟩
  simp [hy, val_pow]

theorem theta_pow {φ : E g → ℂ} (h : Theta Ω 1 χ φ) : Theta Ω ((d : ℂ) • 1) (χ ^ d) (φ ^ d) := by
  refine ⟨h.diff.pow d, fun a v => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, Pi.pow_apply, (theta_one.1 h).shift, mul_pow, mul_pow, AppellHumbert₂.CountAux.fac_eq, AppellHumbert₂.CountAux.fac_eq,
    ← exp_nat_mul]
  congr 3
  push_cast
  ring

theorem theta_div (hΩ : Principal Ω) (hd : 0 < d) {f : E g → ℂ} (hf : Theta Ω ((d : ℂ) • 1) χ f) (a : HomologyBasisIndex g → ℤ) :
    Theta Ω ((d : ℂ) • 1) χ (sh d (rat Ω fun i => a i / d) f) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  obtain ⟨ψ, ψ', -, -, hψ⟩ := form hΩ
  have h2 := theta_sh hf ((d : ℝ)⁻¹ • lat Ω a)
  have h3 : (fun b => χ b * ee (2 * d * B (lat Ω b) ((d : ℝ)⁻¹ • lat Ω a))) = χ := by
    funext b
    rw [B_smul, hψ, mul_assoc, mul_inv_cancel_left₀ hd', ee_two_mul_eq_one, mul_one]
  rwa [h3, ← rat_div] at h2

theorem ratio {ι : Type} {T : E g →L[ℂ] E g} {f f' : ι → E g → ℂ} (h : ∀ i, Theta Ω T χ (f i)) (h' : ∀ i, Theta Ω T χ (f' i))
    (hs : ∀ w, Same (fun i => f i w) fun i => f' i w) : ∃ c : ℂ, ∀ i, f i = c • f' i := by
  choose r hr using fun w => (hs w).2
  replace hr : ∀ w i, f i w = r w * f' i w := fun w i => congrFun (hr w) i
  have h0 : ∀ w, ∃ i, f' i w ≠ 0 := fun w => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hs w).1
    exact ⟨i, fun h => hi (by simp [hr w i, h])⟩
  have hd : Differentiable ℂ r := fun w => by
    obtain ⟨i, hi⟩ := h0 w
    refine (((h i).diff w).mul (((h' i).diff w).inv hi)).congr_of_eventuallyEq ?_
    filter_upwards [((h' i).diff.continuous.continuousAt (x := w)).eventually_ne hi] with v hv
    simp [hr v i, hv]
  have hp : ∀ a v, r (v + lat Ω a) = r v := fun a v => by
    obtain ⟨i, hi⟩ := h0 (v + lat Ω a)
    refine mul_right_cancel₀ hi ?_
    rw [← hr, (h i).shift, (h' i).shift, hr v i]
    ring
  exact ⟨r 0, fun i => funext fun w => by
    rw [hr, AppellHumbert₂.liouville g Ω r hd (fun a v => by rw [hp]) w 0, Pi.smul_apply, smul_eq_mul]⟩

theorem heis {F : Frame g n d} {y : E g} {ψ : Fin (n + 1) → E g → ℂ} (hd : 0 < d) (hχ : Tors χ)
    (ht : ∀ i, Theta F.Ω ((d : ℂ) • 1) χ (ψ i)) (hψ : ∀ w, ∃ c : ℂ, c ≠ 0 ∧ (fun i => ψ i w) = c • F.θ (w + y))
    {a : HomologyBasisIndex g → ℤ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hU : IsHeis F a U) :
    ∃ ζ : ℂ, Root ζ ∧ U *ᵥ (fun i => ψ i 0) = ζ • fun i => val F.Ω d (ψ i) fun j => a j / d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hm : ∀ w, (fun i => (∑ j, U i j • ψ j) w) = U *ᵥ fun j => ψ j w := fun w => by
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨c, hc⟩ := ratio (fun i => theta_div F.principal hd (ht i) a) (f' := fun i => ∑ j, U i j • ψ j)
    (fun i => theta_iff.2 ⟨Differentiable.sum fun j _ => (ht j).diff.const_smul _, fun b => by
      simp only [map_sum, map_smul, (theta_iff.1 (ht _)).2, Finset.smul_sum, smul_comm (χ b)]⟩) fun w => by
      obtain ⟨c₁, h₁, e₁⟩ := hψ w
      obtain ⟨c₂, h₂, e₂⟩ := hψ (w + rat F.Ω fun i => a i / d)
      obtain ⟨h₃, c₃, e₃⟩ := hU.2 (w + y)
      obtain ⟨c₄, h₄, e₄⟩ : ∃ c₄ : ℂ, c₄ ≠ 0 ∧ (fun i => sh d (rat F.Ω fun i => a i / d) (ψ i) w) =
          c₄ • fun i => ψ i (w + rat F.Ω fun i => a i / d) := ⟨_, exp_ne_zero _, funext fun i => sh_apply _ _ _ _⟩
      rw [hm, e₄, e₂, e₁, add_right_comm]
      refine ⟨smul_ne_zero h₄ (smul_ne_zero h₂ h₃), c₄ * c₂ * c₃ * c₁⁻¹, ?_⟩
      rw [e₃, mulVec_smul, smul_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ h₁]
  have hv := rat_div F.Ω a d
  simp only [val_eq]
  generalize (rat F.Ω fun i => a i / d) = v at hc hv ⊢
  have hB : B v v = 0 := by linarith [B_swap v v]
  have hi : ∀ (m : ℕ) i, sh d ((m : ℝ) • v) (ψ i) = c ^ m • ∑ j, (U ^ m) i j • ψ j := by
    intro m
    induction m with
    | zero => simp [sh_zero, one_apply]
    | succ m ih =>
      intro i
      have h1 := sh_sh d v ((m : ℝ) • v) (ψ i)
      rw [B_smul, hB, mul_zero, mul_zero, realExpChar_zero, one_smul, ih] at h1
      rw [Nat.cast_succ, add_smul, one_smul, add_comm, ← h1, pow_succ, pow_succ, map_smul, map_sum, mul_smul]
      congr 1
      simp only [map_smul, hc, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]
  obtain ⟨i, h0⟩ : ∃ i, ψ i 0 ≠ 0 := by
    obtain ⟨c₁, h₁, e₁⟩ := hψ 0
    exact Function.ne_iff.1 (e₁ ▸ smul_ne_zero h₁ (F.ne _) : (fun i => ψ i 0) ≠ 0)
  have h1 := congrFun (hi d i) 0
  rw [hv, smul_inv_smul₀ hd', (theta_iff.1 (ht i)).2, hU.1] at h1
  have h2 : χ a = c ^ d := mul_right_cancel₀ h0 (by simpa [one_apply] using h1)
  have h3 : c ≠ 0 := fun h => tors_ne hχ a (by rw [h2, h, zero_pow hd.ne'])
  obtain ⟨r, hr, h4⟩ := hχ
  refine ⟨c⁻¹, .inr ⟨d * r, Nat.mul_pos hd hr, by rw [inv_pow, pow_mul, ← h2, h4, inv_one]⟩, ?_⟩
  rw [← hm]
  funext j
  simp only [hc, Pi.smul_apply, inv_smul_smul₀ h3]

theorem exists_span (hΩ : Principal Ω) (hd : 0 < d) (hχ : Tors χ) {κ : Type} [Finite κ] [Nonempty κ] {ϑ : κ → E g → ℂ}
    (h : ∀ k, Theta Ω ((d : ℂ) • 1) χ (ϑ k)) (hn : n = d ^ g) :
    ∃ s : Fin n → κ, Submodule.span ℂ (Set.range ϑ) ≤ Submodule.span ℂ (Set.range fun l => ϑ (s l)) := by
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range ϑ)) := Module.Finite.span_of_finite ℂ (Set.finite_range ϑ)
  obtain ⟨f, hf, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range ϑ)
  choose t ht using hf
  have hm := AppellHumbert₂.count AppellHumbert₂.symplectic AppellHumbert₂.fourier g Ω d _ χ f hΩ hd (tors_ne hχ) (fun i => ht i ▸ h _) hi
  rw [← hn] at hm
  refine ⟨fun l => if hl : l.1 < _ then t ⟨l, hl⟩ else Classical.arbitrary κ, hs.symm.trans_le (Submodule.span_mono ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castLE hm, by simp [ht]⟩

end SmallAux
open SmallAux

theorem lSmall (H : LHt) (hH : HeisenbergRepresentationIrreducible) : LSmall := by
  intro g d M
  refine ⟨(d ^ g : ℕ) * d + ((d ^ g : ℕ) * Real.log (M + 1 : ℕ) + Real.log (d ^ g).factorial), ?_⟩
  rintro n F y P Γ γ b hd hn hχ ⟨hP, c, hc⟩ ⟨χ₀, φ, ⟨r, hr, hχ₀⟩, h0, hφ, hb⟩ hγ hΓ a
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨-, s2, s3, s4, -⟩ := lShift g d F.Ω F.principal
  obtain ⟨ψ, ht, hψ⟩ : ∃ ψ : Fin (n + 1) → E g → ℂ, (∀ i, Theta F.Ω ((d : ℂ) • 1) (chi F y) (ψ i)) ∧
      ∀ w, ∃ c : ℂ, c ≠ 0 ∧ (fun i => ψ i w) = c • F.θ (w + y) :=
    ⟨fun i => shift d y fun z => F.θ z i, fun i => s3 _ _ y (F.theta i), fun w => ⟨_, inv_ne_zero (exp_ne_zero _), rfl⟩⟩
  obtain ⟨c₀, hc₀, e₀⟩ := hψ 0
  obtain ⟨i₀, hi₀⟩ : ∃ i, ψ i 0 ≠ 0 := Function.ne_iff.1 (e₀ ▸ smul_ne_zero hc₀ (F.ne _) : (fun i => ψ i 0) ≠ 0)
  have h1 : φ ^ d ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨z, pow_ne_zero d hz⟩
  obtain ⟨a₀, h2⟩ := s4 _ _ _ _ hd ⟨r, hr, fun a => by rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hχ₀, one_pow]⟩ hχ h1
    (Function.ne_iff.2 ⟨0, hi₀⟩) (theta_pow hφ) (ht i₀)
  obtain ⟨s, hs⟩ := exists_span F.principal hd hχ
    (ϑ := fun u : HomologyBasisIndex g → Fin d => shift d (rat F.Ω fun i => (u i : ℕ) / d) (shift d (rat F.Ω a₀) (φ ^ d)))
    (fun u => theta_div F.principal hd h2 (up u)) hn
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hs (hH g d F.Ω _ _ (ψ i) F.principal hd (tors_ne hχ) (sh_ne d _ h1) h2 (ht i)))
  obtain ⟨W, hW, hW'⟩ : ∃ W : (HomologyBasisIndex g → ℚ) → Fin (n + 1) → ℂ, (∀ t, (fun i => val F.Ω d (ψ i) t) = of A *ᵥ W t) ∧
      ∀ t l, ∃ ζ t', Root ζ ∧ W t l = ζ * val F.Ω d (φ ^ d) t' := by
    refine ⟨fun t l => val F.Ω d (shift d (rat F.Ω fun i => (s l i : ℕ) / d) (shift d (rat F.Ω a₀) (φ ^ d))) t,
      fun t => funext fun i => ?_, fun t l => ?_⟩
    · rw [← hA]
      simp [val_eq, mulVec, dotProduct]
    · obtain ⟨ζ, -, hζ, e⟩ := s2 (shift d (rat F.Ω a₀) (φ ^ d)) (fun i => (s l i : ℕ) / d) t
      obtain ⟨ζ', -, hζ', e'⟩ := s2 (φ ^ d) a₀ ((fun i => ((s l i : ℕ) : ℚ) / d) + t)
      exact ⟨_, _, root_mul hζ hζ', e.trans (by rw [e', mul_assoc])⟩
  choose ζ u U hU hΓ using hΓ
  choose η hη hη' using fun j k => heis hd hχ ht hψ (hU j k).2
  have h3 := ht_pow H hb (fun p : Fin (n + 1) × Option (Fin (n + 1) × Fin M) =>
    W (p.2.elim a fun q i => u q.1 q.2 i / d) p.1) fun p => hW' _ _
  have h4 := ht_comb H h3
    (fun (p : Fin (n + 1) × Option (Fin (n + 1))) (k : Option (Fin M)) =>
      p.2.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 fun k => ζ j k * η j k)
    (fun p k => (p.1, p.2.bind fun j => k.map fun k => (j, k))) (by
      rintro ⟨i, _ | j⟩ (_ | k)
      exacts [root_one, .inl rfl, .inl rfl, root_mul (hU j k).1 (hη j k)])
  have h5 := ht_cramer H h4
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Option.bind_none, Option.bind_some, Option.map_some,
    zero_mul, one_mul, zero_add, Finset.sum_const_zero, add_zero, Fintype.card_option, Fintype.card_fin] at h5
  set Γ₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j => ∑ k, ζ j k * η j k * W (fun l => u j k l / d) i with hΓ₁
  have h6 : P = (c * c₀⁻¹) • fun i => ψ i 0 := by rw [e₀, zero_add, hc, smul_smul, inv_mul_cancel_right₀ hc₀]
  have h7 : c * c₀⁻¹ ≠ 0 := fun h => hP (by rw [h6, h, zero_smul])
  have h8 : Γ = (c * c₀⁻¹) • (of A * Γ₁) := by
    ext i j
    have h9 : Γ₁ᵀ j = ∑ k, (ζ j k * η j k) • W fun l => u j k l / d := by
      funext i
      simp [hΓ₁]
    have h10 : Γᵀ j = (c * c₀⁻¹) • of A *ᵥ Γ₁ᵀ j := by
      rw [hΓ, h9, mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h6, mulVec_smul, hη', hW, mulVec_smul, smul_comm, mul_smul (ζ j k)]
    exact congrFun h10 i
  have h9 : ((c * c₀⁻¹) • (γ * of A)) * Γ₁ = 1 := by rw [← hγ, h8, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have h10 : Γ₁.det ≠ 0 := (isUnit_det_of_left_inverse h9).ne_zero
  have h11 : cramer Γ₁ (W a) = (Γ₁.det * (c * c₀⁻¹)) • γ *ᵥ of A *ᵥ W a := by
    rw [← one_mulVec (cramer Γ₁ (W a)), ← h9, ← mulVec_mulVec, mulVec_cramer, mulVec_smul, smul_mulVec, mulVec_mulVec, smul_smul]
  obtain ⟨c₁, h12⟩ : ∃ c₁ : ℂ, F.θ (y + rat F.Ω a) = c₁ • of A *ᵥ W a := by
    obtain ⟨c₂, h₂, e₂⟩ := hψ (rat F.Ω a)
    obtain ⟨c₃, h₃, e₃⟩ : ∃ c₃ : ℂ, c₃ ≠ 0 ∧ (fun i => val F.Ω d (ψ i) a) = c₃ • fun i => ψ i (rat F.Ω a) :=
      ⟨_, ofReal_ne_zero.2 (Real.exp_ne_zero _), funext fun i => mul_comm _ _⟩
    exact ⟨(c₃ * c₂)⁻¹, by rw [← hW, e₃, e₂, smul_smul c₃, inv_smul_smul₀ (mul_ne_zero h₃ h₂), add_comm y]⟩
  have h13 := (H _ (Fin (n + 1)) _ _ h5).2.2.1 (c₁ * (Γ₁.det * (c * c₀⁻¹))⁻¹) (γ *ᵥ F.θ (y + rat F.Ω a)) fun j =>
    ⟨1, j, root_one, by
      rw [show (fun i => W a i) = W a from rfl, h11, h12, mulVec_smul, mul_one, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_assoc c₁, inv_mul_cancel_left₀ (mul_ne_zero h10 h7)]⟩
  refine (H _ Unit _ _ h13).2.1 _ ?_
  have b0 : 0 ≤ b := (H _ Unit _ b (hb 0 Fin.elim0 Fin.elim0)).1
  rw [hn]
  have p1 : (0 : ℝ) ≤ (d ^ g : ℕ) * d := by positivity
  have p2 : (0 : ℝ) ≤ ((d ^ g : ℕ) * Real.log (M + 1 : ℕ) + Real.log (d ^ g).factorial) * b := by positivity
  linarith

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
