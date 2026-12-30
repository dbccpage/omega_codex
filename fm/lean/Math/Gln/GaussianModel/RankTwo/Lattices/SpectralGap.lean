import Gln.GaussianModel.RankTwo.Lattices.Hecke
import Gln.GaussianModel.RankTwo.Lattices.Spectral.HilbertOperatorNorm

noncomputable section
namespace RankTwoForms.Lattices
open Function MeasureTheory Set Spectral
open scoped MatrixGroups

def Expands {ι : Type} [Fintype ι] (g : ι → G) (ρ : ℝ) : Prop :=
  ∀ r, ∑ i, markLen (mark (g i * r)) ^ (-fldDeg / 20 : ℝ) ≤ ρ * markLen (mark r) ^ (-fldDeg / 20 : ℝ)

theorem Spectral.markNorm_rpow (g) : markNorm g ^ (-1 / 20 : ℝ) = markLen (mark g) ^ (-fldDeg / 20 : ℝ) := by
  have := fldDeg_pos
  rw [markLen, ← markNorm, ← Real.rpow_mul (markNorm_pos g).le]; field_simp

theorem Spectral.Decays.nonneg {H : Subgroup G} {f : G ⧸ H → ℂ} {σ C} (h : Decays σ f C) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left (h 1).nonneg (Real.rpow_pos_of_pos (markNorm_pos 1) _)

theorem Expands.small {H : Subgroup G} {ι : Type} [Fintype ι] {g : ι → G} {c : ι → ℝ} {ρ} (k : Expands g ρ) (o : ∀ i, |c i| = 1) {f : G ⧸ H → ℝ} {M C}
    (h : Spectral.Small M f C) : Spectral.Small M (fun x => ∑ i, c i * f (g i • x)) (ρ * C) := by
  have := h.1
  refine ⟨by fun_prop, ⟨_, fun x => norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le le_rfl (h.2.choose_spec _)⟩, fun e m r => ?_⟩
  have := (h.3 e m).nonneg
  refine (Bohr.sum .univ fun i => (h.3 e m (g i * r)).mul (c i)).congr (by simp [mul_assoc]) ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, o, one_mul, markNorm_rpow]; grw [← Finset.mul_sum, k r]; linarith

theorem Expands.gap {N : Ideal FldInt} [NeZero N] {φ ψ : G ⧸ Γm N → ℝ} {ι : Type} [Fintype ι] {g : ι → G} {ρ} (p : 0 < ρ) (h : Expands g ρ) (k : Expands g⁻¹ ρ)
    (a : MemLp φ 2) (b : MemLp ψ 2) (z : ∫ x, φ x = 0) (d : (∀ k, ∃ γ ∈ Γm N, atLevel γ = k) ∨ ∀ k x, φ (ofParts 1 k • x) = φ x) :
    ∑ i, |∫ x, φ (g i • x) * ψ x| ≤ ρ * √(∫ x, φ x ^ 2) * √(∫ x, ψ x ^ 2) := by
  have (t : ℝ) : ∃ c, |c| = 1 ∧ |t| = c * t := (abs_choice t).elim (fun e => ⟨1, by simp [e]⟩) fun e => ⟨-1, by simp [e]⟩
  choose c o e using fun i => this (∫ x, φ (g i • x) * ψ x)
  have m {φ : G ⧸ Γm N → ℝ} (a : MemLp φ 2) (g : G) : MemLp (φ <| g • ·) 2 := a.comp_measurePreserving (measurePreserving_smul g _)
  have t {φ ψ : G ⧸ Γm N → ℝ} (a : MemLp φ 2) (b : MemLp ψ 2) (g : ι → G) : ∫ x, (∑ i, c i * φ (g i • x)) * ψ x = ∑ i, c i * ∫ x, φ (g i • x) * ψ x := by
    simp only [Finset.sum_mul, mul_assoc, ← integral_const_mul]
    exact integral_finsetSum _ fun i _ => ((m a _).integrable_mul b).const_mul _
  replace d : Centred φ := by
    obtain d | d := d
    exacts [centred_of_unit z d, centred_of_smul (a.integrable one_le_two) z d]
  simp only [e, ← t a b]
  refine (le_abs_self _).trans ((period_Γm N).choose_spec.exists_series.choose_spec.gap (A := fun f x => ∑ i, c i * f (g i • x)) (A' := fun f x => ∑ i, c i * f (g⁻¹ i • x))
    p (fun a => memLp_finsetSum _ fun i _ => (m a _).const_mul _) (fun {φ ψ} a b => ?_) (h.small o) (k.small o) a b d)
  simp only [mul_comm (φ _) (∑ _, _), t a b, t b a]
  congr! 2 with i
  rw [← integral_smul_eq_self _ (g := (g i)⁻¹)]; simp [mul_comm]

theorem continuous_hecke {φ : Lat → ℝ} (p) (c : Continuous φ) : Continuous (hecke p φ) :=
  (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.2 (by
    simp only [comp_def, hecke_mk p]; exact continuous_finsetSum _ fun _ _ => c.comp (QuotientGroup.continuous_mk.comp ((continuous_id.mul_const _).mul_const _)))

theorem Spectral.exists_column (p : RayPrime) (e) : ∃ θ : ℕ → Adele, ∀ (f : Lat → ℝ) (g : G), hecke p f (g * sheetMatrix e : G) =
    f (g * dil p.leg * sheetMatrix (e + p.leg.cls) : G) + ∑ b ∈ .range p.1, f (g * slide (θ b) * dil p.leg⁻¹ * sheetMatrix (e + p.leg⁻¹.cls) : G) :=
  (hecke_lower_sheet p (e + p.leg⁻¹.cls)).elim fun θ h => ⟨(p.leg.val * θ ·), fun f g => by
    simpa [mul_assoc, slide_mul_dil, ← mul_assoc p.leg⁻¹.val, -RayPrime.val_leg, ← mul_assoc (dil _) (dil _), ← dil_mul, RayPrime.cls, Leg.cls] using h f (g * dil p.leg⁻¹)⟩

theorem hecke_gap {φ ψ : Lat → ℝ} (p : RayPrime) (a : MemLp φ 2) (b : MemLp ψ 2) (z : ∫ x, φ x = 0) :
    |∫ x, hecke p φ x * ψ x| ≤ 2 * p.1 * p.1 ^ (-1 / 40 : ℝ) * √(∫ x, φ x ^ 2) * √(∫ x, ψ x ^ 2) := by
  have o : (1 : ℝ) ≤ p.1 := mod_cast p.2.pos
  have q := one_pos.trans_le o
  obtain ⟨M, P⟩ := exists_series
  have s {f : Lat → ℝ} {C} (h : Spectral.Small univ f C) : Spectral.Small univ (hecke p f) (2 * p.1 * p.1 ^ (-1 / 40 : ℝ) * C) := by
    refine ⟨continuous_hecke p h.1, ⟨_, fun x => norm_sum_le_of_le _ fun _ _ => h.2.choose_spec _⟩, fun e _ r => ?_⟩
    obtain ⟨θ, k⟩ := exists_column p e
    have u := (h.3 (e + p.leg.cls) trivial).dil ⟨p.gen, by simp⟩
    have v := (h.3 (e + p.leg⁻¹.cls) trivial).dil ⟨(p.gen : Fld)⁻¹,
      left_inv_eq_right_inv (a := p.leg.val.1) (by simp [← map_mul]) (congrArg Prod.fst p.leg.val_mul_inv)⟩
    refine ((u r).add (.sum (.range p.1) fun b => v (r * slide (θ b)))).congr (fun z => ?_) ?_
    · simp only [k, Complex.ofReal_add, Complex.ofReal_sum, ← mul_assoc]
      simp only [slide, mul_assoc r (lower _) (lower _), ← lower_add, add_comm (Adele.inf z)]
    have := mul_nonneg (h.3 e trivial).nonneg (Real.rpow_nonneg (markNorm_pos r).le (-1 / 20))
    simp only [show ∀ g x, markNorm (g * slide x) = markNorm g by simp [markNorm], Leg.coe_inv, p.coe_leg, ← Real.rpow_neg_eq_inv_rpow, ← neg_div]
    have l : (p.1 : ℝ) ^ (1 / 40 : ℝ) ≤ p.1 * p.1 ^ (-1 / 40 : ℝ) := by rw [← Real.rpow_one_add' q.le (by norm_num)]; gcongr; norm_num
    simp; linarith [mul_le_mul_of_nonneg_right l this]
  exact P.gap (by positivity) (memLp_hecke p) (integral_hecke_mul p) s s a b
    (centred_of_unit z fun k => let ⟨γ, _, e⟩ := exists_even_level k; ⟨_, ofInt_mem γ, e⟩)

end RankTwoForms.Lattices
