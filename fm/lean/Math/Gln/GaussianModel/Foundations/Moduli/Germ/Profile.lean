import Gln.GaussianModel.Foundations.Moduli.Germ.Germs
import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology Set Rules GaussianFoundations.Flow MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {ℓ z z₁ z₂ z₃ h a b a' r : ℝ} {φ ψ : line → ℝ} {s : line}

theorem θ_eq (n : θ z h s ≠ 0) : θ z h s = (line.exp s)⁻¹ := (indicator_of_mem (mem_of_indicator_ne_zero n) _).trans (Real.exp_neg _)
theorem θ_mem (n : θ z h s ≠ 0) : line.pos s ∈ Icc z (z + h) := mem_of_indicator_ne_zero n

theorem profile_θ : IsProfile (θ z h) := isProfile_onLine.2 ⟨indicator_nonneg fun _ _ => (Real.exp_pos _).le,
  (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc, .intro isCompact_Icc fun _ m => indicator_of_notMem m _⟩

theorem mass_θ : mass (θ z h) = ∫ ξ in Icc z (z + h), Real.exp (-ξ) := mass_onLine.trans (integral_indicator measurableSet_Icc)

theorem mass_θ_pos (p : 0 < h) : 0 < mass (θ z h) := by
  have : NeZero (volume.restrict (Icc z (z + h))) := ⟨by simpa⟩
  exact mass_θ ▸ integral_exp_pos (Continuous.integrableOn_Icc (by fun_prop))

structure Small (ℓ z h a : ℝ) (φ : line → ℝ) : Prop where
  profile : IsProfile φ
  nonneg : 0 ≤ a
  le {t} : θ z h t ≠ 0 → φ t ≤ a * θ z h t
  near {s t} : φ s ≠ 0 → θ z h t ≠ 0 → |line.pos t - line.pos s| ≤ ℓ

theorem Small.mass_mul_le_width_mul_excess [Regularity c] (k : Small ℓ z h a φ) {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (r : c.IsRegular x) (f : c.Free ℓ x) {F} (l : c.IsLeg F)
    {R w : ℝ} (p : 0 ≤ R) (m : mass φ + R * mass (θ z h) ≤ w) (le : w ≤ F.width) :
    max (R - a) 0 * mass (θ z h) ≤ F.width * exc (x (F.K φ ⊓ F.T w)) (x (F.K (R • θ z h))) := by
  have q : IsProfile (R • θ z h) := profile_θ.smul p
  have q' : IsProfile (a • θ z h) := profile_θ.smul k.nonneg
  have T {φ} (p : IsProfile φ) : x (F.K φ ⊓ F.T w) = x (F.K φ) ⊓ x (F.T w) := by simpa using r.map_Γ_K_T l (B := ⊤) (by member) p w
  have K {φ} (p : IsProfile φ) : F.width * rk (x (F.K φ ⊓ F.T w)) = max (w - mass φ) 0 := by
    rw [x.rk_eq (show c.square.Alg _ by member), F.rk_K_T p le]
  have i := mass_mono (k.1.add q) ((k.1.sup q).add q') fun t => by
    by_cases e : θ z h t = 0
    · simp [e]
    · exact (add_comm ..).trans_le (add_le_add le_sup_right (k.le e))
  rw [mass_add k.1 q, mass_add (k.1.sup q) q', mass_smul, mass_smul] at i
  rw [max_mul_of_nonneg _ _ (mass_nonneg profile_θ), zero_mul]
  refine max_le ?_ (mul_nonneg F.width_pos.le (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub, K k.1, T k.1, inf_right_comm, ← r.map_K_sup_leg l k.1 q (f.apart k.1 q fun s t a b => k.near a (right_ne_zero_of_mul b)),
    ← T (k.1.sup q), K (k.1.sup q), le_sub_comm]
  have := le_max_left (w - mass φ) 0; have := mul_nonneg k.nonneg (mass_nonneg (profile_θ (z := z) (h := h)))
  apply max_le <;> linarith

variable (c) in
theorem exists_peak (z₁ z₂ : ℝ) (p : 0 < ℓ) (q : 0 < r) :
    ∃ ψ, Admissible c ℓ z₁ z₂ 1 ψ ∧ ∀ σ, ψ σ ≤ (Real.exp z₁)⁻¹ ∧ (ψ σ ≠ 0 → |line.pos σ - (z₁ - z₂)| < r) := by
  obtain ⟨χ, t, e, l, s⟩ := c.exists_tame_peak (z₁ - z₂) (lt_min q (div_pos p three_pos))
  have t := (t.smul (t := (Real.exp z₁)⁻¹) (by positivity)).energy
  exact ⟨_, ⟨t.1, t.2, fun n => (lt_min_iff.1 (s _ (right_ne_zero_of_mul n))).2.le, by simp [e, line.pos_real]⟩,
    fun σ => ⟨mul_le_of_le_one_right (by positivity) (l _), fun n => (lt_min_iff.1 (s _ (right_ne_zero_of_mul n))).1⟩⟩

namespace Admissible
variable (k : Admissible c ℓ z₁ z₂ a ψ)
include k

theorem tame : c.square.energy.Tame ψ := ⟨k.1, k.2⟩
theorem profile : IsProfile ψ := k.fin.profile
theorem nonneg : 0 ≤ a := k.order ▸ mul_nonneg (Real.exp_pos _).le (k.profile.1 _)

theorem smul (p : 0 ≤ b) : Admissible c ℓ z₁ z₂ (b * a) (b • ψ) :=
  ⟨(k.tame.smul p).1, (k.tame.smul p).2, fun n => k.near (right_ne_zero_of_mul n), by simp [← k.order, mul_left_comm]⟩

theorem add (k' : Admissible c ℓ z₁ z₂ b φ) : Admissible c ℓ z₁ z₂ (a + b) (ψ + φ) :=
  ⟨(k.tame.add k'.tame).1, k.2.add k'.2, fun {σ} n => (ne_or_eq (ψ σ) 0).elim k.near fun e => k'.near (by simpa [e] using n),
    by simp [mul_add, k.order, k'.order]⟩

theorem sup (k' : Admissible c ℓ z₁ z₂ a φ) : Admissible c ℓ z₁ z₂ a (ψ ⊔ φ) :=
  ⟨(k.tame.sup k'.tame).1, k.2.sup k'.2, fun {σ} n => (ne_or_eq (ψ σ) 0).elim k.near fun e => k'.near fun e' => by simp [e, e'] at n,
    by simp [mul_max_of_nonneg _ _ (Real.exp_pos _).le, k.order, k'.order]⟩

theorem adj : Admissible c ℓ z₂ z₁ a (line.adj ψ) := by
  refine ⟨k.fin.adj, continuous_adj k.2, fun n => .trans (le_of_eq ?_) (k.near (right_ne_zero_of_mul n)), ?_⟩
  · rw [← abs_neg, line.pos_inv]; congr 1; ring
  · simp [Flow.adj, ← line.real_neg, ← k.order, Real.exp_sub]; field_simp

theorem exists_short {U} (m : U ∈ 𝓝 a) : ∃ r > 0, ∀ h₁ < r, ∀ h₂ < r, ∀ {s t}, θ z₁ h₁ s ≠ 0 → θ z₂ h₂ t ≠ 0 → line.exp s * ψ (s * t⁻¹) ∈ U := by
  have := k.continuous
  have : Continuous fun p : ℝ × ℝ => Real.exp p.1 * ψ (line.real (p.1 - p.2)) := by fun_prop
  obtain ⟨r, p, H⟩ := Metric.mem_nhds_iff.1 (this.tendsto' (z₁, z₂) a k.order m)
  have d {z h s} (l : h < r) (n : θ z h s ≠ 0) : dist (line.pos s) z < r := abs_lt.2 ⟨by linarith [(θ_mem n).1], by linarith [(θ_mem n).2]⟩
  exact ⟨r, p, fun h₁ l h₂ l' s t n n' => by simpa [line.real_sub, div_eq_mul_inv, Flow.exp] using @H (line.pos s, line.pos t) (max_lt (d l n) (d l' n'))⟩

theorem exists_fits (p : 0 ≤ a') (q : 0 ≤ b) (l : a' + b < a) :
    ∃ r > 0, ∀ h₁ < r, ∀ h₂ < r, Fits c.square.box ψ (a' • θ z₁ h₁) (b • θ z₂ h₂) := by
  obtain ⟨r, o, H⟩ := k.exists_short (Ici_mem_nhds l)
  refine ⟨r, o, fun h₁ l h₂ l' => c.fits_of_le (profile_θ.smul p).1 (profile_θ.smul q).1 fun σ τ n n' => ?_⟩
  have n := right_ne_zero_of_mul n.ne'; have n' := right_ne_zero_of_mul n'.ne'
  have H := H h₁ l h₂ l' n n'
  rw [mul_inv_cancel_right, mem_Ici, ← div_le_iff₀' (line.exp_pos _)] at H
  refine .trans (le_of_eq ?_) H
  simp only [Pi.smul_apply, θ_eq n, θ_eq n', line.exp_mul, smul_eq_mul]; ring

theorem exists_small (p : 0 < ℓ) (q : 0 ≤ b) (l : a < a') :
    ∃ r > 0, ∀ h₁ < r, ∀ h₂ < r, ∀ {ξ}, θ z₂ h₂ ξ ≠ 0 → Small ℓ z₁ h₁ (b + a') (b • θ z₁ h₁ + line.shift ξ ψ) := by
  obtain ⟨r, o, H⟩ := k.exists_short (Iic_mem_nhds l)
  refine ⟨_, lt_min o (div_pos p three_pos), fun h₁ l₁ h₂ l₂ ξ n => ?_⟩
  rw [lt_min_iff] at l₁ l₂
  refine ⟨(profile_θ.smul q).add (k.profile.shift ξ), by linarith [k.nonneg], fun {t} m => ?_, fun {s t} e m => ?_⟩
  · rw [add_mul]; refine add_le_add le_rfl ?_
    rw [θ_eq m]; exact (le_div_iff₀' (line.exp_pos _)).2 (H _ l₁.1 _ l₂.1 m n)
  obtain ⟨_, _⟩ := θ_mem m; obtain ⟨_, _⟩ := θ_mem n
  by_cases z : θ z₁ h₁ s = 0
  · have := abs_le.1 (k.near (σ := s * ξ⁻¹) (by simpa [z, Flow.shift] using e))
    rw [line.pos_mul, line.pos_inv] at this
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨_, _⟩ := θ_mem z; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_split (z₃ : ℝ) (o : 0 < ℓ) (p : 0 ≤ a') (q : 0 ≤ b) (l : a' + b < a) :
    ∃ α β, Admissible c ℓ z₁ z₃ a' α ∧ Admissible c ℓ z₃ z₂ b β ∧ Fits c.square.box ψ α (line.adj β) := by
  have := k.continuous
  have : ∀ᶠ t in 𝓝 (z₁ - z₂), a' * (Real.exp z₁)⁻¹ + (Real.exp t)⁻¹ * (b * (Real.exp z₂)⁻¹) < ψ (line.real t) := by
    refine ContinuousAt.eventually_lt (by simp only [← Real.exp_neg]; fun_prop) (this.comp line.continuous_real).continuousAt ?_
    rw [Real.exp_sub]; field_simp; rwa [k.order]
  obtain ⟨r, r₀, H⟩ := Metric.eventually_nhds_iff.1 this
  obtain ⟨α, A, hα⟩ := exists_peak c z₁ z₃ o (half_pos r₀); obtain ⟨β, B, hβ⟩ := exists_peak c z₂ z₃ o (half_pos r₀)
  refine ⟨a' • α, line.adj (b • β), by simpa using A.smul p, by simpa using (B.smul q).adj, ?_⟩
  rw [adj_adj]; refine c.fits_of_le (A.profile.smul p).1 (B.profile.smul q).1 fun σ τ n n' => ?_
  have n := abs_lt.1 ((hα _).2 (right_ne_zero_of_mul n.ne')); have n' := abs_lt.1 ((hβ _).2 (right_ne_zero_of_mul n'.ne'))
  rw [line.pos_mul] at n
  refine .trans ?_ (@H (line.pos σ) (abs_lt.2 ⟨by linarith, by linarith⟩)).le
  simp only [Pi.smul_apply, smul_eq_mul, Flow.exp]; grw [(hα _).1, (hβ _).1]

end Admissible
end GaussianFoundations.Moduli.Germ
