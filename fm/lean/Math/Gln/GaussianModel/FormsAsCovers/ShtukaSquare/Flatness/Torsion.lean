import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Modules
import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

variable {R : Type} [Sections R] {s c ρ m : R} {t w t₀ ε C : ℝ}

theorem exists_complete (s : R) : ∃ c ∈ consts R, ‖c‖ ≤ 1 - ‖s‖ ∧ IsUnit (s + c) := by
  let _ : Grand.Variety.Consts (QuaternionForms.Const R) R := ⟨Const.incl R⟩
  have : Grand.Variety.Serves (QuaternionForms.Const R) R := ⟨fun g T x c f =>
    let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩⟩
  obtain ⟨c, h⟩ := Grand.Variety.exists_isUnit_add (QuaternionForms.Const R) s
  exact ⟨c, c.mem, h⟩

namespace Space
variable (Y : Space R) {X : Submodule Y.Λ Y.Amb}

theorem len_const (h : c ∈ consts R) (t) : Y.len (Y.im c t) = ‖c‖ * Y.len (Y.Γ t) := by
  have := Y.toMod.len_const h t
  rwa [Mod.im, sub_zero] at this

theorem le_len_im (h : s ∈ sec R w) (t) : ‖s‖ * Y.len (Y.Γ t) ≤ Y.len (Y.im s t) := by
  obtain ⟨c, m, l, u⟩ := exists_complete s
  have : Y.len (Y.im (s + c) t) ≤ Y.len (Y.im s t) + Y.len (Y.im c t) := ENNReal.toReal_le_add ((Y.G.mono_left (Y.times_le.2 fun ξ k =>
    add_smul s c ξ ▸ Submodule.add_mem_sup ⟨ξ, k, rfl⟩ ⟨ξ, k, rfl⟩)).trans (Y.G.sup_le_add ..)) (Y.ne_top (Y.im_le h t)) (Y.ne_top (Y.im_le (const_mem m) t))
  rw [Y.len_const m, Y.len_times u] at this
  nlinarith [Y.len_nonneg (Y.Γ t)]

theorem len_le_rank (h : X ≤ Y.Γ t) (k : X ≤ Y.times ρ ⊤) : Y.len X ≤ ‖ρ‖ * Y.len (Y.Γ t) := by
  obtain ⟨q, reg⟩ := OpField.regular ρ
  obtain ⟨c, m, l, u⟩ := exists_complete (1 - ρ * q)
  rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg, sub_sub_cancel] at l
  rw [← Y.len_times u]
  refine (Y.len_mono (X' := Y.im c t) (Y.times_le.2 fun ξ x => ⟨ξ, h x, ?_⟩) (Y.im_le (const_mem m) t)).trans ((Y.len_const m t).trans_le (by gcongr; exact Y.len_nonneg _))
  obtain ⟨η, -, rfl⟩ := k x
  simp [← mul_smul, add_mul, sub_mul, reg]

theorem im_le_of_dvd (h : ρ ∣ s) : Y.im s t ≤ Y.times ρ ⊤ := let ⟨_, e⟩ := h; e ▸ (Y.times_mul ..).trans_le (Y.times_mono le_top)

structure Ample : Prop where
  volume : ∃ v > 0, ∃ d : ℕ, ∀ t > 0, Y.len (Y.Γ t) = v * t ^ d
  unit {t : ℝ} : 0 ≤ t → ∃ s ∈ sec R t, IsUnit s

end Space

variable (𝔾 : Type) [Group 𝔾] [MulSemiringAction 𝔾 R] in
def Invariant (ρ : R) (t₀ : ℝ) : Prop := ∀ g : 𝔾, ∃ c : (consts R)ˣ, ∀ t ≥ t₀, ∀ b ∈ sec R t, ∃ b' ∈ sec R t, ρ * b' = c.1 * g • ρ * b

variable {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R}

theorem Geometry.torsion (sym : Y.Symmetric 𝔾) (hom : Y.Homogeneous 𝔾 C) (ample : Y.Ample) (inv : Invariant 𝔾 ρ t₀) (sρ : ρ ∈ sec R w) (le : t₀ ≤ t)
    (pos : 0 ≤ t) (sm : m ∈ sec R (w + t)) (dvd : ρ ∣ m) (p : 0 < ε) : ∃ f ∈ sec R t, ∃ u ∈ sec R (w + t), ‖u‖ ≤ ε ∧
      ∃ T : ℕ, ∀ s ∈ sec R T, ∃ b ∈ sec R T, ∃ b' ∈ sec R T, m * s = ρ * f * b + u * b' := by
  let 𝓜 := (sec R t).map (.mulLeft ρ)
  let 𝔤 := sec R (w + t) ⊓ (AddMonoidHom.mulLeft ρ).range
  have lim (x : ℕ → R) : ∀ᶠ L in Y.limits, ρ * L x = L fun n => ρ * x n := ((Y.lim_mul (fun _ => ρ) x).and (Y.lim_const ρ)).mono fun L h =>
    (h.1.trans (by rw [h.2])).symm
  have M : Y.IsColumns (w + t) 𝓜 := ⟨by rintro _ ⟨b, k, rfl⟩; exact mul_mem_sec sρ k, by rintro _ c ⟨b, k, rfl⟩ h; exact ⟨_, mul_const_mem k h, (mul_assoc ..).symm⟩,
    fun h => by choose b k e using h; exact funext e ▸ ((Y.lim_sec k).and (lim b)).mono fun L h => ⟨_, h⟩⟩
  have N : Y.IsColumns (w + t) 𝔤 := ⟨inf_le_left, by rintro _ c ⟨k, b, rfl⟩ h; exact ⟨mul_const_mem k h, _, (mul_assoc ..).symm⟩,
    fun h => by choose k b e using h; exact (Y.lim_sec k).and (funext e ▸ (lim b).mono fun L h => ⟨_, h⟩)⟩
  obtain ⟨σ, sσ, unit⟩ := ample.unit pos
  have equi : Equivariant 𝔾 (𝓜 : Set R) 𝔤 := fun g => by
    obtain ⟨c, h⟩ := inv g
    refine ⟨c, 1, ?_, ?_⟩
    · rintro _ ⟨b, k, rfl⟩; simpa [𝓜, mul_assoc] using h t le _ (sym.sec g k)
    · rintro _ ⟨k, b, rfl⟩
      obtain ⟨b', -, e⟩ := h t le σ sσ
      obtain ⟨z, q⟩ := unit.dvd (a := g • b)
      exact ⟨const_mul_mem c.1.2 (sym.sec g k), b' * z, by simp [q, ← mul_assoc, e]⟩
  obtain ⟨e, i, rank⟩ := exists_idempotent (QuaternionForms.Const R) (r := min ε 1) (by positivity) (min_le_right ..)
  obtain ⟨v, pv, d, vol⟩ := ample.volume
  obtain ⟨a, pa, pa', small⟩ : ∃ a > 0, 0 < w + t + a ∧ ‖ρ‖ * ((w + t) / a + 1) ^ d < ‖ρ‖ + ‖e‖ :=
    ((eventually_gt_atTop 0).and <| ((tendsto_atTop_add_const_left _ _ tendsto_id).eventually_gt_atTop 0).and <|
      (((tendsto_id.const_div_atTop _).add_const 1).pow d |>.const_mul _).eventually_lt_const (by simpa [rank])).exists
  obtain ⟨_, ⟨f, sf, rfl⟩, u, y, k, h⟩ := Geometry.exists_row sym hom M.isSystem N equi e.mem (congrArg Const.val i) pa (Nat.le_ceil _) (f₀ := ρ * σ) ⟨σ, sσ, rfl⟩ <| by
    intro f x u y
    refine (Y.len_le_rank (ρ := ρ) (Y.row_le (M.le x) y.1 a) (sup_le (Y.im_le_of_dvd (x.imp fun _ h => h.2.symm))
      (Y.im_le_of_dvd (y.2.imp fun _ => Eq.symm)))).trans_lt ?_
    have : ‖ρ‖ ≤ ‖ρ * σ‖ := by simpa [mul_assoc] using rank_mul_le_left (ρ * σ) unit.unit⁻¹.1
    grw [Y.len_const e.mem, ← Y.le_len_im (mul_mem_sec sρ sσ), vol _ pa, vol _ pa', ← this, Const.rank_coe, ← add_mul]
    convert mul_lt_mul_of_pos_right small (show 0 < v * a ^ d by positivity) using 1
    rw [div_add_one pa.ne', div_pow]; field_simp
  exact ⟨f, sf, u, y.1, k ▸ (rank_mul_le_right ..).trans (rank.trans_le (min_le_left ..)), _, h m ⟨sm, dvd.imp fun _ => Eq.symm⟩⟩

end FormsAsCovers.Blur
