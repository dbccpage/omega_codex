import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.IdealSections

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal
variable {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {I J : Set (ℝ × R)} {a w t D C : ℝ} {k m : R} {x y z τ : ℕ → R}

section
variable (Y : Space R)

def Full (t : ℝ) (X : ℕ → Submodule Y.Λ Y.Amb) : Prop := Tendsto (fun n => Y.G (Y.Γ t) (X n)) atTop (𝓝 0)

def back (τ z : ℕ → R) (t : ℝ) (n : ℕ) : Submodule Y.Λ Y.Amb := (Y.Γ (t - 1 / (n + 1))).comap (Y.act (z n)) ⊓ LinearMap.eqLocus (Y.act (τ n) ∘ₗ Y.act (z n)) .id

variable {Y} {X X' : ℕ → Submodule Y.Λ Y.Amb}

theorem mem_back {n ξ} : ξ ∈ back Y τ z t n ↔ z n • ξ ∈ Y.Γ (t - 1 / (n + 1)) ∧ τ n • z n • ξ = ξ := .rfl

theorem squeeze {e e' : ℕ → ℝ≥0∞} (h : Tendsto e atTop (𝓝 0)) (l : ∀ᶠ n in atTop, e' n ≤ e n) : Tendsto e' atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (by simp) l

theorem Full.mono (h : Full Y t X) (l : ∀ n, X n ≤ X' n) : Full Y t X' := squeeze h (.of_forall fun n => Y.G.anti_right (l n))

theorem Full.mono' (h : Full Y t X) (l : ∀ n, ∀ ξ ∈ Y.Γ t, ξ ∈ X n → ξ ∈ X' n) : Full Y t X' :=
  squeeze h (.of_forall fun n => (Y.G.anti_right (Y' := Y.Γ t ⊓ X n) fun ξ m => l n ξ m.1 m.2).trans (Y.G.self_inf ..).le)

theorem Full.of_le (l : ∀ n, Y.Γ t ≤ X n) : Full Y t X := by simp [Full, Y.G.eq_zero (l _)]

theorem Full.comap (h : Full Y (a + t) X) (m : k ∈ sec R a) : Full Y t fun n => (X n).comap (Y.act k) :=
  squeeze h (.of_forall fun _ => (Y.G.map_left ..).ge.trans (Y.G.mono_left (Y.im_le m t)))

theorem coker_add {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) {X Z : Submodule Λ V} (l : X ≤ Z) (W) : G Z (X ⊔ W) + G X W = G Z W := by
  rw [add_comm, ← G.sup_left, sup_eq_right.2 l]

end

variable {Y : Geometry R}

variable (Y) in
theorem lim_mul_const (x : ℕ → R) (k : R) : ∀ᶠ L in Y.limits, L (x · * k) = L x * k := by
  filter_upwards [Y.lim_mul x fun _ => k, Y.lim_const k] with L a b using a.trans (by rw [b])

namespace Nice
variable (h : Nice 𝔾 Y C)
include h

theorem exists_inverse (mem : ∀ n : ℕ, τ n ∈ sec R (1 / (n + 1))) (rank : ∀ n : ℕ, 1 - 1 / (n + 1) ≤ ‖τ n‖) : ∃ z, ∀ t, Full Y.toSpace t (back Y.toSpace τ z t) := by
  obtain ⟨v, pv, d, vol⟩ := h.ample.volume
  have key {δ τ} (p : 0 < δ) (sτ : τ ∈ sec R δ) (rank : 1 - δ ≤ ‖τ‖) : ∃ z : R, ∀ t > δ, Y.G (Y.Γ t)
      ((Y.Γ (t - δ)).comap (Y.act z) ⊓ LinearMap.eqLocus (Y.act τ ∘ₗ Y.act z) .id) ≤ .ofReal (v * t ^ d - v * (t - δ) ^ d) + .ofReal (δ * (v * t ^ d)) := by
    obtain ⟨_, sσ, σ, rfl⟩ := h.ample.unit p.le
    obtain ⟨c, const, small, unit⟩ := exists_complete (τ * σ⁻¹.1)
    obtain ⟨τ', e⟩ := unit.mul σ.isUnit
    rw [add_mul, σ.inv_mul_cancel_right] at e
    refine ⟨τ'⁻¹.1, fun t l => (Y.G.triangle _ (Y.im τ' (t - δ)) _).trans (add_le_add ?_ ?_)⟩
    · have le : Y.im τ' (t - δ) ≤ Y.Γ t := by simpa [e] using Y.im_le (add_mem sτ (const_mul_mem const sσ)) (t - δ)
      rw [← vol t (p.trans l), ← vol _ (sub_pos.2 l), ← Y.len_times τ'.isUnit (Y.Γ (t - δ)), ← Y.len_quot le, ENNReal.ofReal_toReal (Y.ne_top le_rfl)]
    have : ‖τ‖ ≤ ‖τ * σ⁻¹.1‖ := by simpa using rank_mul_le_left (τ * σ⁻¹.1) σ
    calc _ ≤ Y.G (Y.im (c * σ) (t - δ)) ⊥ := by
          simp only [Space.im, Space.times, Y.G.map_left]
          refine (Y.G.anti_right fun ξ x => ?_).trans (Y.G.self_inf ..).le
          have inv : τ'⁻¹.1 • τ'.1 • ξ = ξ := by simp [← mul_smul]
          refine ⟨show τ'⁻¹.1 • τ'.1 • ξ ∈ Y.Γ _ from inv.symm ▸ x.1, show τ • τ'⁻¹.1 • τ'.1 • ξ = τ'.1 • ξ from ?_⟩
          rw [inv, e, add_smul, show (c * σ) • ξ = 0 from x.2, add_zero]
      _ ≤ Y.G (Y.im c t) ⊥ := Y.G.mono_left (by simpa using Y.im_mul_le c sσ (t - δ))
      _ ≤ _ := (ENNReal.ofReal_toReal (Y.ne_top (Y.im_le (const_mem const) t))).ge.trans <| ENNReal.ofReal_le_ofReal <|
        (Y.len_const const t).trans_le (vol t (p.trans l) ▸ mul_le_mul_of_nonneg_right (by linarith) (Y.len_nonneg _))
  choose z key using fun n => key Nat.one_div_pos_of_nat (mem n) (rank n)
  refine ⟨z, fun t => (le_or_gt t 0).elim (fun p => .of_le (by simp [h.empty p])) fun p => ?_⟩
  have c : Continuous fun δ => ENNReal.ofReal (v * t ^ d - v * (t - δ) ^ d) + .ofReal (δ * (v * t ^ d)) := by have := ENNReal.continuous_ofReal; fun_prop
  exact squeeze ((c.tendsto' 0 0 (by simp)).comp tendsto_one_div_add_atTop_nhds_zero_nat) ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const p).mono (key · t))

theorem lim_sec (k : ∀ t, Full Y.toSpace t fun n => (Y.Γ (w + t)).comap (Y.act (x n))) : ∀ᶠ L in Y.limits, L x ∈ sec R w :=
  h.loose.lim_mem fun t _ _ p => ((k t).eventually_le_const (ENNReal.ofReal_pos.2 p)).mono fun _ => (Y.G.map_left ..).trans_le

theorem lim_le (i : IsGens I) {r} {e : ℕ → ℝ≥0∞} (lim : Tendsto e atTop (𝓝 r)) (l : ∀ n, Y.G (Y.im (x n) t) (Y.im (y n) a ⊔ Y.ideal I D) ≤ e n) :
    ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (Y.im (L y) a ⊔ Y.ideal I D) ≤ r := by
  induction r with
  | top => simp
  | coe r => simpa using h.loose.lim_ideal i.mem r.coe_nonneg fun ε p =>
      (lim.eventually_le_const (u := .ofReal (r + ε)) (by simpa)).mono fun n => (l n).trans

theorem lim_coker (i : IsGens I) {r} {e : ℕ → ℝ≥0∞} (lim : Tendsto e atTop (𝓝 r)) (l : ∀ n, Y.G (Y.Γ D) (Y.im (y n) a ⊔ Y.ideal I D) ≤ e n) :
    ∀ᶠ L in Y.limits, Y.G (Y.Γ D) (Y.im (L y) a ⊔ Y.ideal I D) ≤ r := by
  filter_upwards [h.lim_le i lim (x := fun _ => 1) (y := y) (t := D) (a := a) (D := D) (by simpa using l), Y.lim_const 1] with L a b
  simpa [b] using a

theorem eventually_limit_mem_idealSections (i : IsGens I) (k : ∀ t ∈ rationalSubring, Full Y.toSpace t fun n => (cl Y.toSpace I (w + t)).comap (Y.act (x n))) :
    ∀ᶠ L in Y.limits, L x ∈ sec R w → L x ∈ secs Y.toSpace I w := by
  filter_upwards [Y.lim_const 0, eventually_countable_forall.2 fun j : ℕ => h.lim_le i (y := fun _ => 0) (a := 0) (k (1 / (j + 1)) ⟨1 / (j + 1), by simp⟩)
    fun n => (Y.G.anti_right le_sup_right).trans (G_cl.ge.trans (Y.G.map_left ..).le)] with L z l m
  exact h.mem_idealSections_of_im_le_cl i m fun n => le_cl.2 (by simpa [z] using l n)

theorem closed (i : IsGens I) (k : ∀ n, x n ∈ secs Y.toSpace I w) : ∀ᶠ L in Y.limits, L x ∈ secs Y.toSpace I w :=
  (Y.lim_sec fun n => (k n).1).mp (h.eventually_limit_mem_idealSections i fun _ _ => .of_le fun n ξ => (k n).2 ξ)

theorem divide (i : IsGens I) (full : ∀ t, Full Y.toSpace t (back Y.toSpace τ z t)) (k : ∀ n : ℕ, y n ∈ secs Y.toSpace I (w + 1 / (n + 1))) :
    ∀ᶠ L in Y.limits, L (y * z) ∈ secs Y.toSpace I w :=
  (h.lim_sec fun t => (full t).mono fun n ξ m => show (y n * z n) • ξ ∈ Y.Γ _ from mul_smul (y n) _ ξ ▸ sec_smul (k n).1 m.1).mp <|
    h.eventually_limit_mem_idealSections i fun t _ => (full t).mono fun n ξ m => show (y n * z n) • ξ ∈ cl _ _ _ from mul_smul (y n) _ ξ ▸ idealSections_smul (k n) m.1

theorem split (i : IsGens I) (j : IsGens J) (k : m ∈ secs Y.toSpace (I ∪ J) w) : ∃ f ∈ secs Y.toSpace J w, m - f ∈ secs Y.toSpace I w := by
  choose τ mem rank sum using fun n : ℕ => h.near k (Nat.one_div_pos_of_nat (n := n))
    (secs Y.toSpace I (w + 1 / (n + 1)) ⊔ secs Y.toSpace J (w + 1 / (n + 1))).toAddSubmonoid fun _ =>
      Or.rec (fun m _ b => AddSubgroup.mem_sup_left (ideal_sections_mul (i.secs m) b)) fun m _ b => AddSubgroup.mem_sup_right (ideal_sections_mul (j.secs m) b)
  choose x mx y my eq using fun n => AddSubgroup.mem_sup.1 (sum n)
  obtain ⟨z, full⟩ := h.exists_inverse mem rank
  obtain ⟨L, a, b, add, const⟩ := ((h.divide j full my).and <| (h.eventually_limit_mem_idealSections (w := w) (x := fun n => m - y n * z n) i fun t _ => (full t).mono fun n ξ k => by
    have : (m - y n * z n) • ξ = x n • z n • ξ := by rw [eq_sub_of_add_eq (eq n)]; simp only [sub_smul, mul_smul, (mem_back.1 k).2]
    exact mem_comap.2 (this.symm.subst (motive := (· ∈ cl Y.toSpace I (w + t))) (idealSections_smul (mx n) k.1))).and <|
      (Y.lim_add (fun n => m - y n * z n) (y * z)).and (Y.lim_const m)).exists
  simp only [Pi.add_def, Pi.mul_apply, sub_add_cancel, const] at add
  rw [← sub_eq_of_eq_add add] at b
  exact ⟨_, a, b (sub_mem k.1 a.1)⟩

end Nice
end FormsAsCovers.Blur.ModuleRanks.Formula
