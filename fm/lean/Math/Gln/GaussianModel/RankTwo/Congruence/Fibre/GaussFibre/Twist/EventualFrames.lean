import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Twist.TripleProduct
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Twist
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} [Counted 𝓢] (𝓕 : Frames 𝓢) {a b s k θ τ u e : ℝ} {m : Level}

theorem exists_exactly (p : 0 ≤ m) (h : ∫ Λ, m Λ < b) : ∀ᶠ a in atTop, ∀ τ ≥ 0, ∀ e > 0, ∀ᶠ H in 𝓕.frames a b, ∃ G, Exactly 𝓢 H m b τ e G := by
  have pb : 0 < b := (integral_nonneg p).trans_lt h
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const (sub_pos.2 h)).eventually_gt_atTop (∫ Λ, m Λ * m Λ)] with a pa big τ q e pe
  have v : (⟨a, b, m, b⟩ : Kind).Valid := ⟨pa, pb, p, pb.le⟩
  have : ∫ Λ, density a b b (m Λ) ≤ (∫ Λ, m Λ * m Λ) + a * ∫ Λ, m Λ := by
    have i (f : ℝ → ℝ) : Integrable fun Λ => f (m Λ) := (m.map f).integrable_of_isFiniteMeasure
    rw [← integral_const_mul, ← integral_add (i fun x => x * x) (i (a * ·))]
    refine integral_mono (i _) (i fun x => x * x + a * x) fun Λ => ?_
    have : 0 ≤ m Λ := p Λ
    simp only [density, add_sub_cancel_right, posPart_eq_self.2 this, ← add_mul]; gcongr; exact max_le (by linarith) (by linarith)
  filter_upwards [𝓕.eventually_exists v ((𝓕.eventually_holds _ pe).and (𝓕.generates v q (lt_of_lt_of_le (by dsimp at big ⊢; linarith) (𝓕.le_vol v)) pe))]
    with H ⟨G, o, ⟨_, h⟩, g⟩ using ⟨G, h.le, o, h.defect, g⟩

theorem hull_le_ruling (pa : 0 < a) (p : 0 < θ) (l : θ ≤ b) (ps : 0 ≤ s) (i : s ≤ k) (j : k ≤ b) (h : θ * (k + θ - s) < u) :
    ∀ᶠ A in atTop, ∀ Λ ≥ 0, ∃ η > 0, ∀ᶠ F in 𝓕.frames (a + A) b, ∀ Z ≤ F.lat, F.defect 𝓢 s k Z ≤ η → F.hull 𝓢 (k + θ) Λ Z ≤ u * A := by
  filter_upwards [eventually_ge_atTop b, (tendsto_id.atTop_mul_const (sub_pos.2 h)).eventually_ge_atTop (θ * (k + θ - s) * (a + b + (k + θ - s)) + 2)]
    with A o big Λ q
  let σ : Kind := ⟨a + A, b, s, k⟩
  have v : σ.Valid := ⟨by dsimp [σ]; linarith, p.trans_le l, fun _ => ps, ps.trans i⟩
  have d := 𝓕.dim_le v (t := k) p l (fun _ => ⟨(sub_nonpos.2 (le_min (by linarith) j : k ≤ min (a + A) b)).trans ps, i⟩) (by simpa [σ])
  obtain ⟨η, e, near⟩ := 𝓕.len_le v one_pos
  refine ⟨η, e, ?_⟩
  filter_upwards [𝓕.eventually_exists v ((𝓕.eventually_holds _ one_pos).and (near.and (𝓕.hull_le_dim v p.le q one_pos)))] with F ⟨Y, _, ⟨f, y, w, _, _⟩, near, top⟩ Z z n
  have : F.hull 𝓢 (k + θ) Λ Z ≤ F.hull 𝓢 (k + θ) Λ Y + F.len Z Y := by
    rw [Frame.hull, Frame.hull, Frame.len, ← add_div]
    exact div_le_div_of_nonneg_right (𝓢.g.lenHull_le_add_len _ Z Y (vanish _ _ _) (by within) (by within_all) (mul_nonneg q f.κ_pos.le)) f.unit_pos.le
  grw [this, near Z z n, top, d]
  simp [σ] at big ⊢; linarith

end RankTwoForms.Congruence.Fibre.Twist
