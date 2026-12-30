import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Homogeneity
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Cokernel

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [Countable ℒ] (𝓒 : Cells n 𝔎 ℒ) {k : ℚ}
set_option maxHeartbeats 800000

local notation "𝕊" => Q.square mem
local notation "𝖽" => 2 * frank n - 2

theorem eventually_holds (pos : 0 ≤ k) : ∀ᶠ 𝓢 in (𝕊).graded.large, Holds 𝓒 𝓢 k :=
  ((eventually_countable_forall.2 fun _ => eventually_all.2 fun _ => Graded.eventually_subset (basis_subset.trans (Set.sep_subset ..)) basis_countable).and
    (Graded.eventually_mem (𝓐 := (𝕊).graded) (a := (k, k)) (power_mem (S := 𝕊) pos).1)).mono fun _ h => ⟨h.1, h.2, pos⟩

theorem eventually_small (X : ℝ) {x : ℝ} (pos : 0 < x) : ∀ᶠ τ : ℚ in atTop, ∀ {ν 𝓢 Φ}, IsDirect Q mem true ν τ 𝓢 Φ → ν * X ≤ x := by
  filter_upwards [(tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id).eventually_ge_atTop 1, (tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id).eventually_ge_atTop (X / x)]
    with τ one big ν 𝓢 Φ h
  dsimp only [id] at one big
  have rank : ν * max (τ : ℝ) 0 ^ 𝖽 ≤ 1 := (h.rank (a := (τ, 0)) le_rfl).ge.trans (rank_le_one _)
  have p := h.comes.pos
  grw [← le_max_left, ← le_self_pow₀ one (NeZero.ne _)] at rank
  grw [(div_le_iff₀ pos).1 big, ← mul_assoc, rank, one_mul]

theorem exists_linear (k t₁ : ℚ) {T : ℚ} (pos : 0 < T) : ∃ X > 0, ∀ {ν τ 𝓢 Φ t} {W : Labelled 𝓒 Φ M.X.geometry t}, IsDirect Q mem true ν τ 𝓢 Φ → Holds 𝓒 𝓢 k → Glued k W →
    t ≤ t₁ → t + k ≤ τ → W.len T < .ofReal (ν * X * (M.X.tower.v * T ^ 𝖽)) := by
  have pv := M.X.tower.v_pos
  obtain ⟨x, lt⟩ := ENNReal.exists_nat_gt (Square.colength_eq.trans_ne (Square.ne_top le_rfl) : (𝕊).colength (𝓒.set ⊥) (t₁ + k, k + T) ≠ ∞)
  refine ⟨(x + 1) / M.X.tower.v / (M.X.tower.v * T ^ 𝖽), by positivity, fun {ν _ _ _ t _} h holds glued le top => (glued.len_le (toPush h) holds top T).trans_lt ?_⟩
  have p := h.comes.pos
  have : (𝕊).colength (𝓒.set ⊥) (t + k, k + T) ≤ x := ((isPure Q mem).mono _ (by simpa)).trans lt.le
  grw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; field_simp; simp

variable {Q mem 𝓒} in
theorem exists_lengths {K ρ κ κ₀ η} (sharp : (𝕊).IsSharp K (𝓒.set ⊥) ρ κ) (pρ : 0 < ρ) (pκ : 0 < κ₀) (le : κ₀ ≤ κ) (pη : 0 < η) : ∃ K₀ : ℝ,
    ∀ {ν τ 𝓢 Φ k t} {W : Labelled 𝓒 Φ M.X.geometry t}, IsDirect Q mem true ν τ 𝓢 Φ → Holds 𝓒 𝓢 k → Glued k W → 0 ≤ t → t + k ≤ τ → ∀ T : ℚ, 0 ≤ T → K₀ ≤ T →
      W.len T ≤ .ofReal (ρ * ν / (𝕊).vol * (M.X.tower.v * ((1 + η) * (k + T + (t + k) / κ₀) ^ 𝖽))) ∧
        ∀ s ≥ 0, K₀ + s ≤ t → .ofReal (ρ * ν / (𝕊).vol * (M.X.tower.v * (T + κ₀ * s) ^ 𝖽)) ≤ W.len T := by
  obtain ⟨K₁, upper⟩ := eventually_atTop.1 (sharp.upper (ρ * (1 + η)) (by nlinarith))
  obtain ⟨K₂, lower⟩ := sharp.lower
  have pv := M.X.tower.v_pos
  refine ⟨max K₁ K₂, fun {ν _ _ _ k t _} h holds glued pt top T pT big => ?_⟩
  have p := h.comes.pos; have pk := holds.pos; have := pκ.trans_le le
  have scale (x : ℝ) : ENNReal.ofReal (ρ * ν / (𝕊).vol * (M.X.tower.v * x)) = .ofReal (ν / M.X.tower.v) * .ofReal (ρ * x) := by
    rw [← ENNReal.ofReal_mul (by positivity), show (𝕊).vol = M.X.tower.v * M.X.tower.v from rfl]; congr 1; field_simp
  simp only [scale]
  refine ⟨(glued.len_le (toPush h) holds top T).trans (mul_le_mul_right ?_ _), fun s ps room => (mul_le_mul_right ?_ _).trans (glued.le_len (toPush h) holds top T)⟩
  · refine (upper _ (le_add_of_nonneg_of_le (by positivity) (le_of_max_le_left big)) _ (by positivity)).trans ?_
    rw [← mul_assoc, show (𝕊).d = 𝖽 from rfl]; gcongr
  have room : s ≤ t - K₂ := by linarith [le_max_right K₁ K₂]
  obtain ⟨_, l, e⟩ := ((lower _ (ps.trans room) _ (le_of_max_le_right big) {(0, 1)} (Set.singleton_subset_iff.2 (𝕊).one_mem) _ Square.rels_subset subset_rfl (t, T)
    (by simp)).and sharp.rank).exists
  refine le_trans ?_ (l.trans (by simp [Image.Space₂.excess, Square.colength_eq]))
  rw [e, ENNReal.ofReal_mul pρ.le, mul_comm, show (𝕊).d = 𝖽 from rfl]; gcongr

theorem exists_traded {w t : ℚ} (pw : 0 < w) (le : w ≤ 1 / 4) (big : 1 ≤ w * t) : ∃ N : ℕ, t / 4 ≤ N ∧ N + w * N + 1 ≤ t ∧
    t - N + w * N ∈ Set.Icc (w * t) (4 * (w * t)) ∧ t - 3 * (w * t) ≤ (1 + w) * N + 1 := by
  have pt := pos_of_mul_pos_right (one_pos.trans_le big) pw.le
  have a := Nat.floor_le (show 0 ≤ t - 2 * (w * t) by nlinarith); have b := Nat.lt_floor_add_one (t - 2 * (w * t))
  generalize ⌊t - 2 * (w * t)⌋₊ = N at a b
  have x : 0 ≤ w * N := by positivity
  have y : w * N ≤ w * t := by gcongr; linarith
  exact ⟨N, by nlinarith, by linarith, ⟨by linarith, by linarith⟩, by linarith⟩

theorem telescope {N : ℕ} (pos : 0 < N) {ℓ e : ℕ → ℝ≥0∞} {B} (step : ∀ j < N, e j + ℓ (j + 1) ≤ (1 + ((N : ℝ≥0)⁻¹ : ℝ≥0)) ^ 3 * ℓ j) (bound : ∀ j < N, ℓ j ≤ B) :
    ∑ j ∈ .range N, e j ≤ 8 * B := by
  have one : N * (N : ℝ≥0)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have small : (N : ℝ≥0)⁻¹ ≤ 1 := Nat.cast_inv_le_one N
  generalize (N : ℝ≥0)⁻¹ = c at step one small
  have cube : (1 + c) ^ 3 ≤ 1 + 7 * c := by rify at small ⊢; nlinarith [c.coe_nonneg, mul_nonneg c.coe_nonneg (sub_nonneg.2 small)]
  replace cube : (1 + c : ℝ≥0∞) ^ 3 ≤ 1 + 7 * c := mod_cast cube
  have (k) (l : k ≤ N) : ∑ j ∈ .range k, e j + ℓ k ≤ B + k * c * (7 * B) := by
    induction k with
    | zero => simpa using bound 0 pos
    | succ k i =>
      grw [Finset.sum_range_succ, add_assoc, step k l, cube, one_add_mul, ← add_assoc, i (by omega), bound k l]
      exact le_of_eq (by push_cast; ring)
  refine (le_self_add.trans (this N le_rfl)).trans_eq ?_
  rw [show (N * c : ℝ≥0∞) = 1 from mod_cast one]; ring

theorem collect {c r μ : ℝ≥0} {x y y' z l : ℝ≥0∞} (pc : 0 < c) (pr : 0 < r) (pμ : 0 < μ) (h : r * x ≤ (1 + c) * l + c * r * (y + y')) (a : x ≤ μ) (b : y ≤ μ) (b' : y' ≤ μ)
    (k : z ≤ (1 + c) * x) : r * z < l + r * ((5 * c : ℝ≥0) * μ) := by
  grw [b, b'] at h; grw [k]
  lift x to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top a
  induction l with
  | top => simp only [top_add]; finiteness
  | coe l =>
    norm_cast at h a ⊢; rify at h a pc pr pμ ⊢
    have p := mul_pos pc (mul_pos pr pμ); have q := mul_le_mul_of_nonneg_left a pr.le
    obtain le | le := le_total (l : ℝ) (r * μ) <;> nlinarith

end FormsAsCovers.Blur.ModuleRanks.Formula
