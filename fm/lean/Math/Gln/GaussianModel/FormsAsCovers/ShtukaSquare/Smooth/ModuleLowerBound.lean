import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ModuleUpperBound

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ w c x y r : ℝ} {k : ℕ}

structure Gains (d : ℕ) (C k w κ c : ℝ) : Prop where
  room : w * k < 1
  narrow : (((1 + w) * k + 5) / C + (w * k + 1) / κ) ^ d < (1 + c / (3 * C + 1) ^ d) * (((1 + w) * k + 5) / C) ^ d
  trade : ((1 + w) * k + 5 / C + (w * k + 1) / κ) ^ d < c * (5 / C) ^ d + (5 / C + κ * (k + 1)) ^ d

theorem eventually_gains (d : ℕ) (p : 0 < C) (q : 0 < c) : ∀ᶠ k in atTop, ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 1), Gains d C k x.1 x.2 c := by
  filter_upwards [eventually_gt_atTop 0, ((((tendsto_atTop_add_const_right _ 5 tendsto_id).const_div_atTop C).add_const 1).pow d).eventually_lt_const
    (u := 1 + c / (3 * C + 1) ^ d) (by simp; positivity)] with k pk h
  refine ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)).and <| (ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) ?_).and
    (ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) ?_)).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  · simp; refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right h (by positivity))
    rw [← mul_pow]; congr 1; dsimp; field_simp; ring
  · simp [show k + 5 / C + 1 = 5 / C + (k + 1) by ring]; positivity

variable (S) in
def Square.Generates : Prop := ∀ E ≥ 0, ∀ D : ℝ × ℝ, 0 < D.1 → 0 < D.2 → S.space₂.excess {(0, 1)} (.of E fun s : S.sec E => s) (E + D) = 0

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

def Keeps (N : Space₂ S.sec) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (C t T ℓ μ : ℝ) : Prop := ∀ A, ∀ r ≤ S.vol * t ^ S.d, ∀ e ≥ 0,
  S.colength A (t, T / C) < .ofReal (r * (T / C) ^ S.d) → .ofReal (r * (3 * T + T / C) ^ S.d - e * (T / C) ^ S.d) ≤ S.colength A (t, 3 * T + T / C) →
    ∀ ε > 0, ∃ g, .ofReal (r * ℓ - e * μ - ε) ≤ (a.levels.move N g).colen Z (S.rels A) (t, T)

variable (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ)
include a pure small sharp

theorem eventually_le_colength (px : 0 < x) (py : 0 < y) (h : r < ρ * (y + κ * x) ^ S.d) :
    ∀ᶠ b in atTop, ∀ l, .ofReal (r * b ^ S.d) ≤ 𝓒.index l * S.colength (𝓒.set l) (x * b, y * b) := by
  obtain ⟨t, lower⟩ := sharp.lower
  filter_upwards [(tendsto_id.const_mul_atTop px).eventually_ge_atTop t, (tendsto_id.const_mul_atTop py).eventually_ge_atTop t, eventually_gt_atTop 0,
    ((Continuous.tendsto (f := fun s => ρ * (y + κ * (x - t * s)) ^ S.d) (by fun_prop) 0).comp tendsto_inv_atTop_zero).eventually_const_le (u := r) (by simpa)]
    with b lx ly pb le l
  obtain ⟨T, h, e⟩ := ((lower _ (sub_nonneg.2 lx) _ ly {(0, 1)} (Set.singleton_subset_iff.2 S.one_mem) _ rels_subset subset_rfl (x * b, y * b) (by simp)).and sharp.rank).exists
  obtain ⟨_, mono, -⟩ := (a.isRing pure small (x * b, y * b)).grow (bot_le (a := l)) true
  refine le_trans ?_ (h.trans (le_trans (by simp [levels, 𝓒.index_bot, Space₂.excess]) (mono.trans (by simp [levels, colength_eq]))))
  grw [e, ← ENNReal.ofReal_mul' sharp.nonneg, le]
  dsimp; rw [mul_assoc, ← mul_pow, mul_comm]; exact le_of_eq (by congr 3; field_simp)

theorem lower [IsDirectedOrder ℒ] (gen : S.Generates) (dim : S.d ≠ 0) (pρ : 0 < ρ) (pC : 0 < C) (pk : 0 < k) (pw : 0 < w) (pκ : 0 < κ) (pc : 0 < c) (gain : Gains S.d C k w κ c)
    (trade : ∀ᶠ N : ℕ in atTop, S.HasScalarDegreeExchange (𝓒.set ⊥) (N, 0) (w / 2 * N, (1 + w) * N) (w / 2 * N, 0) (w * N + 1, 1)) :
    ∀ᶠ b : ℕ in atTop, ∀ {N : Space₂ S.sec} {m Z} {ℓ μ : ℝ≥0}, a.levels.IsCoker N Z (0, b) m → (∀ t > 0, a.Comes true N Z m C t (5 * b) μ) →
      a.Keeps N Z C ((w * k + 1) * b) (((1 + w) * k + 5) * b) ℓ μ → ∀ ε > 0,
        ∀ᶠ l in atTop, .ofReal (ρ * (ℓ - 2 * c * μ) - ε) ≤ 𝓒.index l * N.colen Z (S.rels (𝓒.set l)) ((k + 1) * b, 5 * b) := by
  obtain ⟨r₁, x₁, y₁⟩ := exists_between (mul_lt_mul_of_pos_left gain.narrow pρ)
  obtain ⟨r₂, x₂, y₂⟩ := exists_between (sub_lt_iff_lt_add'.2 ((mul_lt_mul_of_pos_left gain.trade pρ).trans_eq (mul_add ..)))
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_id.const_mul_atTop' pk).eventually trade, cast.eventually_ge_atTop 1,
    ((cast.const_mul_atTop (r := 5) (by simp)).atTop_div_const pC).eventually_ge_atTop 1, (cast.const_mul_atTop (sub_pos.2 gain.room)).eventually_ge_atTop 1,
    cast.eventually (a.eventually_colength pure small sharp (by positivity) (by positivity) x₁),
    cast.eventually (a.eventually_colength pure small sharp (by positivity) (by positivity) (sub_lt_iff_lt_add.1 x₂)),
    cast.eventually (a.eventually_le_colength pure small sharp (by positivity) (by positivity) y₂),
    cast.eventually (a.eventually_le_colength pure small sharp (x := w * k + 1) (y := 3 * ((1 + w) * k + 5) + ((1 + w) * k + 5) / C) (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (lt_add_of_pos_right _ (by positivity)) (by positivity) dim) pρ)),
    (((tendsto_pow_atTop dim).comp (cast.const_mul_atTop (show 0 < w * k + 1 by positivity))).const_mul_atTop S.vol_pos).eventually_ge_atTop (ρ * (1 + c / (3 * C + 1) ^ S.d))]
    with b trade one big room count upper lower long hi N m Z ℓ μ coker comes keeps ε pε
  simp only [id, Nat.cast_mul] at trade
  have pk' : (0 : ℝ) < k := by positivity
  dsimp only [Function.comp] at hi
  generalize (b : ℝ) = b, (k : ℝ) = k at *
  obtain ⟨_, _, _, _, _, _, d, d', -, deg, eq, spans⟩ := trade
  have pW : (0 : ℝ × ℝ) ≤ (w / 2 * (k * b), 0) := ⟨by dsimp; positivity, le_rfl⟩
  refine (coker.eventually_ge (a.isRing pure small) (D := (b, 5 * b)) (Dc := (b, 5 * b / C)) (c := .ofReal (ρ * (ℓ - c * μ) - ε / 2)) (r := .ofReal (ρ * (c * (5 / C) ^ S.d) * b ^ S.d))
    (fun l => ⟨(eq · |>.1), (eq · |>.2.1), _, _, _, _, pure.injects d _, pure.injects d' _, deg, fun i => rels_mono (𝓒.box_mono (𝓒.anti bot_le) subset_rfl) (eq i).2.2⟩)
    (fun _ => pure.injects (.theta pW) _) (fun D m => spans D ?_) ⟨by dsimp; positivity, le_rfl⟩ ?pos (gen _ ?pos _ (by dsimp; positivity) (by dsimp; positivity))
    ((comes (w / 2 * (k * b) + (k * b + b)) (by positivity)).general 0 le_rfl (by simp [bidegree]) (by simp [bidegree]))
    ((comes (w / 2 * (k * b) + (w / 2 * (k * b) + b)) (by positivity)).general _ le_rfl (by simp [bidegree]) (by simp [bidegree]))
    (fun l => ?_) (fun l => ?_) (ENNReal.ofReal_pos.2 (half_pos pε))).mono fun l h => ?_
  case pos => constructor <;> dsimp <;> positivity
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    obtain rfl | rfl | rfl := m <;> constructor <;> dsimp <;> linarith
  · simp only [Space₂.colen_bot, ← colength_eq]
    convert (upper l).trans ((add_mul r₂ _ _ ▸ ENNReal.ofReal_add_le).trans (add_le_add_left (lower l) _)) using 4
    iterate 6 first | rfl | (dsimp; ring1) | (ext <;> dsimp <;> ring1) | skip
  · rw [show (w / 2 * (k * b), (1 + w) * (k * b)) + ((w / 2 * (k * b), 0) + (b, 5 * b)) = ((w * k + 1) * b, ((1 + w) * k + 5) * b) by ext <;> dsimp <;> ring]
    obtain ⟨j, -, e, -⟩ := 𝓒.cosets (bot_le (a := l))
    have pi : (1 : ℝ) ≤ 𝓒.index l := by simp [e, 𝓒.index_bot]
    have scale (x : ℝ) : ENNReal.ofReal x = 𝓒.index l * .ofReal (x / 𝓒.index l) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), mul_div_cancel₀ _ (by positivity)]
    refine (keeps (𝓒.set l) _ ((div_le_self (by positivity) pi).trans hi) (ρ * c / 𝓒.index l) (by positivity) ?_ ?_ (ε / 2 / 𝓒.index l) (by positivity)).imp fun g h =>
      (scale _).trans_le (mul_le_mul_right (h.trans' (ENNReal.ofReal_le_ofReal ?_)) _)
    · refine lt_of_mul_lt_mul_left' (a := (𝓒.index l : ℝ≥0∞)) ?_
      rw [mul_div_right_comm _ b, div_mul_eq_mul_div (ρ * _), ← scale, mul_pow, ← mul_assoc, mul_assoc ρ]
      exact (count l).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr))
    · refine (ENNReal.mul_le_mul_iff_right (a := 𝓒.index l) (by simp [e, 𝓒.index_bot]) (by simp)).1 ?_
      convert (scale _).ge.trans (long l) using 3
      · rw [mul_assoc ρ (_ ^ _), ← mul_pow, show 3 * (((1 + w) * k + 5) * b) + ((1 + w) * k + 5) * b / C = (3 * C + 1) * (((1 + w) * k + 5) * b / C) by field_simp,
          show (3 * ((1 + w) * k + 5) + ((1 + w) * k + 5) / C) * b = (3 * C + 1) * (((1 + w) * k + 5) * b / C) by field_simp, mul_pow]
        field_simp; ring
      · congr 1; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_div]; gcongr
      linarith [show 0 ≤ ρ * (c / (3 * C + 1) ^ S.d) * ℓ by positivity]
  · rw [add_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at h
    convert h using 2
    · simp only [div_pow, mul_pow]; field_simp; ring
    · rfl
    · congr 1; simp [add_mul]

end Cells.Action
end FormsAsCovers.Blur.Diagonal
