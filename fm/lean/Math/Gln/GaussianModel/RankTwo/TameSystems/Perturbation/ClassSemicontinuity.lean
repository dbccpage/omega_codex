import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.Main
import Gln.GaussianModel.RankTwo.TameSystems.Heights.TwoHeights
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A A' X Y Z : ∀ n, (Ω n).Sub Unit} {b δ ε τ σ q u : ℝ}

@[irreducible] def moveConst : ℝ := Move.const + 2
@[irreducible] def gapConst : ℝ := 12 * (Move.const * √heightsConst)

theorem moveConst_pos : 0 < moveConst := by have := Move.const_pos; unfold moveConst; positivity
theorem gapConst_pos : 0 < gapConst := by have := Move.const_pos; have := heightsConst_pos; unfold gapConst; positivity

theorem NormLe.cls_le_move (x : 𝓕.NormLe (fun n => sys (N n) (A n)) b) (y : 𝓕.Rational fun n => sys (N n) (A' n))
    (move : ∀ᶠ n in 𝓕.𝒰, dist (N n ⊓ A n) (N n ⊓ A' n) ≤ δ * exc (N n) (A n)) :
    𝓕.cls (fun n => sys (N n) (A n)) ≼ 𝓕.cls (fun n => sys (N n) (A' n)) + (moveConst * b * √δ) • 𝓕.rulings := by
  have pos := Eventually.mono x.rational.over fun _ h => (Sys.over_sys.1 h).2.2
  have hd : ∀ᶠ n in 𝓕.𝒰, dist (N n ⊓ A n) (N n ⊓ A' n) / exc (N n) (A n) ∈ Set.Icc 0 δ := by
    filter_upwards [pos, move] with n p m using ⟨by positivity, (div_le_iff₀ p).2 m⟩
  have hr : ∀ᶠ n in 𝓕.𝒰, exc (N n) (A' n) / exc (N n) (A n) ∈ Set.Icc 0 (1 + δ) := by
    filter_upwards [pos, move] with n p m
    refine ⟨div_nonneg (exc_nonneg ..) p.le, (div_le_iff₀ p).2 ?_⟩
    linarith [Hulls.excess_le_add_inf₂ (N n) (A' n) (A n), Hulls.dist_inf_eq (N n) (A n) (A' n), exc_nonneg (N n ⊓ A' n) (A n)]
  have ⟨d0, d1⟩ := 𝓕.lim_mem hd
  have c := mul_nonneg Move.const_pos.le x.nonneg
  have h := (x.cls_le_smul (Eventually.mono y.over fun _ h => (Sys.over_sys.1 h).2.1) (fun _ => y) (𝓕.tendsto_lim hr) (𝓕.tendsto_lim hd)).weaken
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt d1) c)
  replace d0 := d0.trans d1
  refine numLe_add_rulings.2 fun α a => ?_
  have h := (numLe_add_rulings.1 h α a).trans (add_le_add_left ((map_smul ..).trans_le (mul_le_mul_of_nonneg_right (𝓕.lim_mem hr).2 (a.dot_nonneg (.cls _)))) _)
  have top := (Nef.cls fun n => sys (N n) (A n)).numLe_rulings a
  rw [map_smul, dot_rulings_cls x.rational, dot_comm α 𝓕.rulings, smul_eq_mul] at top
  replace top := top.trans (mul_le_mul_of_nonneg_right (add_le_add (x.upperLe.deg_le 0) (x.upperLe.deg_le 1)) a.total_nonneg)
  have s : δ ≤ (1 + δ) * √δ := by nlinarith [Real.sq_sqrt d0, mul_nonneg (Real.sqrt_nonneg δ) (sq_nonneg (√δ - 1))]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + δ)
  unfold moveConst
  linarith [mul_le_mul_of_nonneg_left top d0, mul_le_mul_of_nonneg_left s (mul_nonneg x.nonneg a.total_nonneg),
    mul_nonneg (mul_nonneg (mul_nonneg c (Real.sqrt_nonneg δ)) a.total_nonneg) d0]

theorem Subsheaf.normLe_of_slack (y : 𝓕.Subsheaf Y) (p : 0 < 𝓕.corank Y) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) q) (b0 : 0 ≤ b)
    (l : heightsConst * q ≤ 𝓕.corank Y * b ^ 2) : 𝓕.NormLe (quot Y) b := (y.rational p).normLe b0 fun R r => by
  have := y.squaresLe_tail h R r
  rw [intervalIntegral.integral_const_mul] at this
  exact le_of_mul_le_mul_left (by linarith) p

theorem Move.chern_le (y : 𝓕.Subsheaf Y) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) q) (x : 𝓕.Subsheaf X) :
    𝓕.chern Y ≼ 𝓕.chern X + (gapConst / 12 * √q * √(𝓕.gap X Y)) • 𝓕.rulings := by
  have q0 : 0 ≤ q := by simpa using h 0 le_rfl
  have g := gapConst_pos
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  · rw [chern, ← z, zero_smul]
    exact .of_le ((nef_chern X).add (.smul (by positivity) 𝓕.nef_rulings)).nonneg
  have n := y.normLe_of_slack (b := √heightsConst * √q / √(𝓕.corank Y)) p h (by positivity) (by
    rw [div_pow, mul_pow, Real.sq_sqrt p.le, Real.sq_sqrt q0, Real.sq_sqrt heightsConst_pos.le, mul_div_cancel₀ _ p.ne'])
  have := (n.cls_le_smul (r := 𝓕.corank X / 𝓕.corank Y) (δ := 𝓕.gap Y X / 𝓕.corank Y) x.field (fun h => x.rational ((div_pos_iff_of_pos_right p).1 h))
    (by simpa [exc] using! (tendsto_corank X).div (tendsto_corank Y) p.ne')
    (by simpa [exc] using! (tendsto_gap Y X).div (tendsto_corank Y) p.ne')).smul p.le
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ p.ne', gap_comm, Real.sqrt_div' _ p.le] at this
  refine NumLe.weaken this (le_of_eq ?_)
  have := Real.sqrt_pos.2 p
  unfold gapConst
  field_simp
  rw [Real.sq_sqrt p.le]; ring

theorem Subsheaf.chern_le_of_squares (y : 𝓕.Subsheaf Y) (p : 0 ≤ b) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) (b ^ 2)) (x : 𝓕.Subsheaf X) :
    𝓕.chern Y ≼ 𝓕.chern X + (gapConst * b * √(𝓕.gap X Y)) • 𝓕.rulings := (Move.chern_le y h x).weaken (by
  rw [Real.sqrt_sq p]; gcongr; linarith [gapConst_pos])

variable (𝓕) in
structure Tames (τ : ℝ) (Z Y : ∀ n, (Ω n).Sub Unit) : Prop where
  nonneg : 0 ≤ τ
  subsheaf : 𝓕.Subsheaf Z
  eq : 𝓕.dot 𝓕.rulings (𝓕.chern Z) + τ * 𝓕.gap Z Y = 𝓕.trunc 𝓕.rulings τ Y

theorem exists_tames (𝓕 : Varieties Ω (Fin 2)) (t : 0 ≤ τ) (Y) : ∃ Z, 𝓕.Tames τ Z Y :=
  (exists_trunc_eq 𝓕.nef_rulings one_pos (by simp) t Y).imp fun _ h => ⟨t, h.1, h.2⟩

namespace Move

theorem trunc_mono (p : 0 ≤ σ) (l : σ ≤ τ) : 𝓕.trunc 𝓕.rulings σ Y ≤ 𝓕.trunc 𝓕.rulings τ Y := by
  obtain ⟨Z, z⟩ := 𝓕.exists_tames (p.trans l) Y
  nlinarith [z.subsheaf.trunc_le 𝓕.nef_rulings p Y, z.eq, gap_nonneg (𝓕 := 𝓕) Z Y]

theorem trunc_nonneg (p : 0 ≤ τ) : 0 ≤ 𝓕.trunc 𝓕.rulings τ Y := by
  obtain ⟨Z, z⟩ := 𝓕.exists_tames p Y
  exact z.eq ▸ add_nonneg (nef_chern Z).total_nonneg (mul_nonneg p (gap_nonneg ..))

theorem slack_nonneg (y : 𝓕.Subsheaf Y) (p : 0 ≤ τ) : 0 ≤ 𝓕.slack 𝓕.rulings Y τ := by simpa [slack] using y.trunc_le 𝓕.nef_rulings p Y

theorem slack_anti (p : 0 ≤ σ) (l : σ ≤ τ) : 𝓕.slack 𝓕.rulings Y τ ≤ 𝓕.slack 𝓕.rulings Y σ := sub_le_sub_left (trunc_mono p l) _

theorem integrable (p : 0 ≤ σ) (l : σ ≤ τ) : IntervalIntegrable (𝓕.slack 𝓕.rulings Y) MeasureTheory.volume σ τ :=
  AntitoneOn.intervalIntegrable fun _ a _ _ => slack_anti (p.trans (Set.uIcc_of_le l ▸ a).1)

variable (𝓕) in
def squares (Y : ∀ n, (Ω n).Sub Unit) (τ : ℝ) : ℝ := 2 * ((∫ u in (0)..τ, 𝓕.slack 𝓕.rulings Y u) - τ * 𝓕.slack 𝓕.rulings Y τ)

theorem squares_le (p : 0 ≤ σ) (l : σ ≤ τ) : squares 𝓕 Y τ ≤ squares 𝓕 Y σ + 2 * τ * (𝓕.slack 𝓕.rulings Y σ - 𝓕.slack 𝓕.rulings Y τ) := by
  have a := intervalIntegral.integral_add_adjacent_intervals (integrable (𝓕 := 𝓕) (Y := Y) le_rfl p) (integrable p l)
  have b := intervalIntegral.integral_mono_on l (integrable (𝓕 := 𝓕) (Y := Y) p l) intervalIntegrable_const fun u h => slack_anti p h.1
  simp only [squares, intervalIntegral.integral_const, smul_eq_mul] at b ⊢
  linarith

theorem squares_le_ht (y : 𝓕.Subsheaf Y) (p : 0 ≤ τ) : squares 𝓕 Y τ ≤ 2 * τ * 𝓕.dot 𝓕.rulings (𝓕.chern Y) := by
  refine (squares_le le_rfl p).trans ?_
  rw [show squares 𝓕 Y 0 = 0 by simp [squares], zero_add]
  gcongr
  exact (sub_le_self _ (slack_nonneg y p)).trans (sub_le_self _ (trunc_nonneg le_rfl))

end Move

namespace Tames
variable (z : 𝓕.Tames τ Z Y)
include z

theorem ht_le (y : 𝓕.Subsheaf Y) : 𝓕.dot 𝓕.rulings (𝓕.chern Z) + τ * 𝓕.gap Z Y ≤ 𝓕.dot 𝓕.rulings (𝓕.chern Y) :=
  z.eq.trans_le (sub_nonneg.1 (Move.slack_nonneg y z.nonneg))

theorem gap_le (p : 0 ≤ σ) : (τ - σ) * 𝓕.gap Z Y ≤ 𝓕.slack 𝓕.rulings Y σ - 𝓕.slack 𝓕.rulings Y τ := by
  simp only [slack]; linarith [z.eq, z.subsheaf.trunc_le 𝓕.nef_rulings p Y]

theorem slack_le (p : 0 ≤ u) (l : u ≤ τ) : 𝓕.slack 𝓕.rulings Z u ≤ 𝓕.slack 𝓕.rulings Y u - 𝓕.slack 𝓕.rulings Y τ := by
  obtain ⟨X, x⟩ := 𝓕.exists_tames p Z
  simp only [slack]
  nlinarith [z.eq, x.eq, x.subsheaf.trunc_le 𝓕.nef_rulings p Y, gap_triangle (𝓕 := 𝓕) X Z Y, gap_nonneg (𝓕 := 𝓕) Z Y]

theorem squares : SquaresLe (𝓕.slack 𝓕.rulings Z) (Move.squares 𝓕 Y τ) := fun R r => by
  have t := z.nonneg
  have i {σ τ} := Move.integrable (𝓕 := 𝓕) (Y := Z) (σ := σ) (τ := τ)
  have j := Move.integrable (𝓕 := 𝓕) (Y := Y) le_rfl t
  have a := intervalIntegral.integral_mono_on t (i le_rfl t) (j.sub intervalIntegrable_const) fun u h => z.slack_le h.1 h.2
  rw [intervalIntegral.integral_sub j intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at a
  unfold Move.squares
  obtain l | l := le_total R τ
  · linarith [intervalIntegral.integral_add_adjacent_intervals (i le_rfl r) (i r l),
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) l fun u h => Move.slack_nonneg z.subsheaf (r.trans h.1)]
  · have b := intervalIntegral.integral_mono_on l (i t l) intervalIntegrable_const fun u h => (Move.slack_anti t h.1).trans (z.slack_le t le_rfl)
    rw [sub_self, intervalIntegral.integral_zero] at b
    linarith [intervalIntegral.integral_add_adjacent_intervals (i le_rfl t) (i t l)]

theorem squaresLe (y : 𝓕.Subsheaf Y) : SquaresLe (𝓕.slack 𝓕.rulings Z) (2 * τ * 𝓕.dot 𝓕.rulings (𝓕.chern Y)) :=
  fun R r => (z.squares R r).trans (Move.squares_le_ht y z.nonneg)

end Tames

theorem Move.sqrt_mul_le {q d w : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (p : 0 < w) : √q * √d ≤ w * q + d / w := by
  rw [add_div' _ _ _ p.ne', le_div_iff₀ p]
  nlinarith [sq_nonneg (w * √q - √d), Real.sq_sqrt q0, Real.sq_sqrt d0, mul_nonneg (sq_nonneg w) q0]

theorem Move.dyadic {α} {w : ℝ} (y : 𝓕.Subsheaf Y) (x : 𝓕.Subsheaf X) (t : 0 < τ) (a : Nef α) (w0 : 0 < w) : 𝓕.dot α (𝓕.chern Y) ≤ 𝓕.dot α (𝓕.chern X) +
    gapConst / 12 * 𝓕.dot 𝓕.rulings α * (12 * w * 𝓕.dot 𝓕.rulings (𝓕.chern Y) + 3 / w * (𝓕.slack 𝓕.rulings Y τ + τ * 𝓕.gap X Y)) := by
  have G : 0 ≤ gapConst / 12 * 𝓕.dot 𝓕.rulings α := mul_nonneg (by linarith [gapConst_pos]) a.total_nonneg
  have q0 {σ} (p : 0 < σ) : 0 ≤ squares 𝓕 Y σ := by simpa using (𝓕.exists_tames p.le Y).choose_spec.squares 0 le_rfl
  let E (σ Z) := 2 * (w / σ * squares 𝓕 Y σ) + w⁻¹ * (σ * 𝓕.gap Z Y) + (8 * w + 3 / w) * 𝓕.slack 𝓕.rulings Y σ
  let P (σ Z) := 𝓕.dot α (𝓕.chern Z) + gapConst / 12 * 𝓕.dot 𝓕.rulings α * E σ Z
  have step {σ Z} (p : 0 < σ) (z : 𝓕.Subsheaf Z) : ∃ Z', 𝓕.Tames (2 * σ) Z' Y ∧ P (2 * σ) Z' ≤ P σ Z := by
    obtain ⟨Z', h⟩ := 𝓕.exists_tames (τ := 2 * σ) (by positivity) Y
    have e : √(squares 𝓕 Y (2 * σ)) * √(𝓕.gap Z Z') + E (2 * σ) Z' ≤ E σ Z := by
      have c := sqrt_mul_le (q0 (σ := 2 * σ) (by positivity)) (gap_nonneg (𝓕 := 𝓕) Z Z') (div_pos w0 p)
      have d := mul_le_mul_of_nonneg_left (gap_triangle (𝓕 := 𝓕) Z Y Z') (div_pos p w0).le
      have f := mul_le_mul_of_nonneg_left (squares_le (𝓕 := 𝓕) (Y := Y) (τ := 2 * σ) p.le (by linarith)) (div_pos w0 p).le
      have g := mul_le_mul_of_nonneg_left (h.gap_le p.le) (inv_pos.2 w0).le
      rw [mul_add, show ∀ s, w / σ * (2 * (2 * σ) * s) = 4 * w * s from fun _ => by field_simp; ring] at f
      rw [gap_comm Y] at d
      rw [div_div_eq_mul_div] at c
      simp only [E]
      linear_combination c + d + 2 * f + 3 * g
    exact ⟨Z', h, by simp only [P]; linarith [numLe_add_rulings.1 (chern_le h.subsheaf h.squares z) α a, mul_le_mul_of_nonneg_left e G]⟩
  have all (j : ℕ) : ∃ Z, 𝓕.Tames (2 ^ j * (2 * τ)) Z Y ∧ P (2 ^ j * (2 * τ)) Z ≤ P τ X := by
    induction j with
    | zero => simpa using step t x
    | succ j h =>
      obtain ⟨Z, z, l⟩ := h
      rw [pow_succ', mul_assoc]
      exact (step (by positivity) z.subsheaf).imp fun _ h => ⟨h.1, h.2.trans l⟩
  refine le_trans (b := P τ X) (le_of_forall_pos_le_add fun ε e => ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ G))
  · obtain ⟨δ, d, h⟩ := y.semicontinuous a (𝓕.dot 𝓕.rulings (𝓕.chern Y)) e
    obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt (𝓕.dot 𝓕.rulings (𝓕.chern Y) / δ / (2 * τ)) one_lt_two
    rw [div_lt_iff₀ (by positivity), div_lt_iff₀ d] at lt
    obtain ⟨Z, z, l⟩ := all j
    have p : 0 < 2 ^ j * (2 * τ) := by positivity
    have g := gap_nonneg (𝓕 := 𝓕) Z Y
    refine (h Z z.subsheaf (by linarith [z.ht_le y, mul_nonneg p.le g]) (le_of_mul_le_mul_left ?_ p)).trans
      (add_le_add_left ((le_add_of_nonneg_right (mul_nonneg G ?_)).trans l) _)
    · linarith [z.ht_le y, (nef_chern (𝓕 := 𝓕) Z).total_nonneg]
    · have := q0 p; have := slack_nonneg y p.le; positivity
  · have c := mul_le_mul_of_nonneg_left (squares_le_ht y t.le) (div_pos w0 t).le
    rw [show ∀ s, w / τ * (2 * τ * s) = 2 * w * s from fun _ => by field_simp] at c
    have d : w * 𝓕.slack 𝓕.rulings Y τ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (trunc_nonneg t.le)) w0.le
    have g : 0 ≤ w⁻¹ * (τ * 𝓕.gap X Y) := by have := gap_nonneg (𝓕 := 𝓕) X Y; positivity
    simp only [E]
    linear_combination 2 * c + 8 * d + 2 * g

theorem Move.le_sqrt {x a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : ∀ w > 0, x ≤ w * a + b / w) : x ≤ 2 * √(a * b) := by
  obtain n | p := le_total x 0
  · exact n.trans (by positivity)
  have := discrim_le_zero (a := a) (b := -x) (c := b) fun w => by
    obtain l | l := le_or_gt w 0
    · nlinarith [mul_nonneg a0 (mul_self_nonneg w)]
    · have := h w l; rw [add_div' _ _ _ l.ne', le_div_iff₀ l] at this; linarith
  rw [discrim] at this
  linarith [Real.le_sqrt_of_sq_le (show (x / 2) ^ 2 ≤ a * b by linarith)]

theorem Subsheaf.chern_le (y : 𝓕.Subsheaf Y) (x : 𝓕.Subsheaf X) (t : 0 ≤ τ) : 𝓕.chern Y ≼ 𝓕.chern X +
    (gapConst * √(𝓕.dot 𝓕.rulings (𝓕.chern Y) * (𝓕.slack 𝓕.rulings Y τ + τ * 𝓕.gap X Y))) • 𝓕.rulings := by
  refine numLe_add_rulings.2 fun α a => ?_
  obtain ⟨G, e⟩ : ∃ G, gapConst / 12 * 𝓕.dot 𝓕.rulings α = G := ⟨_, rfl⟩
  have G0 : 0 ≤ G := e ▸ mul_nonneg (by linarith [gapConst_pos]) a.total_nonneg
  have := gap_nonneg (𝓕 := 𝓕) X Y
  have := Move.slack_nonneg y t
  have := (nef_chern (𝓕 := 𝓕) Y).total_nonneg
  have h := Move.le_sqrt (x := 𝓕.dot α (𝓕.chern Y) - 𝓕.dot α (𝓕.chern X)) (a := 12 * G * 𝓕.dot 𝓕.rulings (𝓕.chern Y))
    (b := 3 * G * (𝓕.slack 𝓕.rulings Y τ + τ * 𝓕.gap X Y)) (by positivity) (by positivity) fun w w0 =>
      Degree.le_of_small (fun ε => w * (12 * G * 𝓕.dot 𝓕.rulings (𝓕.chern Y)) + 3 * G * (𝓕.slack 𝓕.rulings Y τ + (τ + ε) * 𝓕.gap X Y) / w) fun ε p => by
        have c := Move.dyadic (τ := τ + ε) y x (by positivity) a w0
        have d := mul_le_mul_of_nonneg_left (Move.slack_anti (𝓕 := 𝓕) (Y := Y) t (le_add_of_nonneg_right p.le)) (show 0 ≤ 3 * G / w by positivity)
        rw [e] at c
        linear_combination c + d
  rw [show ∀ x y, 12 * G * x * (3 * G * y) = (6 * G) ^ 2 * (x * y) from fun _ _ => by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← e] at h
  linarith

theorem Move.slack_arbitrarily_small (y : 𝓕.Subsheaf Y) (e : 0 < ε) : ∃ τ ≥ 0, 𝓕.slack 𝓕.rulings Y τ ≤ ε := by
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  · exact ⟨_, by norm_num, (y.slack_le_tail zero_le_one).trans (by simp [← z, e.le])⟩
  obtain ⟨τ, t, h⟩ := ((eventually_ge_atTop 0).and (((y.rational p).tendsto_tail.const_mul (𝓕.corank Y)).eventually_le_const (u := ε) (by simpa))).exists
  exact ⟨_, by positivity, (y.slack_le_tail t).trans h⟩

theorem Subsheaf.exists_chern_le (y : 𝓕.Subsheaf Y) (e : 0 < ε) :
    ∃ δ > 0, ∀ X, 𝓕.Subsheaf X → 𝓕.gap X Y ≤ δ → 𝓕.chern Y ≼ 𝓕.chern X + ε • 𝓕.rulings := by
  obtain ⟨η, p, h⟩ := Degree.exists_small (b := ε) (fun η => gapConst * √(𝓕.dot 𝓕.rulings (𝓕.chern Y) * (η + η))) (by simpa)
  obtain ⟨τ, t, s⟩ := Move.slack_arbitrarily_small y p
  obtain ⟨δ, d, l⟩ := Degree.exists_small (b := η) (τ * ·) (by simpa)
  refine ⟨δ, d, fun X x g => (y.chern_le x t).weaken (le_trans ?_ h.le)⟩
  have := gapConst_pos
  have := (nef_chern (𝓕 := 𝓕) Y).total_nonneg
  gcongr
  nlinarith

theorem Subsheaf.exists_length_le (y : 𝓕.Subsheaf Y) (e : 0 < ε) : ∃ δ > 0, ∀ X, 𝓕.Subsheaf X → 𝓕.gap X Y ≤ δ →
    𝓕.dot 𝓕.rulings (𝓕.chern X) ≤ 𝓕.dot 𝓕.rulings (𝓕.chern Y) + δ → ‖𝓕.chern X - 𝓕.chern Y‖ ≤ ε := by
  obtain ⟨θ, θ0, hθ⟩ := Degree.exists_small (b := ε ^ 2) (fun θ => 4 * θ ^ 2 + θ * (2 * 𝓕.dot 𝓕.rulings (𝓕.chern Y) + 1)) (by simp [e])
  obtain ⟨η, p, h⟩ := Degree.exists_small (b := θ) (fun η => gapConst * √((𝓕.dot 𝓕.rulings (𝓕.chern Y) + 1) * (2 * η))) (by simpa)
  obtain ⟨τ, t, s⟩ := Move.slack_arbitrarily_small y p
  obtain ⟨δ, d, l⟩ := Degree.exists_small (b := min η 1) ((2 * τ + 1) * ·) (by simpa)
  refine ⟨δ, d, fun X x g ht => ?_⟩
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  have g0 := mul_nonneg t (gap_nonneg (𝓕 := 𝓕) X Y)
  have g := mul_le_mul_of_nonneg_left g t
  have sx : 𝓕.slack 𝓕.rulings X τ ≤ η + δ + τ * δ := by
    obtain ⟨Z, z⟩ := 𝓕.exists_tames t X
    simp only [slack] at s ⊢
    nlinarith [z.eq, z.subsheaf.trunc_le 𝓕.nef_rulings t Y, gap_triangle (𝓕 := 𝓕) Z X Y]
  have := gapConst_pos
  have := (nef_chern (𝓕 := 𝓕) Y).total_nonneg
  have := Move.slack_nonneg x t
  have := Move.slack_nonneg y t
  have := (nef_chern X).length_sq_le (ε := θ) (nef_chern Y)
    ((x.chern_le y t).weaken (le_trans (by rw [gap_comm]; gcongr <;> linarith) h.le)) ((y.chern_le x t).weaken (le_trans (by gcongr <;> linarith) h.le))
  exact (abs_le_of_sq_le_sq' (by nlinarith) e.le).2

theorem Subsheaf.exists_tame (y : 𝓕.Subsheaf Y) (e : 0 < ε) :
    ∃ X, 𝓕.Subsheaf X ∧ 𝓕.gap X Y ≤ ε ∧ ‖𝓕.chern X - 𝓕.chern Y‖ ≤ ε ∧ (0 < 𝓕.corank X → 𝓕.Tame (quot X)) := by
  obtain ⟨δ, d, h⟩ := y.exists_length_le e
  obtain ⟨τ, t, big⟩ := exists_pos_lt_mul (lt_min d e) (𝓕.dot 𝓕.rulings (𝓕.chern Y))
  obtain ⟨X, x⟩ := 𝓕.exists_tames t.le Y
  have g : 𝓕.gap X Y ≤ min δ ε := le_of_mul_le_mul_left (by linarith [x.ht_le y, (nef_chern (𝓕 := 𝓕) X).total_nonneg]) t
  refine ⟨X, x.subsheaf, (le_min_iff.1 g).2, h X x.subsheaf (le_min_iff.1 g).1 (by linarith [x.ht_le y, mul_nonneg t.le (gap_nonneg (𝓕 := 𝓕) X Y)]), fun p => ?_⟩
  exact ((eventually_ge_atTop 0).and (((tendsto_pow_atTop two_ne_zero).const_mul_atTop p).eventually_ge_atTop _)).exists.imp fun _ b =>
    x.subsheaf.normLe_of_slack p x.squares b.1 b.2

end
end Maass.Varieties
