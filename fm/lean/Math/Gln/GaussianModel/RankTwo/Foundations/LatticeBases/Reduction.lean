import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {Y Z : K.Mod ι} {θ : ℝ}

def rkMod (θ : ℝ) (Y : K.Mod ι) : ℝ := len (Y ⊓ ball 0) (ball θ) / θ

namespace Red

def depth (θ : ℝ) : ℝ := if 0 < θ then θ else 1

theorem depth_pos (θ : ℝ) : 0 < depth θ := by unfold depth; split <;> simp [*]
theorem depth_eq (h : 0 < θ) : depth θ = θ := by simp [depth, h]

variable (K θ) in
def subquot : Subquot (Data.lin K) Unit := ⟨ball (depth θ), ball 0, lt_of_le_not_ge (ball_le_ball (depth_pos θ).le) fun h =>
  (depth_pos θ).ne' (by simpa [len_ball_ball (depth_pos θ).le] using len_of_le h)⟩

@[simp] theorem subquot_bot : (subquot K θ).bot = ball (depth θ) := rfl
@[simp] theorem subquot_top : (subquot K θ).top = ball 0 := rfl

end Red
open Red

variable (K θ) in
def _root_.GaussianFoundations.Lin.Red : Lin := (subquot K θ).lin

def fibMod (θ : ℝ) : Lax (Data.lin K) (K.Red θ) := (subquot K θ).lax

def raiseMod (V : (K.Red θ).Sub ι) : K.Mod ι := (subquot K θ).raise V

variable (V W : (K.Red θ).Sub ι)

@[simp] theorem fibMod_raiseMod : fibMod θ (raiseMod V) = V := (subquot K θ).lax_raise V
theorem fibMod_surjective : (fibMod (K := K) θ).Surjective := (subquot K θ).lax_surjective
@[simp] theorem raiseMod_le_iff {V W : (K.Red θ).Sub ι} : raiseMod V ≤ raiseMod W ↔ V ≤ W := (subquot K θ).raise_le_iff
@[simp] theorem raiseMod_inj {V W : (K.Red θ).Sub ι} : raiseMod V = raiseMod W ↔ V = W := (subquot K θ).raise_inj
@[gcongr] theorem raiseMod_mono {V W : (K.Red θ).Sub ι} (h : V ≤ W) : raiseMod V ≤ raiseMod W := raiseMod_le_iff.2 h
@[simp] theorem raiseMod_inf : raiseMod (V ⊓ W) = raiseMod V ⊓ raiseMod W := (subquot K θ).raise_inf V W
@[simp] theorem raiseMod_sup : raiseMod (V ⊔ W) = raiseMod V ⊔ raiseMod W := (subquot K θ).raise_sup V W
@[simp] theorem raiseMod_top : raiseMod (⊤ : (K.Red θ).Sub ι) = ball 0 := (subquot K θ).raise_top.trans (by simp)
@[simp] theorem raiseMod_le_ball : raiseMod V ≤ ball 0 := (raiseMod_mono le_top).trans raiseMod_top.le

namespace Red

theorem raise_bot : raiseMod (⊥ : (K.Red θ).Sub ι) = ball (depth θ) := (subquot K θ).raise_bot.trans (by simp)
theorem le_raise : ball (depth θ) ≤ raiseMod V := raise_bot.ge.trans (raiseMod_mono bot_le)
theorem raise_fib (Y : K.Mod ι) : raiseMod (fibMod θ Y) = Y ⊓ ball 0 ⊔ ball (depth θ) := ((subquot K θ).raise_lax Y).trans (by simp)

theorem raise_map (f : Mat ι κ) : raiseMod (V.map f) = (raiseMod V).map f ⊔ ball (depth θ) :=
  ((subquot K θ).raise_map V f).trans (by simp [raiseMod])

theorem raise_comap (f : Mat κ ι) : raiseMod (V.comap f) = (raiseMod V).comap f ⊓ ball 0 :=
  ((subquot K θ).raise_comap V f).trans (by simp [raiseMod])

instance : Ranked (K.Red θ) := .of (fun V => len (raiseMod V) (ball (depth θ)) / depth θ)
  (by simp [len_ball_ball (depth_pos θ).le, (depth_pos θ).ne'])
  (fun f V => by
    have := raiseMod_le_ball V
    rw [raiseMod_inf, raise_comap, raise_bot, raise_map, len_sup, len_map .., ← add_div, inf_left_comm, inf_eq_left.2 this, inf_comm, add_comm,
      ← len_eq_of_le_right _ (ball_le_comap f _)])
  (by
    intro ι _ V W h
    have := raiseMod_le_ball W; have := le_raise V
    refine div_lt_div_of_pos_right ?_ (depth_pos θ)
    rw [← len_add (le_raise V) (raiseMod_mono h.le) (by within), lt_add_iff_pos_left, ← not_le]
    exact fun l => h.not_ge (raiseMod_le_iff.1 (le_of_len (by within) l)))

theorem rk_eq : rk V = len (raiseMod V) (ball (depth θ)) / depth θ := dite_eq_left (c := Finite ι) (h := Classical.dec _) ‹_›

theorem exc_eq_len_div_depth : exc V W = len (raiseMod V) (raiseMod W) / depth θ := by
  have := raiseMod_le_ball V; have := raiseMod_le_ball W
  rw [exc, rk_eq, rk_eq, raiseMod_sup, len_sup_eq .., sup_eq_left.2 (le_raise W)]; ring

theorem raise_move (g) : raiseMod (fibMod θ (move g (raiseMod V))) = move g (raiseMod V) := by
  rw [raise_fib, inf_eq_left.2 (by simp), sup_eq_left.2 (by simp [le_raise])]

instance : Sited (K.Red θ) where
  perm g := ⟨.mk' (fun V => fibMod θ (move g (raiseMod V))) (fun V W => by rw [← raiseMod_inj, raise_move]; simp [raise_move])
    (fun f V => by rw [← raiseMod_inj, raise_move]; simp [raise_move, raise_map])
    (fun f V => by rw [← raiseMod_inj, raise_move]; simp [raise_move, raise_comap]),
    fun V => show rk (fibMod θ _) = _ by rw [rk_eq, raise_move, rk_eq, ← len_move g (raiseMod V), move_ball]⟩
  perm_one V := show fibMod θ _ = _ by simp
  perm_mul g h V := show fibMod θ _ = fibMod θ (move g (raiseMod (fibMod θ _))) by rw [raise_move, move_mul]
  exists_fixed V := (exists_lies (raiseMod V)).imp fun S h => ⟨h.1, fun g f => show fibMod θ _ = _ by simp [Lies.fixed h.2 f]⟩

instance : Complete (K.Red θ) := ⟨Metric.complete_of_cauchySeq_tendsto fun V h => by
  have p := depth_pos θ
  obtain ⟨M, m, t⟩ := exists_limit (Y := fun n => raiseMod (V n)) (ball_within_ball 0 (depth θ)) (fun n => ⟨le_raise _, by simp⟩) <|
    squeeze_zero (fun _ => len_nonneg ..) (fun n => (div_le_iff₀ p).1 ((exc_eq_len_div_depth _ _).ge.trans (excess_le_dist₂ _ _)))
      (by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 h).mul_const (depth θ))
  refine ⟨fibMod θ M, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  simpa [dist_eq_excess_add_excess, exc_eq_len_div_depth, raise_fib, m.1, m.2, add_div] using t.div_const (depth θ)⟩

end Red

@[simp] theorem raiseMod_perm (g) : raiseMod (perm g V) = move g (raiseMod V) := raise_move V g
theorem raiseMod_comap (f : Mat κ ι) : raiseMod (V.comap f) = (raiseMod V).comap f ⊓ ball 0 := raise_comap V f
@[simp] theorem fibMod_move (g) (Y : K.Mod ι) : fibMod θ (move g Y) = perm g (fibMod θ Y) := by rw [← raiseMod_inj]; simp [raise_fib]
@[simp] theorem fibMod_inf_ball (Y : K.Mod ι) : fibMod θ (Y ⊓ ball 0) = fibMod θ Y := by rw [← raiseMod_inj]; simp [raise_fib]

@[simp] theorem lies_raiseMod {S} : Lies S (raiseMod V) ↔ On S V :=
  exists_congr fun _ => by simp only [← raiseMod_perm, raiseMod_inj]

protected theorem Lies.fibMod {S} : Lies S Y → On S (fibMod θ Y) := fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => by rw [← fibMod_move, h g f]⟩

theorem fibMod_map (f : Mat ι κ) (l : Y ≤ ball 0) : fibMod θ (Y.map f) = (fibMod θ Y).map f := by
  rw [← raiseMod_inj]; simp [raise_fib, raise_map, l, map_le_ball f l, Lin.Sub.map_sup, sup_assoc]

theorem fibMod_sup (l : Y ≤ ball 0) (Z : K.Mod ι) : fibMod θ (Y ⊔ Z) = fibMod θ Y ⊔ fibMod θ Z := by
  rw [← raiseMod_inj]; simp only [raiseMod_sup, raise_fib, sup_inf_assoc_of_le _ l, inf_eq_left.2 l, ← sup_sup_distrib_right]

def redMod (θ : ℝ) : Galois.Point K (K.Red θ) where
  toLax := (fibMod θ).comp sub.toLax
  rk_eq X := by
    rw [Lax.comp_apply, Red.rk_eq, raise_fib, len_sup, ← lat, len_lat_ball X (depth_pos θ).le, mul_div_cancel_left₀ _ (depth_pos θ).ne']
  map_perm g X := by simp [← fibMod_move]

@[simp] theorem fibMod_sub (X : K.Sub ι) : fibMod θ (sub X) = redMod θ X := rfl
@[simp] theorem fibMod_lat (X : K.Sub ι) : fibMod θ (lat X) = redMod θ X := fibMod_inf_ball _

theorem raiseMod_bot (h : 0 < θ := by positivity) : raiseMod (⊥ : (K.Red θ).Sub ι) = ball θ := by rw [raise_bot, depth_eq h]
theorem ball_le_raiseMod (h : 0 < θ := by positivity) : ball θ ≤ raiseMod V := by simpa [depth_eq h] using le_raise V

theorem raiseMod_fibMod (Y : K.Mod ι) (h : 0 < θ := by positivity) : raiseMod (fibMod θ Y) = Y ⊓ ball 0 ⊔ ball θ := by rw [raise_fib, depth_eq h]

theorem raiseMod_redMod (X : K.Sub ι) (h : 0 < θ := by positivity) : raiseMod (redMod θ X) = lat X ⊔ ball θ := raiseMod_fibMod _

theorem raiseMod_map (f : Mat ι κ) (h : 0 < θ := by positivity) : raiseMod (V.map f) = (raiseMod V).map f ⊔ ball θ := by rw [raise_map, depth_eq h]

theorem rk_eq_len (h : 0 < θ := by positivity) : rk V = len (raiseMod V) (ball θ) / θ := by rw [Red.rk_eq, depth_eq h]
theorem excess_eq_len (h : 0 < θ := by positivity) : exc V W = len (raiseMod V) (raiseMod W) / θ := by rw [Red.exc_eq_len_div_depth, depth_eq h]

theorem fibMod_le_iff {V : (K.Red θ).Sub ι} : fibMod θ Y ≤ V ↔ Y ⊓ ball 0 ≤ raiseMod V := by rw [← raiseMod_le_iff, raise_fib]; simp [le_raise]

theorem raiseMod_fibMod' (Y : K.Mod ι) (h : 0 < θ := by positivity) : raiseMod (fibMod θ Y) = (Y ⊔ ball θ) ⊓ ball 0 := by
  rw [raiseMod_fibMod _, sup_comm, sup_comm Y, sup_inf_assoc_of_le _ (ball_le_ball h.le)]

theorem fibMod_le_fibMod_iff (h : 0 < θ := by positivity) : fibMod θ Y ≤ fibMod θ Z ↔ Y ⊓ ball 0 ≤ Z ⊔ ball θ := by
  simp [fibMod_le_iff, raiseMod_fibMod' Z h]

theorem redMod_le_redMod_iff {A B : K.Sub ι} (h : 0 < θ := by positivity) : redMod θ A ≤ redMod θ B ↔ lat A ≤ sub B ⊔ ball θ := fibMod_le_fibMod_iff

theorem fibMod_eq_bot (h : 0 < θ := by positivity) : fibMod θ Y = ⊥ ↔ Y ⊓ ball 0 ≤ ball θ := by rw [← le_bot_iff, fibMod_le_iff, raiseMod_bot]

theorem fibMod_sup_ball (Y : K.Mod ι) (h : 0 < θ := by positivity) : fibMod θ (Y ⊔ ball θ) = fibMod θ Y :=
  le_antisymm ((fibMod_le_fibMod_iff h).2 inf_le_left) (Lax.mono _ le_sup_left)

theorem fibMod_inf (l : ball θ ≤ Y) (Z : K.Mod ι) (h : 0 < θ := by positivity) : fibMod θ (Y ⊓ Z) = fibMod θ Y ⊓ fibMod θ Z := by
  rw [← raiseMod_inj]; simp only [raiseMod_inf, raiseMod_fibMod' _ h, inf_sup_assoc_of_le _ l, sup_eq_left.2 l, ← inf_inf_distrib_right]

theorem fibMod_comap (f : Mat κ ι) (l : ball θ ≤ Y) (h : 0 < θ := by positivity) : fibMod θ (Y.comap f) = (fibMod θ Y).comap f := by
  rw [← raiseMod_inj]; simp [raiseMod_fibMod' _ h, raise_comap, l, (ball_le_comap f θ).trans (comap_mono f l), Lin.Sub.comap_inf, inf_assoc]

theorem rk_fibMod (Y : K.Mod ι) (h : 0 < θ := by positivity) : rk (fibMod θ Y) = rkMod θ Y := by rw [rk_eq_len _, raiseMod_fibMod _, len_sup, rkMod]

theorem excess_fibMod (Y Z : K.Mod ι) (h : 0 < θ := by positivity) : exc (fibMod θ Y) (fibMod θ Z) = len (Y ⊓ ball 0) (Z ⊔ ball θ) / θ := by
  rw [excess_eq_len .., raiseMod_fibMod Y, len_sup_of_le (ball_le_raiseMod _), raiseMod_fibMod' _, len_inf_of_le inf_le_right]

theorem rkMod_of_le (l : Y ≤ ball 0) : rkMod θ Y = len Y (ball θ) / θ := by rw [rkMod, inf_eq_left.2 l]

theorem test_eq_rkMod (θ : ℝ) (f : Mat ι κ) (X : K.Sub ι) : test θ f X = rkMod θ ((lat X).map f) := (rkMod_of_le (map_le_ball f (by simp))).symm

theorem test_eq_rk (f : Mat ι κ) (X : K.Sub ι) (h : 0 < θ := by positivity) : test θ f X = rk ((redMod θ X).map f) := by
  rw [test_eq_rkMod, ← rk_fibMod _, fibMod_map f (by simp), fibMod_lat]

theorem excMod_eq_excess (X Y : K.Sub ι) (h : 0 < θ := by positivity) : excMod θ X Y = exc (redMod θ X) (redMod θ Y) := (excess_fibMod _ _).symm

theorem distMod_eq_dist (X Y : K.Sub ι) (h : 0 < θ := by positivity) : distMod θ X Y = dist (redMod θ X) (redMod θ Y) := by
  rw [distMod, excMod_eq_excess .., excMod_eq_excess .., dist_eq_excess_add_excess]

end RankTwoForms.ValuedField
