import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {H : K.Mod α} {B : K.Sub α} {D θ s t : ℝ} (m : Mat α ι)
  (f : Mat ι κ)

theorem len_exact_part (b : sub B ≤ H) (h : ball t ≤ H) (l : s ≤ t) :
    len (ball s ⊓ H) (ball t) = len (ball s ⊓ H) (ball t ⊔ sub B) + (t - s) * rk B := by
  rw [← len_split (sub B) (le_inf (ball_le_ball l) h), inf_assoc, inf_of_le_right b, inf_comm, ← twist_lat, len_twist_left _ _ _, twist_ball,
    len_lat_ball _ (by linarith)]
  ring

variable (H D) in
def rough : K.Mod α := ball (-D) ⊓ H ⊓ (ball 0).comap m

variable (H B D) in
def excess : ℝ := len (rough H D m) (ball D) / D - (2 * rk B - rk (B.map m))

variable (b : sub B ≤ H) (h : ball D ≤ H) (p : 0 < D)
include b h p

omit b in
theorem le_rough : ball D ≤ rough H D m := le_inf (le_inf (ball_le_ball (by linarith)) h) ((ball_le_ball p.le).trans (by simp))

theorem excess_eq : excess H B D m = len (rough H D m) (ball D ⊔ sub B) / D + (rk (B.map m) - test D m B) := by
  have e : rough H D m ⊓ sub B = twist (-D) (lat B ⊓ (ball D).comap m) := by
    simp only [Hom.map_inf, Hom.map_comap, twist_lat, twist_ball, neg_add_cancel]
    rw [rough, inf_right_comm, inf_assoc _ H, inf_of_le_right b, inf_comm (ball _)]
  have k := len_eq_of_le_right (lat B) ((ball_le_ball (le_add_of_nonneg_left p.le)).trans (ball_le_comap m D))
  rw [← len_map m (lat B) (ball D), ← mul_test, len_lat_ball _ (by positivity), ← sub_eq_iff_eq_add'] at k
  rw [excess, ← len_split (sub B) (le_rough m h p) (by unfold rough; within), e, len_twist_left _ _ _, twist_ball, neg_neg, ← k]
  field_simp; linarith

theorem excess_le : excess H B D m ≤ len (ball (-D) ⊓ H) (ball D) / D - 2 * rk B + (rk (B.map m) - test D m B) := by
  grw [excess_eq m b h p, len_mono_left (show rough H D m ≤ _ from inf_le_left) _, len_exact_part b h (by linarith)]
  field_simp; linarith

theorem le_excess : len (ball (-D) ⊓ H) (ball D ⊔ sub B) / D / 2 + (rk (B.map m) - test D m B) ≤ excess H B D m := by
  have n : -D ≤ 0 := by linarith
  have a := len_eq_of_le_right (ball (-D) ⊓ H) (ball_le_ball p.le)
  rw [inf_right_comm, ball_inf_ball, max_eq_right n, ← len_twist D (ball (-D) ⊓ H) (ball 0), Hom.map_inf, twist_ball, twist_ball, add_neg_cancel, add_zero] at a
  have c := len_mono_left (inf_le_inf_left (ball 0) (twist_le H p.le)) (ball D)
  have d := len_mono_left (show ball 0 ⊓ H ≤ rough H D m from le_inf (by gcongr) (inf_le_left.trans (by simp))) (ball D ⊔ sub B) (by unfold rough; within)
  rw [excess_eq m b h p, div_right_comm]; gcongr ?_ / _ + _
  linarith [len_exact_part b h p.le, len_exact_part b h (n.trans p.le)]

theorem loss_le_excess : rk (B.map m) - test D m B ≤ excess H B D m := by
  grw [excess_eq m b h p, ← len_nonneg]; simp

theorem excess_nonneg : 0 ≤ excess H B D m := (sub_nonneg.2 (test_le_rk_map _ _)).trans (loss_le_excess m b h p)

theorem mark_rough (q : 0 < θ) (l : θ ≤ D) {C : K.Mod ι} (big : ball θ ≤ C) :
    |(len (rough H D m) (ball D) - len (rough H D m ⊓ C.comap m) (ball D)) / θ - len (lat (B.map m)) C / θ| ≤ 2 * excess H B D m := by
  have key := le_excess m b h p
  rw [rough, len_eq_of_le_right (ball (-D) ⊓ H ⊓ (ball 0).comap m) (show ball D ≤ C.comap m by grw [← big, ← ball_le_comap, l]),
    add_sub_cancel_right, ← len_map m _ _ (Within.trans_le (by within) big), Lin.Sub.map_inf_comap, lat]
  have hard : len ((ball (-D) ⊓ H).map m) (ball D ⊔ sub (B.map m)) ≤ len (ball (-D) ⊓ H) (ball D ⊔ sub B) :=
    (len_map ..).trans_le (len_mono_right _ (Lin.Sub.map_le_iff.1 (by rw [Lin.Sub.map_sup, Hom.map_map]; gcongr; simp)))
  have low : twist (-D) ((lat B).map m) ≤ (ball (-D) ⊓ H).map m ⊓ sub (B.map m) := by
    rw [Hom.map_map, Hom.map_map, twist_lat, inf_comm]; exact le_inf (by gcongr) (by gcongr; simp)
  have bdd : (ball (-D) ⊓ H).map m ≤ ball (-D) := map_le_ball _ inf_le_left
  generalize (ball (-D) ⊓ H).map m = Z at *
  have lo : test D m B ≤ rkMod θ (Z ⊓ sub (B.map m)) := by
    grw [← rkMod_mono le_rfl low, ← rk_fib_le_rkMod _ q]
    simpa only [rkMod, inf_of_le_left (map_le_ball m (lat_le_ball B)), test, lead] using rkMod_le_rk_lead ((lat B).map m) p
  have pos := test_le_rk_map m B p
  generalize B.map m = X at *
  have hi : rkMod θ (Z ⊔ (ball D ⊔ sub X)) ≤ len (ball (-D) ⊓ H) (ball D ⊔ sub B) / D + rk X := by
    grw [rkMod_mono l le_rfl, rkMod, inf_comm, len_exact_part (B := X) (by order) (by order) p.le, len_mono_left (inf_le_right (a := ball 0)) _, len_sup, hard]
    field_simp; simp
  have a : Z ∈ Set.Icc (Z ⊓ sub X) (Z ⊔ (ball D ⊔ sub X)) := by simp
  have c : sub X ∈ Set.Icc (Z ⊓ sub X) (Z ⊔ (ball D ⊔ sub X)) := ⟨by simp, by order⟩
  generalize Z ⊓ sub X = U, Z ⊔ (ball D ⊔ sub X) = V at *
  have cmp {Y Y'} (a : Y ≤ V) (c : Y' ∈ Set.Icc U V) : len (Y ⊓ ball 0) C / θ - len (Y' ⊓ ball 0) C / θ ≤ rkMod θ V - rkMod θ U := by
    have u := inf_le_inf_right (ball 0) (c.1.trans c.2)
    rw [rkMod, rkMod, ← sub_div, ← sub_div]; gcongr ?_ / _
    linarith [len_eq_of_le_left u C, len_eq_of_le_left u (ball θ), len_mono_left (inf_le_inf_right (ball 0) a) C,
      len_mono_left (inf_le_inf_right (ball 0) c.1) C, len_mono_right (V ⊓ ball 0) (sup_le_sup_left big (U ⊓ ball 0))]
  exact abs_sub_le_iff.2 ⟨by linarith [cmp a.2 c], by linarith [cmp c.2 a]⟩

theorem test_rough (q : 0 < θ) (l : θ ≤ D) :
    |(len (rough H D m) (ball D) - len (rough H D m ⊓ ((ball θ).comap f).comap m) (ball D)) / θ - test θ f (B.map m)| ≤ 2 * excess H B D m := by
  rw [test, len_map f _ _]; exact mark_rough m b h p q l (ball_le_comap f θ)

end SteinbergForms.Canonical.Types
