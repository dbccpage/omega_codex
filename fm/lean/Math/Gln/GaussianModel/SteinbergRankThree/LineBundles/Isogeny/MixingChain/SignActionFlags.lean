import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SignChanges
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Lin.Sub MeasureTheory
open Maass.HardSubspace₂.Permutations (rows mem_rows)
section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {S T : α} {a b t : ℝ}

def lag (a : ℝ) (y z : GaussianFoundations.Flag α) : ℝ := ∫ p, max (p.1 - p.2 - a) 0 ∂joint y z

theorem integrates_meanExcess (a) (y z : GaussianFoundations.Flag α) : Integrates (fun t => exc (y (t + a)) (z t)) (lag a y z) := integrates_excess_shift y z a

theorem meanExcess_le_sq_div (p : 0 < a) (y z : GaussianFoundations.Flag α) : lag a y z ≤ d2 y z ^ 2 / (4 * a) := by
  rw [d2_sq_eq_integral, ← integral_div]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((memLp_sub y z).integrable_sq.div_const _) (.of_forall fun x => ?_)
  exact max_le (by rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (x.1 - x.2 - 2 * a)]) (by positivity)

theorem dist_eq_two_mul_meanExcess (h : y.mean = z.mean) : dist y z = 2 * lag 0 y z := by
  simpa [h] using (integrates_dist y z).unique (((integrates_meanExcess 0 y z).mul 2).add (integrates_rk_sub z y)) fun t => by
    simp [dist_eq_two_mul_excess, add_sub]

theorem lag_map_le_add_dist {f : Map α α} (e : f.IsEmb) (y z : GaussianFoundations.Flag α) : lag 0 y (y.map f) ≤ lag 0 z (z.map f) + dist y z := by
  linarith [dist_eq_two_mul_meanExcess (e.mean y).symm, dist_eq_two_mul_meanExcess (e.mean z).symm, dist_triangle4 y z (z.map f) (y.map f), e.dist z y, dist_comm y z]

theorem meanOn_super (l : y ≤ z) (S T) : y.meanOn S + z.meanOn T ≤ y.meanOn (S ⊓ T) + z.meanOn (S ⊔ T) := by
  refine ((y.integrates_meanOn _).add (z.integrates_meanOn _)).le ((y.integrates_meanOn _).add (z.integrates_meanOn _)) fun t => ?_
  have a := rectangle (l t) (inf_le_left : S ⊓ T ≤ S)
  have b := rk_sup_add_inf (z t ⊓ S) (z t ⊓ T)
  have c : rk (z t ⊓ S ⊔ z t ⊓ T) ≤ rk (z t ⊓ (S ⊔ T)) := rk_mono (by order)
  rw [← inf_inf_distrib_left] at b
  split <;> linarith [rk_sup_add_inf S T]

theorem le_meanOn_sub (l : S ≤ T) (h : T ≤ y t) : t * (rk T - rk S) ≤ y.meanOn T - y.meanOn S := by
  rw [mul_sub, ← meanOn_const, ← meanOn_const]
  refine ((integrates_meanOn ..).sub (integrates_meanOn ..)).le ((y.integrates_meanOn _).sub (y.integrates_meanOn _)) fun s => ?_
  by_cases k : s ≤ t
  · have := h.trans (y.antitone k); simp [const_apply, k, this, l.trans this]
  · simp only [const_apply, k, ite_false, bot_inf_eq]; linarith [rk_mono (inf_le_inf_left (y s) l)]

theorem meanOn_sub_le (l : S ≤ T) (h : y.LawSupportedIn (.Icc a b)) : y.meanOn T - y.meanOn S ≤ b * (rk T - rk S) := by
  have := meanOn_super (y := y) (z := .const b) (Flag.le_def.2 fun t => by
    rw [const_apply]; split; exacts [le_top, ((lawSupportedIn_Icc_iff.1 h).2 t (not_le.1 ‹_›)).le]) T S
  simp [l] at this; linarith

theorem meanOn_shift (y : GaussianFoundations.Flag α) (c S) : (y.shift c).meanOn S = y.meanOn S + c * rk S := by simpa using pair_shift_left y (ind S) c

theorem integrates_unit : Integrates ((Set.Ioc (0 : ℝ) 1).indicator 1) 1 :=
  ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)), by simp [integral_indicator_one]⟩

theorem mean_of_slopes {M : ℝ → ℝ} (h : ∀ u v, M u - (v - u) * rk (y u) ≤ M v) (l : a ≤ b) (top : y a = ⊤) (bot : y b = ⊥) :
    y.mean = a * rk (⊤ : α) + M a - M b := by
  have anti : Antitone fun t => rk (y t) := fun _ _ l => rk_mono (y.antitone l)
  have H (n : ℕ) {u v} (l : u ≤ v) : |(∫ t in u..v, rk (y t)) + M v - M u| ≤ (1 / 2) ^ n * ((v - u) * (rk (y u) - rk (y v))) := by
    induction n generalizing u v with
    | zero =>
      have a := intervalIntegral.integral_mono_on (μ := volume) l anti.intervalIntegrable intervalIntegrable_const fun _ m => anti m.1
      have b := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const anti.intervalIntegrable fun _ m => anti m.2
      simp at a b; rw [abs_le]; constructor <;> linarith [h u v, h v u]
    | succ n H =>
      have a := abs_le.1 (@H u ((u + v) / 2) (by linarith))
      have b := abs_le.1 (@H ((u + v) / 2) v (by linarith))
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (u + v) / 2) anti.intervalIntegrable anti.intervalIntegrable, abs_le, pow_succ]
      constructor <;> linarith
  have e := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _) fun n => H n l
  have k := (integrates_rk_sub y (.const a)).on (g := fun t => rk (y t)) (S := .Ioc a b) measurableSet_Ioc fun t => by
    obtain c | c := le_or_gt t a
    · simp [const_apply, c, c.not_gt, top_unique (top ▸ y.antitone c)]
    obtain d | d := le_or_gt t b
    · simp [const_apply, c, c.not_ge, d]
    · simp [const_apply, c.not_ge, d.not_ge, bot_unique (bot ▸ y.antitone d.le)]
  rw [intervalIntegral.integral_of_le l, k.2] at e; simp at e; linarith

end
variable {L : Lin} {ι : Type} [Fintype ι] {S T : Set ι} {X : L.Sub ι}

theorem mem_map_signs {x} : x ∈ X.map (signs S) ↔ (signs S).app x ∈ X :=
  mem_map.trans ⟨by rintro ⟨x, m, rfl⟩; simpa, fun h => ⟨_, h, by simp⟩⟩

def Halved (L : Lin) : Prop := ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {x}, x + x ∈ X → x ∈ X

theorem Halved.inf_signs (h : Halved L) (X : L.Sub ι) (S) : X ⊓ X.map (signs S) = X ⊓ rows L S ⊔ X ⊓ rows L Sᶜ := by
  classical
  refine le_antisymm ?_ (sup_le (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)) <;> rintro x ⟨a : x ∈ X, b⟩
  · have c : S.indicator x ∈ X := h <| by
      convert sub_mem a (mem_map_signs.1 b) using 1; ext i; by_cases m : i ∈ S <;> simp [m]
    exact mem_sup.2 ⟨_, ⟨c, mem_rows.2 (by simp +contextual)⟩, _, ⟨(sub_mem a c : _ ∈ X), mem_rows.2 (by simp +contextual)⟩, add_sub_cancel ..⟩
  · rw [mem_map_signs]; convert neg_mem a using 1; ext i; by_cases m : i ∈ S <;> simp [m, mem_rows.1 b i]
  · rw [mem_map_signs]; convert a using 1; ext i; by_cases m : i ∈ S <;> simp [m, mem_rows.1 b i]

variable [Ranked L]

theorem Halved.width_eq (h : Halved L) (S) (X : L.Sub ι) : width S X = rk X - rk (X ⊓ rows L S) - rk (X ⊓ rows L Sᶜ) := by
  have : X ⊓ rows L S ⊓ (X ⊓ rows L Sᶜ) = ⊥ := bot_unique fun x ⟨a, b⟩ => mem_bot.2 <| funext fun i =>
    (em (i ∈ S)).elim (fun m => mem_rows.1 b.2 i (by simpa)) (mem_rows.1 a.2 i)
  rw [width, excess_eq_rank_sub_rank_inf₂, h.inf_signs, sub_sub, ← rk_sup_add_inf, this, rk_bot, add_zero]

theorem Halved.width_compl (h : Halved L) (S) (X : L.Sub ι) : width Sᶜ X = width S X := by rw [h.width_eq, h.width_eq, compl_compl, sub_right_comm]

theorem Halved.width_submodular (h : Halved L) (S T) (X : L.Sub ι) : width (S ∪ T) X + width (S ∩ T) X ≤ width S X + width T X := by
  have k (S T) : rk (X ⊓ rows L S) + rk (X ⊓ rows L T) ≤ rk (X ⊓ rows L (S ∪ T)) + rk (X ⊓ rows L (S ∩ T)) := by
    rw [← rk_sup_add_inf]
    refine add_le_add (rk_mono (sup_le ?_ ?_)) (rk_mono ?_) <;> intro x <;> simp only [Lin.Sub.mem_inf, mem_rows] <;> grind
  simp only [h.width_eq, Set.compl_union, Set.compl_inter]; linarith [k S T, k Sᶜ Tᶜ]

def matMap (g : Mat ι ι) (h : Function.Injective (g.app (M := L.M))) : Flag.Map (L.Sub ι) (L.Sub ι) :=
  have e (X : L.Sub ι) : rk (X.map g) = rk X := rk_map_eq fun _ _ e => h (by simpa)
  .ofRk (Lin.Sub.map g) (gc g).monotone_l (eq_of_le_of_rk_le le_top (e _).ge) e

@[simp] theorem matMap_apply (g h) (X : L.Sub ι) : matMap g h X = X.map g := rfl

theorem isEmb_matMap (g : Mat ι ι) (h) : (matMap (L := L) g h).IsEmb :=
  ⟨⟨fun _ => rk_map_eq fun _ _ e => h (by simpa)⟩, fun _ _ => by ext; simp only [matMap_apply, mem_map, Lin.Sub.mem_inf]; grind⟩

def signMap (S : Set ι) : Flag.Map (L.Sub ι) (L.Sub ι) := matMap (signs S) (Function.LeftInverse.injective (signs_self S))

@[simp] theorem signMap_apply (S) (X : L.Sub ι) : signMap S X = X.map (signs S) := rfl

theorem isEmb_signMap (S : Set ι) : (signMap (L := L) S).IsEmb := isEmb_matMap ..

theorem integrates_width (S) (y : GaussianFoundations.Flag (L.Sub ι)) : Integrates (fun t => width S (y t)) (lag 0 y (y.map (signMap S))) := by
  simpa [width] using integrates_meanExcess 0 y (y.map (signMap S))

theorem signMap_compl (S : Set ι) (y : GaussianFoundations.Flag (L.Sub ι)) : y.map (signMap Sᶜ) = y.map (signMap S) := by
  classical
  ext t x
  have : (signs Sᶜ).app x = -(signs S).app x := by ext i; by_cases m : i ∈ S <;> simp [m]
  simp only [Flag.map_apply, signMap_apply, mem_map_signs, this, neg_mem_iff]
