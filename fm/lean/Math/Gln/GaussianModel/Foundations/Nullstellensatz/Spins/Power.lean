import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.FlagProduct

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv

variable {K L : Lin} {S T : Set Site} {a b s t : ℝ} {d : ℕ}

section
variable [Sited L] [Complete L] {ι : Type} [Finite ι] {y z : Flag (L.Sub ι)}

theorem on_times (hy : IsWeight y) (hz : IsWeight z) (o : ∀ t, On S (y t)) (o' : ∀ t, On S (z t)) (t) : On S (times y z t) :=
  times_in hy hz (isLat_class (On S)) (On.closed S ι) o o' t

theorem img_times [Ranked K] [Complete K] (hy : IsWeight y) (hz : IsWeight z) (φ : Emb L K) : img φ (times y z) = times (img φ y) (img φ z) :=
  map_times hy hz (Map.isEmb_ofEmb φ)

end

section
variable [Tensor L] [Complete L] {y z : RankOneConstantFlag L} (hy : IsWeight y) (hz : IsWeight z) (i : ∀ s t, Indep (y s) (z t))
include hy hz i

theorem mean_times_indep : (times y z).mean = y.mean * z.mean := by rw [mean_times hy hz, pair_eq_mul fun s t => (i s t).rk_inf]

theorem entropy_times : entropy (times y z) = entropy y * z.mean + y.mean * entropy z := by
  rw [entropy, integral_times hy hz _, joint_eq_prod fun s t => (i s t).rk_inf]
  simp only [Real.negMulLog_mul, mul_comm (Prod.snd _)]
  rw [integral_add ((hy.choose_spec.integrable Real.continuous_negMulLog).mul_prod z.integrable)
    (y.integrable.mul_prod (hz.choose_spec.integrable Real.continuous_negMulLog))]
  exact congrArg₂ _ (integral_prod_mul _ fun x => x) (integral_prod_mul (fun x => x) _)

end

namespace Spins
variable (P : Spins)

section
variable [Sited L] [Complete L] [Sited K] [Complete K] {ρ ρ' : RankOneConstantFlag L}

omit [Complete L] in
@[simp] theorem statePower_zero : P.statePower ρ 0 = .const 1 := rfl

omit [Complete L] in
theorem statePower_succ (d) : P.statePower ρ (d + 1) = times (P.statePower ρ d) (img (P.copy d) ρ) := rfl

theorem lawSupportedIn_statePower (h : ρ.LawSupportedIn (Icc a b)) (a0 : 0 ≤ a) : ∀ d, (P.statePower ρ d).LawSupportedIn (Icc (a ^ d) (b ^ d))
  | 0 => lawSupportedIn_Icc_iff.2 (by simp only [statePower_zero, const_apply]; grind)
  | d + 1 => lawSupportedIn_times (lawSupportedIn_statePower h a0 d) (h.map _) (pow_nonneg a0 _) a0

theorem isWeight_statePower (h : IsWeight ρ) : ∀ d, IsWeight (P.statePower ρ d)
  | 0 => .const zero_le_one
  | d + 1 => (isWeight_statePower h d).times (h.map _)

theorem statePower_one (h : IsWeight ρ) : P.statePower ρ 1 = ρ := (one_times (h.map _)).trans (by ext1; simp)

theorem statePower_in {C : Class L} (h : IsWeight ρ) (c : C.Closed) (m : ∀ n < d, ∀ t, C (P.copy n (ρ t))) (t) : C (P.statePower ρ d t) := by
  induction d generalizing t with
  | zero => exact (isLat_class C).const _ _
  | succ d ih => exact times_in (P.isWeight_statePower h d) (h.map (.ofEmb (P.copy d))) (isLat_class C) (c _) (ih fun n l => m n (by omega)) (m d (by omega)) t

theorem on_statePower (h : IsWeight ρ) (o : ∀ t, On (P.sites {0}) (ρ t)) (d t) : On (P.sites (Iio d)) (P.statePower ρ d t) :=
  P.statePower_in h (On.closed _) (fun n _ t => P.on_mono (P.on_copy (o t) n)) t

theorem img_statePower (h : IsWeight ρ) (j : SitedFieldEmbedding L K) (d) : img j.toEmb (P.statePower ρ d) = P.statePower (img j.toEmb ρ) d := by
  induction d with
  | zero => simp
  | succ d ih => rw [statePower_succ, statePower_succ, img_times (P.isWeight_statePower h d) (h.map _), ih]; congr 1; ext1; simp

theorem statePower_mono (h : IsWeight ρ) (h' : IsWeight ρ') (l : ρ ≤ ρ') : ∀ d, P.statePower ρ d ≤ P.statePower ρ' d
  | 0 => le_rfl
  | d + 1 => times_mono (P.isWeight_statePower h d) (h.map _) (P.isWeight_statePower h' d) (h'.map _) (statePower_mono h h' l d) (Flag.map_mono _ l)

theorem inf_le_statePower (h : IsWeight ρ) {a : ℕ → ℝ} (a0 : ∀ n, 0 ≤ a n) (d) :
    ((Finset.range d).inf fun n => P.copy n (ρ (a n))) ≤ P.statePower ρ d (∏ n ∈ .range d, a n) := by
  induction d with
  | zero => simp [const_apply]
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.range_add_one, Finset.inf_insert, inf_comm]
    exact (inf_le_inf_right _ ih).trans
      (inf_le_times (z := img (P.copy d) ρ) (P.isWeight_statePower h d) (h.map _) (Finset.prod_nonneg fun n _ => a0 n) (a0 d) le_rfl)

theorem power_le_statePower (h : IsWeight ρ) (a0 : 0 ≤ a) (d) : P.power (ρ a) d ≤ P.statePower ρ d (a ^ d) := by
  simpa [power] using P.inf_le_statePower h (fun _ => a0) d

end

variable [Tensor L] [Complete L] {ρ w : RankOneConstantFlag L} (h : IsState (P.sites {0}) ρ)
include h

theorem indep_statePower (d s t) : Indep (P.statePower ρ d s) (img (P.copy d) ρ t) := P.indep (P.on_statePower h.bounded h.on d s) (P.on_copy (h.on t) d)

theorem isState_statePower (d) : IsState (P.sites (Iio d)) (P.statePower ρ d) := by
  refine ⟨P.on_statePower h.bounded h.on d, P.isWeight_statePower h.bounded d, ?_⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [statePower_succ, mean_times_indep (P.isWeight_statePower h.bounded d) (.map h.bounded _) (P.indep_statePower h d), ih,
      (Map.isEmb_ofEmb _).mean, h.mean, mul_one]

theorem entropy_statePower (d) : entropy (P.statePower ρ d) = d * entropy ρ := by
  induction d with
  | zero => rw [entropy, statePower_zero, const, Flag.integral_comp _ _ Real.negMulLog]; simp
  | succ d ih =>
    rw [statePower_succ, entropy_times (P.isWeight_statePower h.bounded d) (.map h.bounded _) (P.indep_statePower h d), ih,
      (Map.isEmb_ofEmb _).mean, h.mean, (P.isState_statePower h d).mean]
    simp only [entropy, (Map.isEmb_ofEmb _).law]; push_cast; ring

theorem statePower_inf_le {Y Z : L.Sub Unit} (o : On (P.sites (Iio d))ᶜ Y) (t0 : 0 < t) (l : s < t)
    (k : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → s ≤ ∏ n ∈ .range d, a n → ((Finset.range d).inf fun n => P.copy n (ρ (a n))) ⊓ Y ≤ Z) :
    P.statePower ρ d t ⊓ Y ≤ Z := by
  induction d generalizing s t Y with
  | zero =>
    rw [statePower_zero, const_apply]; split_ifs with m
    exacts [k (fun _ => 1) (by simp) (l.le.trans m), by simp]
  | succ d ih =>
    obtain ⟨r, l₁, l₂⟩ := exists_between l
    refine (times_induction (P.isWeight_statePower h.bounded d) (.map h.bounded _) (p := fun X => On (P.sites (Iio (d + 1))) X ∧ X ⊓ Y ≤ Z)
      ((On.closed _ _).inter (isClosed_le (f := (· ⊓ Y)) (by fun_prop) continuous_const)) ⟨Class.bot _, by simp⟩
      (fun X X' x x' => ⟨Class.sup _ x.1 x'.1, ((On.indep_compl x.1 o).sup_inf (On.indep_compl x'.1 o)).trans_le (sup_le x.2 x'.2)⟩) t0 l₂
      fun a a0 b b0 m => ⟨Class.inf _ (P.on_mono (P.on_statePower h.bounded h.on d a)) (P.on_mono (P.on_copy (h.on b) d)), ?_⟩).2
    rw [inf_assoc]
    refine ih (s := s / b) (Class.inf _ (P.on_compl (P.on_copy (h.on b) d)) (P.off_mono o)) a0 ((div_lt_iff₀ b0).2 (l₁.trans_le m)) fun c c0 m => ?_
    refine le_trans ?_ (k (Function.update c d b) (by grind) ?_)
    · rw [← inf_assoc, Finset.range_add_one, Finset.inf_insert, Function.update_self, inf_comm (P.copy d _)]
      exact inf_le_inf_right _ (inf_le_inf_right _ (Finset.inf_congr rfl fun n _ => by rw [Function.update_of_ne (by grind)]).le)
    · rwa [Finset.prod_range_succ, Function.update_self, Finset.prod_update_of_notMem (by simp), ← div_le_iff₀ b0]

theorem statePower_le (hw : IsWeight w)
    (k : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → ((Finset.range d).inf fun n => P.copy n (ρ (a n))) ≤ w (∏ n ∈ .range d, a n)) : P.statePower ρ d ≤ w := by
  refine le_of_lt_steps fun s t l => (le_or_gt s 0).elim (fun m => hw.eq_top m ▸ le_top) fun s0 => ?_
  simpa using P.statePower_inf_le h (Class.top _) (s0.trans l) l fun a a0 m => inf_le_of_left_le ((k a a0).trans (w.antitone m))

theorem move_statePower {π : Perm ℕ} (k : ∀ n, π n < d ↔ n < d) : img (perm (P.move π)) (P.statePower ρ d) = P.statePower ρ d := by
  refine (eq_of_le_of_mean_le (P.statePower_le h ((P.isWeight_statePower h.bounded d).map _) fun a a0 => ?_) ((Map.isEmb_ofEmb _).mean _).le).symm
  rw [← Finset.prod_equiv π (s := .range d) (f := fun n => a (π n)) (by simp [k]) fun _ _ => rfl]
  refine le_trans ?_ ((perm (P.move π)).mono (P.inf_le_statePower h.bounded (fun n => (a0 (π n)).le) d))
  simp only [Hom.map_finsetInf, P.move_copy (h.on _)]
  exact Finset.le_inf fun n m => Finset.inf_le_of_le (b := π n) (by simpa [k] using m) le_rfl

theorem shuffle_statePower (π : Perm (Fin d)) : img (P.shuffle π) (P.statePower ρ d) = P.statePower ρ d := P.move_statePower h fun _ => ofFin_lt π

theorem statePower_add {e : ℕ} {π : Perm ℕ} (k : ∀ n < e, π n = d + n) :
    P.statePower ρ (d + e) = times (P.statePower ρ d) (img (perm (P.move π)) (P.statePower ρ e)) := by
  have x := P.isState_statePower h
  have y : IsWeight (img (perm (P.move π)) (P.statePower ρ e)) := .map (x e).bounded _
  refine eq_of_le_of_mean_le (P.statePower_le h (.times (x d).bounded y) fun a a0 => ?_) ?_
  · refine le_trans (le_inf ?_ ?_)
      (inf_le_times (x d).bounded y (Finset.prod_nonneg fun _ _ => (a0 _).le) (Finset.prod_nonneg fun _ _ => (a0 _).le) (Finset.prod_range_add ..).le)
    · exact (Finset.inf_mono (by simp)).trans (P.inf_le_statePower h.bounded (fun n => (a0 n).le) d)
    refine le_trans ?_ ((perm (P.move π)).mono (P.inf_le_statePower h.bounded (fun n => (a0 (d + n)).le) e))
    simp only [Hom.map_finsetInf, P.move_copy (h.on _)]
    exact Finset.le_inf fun n m => Finset.inf_le_of_le (b := d + n) (by simpa using m) (by rw [k n (by simpa using m)])
  · rw [mean_times_indep (x d).bounded y fun s t => P.indep ((x d).on s) (P.on_move (B := Ici d) ((x e).on t) (by simp +contextual [k])),
      (Map.isEmb_ofEmb _).mean]
    simp [(x _).mean]

end Spins
end GaussianFoundations.Nullstellensatz
