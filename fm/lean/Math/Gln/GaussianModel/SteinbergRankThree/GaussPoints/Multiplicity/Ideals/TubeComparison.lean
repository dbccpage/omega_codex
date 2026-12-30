import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.PowerOfSum
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset
open scoped ENNReal NNReal

def climb (u v : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => u
  | n + 1 => (6⁻¹ : ℝ≥0) • (v + (5 : ℝ≥0) • climb u v n)

theorem climb_succ (u v n) : 6 * climb u v (n + 1) = v + 5 * climb u v n := by
  rw [climb, ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; simp [ENNReal.smul_def]

theorem climb_mem {u v} (l : u ≤ v) (n) : climb u v n ∈ Set.Icc u v := by
  induction n with
  | zero => exact ⟨le_rfl, l⟩
  | succ n h =>
    constructor <;> rw [← ENNReal.mul_le_mul_iff_right (a := 6) (by simp) (by simp), climb_succ]
    exacts [by grw [← h.1, ← l]; exact le_of_eq (by ring), by grw [h.2]; exact le_of_eq (by ring)]

theorem le_climb (u v) (n : ℕ) : (1 - (5 / 6 : ℝ≥0) ^ n) • v ≤ climb u v n := by
  induction n with
  | zero => simp
  | succ n h =>
    have e : 1 - (5 / 6 : ℝ≥0) ^ (n + 1) = 6⁻¹ * (1 + 5 * (1 - (5 / 6) ^ n)) := NNReal.eq <| by
      push_cast [NNReal.coe_sub (pow_le_one₀ zero_le (show (5 / 6 : ℝ≥0) ≤ 1 by norm_num [div_le_one]))]; ring
    rw [e, mul_smul, add_smul, one_smul, mul_smul, climb]; gcongr

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {B : Fibre V.const} {a b c d : Letters F} {φ f g h : B.Arc → ℝ≥0∞}

theorem Order.reached (o : B.Order a h) : B.Reached a h := by
  obtain ⟨t, u, k⟩ := o.exists_term id
  obtain ⟨v, (rfl : _ = h)⟩ := k B id id (by simp) (by simp)
  choose S _ c o using fun Y : B.κ.Sub Unit => On.exists_countable (on_univ Y)
  exact ⟨_, v.approach u c o⟩

theorem Order.climb (o : B.Order a f) (p : B.Order a h) : ∀ n, B.Order a fun w => climb (f w) (h w) n
  | 0 => o
  | n + 1 => ((p.add ((o.climb p n).smul 5)).smul 6⁻¹).mono (le_of_eq (by ext; simp; ring))

variable [Complete F] [DecidableEq (B.Arc → ℝ≥0∞)] {s : Finset (B.Arc → ℝ≥0∞)}

theorem mults_cover (fin : a.Finite V) (W : Whole V) (k : ∀ h ∈ s, B.Reached a h) (oφ : B.Order b φ) (of : B.Order c f) (oh : B.Order c h)
    (og : B.Order d g) (le : b + c + d ≤ a) (tube : ∀ w, g w ≠ 0 → h w ≤ f w) (mh : φ + h ∈ s) (mg : φ + g ∈ s) :
    B.mults a s ≤ B.mults a (insert (φ + f) s) := by
  let H (i w) := climb (min (f w) (h w)) (h w) i
  let G (j w) := climb 0 (g w) j
  have oH (i) : B.Order c (H i) := (of.inf oh).climb oh i
  have oG (j) : B.Order d (G j) := (Order.zero.mono zero_le).climb og j
  have r {x y} (o : B.Order c x) (p : B.Order d y) : B.Reached a (φ + x + y) := (((oφ.add o).add p).mono le).reached
  have mH (i w) : H i w ∈ _ := climb_mem (min_le_right (f w) (h w)) i
  have mG (j w) : G j w ≤ g w := (climb_mem zero_le j).2
  have meet (i j w) : min ((φ + h + G j) w) ((φ + H i + g) w) = (φ + H i + G j) w := by
    by_cases z : g w = 0
    · simpa [z, show G j w = 0 by simpa [z] using mG j w] using add_le_add_right (mH i w).2 (φ w)
    · simpa [show H i w = h w by simpa [tube w z] using mH i w] using add_le_add_right (mG j w) (φ w + h w)
  refine le_of_forall_lt fun x lt => ?_
  obtain ⟨e, p, near⟩ := exists_lt_multOf (β := B.Arc → ℝ≥0∞) fin W lt (#s + 1 + 1)
  obtain ⟨n, small⟩ := NNReal.exists_pow_lt_of_lt_one (Real.toNNReal_pos.2 p) (show 5 / 6 < 1 by norm_num [div_lt_one])
  have close (z u v) : min (z + v) 1 ≤ z + climb u v n + .ofReal e := by
    refine (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (le_tsub_add (a := (5 / 6) ^ n)))).trans ?_
    rw [ENNReal.coe_add, add_mul]
    refine add_le_add ?_ (mul_le_of_le_of_le_one (ENNReal.coe_le_coe.2 small.le) (min_le_right ..))
    grw [min_le_left, mul_add]; exact add_le_add (mul_le_of_le_one_left' (by simp)) (le_climb ..)
  have grid (m) : ∀ i j, i ≤ n → j ≤ n → i + j + m = 2 * n → ∀ t : Finset (B.Arc → ℝ≥0∞), (∀ h ∈ t, B.Reached a h) → φ + H n + G 0 ∈ t → φ + H 0 + G n ∈ t →
      B.mults a t ≤ B.mults a (insert (φ + H i + G j) t) := by
    induction m using Nat.strong_induction_on with | _ m ih => ?_
    intro i j li lj sum t k m₁ m₂
    have k' (i j) := (forall_mem_insert ..).2 ⟨r (oH i) (oG j), k⟩
    obtain rfl | li' := li.eq_or_lt
    · exact mults_absorb fin W (k' _ _) m₁ fun w => add_le_add_right zero_le _
    obtain rfl | lj' := lj.eq_or_lt
    · exact mults_absorb fin W (k' _ _) m₂ fun w => add_le_add_left (add_le_add_right (mH i w).1 _) _
    grw [ih (m - 1) (by omega) (i + 1) j li' lj (by omega) t k m₁ m₂,
      ih (m - 1) (by omega) i (j + 1) li lj' (by omega) _ (k' (i + 1) j) (mem_insert_of_mem m₁) (mem_insert_of_mem m₂)]
    refine (mults_split fin W (r oh (oG j)) (r (oH i) og) (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..) (fun w => ?_) fun w => ?_).trans ?_
    iterate 2 rw [meet]; simp only [Pi.add_apply, mul_add, H, G, climb_succ]; exact le_of_eq (by ring)
    rw [show (φ + h + G j) ⊓ (φ + H i + g) = _ from funext (meet i j)]
    exact mults_anti fin W (k' i j) (insert_subset_insert _ ((subset_insert ..).trans (subset_insert ..)))
  have k' := (forall_mem_insert ..).2 ⟨r (oH n) (oG 0), (forall_mem_insert ..).2 ⟨r (oH 0) (oG n), k⟩⟩
  refine (near _ id (by grw [card_insert_le, card_insert_le]) k' ?_).trans_le <|
    (grid (2 * n) 0 0 zero_le zero_le (by simp) _ k' (by simp) (by simp)).trans (mults_mono fin W ?_ ?_) <;> simp only [forall_mem_insert]
  · exact ⟨⟨_, mh, fun w => (close ..).trans (add_le_add_left le_self_add _)⟩,
      ⟨_, mg, fun w => (close _ 0 _).trans (add_le_add_left (add_le_add_left le_self_add _) _)⟩, fun f m => ⟨f, m, by simp⟩⟩
  · exact ⟨((oφ.add of).mono (le_self_add.trans le)).reached, k⟩
  · exact ⟨⟨_, mem_insert_self .., fun w => (add_zero _).trans_le (add_le_add_right (min_le_left ..) _)⟩, fun f m => ⟨f, by simp [m]⟩⟩

end SteinbergRankThree.Gauss.Fibre
