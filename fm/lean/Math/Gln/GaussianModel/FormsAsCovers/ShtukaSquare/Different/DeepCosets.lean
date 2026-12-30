import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Neighbours
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Main

noncomputable section
namespace FormsAsCovers.Blur.Different
open Grand GaussianFoundations GaussianFoundations.Galois 𝔸 Diagonal Hodge Filter
open Matrix hiding vec
open scoped Matrix.Norms.Elementwise Pointwise MatrixGroups

section
variable {q k : ℕ} [prime : Fact q.Prime]

variable (q) in
def rad (m : ℕ) : ℝ := ((q : ℝ) ^ m)⁻¹

theorem rad_pos (m) : 0 < rad q m := inv_pos.2 (pow_pos q_pos m)
theorem rad_anti : StrictAnti (rad q) := fun _ _ l => inv_strictAnti₀ (pow_pos q_pos _) (pow_lt_pow_right₀ (Nat.one_lt_cast.2 prime.out.one_lt) l)
theorem rad_lt_one {m} (p : 0 < m) : rad q m < 1 := (rad_anti p).trans_eq (by simp [rad])
theorem rad_add (m j) : ((q : ℝ) ^ 2) ^ j * rad q (m + 2 * j) = rad q m := by have := q_pos (q := q); rw [rad, rad, pow_add, pow_mul]; field_simp

theorem norm_lt_rad {X : Mat q k} {m} : ‖X‖ < rad q m ↔ ‖X‖ ≤ rad q (m + 1) := by
  rw [norm_lt_iff (rad_pos _), norm_le_iff (rad_pos _).le]
  exact forall₂_congr fun i j => by simp only [rad, ← zpow_natCast, ← _root_.zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simp

theorem norm_sub_le_of {X Y Z : Mat q k} {r} (a : ‖X - Y‖ ≤ r) (b : ‖Y - Z‖ ≤ r) : ‖X - Z‖ ≤ r := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)

variable {c : SL(k, ℚ_[q])}

theorem val_mul (g h : SL(k, ℚ_[q])) : (g * h).1 = g.1 * h.1 := rfl
theorem val_one : (1 : SL(k, ℚ_[q])).1 = 1 := rfl

theorem norm_inv_le (h : ‖c.1 - 1‖ < 1) : ‖c⁻¹.1‖ ≤ 1 := by
  have := (ultra_sub 1 _).trans (max_le_max norm_one_le (norm_mul_le c⁻¹.1 (c.1 - 1)))
  rw [mul_sub, ← val_mul, inv_mul_cancel, mul_one, val_one, sub_sub_cancel] at this
  exact (le_max_iff.1 this).elim id fun _ => by nlinarith

theorem norm_inv_mul (h : ‖c.1 - 1‖ < 1) (X : Mat q k) : ‖c⁻¹.1 * X‖ = ‖X‖ := le_antisymm (by grw [norm_mul_le, norm_inv_le h, one_mul]) <| by
  have := norm_mul_le c.1 (c⁻¹.1 * X)
  rw [← mul_assoc, ← val_mul, mul_inv_cancel, val_one, one_mul] at this
  grw [this, norm_le_one h.le, one_mul]

theorem conj_mul (g h : SL(k, ℚ_[q])) (X : Mat q k) : (g * h).1 * X * (g * h)⁻¹.1 = g.1 * (h.1 * X * h⁻¹.1) * g⁻¹.1 := by
  simp only [_root_.mul_inv_rev, val_mul, mul_assoc]

variable [NeZero k]

def step (i : (Fin k → Fin q) × (Fin k → Fin q)) : SL(k, ℚ_[q]) := ⟨_, det_shear (wall_ray 0 i.1 i.2)⟩

theorem toGL_step (i) : (step i : SL(k, ℚ_[q])).toGL = shear _ _ (wall_ray 0 i.1 i.2) := Units.ext rfl
theorem step_inv (i) : (step i : SL(k, ℚ_[q]))⁻¹.1 = (shear _ _ (wall_ray 0 i.1 i.2))⁻¹.1 := by rw [← toGL_step]; rfl

variable (q k) in
def walks : ℕ → Set SL(k, ℚ_[q])
  | 0 => {1}
  | j + 1 => .range step * walks j

theorem finite_walks (j) : (walks q k j).Finite := j.rec (Set.finite_singleton _) fun _ => (Set.finite_range _).mul

theorem norm_walk_le {j g} (m : g ∈ walks q k j) (X : Mat q k) : ‖g.1 * X * g⁻¹.1‖ ≤ (q ^ 2) ^ j * ‖X‖ := by
  induction j generalizing g with
  | zero => cases m; simp
  | succ j l =>
    obtain ⟨_, ⟨i, rfl⟩, g, m, rfl⟩ := m
    rw [conj_mul, step_inv, pow_succ' _ j, mul_assoc (_ : ℝ)]
    exact (norm_conj_le (wall_ray 0 i.1 i.2) (norm_ray ..) (norm_wall ..) _).trans (by grw [l m])

end

variable {n q a : ℕ} [HasField n] [NeZero n] [prime : Fact q.Prime] (ι : Fld n →+* ℚ_[q])

def label : SL(frank n, ℚ_[q]) →* Label n := ((embed ι).comp SpecialLinearGroup.toGL).codRestrict _ fun g => ⟨embed_mem .., absDet_embed ι g.2⟩

def cell (c : SL(frank n, ℚ_[q])) (m : ℕ) (E : Set (Label n)) : Set (Label n) := label ι '' {g | ‖g.1 - c.1‖ ≤ rad q m} * E

def exactLevelLabels (m : ℕ) (E : Set (Label n)) : Set (Label n) := label ι '' {g | ‖g.1 - 1‖ = rad q m} * E

structure IsLarge : Prop where
  clean : IsClean ι
  rank : ¬q ∣ frank n
  stretch {r : ℝ} {X : Mat q (frank n)} : Leans r X → ∃ i, Leans (q ^ 2 * r) ((step i).1 * X * (step i)⁻¹.1)
  walk {a : ℕ} {r : ℝ} {X : Mat q (frank n)} {c c' : Chain n} : a ≠ 0 → Leans r X → IsGeneric c → IsGeneric c' → ∃ i, Leans (q ^ 2 * r) ((step i).1 * X * (step i)⁻¹.1) ∧
    height a ((label ι (step i)).1 • c) ≤ 2⁻¹ * height a c ∧ height a ((label ι (step i)).1 • c') ≤ 2⁻¹ * height a c'

variable (n) in
theorem eventually_isLarge (two : 2 ≤ frank n) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]), IsLarge ι := by
  filter_upwards [eventually_card_le n two (w := 2⁻¹) (δ := 4⁻¹) (by simp) (by simp), eventually_isClean n, eventually_gt_atTop (frank n + 12)] with q halve clean big _ ι
  refine ⟨clean ι, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), fun {r X} l => ?_, fun {a r X c c'} z l h h' => ?_⟩
  · by_contra! no
    have := l.card 0 (by omega)
    rw [Finset.filter_true_of_mem fun i _ => not_le.1 fun k => no i (step_inv i ▸ l.conj (wall_ray 0 i.1 i.2) (norm_ray ..) (norm_wall ..) k)] at this
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← sq] at this
    have := Nat.le_of_mul_le_mul_right this (pow_pos (pow_pos (by omega) _) _); omega
  have few {c} (h : IsGeneric c) := halve ι a c (h.hasHeight z) h.fixed (h.anomaly _) (h.anomaly' _)
  obtain ⟨i, k⟩ := exists_of_card_le (I := Index n q) (H := ![-r, 2⁻¹ * height a c, 2⁻¹ * height a c'])
    (f := ![fun i => -‖wall 0 i.1 i.2 ⬝ᵥ X *ᵥ ray 0 i.1‖, fun i => height a (neighbour ι i • c), fun i => height a (neighbour ι i • c')]) <| by
      rw [show (Fintype.card (Fin 3) + 1 : ℝ) = 4 by norm_num]
      refine Fin.forall_fin_succ.2 ⟨(le_inv_mul_iff₀ four_pos).2 ?_, Fin.forall_fin_two.2 ⟨few h, few h'⟩⟩
      have := (Nat.mul_le_mul_right _ (show 12 ≤ q by omega)).trans (l.card 0 (by omega))
      simp only [cons_val_zero, neg_lt_neg_iff, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← sq]
      norm_cast; exact (by omega : ∀ x y : ℕ, 12 * x ≤ 3 * y → 4 * x ≤ y) _ _ this
  have e : (label ι (step i)).1 = neighbour ι i := congrArg (embed ι) (toGL_step i)
  exact ⟨i, step_inv i ▸ l.conj (wall_ray 0 i.1 i.2) (norm_ray ..) (norm_wall ..) (neg_le_neg_iff.1 (k 0)), e ▸ ⟨k 1, k 2⟩⟩

variable {ι} {c c' : Chain n}

theorem height_integral (clean : IsClean ι) {g : SL(frank n, ℚ_[q])} (x : ‖g.1‖ ≤ 1) (y : ‖g⁻¹.1‖ ≤ 1) (h : IsGeneric c) : height a ((label ι g).1 • c) = height a c := by
  have this {R : ℝ} (z : R ≠ 0) : divisor ((label ι g).1 • c) (widen R (bell n)) = divisor c (widen R (bell n)) := by
    rw [← divisor_act c (label ι g).1]; congr 1; ext v
    rw [Test.act_apply, show (label ι g).1⁻¹ = embed ι g⁻¹.toGL from (congrArg Subtype.val (map_inv (label ι) g)).symm, clean.widen_eq z v, clean.widen_eq z (_ *ᵥ v),
      rest_embed, part_embed]
    refine if_congr ⟨fun l => (norm_mulVec ..).trans (mul_le_one₀ y (norm_nonneg _) l), fun l => ?_⟩ rfl rfl
    have := (norm_mulVec g.1 (g⁻¹.1 *ᵥ _)).trans (mul_le_one₀ x (norm_nonneg _) l)
    rwa [mulVec_mulVec, ← val_mul, mul_inv_cancel, val_one, one_mulVec] at this
  exact tsum_congr fun j => by rw [h.proper.divisor_term_eq, (h.smul (label ι g).2.1).proper.divisor_term_eq, this (by positivity), this (by positivity)]

theorem IsLarge.exists_walk (large : IsLarge ι) (z : a ≠ 0) {r} {X : Mat q (frank n)} (l : Leans r X) (h : IsGeneric c) (h' : IsGeneric c') (j) :
    ∃ g ∈ walks q (frank n) j, Leans ((q ^ 2) ^ j * r) (g.1 * X * g⁻¹.1) ∧
      height a ((label ι g).1 • c) ≤ 2⁻¹ ^ j * height a c ∧ height a ((label ι g).1 • c') ≤ 2⁻¹ ^ j * height a c' := by
  induction j with
  | zero => exact ⟨1, rfl, by simpa⟩
  | succ j k =>
    obtain ⟨g, m, l, x, y⟩ := k
    obtain ⟨i, l, u, v⟩ := large.walk z l (h.smul (label ι g).2.1) (h'.smul (label ι g).2.1)
    refine ⟨step i * g, Set.mul_mem_mul ⟨i, rfl⟩ m, by rwa [conj_mul, pow_succ' _ j, mul_assoc (_ : ℝ)], ?_⟩
    rw [map_mul, Subgroup.coe_mul, mul_smul, mul_smul, pow_succ]
    constructor <;> linarith

variable {L : Lin} [World L] [Arith L] {S : Square L n} {θ : ℝ} {E : Set (Label n)} {m : ℕ} {𝔾 : Subgroup (Label n)}

theorem IsLarge.meets (large : IsLarge ι) (z : a ≠ 0) (pos : 0 < m) (comm : ∀ x ∈ E, ∀ g, Commute x (label ι g)) (steps : ∀ i, label ι (step i) ∈ 𝔾)
    (sep : S.Separates 𝔾 a θ (cell ι 1 (m + 1) E) (exactLevelLabels ι m E)) :
    ∀ᶠ C in atTop, ∀ (j : ℕ) (b b' : SL(frank n, ℚ_[q])), label ι b ∈ 𝔾 → ‖b.1 - 1‖ < 1 → ‖b'.1 - b.1‖ = rad q (m + 2 * j) →
      S.Meets θ C (C * 2⁻¹ ^ j) (cell ι b (m + 2 * j + 1) E) (cell ι b' (m + 2 * j + 1) E) := sep.mono fun C sep j b b' mem near far => by
  have diff (u v : SL(frank n, ℚ_[q])) : ‖(b⁻¹ * u).1 - (b⁻¹ * v).1‖ = ‖u.1 - v.1‖ := by rw [← norm_inv_mul near (u.1 - v.1), mul_sub]; rfl
  rw [← diff, inv_mul_cancel, val_one] at far
  have leans := far ▸ leans_of_det large.rank (b⁻¹ * b').2 (far ▸ rad_pos _) (far ▸ rad_lt_one (by omega))
  have conj (g u v : SL(frank n, ℚ_[q])) : (g * u * g⁻¹).1 - (g * v * g⁻¹).1 = g.1 * (u.1 - v.1) * g⁻¹.1 := by rw [mul_sub, sub_mul]; rfl
  refine sep _ ⟨by positivity, pow_le_one₀ (by simp) (by norm_num)⟩ _ _
    ((fun g => (label ι (b * g⁻¹), label ι g⁻¹)) '' {g ∈ walks q _ j | ‖g.1 * ((b⁻¹ * b').1 - 1) * g⁻¹.1‖ = rad q m}) (((finite_walks j).sep _).image _) ?_ ?_ ?_ fun c c' h h' => ?_
  · have this {r} {X : Mat q (frank n)} (l : Leans r X) (j) : ∃ g ∈ walks q (frank n) j, Leans ((q ^ 2) ^ j * r) (g.1 * X * g⁻¹.1) := by
      induction j with
      | zero => exact ⟨1, rfl, by simpa⟩
      | succ j k =>
        obtain ⟨g, m, l⟩ := k; obtain ⟨i, l⟩ := large.stretch l
        exact ⟨step i * g, Set.mul_mem_mul ⟨i, rfl⟩ m, by rwa [conj_mul, pow_succ' _ j, mul_assoc (_ : ℝ)]⟩
    obtain ⟨g, w, l⟩ := this leans j
    exact ⟨_, g, ⟨w, l.norm.trans (rad_add ..)⟩, rfl⟩
  · have this (j) : walks q (frank n) j ⊆ 𝔾.comap (label ι) :=
      j.rec (Set.singleton_subset_iff.2 (one_mem _)) fun _ k => Set.mul_subset_iff.2 (Set.forall_mem_range.2 fun i _ w => (𝔾.comap (label ι)).mul_mem (steps i) (k w))
    rintro _ ⟨g, ⟨w, -⟩, rfl⟩
    exact ⟨(𝔾.comap (label ι)).mul_mem mem (inv_mem (this j w)), (𝔾.comap (label ι)).inv_mem (this j w)⟩
  · rintro _ ⟨g, ⟨w, e⟩, rfl⟩
    have move (u) {x} (k : x ∈ E) : label ι (g * (b⁻¹ * u) * g⁻¹) * x = (label ι (b * g⁻¹))⁻¹ * (label ι u * x) * label ι g⁻¹ := by
      simp only [mul_assoc, (comm x k _).eq]; simp [mul_assoc]
    have small {u v : SL(frank n, ℚ_[q])} (l : ‖u.1 - v.1‖ ≤ rad q (m + 2 * j + 1)) : ‖(g * (b⁻¹ * u) * g⁻¹).1 - (g * (b⁻¹ * v) * g⁻¹).1‖ ≤ rad q (m + 1) := by
      grw [conj, norm_walk_le w, diff, l, add_right_comm, rad_add]
    constructor <;> rintro _ ⟨_, ⟨u, l, rfl⟩, x, k, rfl⟩ <;> refine ⟨_, ⟨_, ?_, rfl⟩, x, k, move u k⟩
    · have := small l
      rwa [inv_mul_cancel, mul_one, mul_inv_cancel] at this
    · rw [← val_one, ← conj, mul_one, mul_inv_cancel, val_one] at e
      have lt := (norm_lt_rad.2 (small l)).trans_eq e.symm
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne
      rwa [sub_add_sub_cancel, max_eq_right lt.le, e] at this
  · obtain ⟨g, w, l, x, y⟩ := large.exists_walk z leans (h.smul (label ι b⁻¹).2.1) h' j
    rw [height_integral large.clean (norm_inv_le near) (by rw [inv_inv]; exact norm_le_one near.le) h] at x
    exact ⟨_, ⟨g, ⟨w, l.norm.trans (rad_add ..)⟩, rfl⟩, by simpa [mul_smul] using x, by simpa using y⟩

end FormsAsCovers.Blur.Different
