import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.TestFunctions
import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.FamilyDerivativeBounds

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.Limit Finset Matrix Filter Topology

abbrev Arr (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ} {r H H' : ℝ} {g t u : Mat n} {j k : Fin n}

theorem det_unipotent {K : Type*} [CommRing K] {u : Matrix (Fin n) (Fin n) K} (h : IsUnipotent u) : u.det = 1 := by simp [det_of_isUpperTriangular h.1, h.2]

theorem abs_mul_le (a : ∀ k j, |g k j| ≤ H) (b : ∀ k j, |t k j| ≤ H') (k j) : |(g * t) k j| ≤ n * (H * H') :=
  (norm_sum_le_of_le univ fun l _ => norm_mul_le_of_le (α := ℝ) (a k l) (b l j)).trans (by simp)

theorem small_mul {g t : GL (Fin n) ℝ} (a : IsSmall H g) (b : IsSmall H' t) : IsSmall (n * (H * H')) (g * t) := fun k j =>
  ⟨abs_mul_le (a · · |>.1) (b · · |>.1) k j, mul_comm H' H ▸ abs_mul_le (b · · |>.2) (a · · |>.2) k j⟩

theorem small_mono {g : GL (Fin n) ℝ} (a : IsSmall H g) (l : H ≤ H') : IsSmall H' g := fun k j => (a k j).imp (·.trans l) (·.trans l)

theorem abs_one_le : |(1 : Mat n) k j| ≤ 1 := by rw [one_apply]; split_ifs <;> simp

def Within (r : ℝ) (t : Mat n) : Prop := ∀ k j, |t k j - (1 : Mat n) k j| ≤ r

variable (n) in
def gap : ℝ := (32 * (n + 1))⁻¹

theorem gap_pos : 0 < gap n := by unfold gap; positivity
theorem gap_le : gap n ≤ 32⁻¹ := by unfold gap; gcongr; simp

namespace Within
variable (h : Within (2 * (8 * gap n)) t)
include h

theorem le (x) : ‖t *ᵥ x - x‖ ≤ ‖x‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
  nth_rw 2 [← one_mulVec x]
  rw [← sub_mulVec]
  refine (norm_sum_le_of_le univ fun l _ => norm_mul_le_of_le (α := ℝ) (h k l) (norm_le_pi_norm x l)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, gap]; field_simp; linarith [norm_nonneg x]

theorem abs_le (k j) : |t k j| ≤ 2 := by linarith [h k j, gap_le (n := n), abs_one_le (k := k) (j := j), abs_sub_abs_le_abs_sub (t k j) ((1 : Mat n) k j)]

theorem half_le (k) : 1 / 2 ≤ t k k := by linarith [_root_.abs_le.1 (h k k), gap_le (n := n), one_apply_eq (α := ℝ) k]

theorem val_unit : (unit t).1 = t := Sample.val_unit <| det_ne_of_injective <| (injective_iff_map_eq_zero t.mulVecLin).2 fun x (e : t *ᵥ x = 0) =>
  norm_le_zero_iff.1 (by have := h.le x; rw [e, zero_sub, norm_neg] at this; linarith)

theorem small : IsSmall 2 (unit t) := fun k j => ⟨h.val_unit.symm ▸ h.abs_le k j, by
  have e : t *ᵥ ((unit t)⁻¹.1 *ᵥ Pi.single j 1) = Pi.single j 1 := by rw [mulVec_mulVec, Units.mul_inv_of_eq h.val_unit, one_mulVec]
  have := (norm_sub_norm_le ..).trans ((norm_sub_rev ..).trans_le (h.le ((unit t)⁻¹.1 *ᵥ Pi.single j 1)))
  rw [e, Pi.norm_single, norm_one, mulVec_single_one] at this
  exact (norm_le_pi_norm ((unit t)⁻¹.1.col j) k).trans (by linarith)⟩

end Within

def matrixTentFunction (r : ℝ) (t : Mat n) : ℝ := ∏ k, ∏ j, bump ((4 * r)⁻¹ * (t k j - (1 : Mat n) k j))

theorem matrixTentFunction_eq_one (p : 0 < r) (h : Within r t) : matrixTentFunction r t = 1 := prod_eq_one fun k _ => prod_eq_one fun j _ => bump_one <| by
  grw [abs_mul, h k j, abs_of_pos (by positivity)]; field_simp; rfl

theorem within_two_mul_of_tent_ne_zero (p : 0 < r) (h : matrixTentFunction r t ≠ 0) : Within (2 * r) t := fun k j => by
  have := abs_le_of_bump (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 h k (mem_univ _)) j (mem_univ _))
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this; linarith

def minors (t : Mat n) : Mat n := .of fun k j => Matrix.det (.of fun i l => if l ≤ j then t (if i = j then k else i) l else (1 : Mat n) i l)

def lead (g : Mat n) (j : ℕ) : ℝ := ∏ i : Fin n, if i < j then g i i else 1

theorem minors_mul (un : IsUnipotent u) : minors (t * u) = minors t := by
  ext k j
  simp only [minors, of_apply]
  have : IsUnipotent (.of fun i l => if l ≤ j then u i l else (1 : Mat n) i l) := ⟨fun i l (a : l < i) => by simp [un.1 a, a.ne'], by simp [un.2]⟩
  conv_rhs => rw [← mul_one (Matrix.det _), ← det_unipotent this, ← det_mul]
  congr 1; ext i l
  by_cases a : l ≤ j; swap
  · simp [mul_apply, a, one_apply (j := l)]
  simp only [of_apply, mul_apply, a, ↓reduceIte]
  exact sum_congr rfl fun m _ => by obtain b | b := le_or_gt m l; exacts [by simp [b.trans a], by simp [un.1 b]]

theorem minors_eq (h : ∀ i l, i < j → i < l → g i l = 0) : minors g k j = lead g j * g k j := by
  rw [minors, of_apply, det_of_isLowerTriangular _ fun i l (a : i < l) => by simp only [of_apply, one_apply]; grind, lead,
    ← Fintype.prod_ite_eq' j (g k), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by simp only [of_apply, one_apply]; grind

theorem exists_lower (h : ∀ j, minors t j j ≠ 0) : ∃ g u, Lower g ∧ IsUnipotent u ∧ g * u = t := by
  suffices ∀ l ≤ n, ∃ g u : Mat n, (∀ k j : Fin n, k < l → k < j → g k j = 0) ∧ IsUnipotent u ∧ g * u = t from
    (this n le_rfl).imp fun _ => .imp fun _ => .imp_left fun h k j => h k j k.2
  intro i lt
  induction i with
  | zero => exact ⟨t, 1, by simp, ⟨blockTriangular_one, by simp⟩, mul_one t⟩
  | succ i ih =>
    obtain ⟨g, u, z, un, rfl⟩ := ih (by omega)
    let l : Fin n := ⟨i, lt⟩
    have dia : g l l ≠ 0 := fun e => h l (by rw [minors_mul un, minors_eq (j := l) z, e, mul_zero])
    let r j := if l < j then g l j / g l l else 0
    refine ⟨.of fun k j => g k j - g k l * r j, (1 + .of fun k j => if k = l then r j else 0) * u, fun k j a o => ?_, unipotent_mul ⟨fun k j a => ?_, ?_⟩ un, ?_⟩
    · obtain rfl | a := (show k ≤ l from Nat.le_of_lt_succ a).eq_or_lt
      · simp [r, o, mul_div_cancel₀ _ dia]
      simp [z k j a o, z k l a a]
    · simp only [Matrix.add_apply, one_apply, of_apply, id, r] at *; grind
    · simp +contextual [r]
    rw [← mul_assoc, mul_add, mul_one]; congr 1; ext k j; simp [mul_apply, show r l = 0 by simp [r]]

theorem exists_within (h : Within (2 * gap n) (minors t)) : ∃ g u, Lower g ∧ Within (8 * gap n) g ∧ IsUnipotent u ∧ g * u = t := by
  have p := gap_pos (n := n)
  have q := gap_le (n := n)
  obtain ⟨g, u, low, un, rfl⟩ := exists_lower (t := t) fun j e => by linarith [abs_le.1 (h j j), one_apply_eq (α := ℝ) j]
  simp only [Within, minors_mul un, minors_eq fun i l _ => low i l] at h
  refine ⟨g, u, low, fun k j => ?_, un, rfl⟩
  have a : |lead g j - 1| ≤ 2 * gap n := by
    obtain ⟨_ | j, l⟩ := j
    · simpa [lead] using p.le
    convert h ⟨j, by omega⟩ ⟨j, by omega⟩ using 3
    · rw [lead, lead, ← Fintype.prod_ite_eq' _ fun i => g i i, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by grind
    simp
  have b := h k j
  rw [abs_le] at a b ⊢
  rw [one_apply] at b ⊢
  split_ifs at b ⊢ <;> constructor <;> by_contra! <;> nlinarith

variable (n) in
theorem exists_radius : ∃ r > 0, ∀ t : Mat n, Within r t → Within (gap n) (minors t) := by
  have : ∀ᶠ t : Arr n in 𝓝 (of.symm 1), Within (gap n) (minors (.of t)) := eventually_all.2 fun k => eventually_all.2 fun j =>
    (Continuous.tendsto' (((continuous_matrix fun i l => by simp only [of_apply]; split_ifs <;> fun_prop).matrix_det.fun_sub continuous_const).abs) _ 0
      (by change |minors 1 k j - _| = 0; rw [minors_eq (g := 1) fun _ _ _ l => one_apply_ne l.ne]; simp [lead])).eventually_le_const gap_pos
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  exact ⟨r, p, fun t l => h (x := of.symm t) ((dist_pi_le_iff p.le).2 fun k => (dist_pi_le_iff p.le).2 (l k))⟩

variable (n) in
def cube (D : ℝ) : Finset (Fin n → Fin n → ℤ) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc (-⌈D⌉₊ : ℤ) ⌈D⌉₊

theorem mem_cube {D : ℝ} {A : Fin n → Fin n → ℤ} (h : ∀ k j, |(A k j : ℝ)| ≤ D) : A ∈ cube n D :=
  Fintype.mem_piFinset.2 fun k => Fintype.mem_piFinset.2 fun j => mem_Icc.2 (abs_le.1 (mod_cast (h k j).trans (Nat.le_ceil D)))

theorem bounded_cube {ι : Type} {R D : ι → ℝ} (b : Bounded R D) : Bounded R fun i => (#(cube n (D i)) : ℝ) := by
  have e (m : ℕ) : #(Icc (-m : ℤ) m) = 2 * m + 1 := by simp; omega
  simp only [cube, Fintype.card_piFinset_const, e]; push_cast; bounded

attribute [irreducible] cube

variable (n) in
theorem exists_net (one : 1 ≤ H) (p : 0 < r) : ∃ τ : ℕ → GL (Fin n) ℝ, (∀ b, IsSmall H (τ b)) ∧
    ∀ g, IsSmall H g → ∃ b < #(cube n ((n + 1) * H / r * H + 1)), Within r ((τ b)⁻¹.1 * g.1) := by
  set L := (n + 1) * H / r
  have l : 0 < L := by positivity
  have (z : Fin n → Fin n → ℤ) : ∃ τ : GL (Fin n) ℝ, IsSmall H τ ∧ ∀ g, IsSmall H g → (∀ k j, ⌊L * g.1 k j⌋ = z k j) → ∀ k j, ⌊L * τ.1 k j⌋ = z k j := by
    by_cases h : ∃ g, IsSmall H g ∧ ∀ k j, ⌊L * g.1 k j⌋ = z k j
    · exact h.imp fun _ h => ⟨h.1, fun _ _ _ => h.2⟩
    exact ⟨1, fun _ _ => ⟨abs_one_le.trans one, abs_one_le.trans one⟩, fun g a b => (h ⟨g, a, b⟩).elim⟩
  choose τ small near using this
  refine ⟨fun b => τ ((cube n (L * H + 1)).toList.getD b 0), fun _ => small _, fun g s => ?_⟩
  obtain ⟨b, lt, e⟩ := List.getElem_of_mem <| mem_toList.2 <| mem_cube (D := L * H + 1) (A := fun k j => ⌊L * g.1 k j⌋) fun k j => by
    have := abs_le.1 (s k j).1
    exact abs_le.2 ⟨by nlinarith [Int.lt_floor_add_one (L * g.1 k j)], by nlinarith [Int.floor_le (L * g.1 k j)]⟩
  refine ⟨b, by simpa using lt, fun k j => ?_⟩
  simp only [List.getD_eq_getElem _ _ lt, e]
  rw [← (τ _).inv_mul, ← Matrix.sub_apply, ← mul_sub]
  refine (abs_mul_le (H' := 1 / L) (small _ · · |>.2) (fun k j => (le_div_iff₀' l).2 ?_) k j).trans (by unfold L; field_simp; simp)
  simpa [← mul_sub, abs_of_pos l] using (Int.abs_sub_lt_one_of_floor_eq_floor (near _ g s (fun _ _ => rfl) k j).symm).le

variable (τ : ℕ → GL (Fin n) ℝ) (b : ℕ)

def total (t : Mat n) : ℝ := ∑ a ∈ range b, matrixTentFunction (gap n) (minors ((τ a)⁻¹.1 * t))

def share (t : Mat n) : ℝ := bump (total τ b t) - bump (total τ (b + 1) t)

def leads (g : Mat n) : ℝ := ∏ j : Fin n, lead g j

def piece (f : Mat n → ℂ) (g : Arr n) : ℂ := (matrixTentFunction (8 * gap n) (.of g) * share τ b ((τ b).1 * .of g) * leads (.of g) : ℝ) * f ((τ b).1 * .of g)

variable {τ b}

theorem share_mul (un : IsUnipotent u) : share τ b (t * u) = share τ b t := by simp only [share, total, ← mul_assoc, minors_mul un]

theorem sum_share : ∑ a ∈ range b, share τ a t = 1 - bump (total τ b t) :=
  (sum_range_sub' (fun a => bump (total τ a t)) b).trans (by rw [bump_one (by simp [total])])

theorem exists_of_share (h : share τ b t ≠ 0) : ∃ g u, Lower g ∧ Within (8 * gap n) g ∧ IsUnipotent u ∧ g * u = (τ b)⁻¹.1 * t :=
  exists_within (within_two_mul_of_tent_ne_zero gap_pos fun e => h (by simp only [share, total, sum_range_succ, e, add_zero, sub_self]))

theorem mild_piece {ι : Type} {R H : ι → ℝ} {τ : ι → ℕ → GL (Fin n) ℝ} {b : ι → ℕ} {f : ι → Mat n → ℂ} (high : Bounded R H) (few : Bounded R fun i => (b i : ℝ))
    (small : ∀ i a, IsSmall (H i) (τ i a)) (mild : ∀ t : ι → GL (Fin n) ℝ, Mild R (fun i (X : Arr n) => f i ((1 + .of X) * (t i).1)) fun _ => 0) (g) :
    Mild R (fun i => piece (τ i) (b i) (f i)) g := by
  have p : 0 < 8 * gap n := by linarith [gap_pos (n := n)]
  refine .of_support (fun i => Within (2 * (8 * gap n)) (.of (g i))) ?_ fun i no => ?_; swap
  · obtain ⟨k, j, l⟩ : ∃ k j, 2 * (8 * gap n) < |g i k j - (1 : Mat n) k j| := by simpa [Within] using no
    filter_upwards [(Continuous.tendsto (f := fun g : Arr n => |g k j - (1 : Mat n) k j|) (by fun_prop) (g i)).eventually_const_lt l] with x l
    simp [piece, of_not_not fun h => l.not_ge (within_two_mul_of_tent_ne_zero (t := .of x) p h k j)]
  have left {κ : Type} {R H : κ → ℝ} {A : κ → Mat n} {t : κ → Arr n → Mat n} {x} (b : Bounded R H) (le : ∀ i k j, |A i k j| ≤ H i)
      (h : ∀ k j, Mild R (t · · k j) x) (k j) : Mild R (fun i y => (A i * t i y) k j) x := .sum fun l => .mul (.const (b.of_abs_le fun i => le i k l)) (h l j)
  have top {κ : Type} {R : κ → ℝ} {t : κ → Arr n → Mat n} {x} (r) (h : ∀ k j, Mild R (t · · k j) x) : Mild R (fun i y => matrixTentFunction r (t i y)) x :=
    .prod (fun k => .prod (fun j => .bump (.mul (.const (.const _)) ((h k j).sub (.const (.const _))))) _) _
  have minor {κ : Type} {R : κ → ℝ} {t : κ → Arr n → Mat n} {x} (h : ∀ k j, Mild R (t · · k j) x) (k j) : Mild R (fun i y => minors (t i y) k j) x := by
    simp only [minors, of_apply, det_apply']
    exact .sum fun σ => .mul (.const (.const _)) (.prod (fun l => by split_ifs; exacts [h _ _, h _ _, .const (.const _)]) _)
  let κ := {i // Within (2 * (8 * gap n)) (.of (g i))}
  have id (k j) : Mild (fun i : κ => R i) (fun _ y => of y k j) (g ·) := by
    simpa using Mild.affine (R := fun i : κ => R i) (x := (g ·)) (a := 0) (.const ((.proj j : (Fin n → ℝ) →L[ℝ] ℝ) ∘L (.proj k : Arr n →L[ℝ] _)))
      (.of_le_const 2 fun i => by simpa using i.2.abs_le k j)
  have moved := left (t := fun _ => of) (high.comp (Subtype.val : κ → ι)) (fun i k j => (small i (b i) k j).1) id
  have tot {c : κ → ℕ} (h : Bounded (fun i : κ => R i) fun i => (c i : ℝ)) : Mild (fun i : κ => R i) (fun i y => total (τ i) (c i) ((τ i (b i)).1 * .of y)) (g ·) :=
    .sum_finset (by simpa) (top _ (minor (left (high.comp _) (fun x k j => (small _ _ k j).2) fun k j => (moved k j).reindex Prod.fst)))
  refine .mul (.map (((top _ id).mul ((tot (few.comp _)).bump.sub (tot (by push_cast; exact (few.comp _).add (.const _))).bump)).mul
    (.prod (fun j => .prod (fun k => ?_) _) _)) Complex.ofRealCLM) ?_
  · split_ifs; exacts [id k k, .const (.const _)]
  let t i := τ i (b i) * unit (.of (g i))
  have pi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : κ → Arr n → Fin n → F} (h : ∀ k, Mild (fun i : κ => R i) (v · · k) (g ·)) :
      Mild (fun i : κ => R i) v (g ·) := (Mild.sum fun k => (h k).map (.single ℝ (fun _ => F) k)).congr fun _ _ => univ_sum_single _
  refine (Mild.comp (g := fun (i : κ) (X : Arr n) => f i ((1 + .of X) * (t i).1)) (f := fun (i : κ) (y : Arr n) => of.symm ((τ i (b i)).1 * .of y * (t i)⁻¹.1 - 1)) ?_
    (pi fun k => pi fun j => .sub (.sum fun l => (moved k l).mul (.const ?_)) (.const (.const _)))).congr fun i y => ?_
  · convert (mild t).reindex (Subtype.val : κ → ι) with i
    rw [Units.mul_inv_of_eq (by rw [Units.val_mul, i.2.val_unit]), sub_self]; rfl
  · exact ((Bounded.const (n : ℝ)).mul ((high.comp (Subtype.val : κ → ι)).mul (.const 2))).of_abs_le fun i => (small_mul (small i (b i)) i.2.small l j).2
  rw [Equiv.apply_symm_apply, add_sub_cancel, Units.inv_mul_cancel_right]

end GaussianTensorProducts.Cycle.Sample
