import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Panels

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise
open Function Set Filter Hs

variable [Datum]

namespace Vertex

structure HasOrders (θ : Hs → Cl) (m : Vertex → ℤ) : Prop where
  isFn : IsFn ⊥ θ
  isInv : IsInv ⊥ θ
  nnnorm (z) : ‖θ z‖₊ = (ℓ : ℝ≥0) ^ (-affine (m ·) z)

theorem logb_padic {c : ℚ_[ℓ]} (n : c ≠ 0) : Real.logb ℓ ‖c‖ = -c.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation n, ← Real.rpow_intCast, Real.logb_rpow real_pos one_lt_real.ne', Int.cast_neg]

namespace HasOrders
variable {θ η : Hs → Cl} {m n : Vertex → ℤ}

theorem ne_zero (h : HasOrders θ m) (z) : θ z ≠ 0 := nnnorm_pos.1 (h.nnnorm z ▸ NNReal.rpow_pos ell_pos)

theorem logb (h : HasOrders θ m) (z) : Real.logb ℓ ‖θ z‖ = -affine (m ·) z := by
  rw [← coe_nnnorm, h.nnnorm, NNReal.coe_rpow]; exact Real.logb_rpow real_pos one_lt_real.ne'

theorem of_logb (a : IsFn ⊥ θ) (b : IsInv ⊥ θ) (n : ∀ z, θ z ≠ 0) (e : ∀ z, Real.logb ℓ ‖θ z‖ = -affine (m ·) z) : HasOrders θ m :=
  ⟨a, b, fun z => NNReal.eq (by simp [← e, Real.rpow_logb real_pos one_lt_real.ne', n])⟩

theorem const {c : ℚ_[ℓ]} (n : c ≠ 0) : HasOrders (fun _ => algebraMap _ Cl c) fun _ => c.valuation :=
  of_logb (by is_fn) (by is_fn) (by simp [n]) (by simp [logb_padic n])

theorem one : HasOrders 1 0 := by simpa using! const one_ne_zero

theorem mul (a : HasOrders θ m) (b : HasOrders η n) : HasOrders (θ * η) (m + n) :=
  ⟨a.isFn.mul b.isFn, a.isInv.mul b.isInv, fun z => by
    rw [Pi.mul_apply, nnnorm_mul, a.nnnorm, b.nnnorm, ← NNReal.rpow_add ell_pos.ne', ← neg_add, ← affine_add]; simp [Pi.add_def]⟩

theorem inv (a : HasOrders θ m) : HasOrders θ⁻¹ (-m) :=
  ⟨a.isInv, .inv a.isFn, fun z => by rw [Pi.inv_apply, nnnorm_inv, a.nnnorm, ← NNReal.rpow_neg, ← affine_neg]; simp [Pi.neg_def]⟩

theorem pow (a : HasOrders θ m) (k : ℕ) : HasOrders (θ ^ k) (k • m) := by
  induction k with
  | zero => simpa using one
  | succ k h => rw [pow_succ, succ_nsmul]; exact h.mul a

theorem prod {α : Type*} {F : Finset α} {θ : α → Hs → Cl} {m : α → Vertex → ℤ} (h : ∀ i ∈ F, HasOrders (θ i) (m i)) :
    HasOrders (∏ i ∈ F, θ i) (∑ i ∈ F, m i) := by
  induction F using Finset.cons_induction with
  | empty => exact one
  | cons i F _ k => rw [Finset.prod_cons, Finset.sum_cons]; exact (h i (by simp)).mul (k fun j m => h j (by simp [m]))

theorem comp_smul {θ m} (h : HasOrders θ m) (γ : GL (Fin 3) ℚ_[ℓ]) : HasOrders (fun z => θ (γ • z)) fun v => m (γ • v) :=
  ⟨h.isFn.comp (by is_fn), IsFn.comp (g := fun z => (θ z)⁻¹) h.isInv (by is_fn), fun z => by rw [h.nnnorm, affine_smul]⟩

theorem congr (h : HasOrders θ m) (e : ∀ z, θ z = η z) : HasOrders η m := funext e ▸ h

theorem logb_smul_pt (h : HasOrders θ m) (γ : GL (Fin 3) ℚ_[ℓ]) (v) : Real.logb ℓ ‖θ (γ • pt v)‖ = -m (γ • v) := by
  rw [h.logb, affine_smul, affine_pt]

end HasOrders

def divisors : AddSubgroup (Vertex → ℤ) where
  carrier := {m | ∃ θ, HasOrders θ m}
  zero_mem' := ⟨_, .one⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  neg_mem' := fun ⟨_, a⟩ => ⟨_, a.inv⟩

variable {u v w : Vertex} {z : Hs} (γ : GL (Fin 3) ℚ_[ℓ]) {S : Set Vertex}

theorem const_mem_divisors (c : ℤ) : (fun _ => c) ∈ divisors :=
  ⟨_, by simpa using HasOrders.const (zpow_ne_zero c (NeZero.ne (ℓ : ℚ_[ℓ])))⟩

theorem comp_smul_mem_divisors {d} : d ∈ divisors → (fun v => d (γ • v)) ∈ divisors | ⟨_, h⟩ => ⟨_, h.comp_smul γ⟩

theorem exists_hasOrders_form {a} (h : a ≠ 0) : ∃ m, HasOrders (·.form a) m := by
  choose c e using fun v => (isVertex_pt v).exists_nnnorm a
  refine ⟨fun v => (c v).valuation, .of_logb (by is_fn) (by is_fn) (by simp [h]) fun z => ?_⟩
  rw [← affine_form, ← affine_neg]
  refine affine_congr fun v _ => ?_
  rw [← coe_nnnorm, e]; exact logb_padic (nnnorm_ne_zero_iff.1 (by rw [← e]; simpa))

theorem exists_hasOrders_logForm : ∃ m, HasOrders (logForm γ) m := by
  choose m h using fun i => exists_hasOrders_form (row_ne_zero γ i)
  exact ⟨_, ((HasOrders.const γ.det_ne_zero).mul (.prod (F := .univ) fun i _ => (h i).inv)).congr fun z => by simp [logForm]⟩

theorem exists_hasOrders_peak : ∃ m, HasOrders (slash 2 γ peak) m := by
  obtain ⟨δ, e⟩ := exists_bump_eq peak_unit
  choose m h using exists_hasOrders_logForm
  refine ⟨_, by is_fn, by is_fn, fun z => .trans ?_ (((h (1 * γ)).mul (h (δ * γ))).nnnorm z)⟩
  rw [← slash_logForm, ← slash_logForm, slash_mul_slash]; simp only [slash, nnnorm_mul, peak_eq, e, Pi.mul_apply]

theorem exists_canon_eq : ∃ m : Vertex → ℤ, ∀ z, canon z = (ℓ : ℝ≥0) ^ (-affine (m ·) z) := by
  choose m h using exists_hasOrders_logForm
  choose γ e using fun v => exists_logForm_eq (pt v)
  refine ⟨fun v => m (γ v) v, fun z => ?_⟩
  obtain ⟨s, c⟩ := exists_inv_smul_mem z
  rw [← (orth_smul _).1 (orth_of_mem c), (h _).nnnorm, affine_congr fun v n => ?_]
  obtain ⟨k, rfl⟩ := support_hat_subset c n
  simpa [(h _).logb] using congrArg (fun x : ℝ≥0 => Real.logb ℓ x) (((orth_smul _).1 (orth_of_mem (pt_corner_mem s k))).trans (e _).symm)

theorem exists_spread_eq (v R) : ∃ F : Finset (Hs → Cl), (∀ θ ∈ F, ∃ m, HasOrders θ m) ∧ EqOn (maxNorm F) (spread (pt v)) (region Hs R) := by
  classical
  obtain ⟨Q, q⟩ := exists_region (pt v)
  obtain ⟨S, f, h⟩ := exists_finite_rows (R ⊔ Q)
  choose c e using (isVertex_pt v).exists_nnnorm
  let θ (a) (z : Hs) := z.form a * (algebraMap _ Cl (c a))⁻¹
  have o {a} (n : a ≠ 0) : ∃ m, HasOrders (θ a) m :=
    let ⟨_, h⟩ := exists_hasOrders_form n; ⟨_, h.mul (HasOrders.const (nnnorm_ne_zero_iff.1 (by rw [← e]; simpa))).inv⟩
  have e (a z) : ‖θ a z‖₊ = ‖z.form a‖₊ / ‖(pt v).form a‖₊ := by simp [θ, e, div_eq_mul_inv]
  let T := f.toFinset.erase 0
  refine ⟨Finset.image₂ (fun a b => (θ a)⁻¹ * θ b) T T, Finset.forall_mem_image₂.2 fun a m b n => ?_, fun z m => le_antisymm ?_ ?_⟩
  · exact ⟨_, (o (Finset.ne_of_mem_erase m)).choose_spec.inv.mul (o (Finset.ne_of_mem_erase n)).choose_spec⟩
  · exact Finset.sup_le (Finset.forall_mem_image₂.2 fun a _ b _ => by simpa [e] using le_spread (pt v) z a b)
  have k {a} (n : a ≠ 0) : ∃ b ∈ T, ‖θ b z‖₊ = ‖θ a z‖₊ := by
    obtain ⟨c, n, u⟩ := exists_norm_smul n
    obtain ⟨b, s, k⟩ := h _ u
    have p := k z (region_mono le_sup_left m)
    refine ⟨b, Finset.mem_erase.2 ⟨by rintro rfl; simp_all, by simpa⟩, ?_⟩
    simp [e, ← p, ← k _ (region_mono le_sup_right q), nnnorm_smul, mul_div_mul_left, n]
  refine NNReal.iSup_mul_iSup_le fun a b => ?_
  rcases eq_or_ne a 0 with rfl | p
  · simp
  rcases eq_or_ne b 0 with rfl | q
  · simp
  obtain ⟨⟨a, i, p⟩, b, j, q⟩ := And.intro (k p) (k q)
  refine Finset.le_sup_of_le (Finset.mem_image₂_of_mem i j) ?_
  simp only [Pi.mul_apply, Pi.inv_apply, nnnorm_mul, nnnorm_inv, p, q]; simp [e]

theorem logb_vec_corner (k) : Real.logb ℓ ‖(pt (corner 1 k)).vec 0‖ = -(![0, 1, 1] k : ℤ) ∧
    Real.logb ℓ ‖(pt (corner 1 k)).vec 1‖ = -(![0, 0, 1] k : ℤ) := by
  have h := hat_corner (z := pt (corner 1 k)) (by simpa using pt_corner_mem 1 k)
  simp only [hat_pt, (corner_injective 1).eq_iff] at h
  have a := h 0
  have b := h 2
  fin_cases k <;> simp [-Real.logb_eq_zero] at a b ⊢ <;> constructor <;> linarith

theorem exists_corner_divisor (s) : ∃ d ∈ divisors, d (corner s 0) = 0 ∧ d (corner s 2) = 1 ∧
    ∀ w, IsChamber (corner s 2) (corner s 0) w → d w = if w = corner s 1 then 1 else 0 := by
  obtain ⟨d, h⟩ := exists_hasOrders_form (a := Pi.single 0 1) (by simp)
  have a (k) : d (corner 1 k) = ![0, 1, 1] k := by simpa [(logb_vec_corner k).1] using (h.logb (pt (corner 1 k))).symm
  refine ⟨_, comp_smul_mem_divisors s⁻¹ ⟨_, h⟩, by simp [smul_corner, a], by simp [smul_corner, a], fun w c => ?_⟩
  obtain ⟨_ | i, rfl⟩ := isChamber_standard_panel_iff.1 c
  · simp [smul_corner, a]
  have e (z : Hs) : (side (some i) • z).vec 0 = z.vec 1 := by simp [vec_smul, factor, form_apply, val_side, Fin.sum_univ_three]
  rw [ite_eq_right (by simpa using (corner_side_injective s).ne (Option.some_ne_none i))]
  simpa [e, (logb_vec_corner 1).2, smul_corner] using h.logb_smul_pt (side (some i)) (corner 1 1)

theorem exists_side_divisor (s i) : ∃ d ∈ divisors, d (corner s 0) = 0 ∧ d (corner s 2) = 1 ∧
    ∀ j, d (corner (s * side j) 1) = if j = i then 1 else 0 := by
  simpa [isChamber_standard_panel_iff, (corner_side_injective s).eq_iff] using exists_corner_divisor (s * side i)

theorem IsSimplex.exists_divisor (h : IsSimplex S) (m : Vertex → ℤ) : ∃ d ∈ divisors, EqOn d m S := by
  obtain ⟨s, l⟩ := h
  choose d p a b c using exists_side_divisor s
  have c (i) := c i none
  simp only [side_none, mul_one] at c
  refine ⟨_, add_mem (const_mem_divisors (m (corner s 0))) (add_mem (zsmul_mem (p none) (m (corner s 1) - m (corner s 0)))
    (zsmul_mem (p (some 0)) (m (corner s 2) - m (corner s 1)))), fun v h => ?_⟩
  obtain ⟨k, rfl⟩ := l h
  fin_cases k <;> simp [a, b, c]

theorem exists_sum_divisors {R : Type*} [CommRing R] (h : IsSimplex {u, v}) (n : u ≠ v) (m : Vertex → R) (a : m u = 0) (b : m v = 0)
    (e : ∑ᶠ w ∈ {w | IsChamber u v w}, m w = 0) :
    ∃ (c : Option (Fin ℓ) → R) (d : _ → divisors), ∀ w, IsSimplex {u, v, w} → ∑ i, c i * (d i).1 w = m w := by
  revert a b e
  refine h.edge_induction_on_standard_panel (fun u v k a b e => ?_) (fun s a b e => ?_) n
  · simpa only [insert_comm u] using k b a (by simpa only [isChamber_comm (u := u)] using e)
  · choose d p x y z using exists_side_divisor s
    rw [finsum_chambers] at e
    refine ⟨fun i => m (corner (s * side i) 1), fun i => ⟨_, p i⟩, fun w h => ?_⟩
    by_cases q : corner s 2 = w
    · simp [← q, y, a, e]
    by_cases r : corner s 0 = w
    · simp [← r, x, b]
    obtain ⟨j, rfl⟩ := isChamber_standard_panel_iff.1 ⟨h, (corner_injective s).ne (by decide), q, r⟩
    simp [z, -Fintype.sum_option]

theorem exists_divisor_of_sum (h : IsSimplex {u, v}) (n : u ≠ v) (m : Vertex → ℤ) (a : m u = 0) (b : m v = 0)
    (e : ∑ᶠ w ∈ {w | IsChamber u v w}, m w = 0) : ∃ d ∈ divisors, ∀ w, IsSimplex {u, v, w} → d w = m w := by
  obtain ⟨c, d, k⟩ := exists_sum_divisors h n m a b e
  exact ⟨∑ i, c i • (d i).1, sum_mem fun i _ => zsmul_mem (d i).2 _, by simpa using k⟩

theorem exists_span_divisors (h : IsSimplex {u, v}) (n : u ≠ v) (m : Vertex → ℝ) (a : m u = 0) (b : m v = 0)
    (e : ∑ᶠ w ∈ {w | IsChamber u v w}, m w = 0) :
    ∃ d ∈ Submodule.span ℝ ((fun d v => (d v : ℝ)) '' (divisors : Set (Vertex → ℤ))), ∀ w, IsSimplex {u, v, w} → d w = m w := by
  obtain ⟨c, d, k⟩ := exists_sum_divisors h n m a b e
  exact ⟨∑ i, c i • fun v => ((d i).1 v : ℝ), sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (d i).2, rfl⟩),
    by simpa using k⟩

end Vertex
end SteinbergRankThree.Half
