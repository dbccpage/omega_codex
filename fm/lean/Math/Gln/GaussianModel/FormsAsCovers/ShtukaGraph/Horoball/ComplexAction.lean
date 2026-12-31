import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.ChainsWithoutLattice

namespace FormsAsCovers.Graph.Horoball
open Grand Set Filter Topology Matrix
noncomputable section
variable {n k : ℕ} {u : Fin n → ℝ}

theorem exists_factor {g h : Matrix (Fin n) (Fin n) ℝ} (l : lat g ≤ lat h) : ∃ A : Matrix (Fin n) (Fin n) ℤ, (∀ v, g *ᵥ int v = h *ᵥ int (A *ᵥ v)) ∧ g.det = h.det * A.det := by
  choose A e using fun a => mem_lat.1 (l (mem_lat.2 ⟨Pi.single a 1, rfl⟩))
  obtain rfl : h * (of A)ᵀ.map Int.cast = g := Matrix.ext fun a b => (congrFun (e b) a).trans (by simp)
  exact ⟨(of A)ᵀ, fun v => by rw [← mulVec_mulVec]; congr; ext; simp [mulVec, dotProduct], by rw [det_mul, Int.cast_det]⟩

theorem lat_eq_of_det {g h : GL (Fin n) ℝ} (l : lat g.1 ≤ lat h.1) (d : |g.1.det| < 2 * |h.1.det|) : lat g.1 = lat h.1 ∧ |g.1.det| = |h.1.det| := by
  obtain ⟨A, e, q⟩ := exists_factor l
  have z : A.det ≠ 0 := fun z => g.det_ne_zero (by simp [q, z])
  rw [q, abs_mul, mul_comm] at d ⊢
  have one : |A.det| = 1 := by
    have : |A.det| < 2 := by exact_mod_cast lt_of_mul_lt_mul_right (α := ℝ) d (abs_nonneg _)
    grind
  refine ⟨l.antisymm fun u m => ?_, by simp [← Int.cast_abs, one]⟩
  obtain ⟨v, rfl⟩ := mem_lat.1 m
  exact mem_lat.2 ⟨A⁻¹ *ᵥ v, by rw [e, mulVec_mulVec, mul_nonsing_inv _ (Int.isUnit_iff_abs_eq.2 one), one_mulVec]⟩

theorem det_le_of_lat {g h : GL (Fin n) ℝ} (l : lat g.1 ≤ lat h.1) : |h.1.det| ≤ |g.1.det| :=
  le_of_not_gt fun k => (lat_eq_of_det l (by linarith [abs_nonneg h.1.det])).2.not_lt k

theorem int_eq_zero_of_lt {x : ℝ} (h : ∃ m : ℤ, m = x) (l : |x| < 1) : x = 0 := by
  obtain ⟨m, rfl⟩ := h
  exact mod_cast Int.abs_lt_one_iff.1 (mod_cast l)

namespace Blocks
variable (B : Blocks n k) (i : Fin k)

def field : Subfield ℂ where
  carrier := {w | B.M * B.M ≠ -1 → w.im = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' a b h := by simp [a h, b h]
  mul_mem' a b h := by simp [a h, b h]
  neg_mem' a h := by simp [a h]
  inv_mem' _ a h := by simp [a h]

theorem mem_field {w} : w ∈ B.field ↔ (B.M * B.M ≠ -1 → w.im = 0) := .rfl

instance : ProperSpace B.field := .of_isClosed (s := (B.field : Set ℂ)) (isClosed_imp isOpen_const (isClosed_eq Complex.continuous_im continuous_const))

def ofReal : ℝ →+* B.field := Complex.ofRealHom.codRestrict _ fun _ _ => rfl

@[simp] theorem val_ofReal (x) : (B.ofReal x).1 = x := rfl
@[simp] theorem norm_ofReal (x) : ‖B.ofReal x‖ = |x| := Complex.norm_real x

def rot : B.field →+* Matrix (Fin n) (Fin n) ℝ where
  toFun w := w.1.re • 1 + w.1.im • B.mat ℝ
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp; module
  map_mul' w w' := by
    by_cases h : B.M * B.M = -1
    · simp [add_mul, mul_add, B.mat_sq ℝ h]; module
    · simp [w.2 h, w'.2 h]; module

theorem rot_eq (w) : B.rot w = w.1.re • 1 + w.1.im • B.mat ℝ := rfl

theorem rot_mulVec (w) : B.rot w *ᵥ u = w.1.re • u + w.1.im • B.mat ℝ *ᵥ u := by simp [rot_eq, add_mulVec, smul_mulVec]

@[fun_prop] theorem continuous_rot : Continuous B.rot := (continuous_congr B.rot_eq).2 (by fun_prop)

def proj : Matrix (Fin n) (Fin n) ℝ := diagonal fun a => if B.blk a = i then 1 else 0

theorem proj_mulVec (a) : (B.proj i *ᵥ u) a = if B.blk a = i then u a else 0 := by simp [proj, mulVec_diagonal]

@[simp] theorem proj_proj : B.proj i * B.proj i = B.proj i := by simp +contextual [proj]

theorem commute_proj : Commute (B.proj i) (B.mat ℝ) := Matrix.ext fun a b => by
  by_cases e : B.blk a = B.blk b
  · simp [proj, e]
  · simp [proj, B.mat_block ℝ e]

theorem commute_rot {g} (h : Commute g (B.mat ℝ)) (w) : Commute g (B.rot w) := ((Commute.one_right g).smul_right _).add_right (h.smul_right _)

def twist : B.field →* Matrix (Fin n) (Fin n) ℝ where
  toFun w := 1 + (B.rot w - 1) * B.proj i
  map_one' := by simp
  map_mul' w w' := by
    have : B.proj i * (B.rot w' * B.proj i) = B.rot w' * B.proj i := by rw [(B.commute_rot (B.commute_proj i) w').left_comm, proj_proj]
    simp only [map_mul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, this, proj_proj]; abel

theorem twist_eq (w) : B.twist i w = 1 + (B.rot w - 1) * B.proj i := rfl

@[fun_prop] theorem continuous_twist : Continuous (B.twist i) := (continuous_congr (B.twist_eq i)).2 (by fun_prop)

theorem commute_twist (w) : Commute (B.twist i w) (B.mat ℝ) :=
  (Commute.one_left _).add_left (((B.commute_rot (.refl _) w).symm.sub_left (.one_left _)).mul_left (B.commute_proj i))

def degree : ℕ := Finset.card {a | B.blk a = i}

theorem degree_cases : B.degree i = 1 ∨ B.degree i = 2 := (B.turn i).imp (·.2) (·.2)

theorem degree_ne_zero : B.degree i ≠ 0 := by have := B.degree_cases i; omega

theorem det_twist (w) : |(B.twist i w).det| = ‖w‖ ^ B.degree i := by
  have real (x) : (B.twist i (B.ofReal x)).det = x ^ B.degree i := by
    have : B.twist i (B.ofReal x) = diagonal fun a => if B.blk a = i then x else 1 := by
      ext a b; simp [twist_eq, rot_eq, proj, one_apply, diagonal_apply]; grind
    simp [this, Finset.prod_ite, degree]
  obtain rfl | z := eq_or_ne w 0
  · simpa using congrArg abs (real 0)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : B.field) 1).exists_bound_of_continuousOn (B.continuous_twist i).matrix_det.continuousOn
  have le {w : B.field} (e : ‖w‖ = 1) : |(B.twist i w).det| ≤ 1 := le_of_not_gt fun l =>
    let ⟨m, k⟩ := pow_unbounded_of_one_lt C l
    k.not_ge (by simpa using h (w ^ m) (by rw [mem_sphere_zero_iff_norm, norm_pow, e, one_pow]))
  have p := norm_pos_iff.2 z
  obtain ⟨x, e⟩ : ∃ x, x * B.ofReal ‖w‖ = w := ⟨_, div_mul_cancel₀ _ ((map_ne_zero _).2 p.ne')⟩
  have one : ‖x‖ = 1 := (mul_eq_right₀ p.ne').1 (by simpa only [norm_mul, norm_ofReal, abs_norm] using congrArg norm e)
  have q : |(B.twist i x).det| * |(B.twist i x⁻¹).det| = 1 := by
    rw [← abs_mul, ← det_mul, ← map_mul, mul_inv_cancel₀ (norm_pos_iff.1 (by linarith))]; simp
  have q : |(B.twist i x).det| = 1 := by nlinarith [le one, le (w := x⁻¹) (by rw [norm_inv, one, inv_one]), abs_nonneg (B.twist i x).det]
  conv_lhs => rw [← e, map_mul, det_mul, abs_mul, q, real, one_mul, abs_pow, abs_norm]

open Classical in
def spin (w : B.field) : GL (Fin n) ℝ := if h : w = 0 then 1 else Units.map (B.twist i) (.mk0 w h)

variable {B i} {w w' : B.field}

theorem val_spin (z : w ≠ 0) : (B.spin i w).1 = B.twist i w := by simp [spin, z]

theorem det_spin (z : w ≠ 0) : |(B.spin i w).1.det| = ‖w‖ ^ B.degree i := by rw [val_spin z, det_twist]

def toDual (w : B.field) : B.dual.field := ⟨w, fun h => w.2 fun e => h (by simp [← transpose_mul, e])⟩

@[simp] theorem toDual_eq_zero : toDual w = 0 ↔ w = 0 := Subtype.ext_iff.trans (Subtype.ext_iff (a1 := w) (a2 := 0)).symm

theorem rot_toDual : B.dual.rot (toDual w) = (B.rot w)ᵀ := by simp [rot_eq, mat_dual, toDual]

theorem dual_spin (z : w ≠ 0) : Horoball.dual (B.spin i w) = B.dual.spin i (toDual w⁻¹) := by
  refine Units.ext (.trans (?_ : _ = (B.twist i w⁻¹)ᵀ) ?_)
  · simp [Horoball.dual, spin, z, -coe_units_inv]
  rw [val_spin (by simpa), twist_eq, twist_eq, rot_toDual, ← ((B.commute_rot (B.commute_proj i) _).sub_right (.one_right _)).eq]
  simp [proj]

theorem LiesOnLine.proj (o : B.LiesOnLine i u) : B.proj i *ᵥ u = u := funext fun a => by rw [proj_mulVec]; exact ite_eq_left_iff.2 fun e => (o a e).symm

theorem Off.proj (o : B.Off i u) : B.proj i *ᵥ u = 0 := funext fun a => by rw [proj_mulVec]; exact ite_eq_right_iff.2 (o a)

theorem LiesOnLine.twist (o : B.LiesOnLine i u) : B.twist i w *ᵥ u = B.rot w *ᵥ u := by simp [twist_eq, add_mulVec, ← mulVec_mulVec, o.proj, sub_mulVec]

theorem Off.twist (o : B.Off i u) : B.twist i w *ᵥ u = u := by simp [twist_eq, add_mulVec, ← mulVec_mulVec, o.proj]

theorem Off.int {v} (o : B.Off i v) : B.Off i (int v) := fun a e => by simp [o a e]

theorem LiesOnLine.rot (o : B.LiesOnLine i u) (w) : B.LiesOnLine i (B.rot w *ᵥ u) := fun a e => by
  simp [rot_mulVec, o a e, B.mulVec_eq_zero (y := u) (a := a) fun b q => o b (q ▸ e)]

theorem rot_eq_zero : B.rot w *ᵥ u = 0 ↔ w = 0 ∨ u = 0 :=
  ⟨fun e => or_iff_not_imp_left.2 fun z => mulVec_injective_of_isUnit ((Ne.isUnit z).map B.rot) (by simpa), by rintro (rfl | rfl) <;> simp⟩

theorem rot_injective (z : u ≠ 0) : Function.Injective fun w => B.rot w *ᵥ u := fun _ _ e =>
  sub_eq_zero.1 ((rot_eq_zero.1 (by simpa [sub_mulVec, sub_eq_zero] using e)).resolve_right z)

theorem LiesOnLine.exists_rot (o : B.LiesOnLine i u) (z : u ≠ 0) {v} (m : B.LiesOnLine i v) : ∃ w, B.rot w *ᵥ u = v := by
  obtain ⟨p, t, rfl⟩ := B.spans z o m
  obtain ⟨e, -⟩ | ⟨e, -⟩ := B.turn i
  · exact ⟨B.ofReal p, by simp [rot_mulVec, B.mat_zero ℝ e]⟩
  · exact ⟨⟨⟨p, t⟩, absurd e⟩, B.rot_mulVec _⟩

def IsInt (w : B.field) : Prop := ∃ a b : ℤ, w.1 = ⟨a, b⟩

theorem IsInt.mem (h : IsInt w) {Λ : AddSubgroup (Fin n → ℝ)} (s : ∀ {u}, u ∈ Λ → B.mat ℝ *ᵥ u ∈ Λ) (m : u ∈ Λ) : B.rot w *ᵥ u ∈ Λ := by
  obtain ⟨a, b, e⟩ := h
  simpa only [rot_mulVec, e, Int.cast_smul_eq_zsmul] using add_mem (zsmul_mem m a) (zsmul_mem (s m) b)

theorem exists_least {Λ : AddSubgroup (Fin n → ℝ)} (s : ∀ {u}, u ∈ Λ → B.mat ℝ *ᵥ u ∈ Λ) (fin : ∀ {K : Set (Fin n → ℝ)}, IsCompact K → (K ∩ Λ).Finite) (z : u ≠ 0)
    (ne : w' ≠ 0) (m : B.rot w' *ᵥ u ∈ Λ) : ∃ w ≠ 0, ‖w‖ ≤ ‖w'‖ ∧ B.rot w *ᵥ u ∈ Λ ∧ ∀ x, B.rot x *ᵥ u ∈ Λ → ∃ q, IsInt q ∧ q * w = x := by
  have f : {w | w ≠ 0 ∧ ‖w‖ ≤ ‖w'‖ ∧ B.rot w *ᵥ u ∈ Λ}.Finite :=
    ((fin ((isCompact_closedBall 0 ‖w'‖).image (f := fun w => B.rot w *ᵥ u) (by fun_prop))).preimage (rot_injective z).injOn).subset
      fun w h => ⟨⟨w, mem_closedBall_zero_iff.2 h.2.1, rfl⟩, h.2.2⟩
  obtain ⟨w, ⟨o, l, k⟩, min⟩ := exists_min_image _ norm f ⟨w', ne, le_rfl, m⟩
  refine ⟨w, o, l, k, fun x m => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, y * w = x := ⟨_, div_mul_cancel₀ _ o⟩
  let q : B.field := ⟨⟨round y.1.re, round y.1.im⟩, fun h => by simp [y.2 h]⟩
  have int : IsInt q := ⟨_, _, rfl⟩
  have lt : ‖(y - q) * w‖ < ‖w‖ := by
    refine (norm_mul ..).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 o) ((sq_lt_one_iff₀ (norm_nonneg _)).1 ((Complex.sq_norm _).trans_lt ?_)))
    change (y.1.re - round y.1.re) * (y.1.re - round y.1.re) + (y.1.im - round y.1.im) * (y.1.im - round y.1.im) < 1
    nlinarith [abs_le.1 (abs_sub_round y.1.re), abs_le.1 (abs_sub_round y.1.im)]
  refine ⟨q, int, .symm (by_contra fun ne => lt.not_ge (min _ ⟨by rwa [sub_mul, sub_ne_zero], lt.le.trans l, ?_⟩))⟩
  simpa only [sub_mul, map_sub, map_mul, sub_mulVec, mulVec_mulVec] using sub_mem m (int.mem s k)

theorem mat_int (v) : B.mat ℝ *ᵥ int v = int (B.mat ℤ *ᵥ v) := (B.map_mulVec (Int.castRingHom ℝ) v).symm

variable (B i)

theorem exists_gen : ∃ e : Fin n → ℝ, e ≠ 0 ∧ B.LiesOnLine i e ∧ (∃ v, int v = e) ∧ ∀ v, B.LiesOnLine i (int v) → ∃ q, IsInt q ∧ B.rot q *ᵥ e = int v := by
  obtain ⟨a, e⟩ := B.exists_mem i
  have o : B.LiesOnLine i (Pi.single a (1 : ℝ)) := fun b q => Pi.single_eq_of_ne (by grind) _
  obtain ⟨w, z, -, m, h⟩ := B.exists_least (Λ := int.range) (u := Pi.single a 1) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (mat_int v).symm⟩) (fun {K} k => by
    obtain ⟨C, h⟩ := k.isBounded.exists_norm_le
    refine ((finite_Icc (fun _ => -⌈C⌉ : Fin n → ℤ) fun _ => ⌈C⌉).image int).subset ?_
    rintro _ ⟨m, v, rfl⟩
    have this (a : Fin n) : |v a| ≤ ⌈C⌉ := Int.cast_le (R := ℝ).1 (by simpa using ((norm_le_pi_norm _ a).trans (h _ m)).trans (Int.le_ceil C))
    exact ⟨v, ⟨fun a => (abs_le.1 (this a)).1, fun a => (abs_le.1 (this a)).2⟩, rfl⟩) (by simp) one_ne_zero ⟨Pi.single a 1, by rw [map_one, one_mulVec, int_single]⟩
  refine ⟨_, rot_eq_zero.not.2 (by simpa), o.rot w, m, fun v k => ?_⟩
  obtain ⟨x, e⟩ := o.exists_rot (by simp) k
  obtain ⟨q, l, rfl⟩ := h x ⟨v, e.symm⟩
  exact ⟨q, l, by rw [← e, map_mul, mulVec_mulVec]⟩

def gen : Fin n → ℝ := (B.exists_gen i).choose

theorem gen_ne_zero : B.gen i ≠ 0 := (B.exists_gen i).choose_spec.1
theorem on_gen : B.LiesOnLine i (B.gen i) := (B.exists_gen i).choose_spec.2.1
theorem exists_int_gen : ∃ v, int v = B.gen i := (B.exists_gen i).choose_spec.2.2.1

abbrev pt (w : B.field) : Fin n → ℝ := B.rot w *ᵥ B.gen i

variable {B i}

theorem pt_mem : B.pt i w ∈ lat (B.twist i w) := let ⟨v, e⟩ := B.exists_int_gen i; mem_lat.2 ⟨v, e ▸ (B.on_gen i).twist⟩

theorem exists_int_of_mem (m : u ∈ lat (B.twist i w)) (a) (e : B.blk a ≠ i) : ∃ m : ℤ, m = u a := by
  obtain ⟨v, rfl⟩ := mem_lat.1 m
  obtain ⟨t, off, on⟩ := exists_off B i (u := int v) fun a _ => ⟨v a, rfl⟩
  exact ⟨t a, by rw [← sub_add_cancel (int v) (int t), mulVec_add, on.twist, off.int.twist, Pi.add_apply, on.rot w a e]; simp⟩

variable (B i) in
theorem exists_norm_le : ∃ C > 0, ∀ w, ‖w‖ ≤ C * ‖B.pt i w‖ := by
  obtain ⟨δ, p, h⟩ := (isCompact_sphere (0 : B.field) 1).exists_forall_le' (f := fun w => ‖B.pt i w‖) (by unfold pt; fun_prop) fun w m =>
    norm_pos_iff.2 (rot_eq_zero.not.2 (not_or.2 ⟨Metric.ne_of_mem_sphere m one_ne_zero, B.gen_ne_zero i⟩))
  refine ⟨δ⁻¹, inv_pos.2 p, fun w => ?_⟩
  obtain e | q := (norm_nonneg w).eq_or_lt
  · rw [← e]; positivity
  have := h (B.ofReal ‖w‖⁻¹ * w) (by rw [mem_sphere_zero_iff_norm, norm_mul, norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ q.ne'])
  rw [pt, map_mul, ← mulVec_mulVec, rot_mulVec, val_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ q] at this
  rwa [le_inv_mul_iff₀' p]

end Blocks

variable {B : Blocks n k} {i : Fin k} {c : Chain n} {r s : ℝ} {w w' : B.field}

theorem Half.lat_le (H : Half B i c s) (R : c.Atomic r) (l : s ≤ r) (m : B.pt i w ∈ Horoball.ball c r) : lat (B.twist i w) ≤ Horoball.ball c r := fun u k => by
  obtain ⟨v, rfl⟩ := mem_lat.1 k
  obtain ⟨t, off, on⟩ := exists_off B i (u := int v) fun a _ => ⟨v a, rfl⟩
  obtain ⟨q, h, e : B.pt i q = _⟩ := (B.exists_gen i).choose_spec.2.2.2 (v - t) (by rwa [map_sub])
  rw [← sub_add_cancel (int v) (int t), mulVec_add, on.twist, off.int.twist, ← map_sub, ← e, mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← mulVec_mulVec]
  exact add_mem (h.mem (H.ball R) m) (ball_mono l (H.int_mem off))

theorem Half.exists_at (H : Half B i c s) (R : c.Atomic r) (l : s ≤ r) (h : ∀ u ∈ Horoball.ball c r, ∀ a, B.blk a ≠ i → ∃ m : ℤ, m = u a) (z : w' ≠ 0)
    (m : B.pt i w' ∈ Horoball.ball c r) : ∃ w ≠ 0, ‖w‖ ≤ ‖w'‖ ∧ At c (B.spin i w) r := by
  obtain ⟨w, z, le, m, all⟩ := B.exists_least (H.ball R) (finite_ball R) (B.gen_ne_zero i) z m
  refine ⟨w, z, le, H.sharp, R, Blocks.val_spin z ▸ le_antisymm (fun u k => ?_) (H.lat_le R l m)⟩
  obtain ⟨t, off, on⟩ := exists_off B i (h u k)
  obtain ⟨x, e⟩ := (B.on_gen i).exists_rot (B.gen_ne_zero i) on
  obtain ⟨q, o, rfl⟩ := all x (e ▸ sub_mem k (ball_mono l (H.int_mem off)))
  obtain ⟨v, f⟩ := o.mem (Λ := int.range) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (Blocks.mat_int v).symm⟩) (B.exists_int_gen i)
  exact mem_lat.2 ⟨v + t, by rw [map_add, mulVec_add, off.int.twist, f, ((B.on_gen i).rot q).twist, mulVec_mulVec, ← map_mul, mul_comm, e, sub_add_cancel]⟩

end
end FormsAsCovers.Graph.Horoball
