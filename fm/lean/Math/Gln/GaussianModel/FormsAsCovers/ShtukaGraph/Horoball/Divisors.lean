import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.PlaceOnBand
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSetPrinciples

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.Limit Set Filter Topology Tube Tests Matrix
open Tests.Flat (std Label IsUnits IsDepth Spans comb)
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {R ε : ℝ} {g : GL (Fin n) ℝ}

def cols : Matrix (Fin n) (Fin n) ℝ ≃ₜ Label n :=
  ⟨⟨fun T a b => T b a, fun g => (of g)ᵀ, fun _ => rfl, fun _ => rfl⟩, continuous_id.matrix_transpose, Continuous.matrix_transpose (by fun_prop)⟩

@[simp] theorem cols_one : cols 1 = std (n := n) := funext₂ fun a b => (one_apply (i := b) (j := a)).trans (Pi.single_apply a (1 : ℝ) b).symm

@[simp] theorem cols_std : cols.symm std = (1 : Matrix (Fin n) (Fin n) ℝ) := cols.symm_apply_eq.2 cols_one.symm

theorem cols_apply (T : Matrix (Fin n) (Fin n) ℝ) (a) : cols T a = T *ᵥ Pi.single a 1 := (mulVec_single_one T a).symm

theorem comb_eq (h : Label n) (v) : comb h v = cols.symm h *ᵥ v := by ext; simp [Flat.comb_apply, show cols.symm h = (of h)ᵀ from rfl, mulVec, dotProduct, mul_comm]

@[simp] theorem frame_cols : Flat.frame (cols g.1) = g := (dite_eq_left g.isUnit).trans (Units.ext rfl)

@[simp] theorem seen_cols {c : Chain n} : Flat.seen c (cols g.1) = move c g := congrArg (move c) frame_cols

variable (n) in
theorem eventually_small : ∀ᶠ h : Label n in 𝓝 std, n * dist h std ≤ 8⁻¹ ∧ dist h std ≤ 16⁻¹ :=
  ((Continuous.tendsto' (f := fun h : Label n => n * dist h std) (by fun_prop) std 0 (by simp)).eventually_le_const (by simp)).and (Metric.closedBall_mem_nhds _ (by simp))

theorem eventually_twice {X : Type} [PseudoMetricSpace X] {o : X} {Q : X → Prop} (h : ∀ᶠ x in 𝓝 o, Q x) : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ ∀ {x}, dist x o ≤ 2 * ε → Q x :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_const_mul 2).tendsto' 0 0 (mul_zero _)).eventually (eventually_closedBall_subset h)))

variable (B i) in
def outside : Finset (Fin n) := {a | B.blk a ≠ i}

@[simp] theorem mem_outside {a} : a ∈ outside B i ↔ B.blk a ≠ i := by simp [outside]

variable (B i) in
def axis : Fin n → ℤ := Pi.single (B.exists_mem i).choose 1

theorem axis_ne_zero : axis B i ≠ 0 := by simp [axis]

theorem on_single (a) : B.LiesOnLine (B.blk a) (Pi.single a (1 : ℤ)) := fun b q => Pi.single_eq_of_ne (by grind) _

theorem Plain.age_axis {c : Chain n} (p : Plain B i c) : age c (axis B i) = 0 := p.age_eq_zero fun o => by simpa [axis] using o _ (B.exists_mem i).choose_spec

theorem Modular.exists_short {c : Chain n} {h a b} (A : Modular B c) (S : Spans c (outside B i) R h a b) :
    ∃ s r, s < r ∧ Short B i R c (cols.symm h) s ∧ Short B i R c (cols.symm h) r := by
  have short {t} (l : a ≤ t) (l' : t < b) : Short B i R c (cols.symm h) (c.radius 1 t) := by
    have T := c.atomic_radius (S.atomic l')
    have e {u} : u ∈ Flat.pts c t ↔ u ∈ Horoball.ball c (c.radius 1 t) := by rw [← mem_points T, c.time_radius (S.atomic l')]; rfl
    refine ⟨A, T, fun {v} o => e.1 (comb_eq h _ ▸ Flat.pts_mono l (S.comb_mem (k := v) fun a m => o a (by simpa using m))),
      fun {a} q => by rw [← comb_eq, Flat.comb_single, S.other (by simpa)]; rfl, fun u m l => ?_⟩
    exact (S.span l' (e.2 m) l).imp fun v q => ⟨fun a e => q.1 a (by simpa), (comb_eq h _).symm.trans q.2⟩
  obtain ⟨t, l, l'⟩ := exists_between S.lt
  exact ⟨_, _, c.strictMonoOn_radius 1 (S.atomic S.lt) (S.atomic l') l, short le_rfl S.lt, short l.le l'⟩

section
variable {P : Type} [Divisors P] {c : P → Chain n} {X Y X' Y' : P → ℝ} {G G' : P → Label n} {p : P}

theorem Plain.depth (t : Plain B i (move (c p) g)) (D : IsDepth c (outside B i) R ε X Y G) (two : 2 ≤ R) (ne : ∃ j, j ≠ i) (d : n * dist (cols g.1) std ≤ 8⁻¹)
    (pos : 0 ≤ ε) (l : ∀ a, B.blk a ≠ i → dist (cols g.1 a) (std a) ≤ ε) :
    Y p < X p ∧ G p = (outside B i).piecewise (cols g.1) std ∧ IsLeast (range fun j : {j // j ≠ i} => age (move (c p) g) (axis B j)) (X p - Y p) := by
  have z : (c p).z = 0 := by simpa using t.stays.sharp
  obtain ⟨x, S, e⟩ := Flat.exists_spans (seen_cols ▸ t.stays) d
  rw [seen_cols] at S e
  have mem {v s} (z : v ≠ 0) : comb (cols g.1) (Flat.int v) ∈ Flat.pts (c p) s ↔ x - age (move (c p) g) v ≤ s :=
    e v z ▸ Flat.mem_pts_iff (Flat.comb_ne_zero d z) ((S 1).comb_mem (by simp))
  have col (a s) : cols g.1 a ∈ Flat.pts (c p) s ↔ x - age (move (c p) g) (axis B (B.blk a)) ≤ s := by
    have o : B.LiesOnLine (B.blk a) (axis B (B.blk a)) := by simpa only [(B.exists_mem _).choose_spec] using! on_single (B := B) (B.exists_mem (B.blk a)).choose
    rw [(t.idle.age_le t.stays t.modular axis_ne_zero (by simp) o (on_single a)).antisymm (t.idle.age_le t.stays t.modular (by simp) axis_ne_zero (on_single a) o), ← mem (by simp)]
    simp
  have comb_eq {v} (o : ∀ a ∉ outside B i, v a = 0) : comb ((outside B i).piecewise (cols g.1) std) (Flat.int v) = comb (cols g.1) (Flat.int v) := by
    simp only [Flat.comb_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases m : a ∈ outside B i
    · rw [Finset.piecewise_eq_of_mem _ _ _ m]
    · simp [Flat.int, o a m]
  have := nonempty_subtype.2 ne
  obtain ⟨j, min⟩ := Finite.exists_min fun j : {j // j ≠ i} => age (move (c p) g) (axis B j)
  have q := t.corner (axis B j) axis_ne_zero fun a e => Pi.single_eq_of_ne (ne_of_apply_ne B.blk (by rw [e, (B.exists_mem j).choose_spec]; exact j.2.symm)) _
  have lt := t.stays.duration_pos
  obtain ⟨lo, hi, eq⟩ := D.le (h := (outside B i).piecewise (cols g.1) std) (a := x - age (move (c p) g) (axis B j)) (b := x) z
    ((dist_pi_le_iff pos).2 fun a => by by_cases m : B.blk a = i <;> simp [m, pos, l])
    ⟨by linarith, fun {a} m => by rw [Finset.piecewise_eq_of_mem _ _ _ m, col]; linarith [min ⟨_, mem_outside.1 m⟩], Finset.piecewise_eq_of_notMem _ _ _,
      fun l => (S 1).atomic (by linarith), fun {s v} l m r => by
        obtain ⟨v, -, rfl⟩ := (S _).span (by linarith) m r
        have o (a) (e : a ∉ outside B i) : v a = 0 := by_contra fun z => by
          linarith [(mem (Function.ne_iff.2 ⟨a, z⟩)).1 m, t.age_eq_zero (v := v) fun o => z (o a (by simpa using e))]
        exact ⟨v, o, comb_eq o⟩⟩
  have S' := eq ▸ D.spans z (by linarith)
  have e : X p - Y p = age (move (c p) g) (axis B j) := by
    obtain ⟨a, e⟩ := B.exists_mem j
    obtain ⟨b, e'⟩ := B.exists_mem i
    have m : a ∈ outside B i := mem_outside.2 (e ▸ j.2)
    have lo' := (col a (Y p)).1 (by simpa only [Finset.piecewise_eq_of_mem _ _ _ m] using S'.mem m)
    have hi' : X p ≤ x := not_lt.1 fun l => by
      have bound := (Flat.norm_comb d (Pi.single b 1)).2
      rw [Flat.comb_single, Pi.norm_single, norm_one] at bound
      obtain ⟨v, o, q⟩ := S'.span l ((S 1).mem (Finset.mem_univ b)) (by linarith)
      rw [comb_eq o, ← Flat.comb_single (g := cols g.1)] at q
      simpa [Flat.int, o b (by simpa)] using congrFun (Flat.comb_injective d q) b
    linarith [e ▸ lo']
  exact ⟨by linarith, eq, e ▸ ⟨⟨j, rfl⟩, forall_mem_range.2 min⟩⟩

theorem isLabel_pair (U : IsUnits c) {J} (D : IsDepth c J R ε X Y G) (D' : IsDepth (fun p => (c p).mirror) J R ε X' Y' G') (one : 1 ≤ R)
    (small : ∀ {h : Label n}, dist h std ≤ 2 * ε → n * dist h std ≤ 8⁻¹ ∧ dist h std ≤ 16⁻¹) :
    IsLabel (fun p => (c p).z + (c p).mirror.z) (fun p => min (X p - Y p) (X' p - Y' p)) fun p => (G p, G' p) := by
  rintro u C ⟨H, dom⟩ l
  let ext (x : J → Fin n → ℝ) : Label n := fun a => if m : a ∈ J then x ⟨a, m⟩ else std a
  have lip (f : J → J ⊕ J) : LipschitzWith 1 fun x : J ⊕ J → Fin n → ℝ => ext (x ∘ f) := .mk_one fun x y => (dist_pi_le_iff dist_nonneg).2 fun a => by
    by_cases m : a ∈ J <;> simp [ext, m, dist_le_pi_dist]
  have sharp {p} (z : (c p).z + (c p).mirror.z = 0) := (add_eq_zero_iff_of_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)).1 z
  have pos {p} (ne : u p ≠ 0) : Y p < X p ∧ Y' p < X' p := by simpa using not_le.1 fun k : min (X p - Y p) (X' p - Y' p) ≤ 0 => ne (by simpa [max_eq_right k] using l p)
  refine (Flat.exists_weighs (ι := J ⊕ J) (Z := {p | (c p).z + (c p).mirror.z = 0}) (c := Sum.elim (fun _ => c) fun _ p => (c p).mirror) (Sum.rec (fun _ => U) fun _ => U.mirror)
    (x := Sum.elim (std ·) (std ·)) (g := fun p => Sum.elim (G p ·) (G' p ·)) (C := |C|) (by simp) dom (fun p z => Sum.rec (fun _ => (sharp z).1) fun _ => (sharp z).2) fun p z ne => ?_).imp
    fun _ => .imp_right fun k f K a b => (k _ _ (a.comp ((lip .inl).prodMk (lip .inr))) fun _ => b _).imp fun _ => .imp_right fun e p z => (e z).symm.trans ?_
  · have le := (l p).trans (mul_le_mul (le_abs_self C) (max_le le_rfl (by simp [(pos ne).1.le, (pos ne).2.le])) (le_max_right ..) (abs_nonneg _))
    refine ⟨(dist_pi_le_iff (by simp)).2 (Sum.rec (fun a => (dist_le_pi_dist _ _ a.1).trans (small (D.near p)).2) fun a => (dist_le_pi_dist _ _ a.1).trans (small (D'.near p)).2), ?_⟩
    rintro (a | a)
    · obtain ⟨x, y⟩ := (D.spans (sharp z).1 (pos ne).1).lone (sharp z).1 one (small (D.near p)).1 a.2
      exact ⟨_, x, le.trans (mul_le_mul_of_nonneg_left (min_le_of_left_le (sub_le_sub_left y _)) (abs_nonneg _))⟩
    · obtain ⟨x, y⟩ := (D'.spans (sharp z).2 (pos ne).2).lone (sharp z).2 one (small (D'.near p)).1 a.2
      exact ⟨_, x, le.trans (mul_le_mul_of_nonneg_left (min_le_of_right_le (sub_le_sub_left y _)) (abs_nonneg _))⟩
  by_cases ne : u p = 0
  · simp [ne]
  have eq {c h a b} (S : Spans c J R h a b) : ext (h ·) = h := funext fun a => dite_eq_left_iff.2 fun m => (S.other m).symm
  exact congrArg (fun x => _ + f x * u p) (Prod.ext (eq (D.spans (sharp z).1 (pos ne).1)) (eq (D'.spans (sharp z).2 (pos ne).2)))

theorem exists_cover (U : IsUnits c) {K : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsCompact K) (det : ∀ T ∈ K, T.det ≠ 0) : ∃ A : P → ℝ, IsDivisor A ∧ 0 ≤ A ∧
    (∀ p, (c p).z = 0 → 0 < A p → ∃ g, Stays (move (c p) g) ∧ A p ≤ duration (move (c p) g)) ∧ ∀ p g, g.1 ∈ K → Stays (move (c p) g) → duration (move (c p) g) ≤ A p := by
  refine hK.induction_on ⟨_, .zero, le_rfl, by simp⟩ (fun _ _ l ⟨A, a, b, x, y⟩ => ⟨A, a, b, x, fun p g m => y p g (l m)⟩)
    (fun _ _ ⟨A, a, b, x, y⟩ ⟨A', a', _, x', y'⟩ => ⟨_, a.max a', le_sup_of_le_left b, fun p z => ?_,
      fun p g m t => le_max_iff.2 (m.imp (y p g · t) (y' p g · t))⟩) fun T m => ?_
  · obtain e | e := max_choice (A p) (A' p) <;> rw [e]
    exacts [x p z, x' p z]
  let h := GeneralLinearGroup.mkOfDetNeZero T (det T m)
  obtain ⟨ε, ⟨A, G, div, near, le, central⟩, pos⟩ := ((U.smul (Chain.join h 1)⁻¹).exists_patch.and eventually_mem_nhdsWithin).exists
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Continuous.tendsto' (f := fun T => cols (h⁻¹.1 * T)) (by fun_prop) T std ((congrArg cols h.inv_mul).trans cols_one)
    (Metric.closedBall_mem_nhds _ pos)), _, IsDivisor.max div .zero, fun _ => le_max_right .., fun p z l => ?_, fun p g m t => ?_⟩
  · have l : 0 < A p := by simpa using l
    exact ⟨h * Flat.frame (G p), move_move ▸ near.stays ⟨by simpa, l⟩, move_move ▸ (max_eq_left l.le).trans_le (le p (by simpa) l)⟩
  have := central p (cols (h⁻¹ * g).1) m
  rw [seen_cols, move_move, mul_inv_cancel_left] at this
  exact le_max_of_le_left (this t).2.ge
end

theorem isVertical_of_three {d : ℕ} {P : Type} [Meets d P] {c : P → Chain n} (U : IsUnits c) {D : P → ℝ} (div : IsDivisor D) (pos : 0 ≤ D)
    (h : ∀ᶠ p in almost P, (c p).z = 0 ∨ (c p).mirror.z = 0 → 0 < D p → (c p).zp 3 = 0 ∧ (c p).mirror.zp 3 = 0) : IsVertical (fun p => (c p).z + (c p).mirror.z) D := by
  have one {c : P → Chain n} (U : IsUnits c) (h : ∀ᶠ p in almost P, (c p).z = 0 → 0 < D p → (c p).zp 3 = 0) : IsVertical (fun p => (c p).z) D := by
    have l : 0 < Real.log 3 := by positivity
    have unit : (fun p => (c p).zp 3 - Real.log 3 * (c p).z) ∈ units P := by
      convert U.unit (Chain.shrink (3 : ℕ) (Chain.origin n)) with p
      exact .trans (by simp [mul_comm]) ((c p).anomaly_nat three_ne_zero).symm
    have apart (p) := (mul_eq_zero.1 ((c p).z_mul_fibreWeight 3)).symm
    refine isVertical_of_le (C := 0) ((((IsConvex.of_unit (neg_mem unit)).max .zero).div_const l.le).congr fun p => ?_) (fun _ => Chain.z_nonneg _)
      (fun p => (c p).fibreWeight_nonneg 3) l unit apart div pos (h.mono fun p h l => by simpa using mt (h ((apart p).resolve_left l.ne')) l.ne')
    obtain e | e := apart p <;> simp [e, l, l.ne', Chain.z_nonneg, Chain.fibreWeight_nonneg]
  have a := one U (h.mono fun _ h z l => (h (.inl z) l).1)
  have b := one U.mirror (h.mono fun _ h z l => (h (.inr z) l).2)
  exact ⟨a.convex.add b.convex, add_nonneg a.fibre_nonneg b.fibre_nonneg, div, pos, fun x => by rw [cl_add, mul_add, add_mul, map_add, a.eq, b.eq, add_zero]⟩

end
end FormsAsCovers.Graph.Horoball
