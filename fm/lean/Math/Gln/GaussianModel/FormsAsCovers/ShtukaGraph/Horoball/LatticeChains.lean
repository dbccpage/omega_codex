import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.ComplexAction

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Tube Blocks
open Matrix hiding vec diag
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {c c' : Chain n} {r r' s s' ρ : ℝ} {u : Fin n → ℝ} {v y : Fin n → ℤ} {g h : GL (Fin n) ℝ} {w w' π : B.field}
  {φ ψ : Test (Fin n) ℝ}

variable (B i) in
def Long (c : Chain n) (s : ℝ) : Prop := ∀ w, ‖w‖ ≤ 2 → B.pt i w ∈ ball c s → w = 0

variable (B i) in
structure Deep (c : Chain n) (s s' : ℝ) : Prop extends Horo B i c s s' where
  long : Long B i c s
  long' : Long B.dual i c.mirror s'

variable (B i) in
def Corner (c : Chain n) : Prop := ∀ v ≠ 0, B.Off i v → 0 < age c v

theorem int_mem_ball (t : Stays c) (R : c.Atomic r) (z : v ≠ 0) : int v ∈ ball c r ↔ start c - age c v ≤ c.time 1 r := (mem_points R).symm.trans (t.mem_points z)

theorem At.pt_mem (a : At c (B.spin i w) r) (z : w ≠ 0) : B.pt i w ∈ ball c r := a.eq.ge (val_spin z ▸ Blocks.pt_mem)

theorem Long.lt (L : Long B i c s) (z : w ≠ 0) (l : ‖w‖ ≤ 2) (m : B.pt i w ∈ ball c r) : s < r := not_le.1 fun k => z (L w l (ball_mono k m))

theorem Half.corner (H : Half B i c s) (L : Long B i c s) (z : w ≠ 0) (l : ‖w‖ ≤ 2) (t : Stays c') (S : c'.Atomic s)
    (e : ∀ u, u ∈ Horoball.ball c' s ↔ (B.spin i w).1 *ᵥ u ∈ Horoball.ball c s) : Corner B i c' := fun v ne o => by
  obtain ⟨y, q⟩ := B.exists_int_gen i
  simp only [val_spin z] at e
  have a := (int_mem_ball t S ne).1 ((e _).2 (o.int.twist.symm ▸ H.int_mem o))
  have b := (int_mem_ball t S (int_eq_zero.not.1 (q ▸ B.gen_ne_zero i))).not.1 (by rw [e, q, (B.on_gen i).twist]; exact mt (L w l) z)
  linarith [t.age_nonneg y, not_le.1 b]

@[simp] theorem norm_toDual : ‖toDual w‖ = ‖w‖ := rfl

theorem Deep.corner (D : Deep B i c s s') (l : ‖w‖ ∈ Icc 2⁻¹ 2) (t : Stays (move c (B.spin i w))) :
    Corner B i (move c (B.spin i w)) ∧ Corner B i (move c (B.spin i w)).mirror :=
  have z : w ≠ 0 := norm_pos_iff.1 (by linarith [l.1])
  ⟨D.toHalf.corner D.long z l.2 t (atomic_smul.2 D.atomic) fun _ => ball_move, Half.corner (B := B.dual) (w := toDual w⁻¹) D.right D.long' (by simpa)
    (by rw [norm_toDual, norm_inv]; exact inv_le_of_inv_le₀ two_pos l.1) t.mirror ((atomic_smul_mirror _).2 D.right.atomic) fun _ => dual_spin z ▸ ball_move_mirror⟩

theorem Horo.exists_stays (H : Horo B i c s s') (O : Overlaps c) : ∃ w ≠ 0, Stays (move c (B.spin i w)) := by
  obtain ⟨r, l, lt, R, R'⟩ : ∃ r, s ≤ r ∧ r + s' < 0 ∧ c.Atomic r ∧ c.mirror.Atomic (-r) := by
    obtain ⟨r, R, R'⟩ := O
    obtain ⟨a, l, A⟩ := (max_rec' c.mirror.Atomic R' H.right.atomic).exists_gt
    exact ⟨max s (-a), le_max_left .., by have := H.lt; grind, max_rec' _ H.atomic (R.mono (by grind)), A.mono (by grind)⟩
  obtain ⟨a, e⟩ := B.exists_mem i
  obtain ⟨u, m, z⟩ : ∃ u ∈ Horoball.ball c r, u a ≠ 0 := by
    by_contra! h
    exact R' (.inl ⟨WithLp.toLp 2 (Pi.single a 1), by simp, fun t => mem_mirror_stab (w := t • Pi.single a 1) H.sharp R fun u m => by simp [h u m]⟩)
  obtain ⟨v, off, on⟩ := exists_off B i (H.exists_int lt m)
  obtain ⟨x, q⟩ := (B.on_gen i).exists_rot (B.gen_ne_zero i) on
  obtain ⟨w, z, -, t⟩ := H.exists_at (w' := x) R l (fun _ => H.exists_int lt) (fun o => z (by simpa [o, off a e] using congrFun q.symm a))
    (by rw [Blocks.pt, q]; exact sub_mem m (ball_mono l (H.int_mem off)))
  exact ⟨w, z, t.stays⟩

variable (B) in
def Periodic (c : Chain n) (π : B.field) : Prop := ∀ r, c.Atomic r → ∃ r' < r, ∀ u ∈ ball c r, B.rot π *ᵥ u ∈ ball c r'

theorem Half.exists_before (H : Half B i c s) (L : Long B i c s) (p : Periodic B c π) (o : π ≠ 0) (z : w ≠ 0) (l : ‖w‖ ≤ 2) (t : Stays (move c (B.spin i w))) :
    ∃ w', ‖w‖ < ‖w'‖ ∧ ‖w'‖ ≤ ‖π‖ * ‖w‖ ∧ Stays (move c (B.spin i w')) := by
  obtain ⟨r, a⟩ := stays_move.1 t
  obtain ⟨m, min⟩ := (isClosed_radii (c := c) _).isLeast_csInf ⟨r, a.pt_mem z⟩ ⟨s, fun _ m => (L.lt z l m).le⟩
  obtain ⟨b, lt, h⟩ := p _ (a.atomic.mono (min (a.pt_mem z)))
  have lt := max_lt (L.lt z l m) lt
  have le := lt.le.trans (min (a.pt_mem z))
  have sub := (ball_mono le).trans a.eq.le
  obtain ⟨x, ne, k, e⟩ := H.exists_at (a.atomic.mono le) (le_max_left ..) (fun u m => exists_int_of_mem (val_spin z ▸ sub m)) (mul_ne_zero o z)
    (ball_mono (le_max_right ..) (by simpa [Blocks.pt] using h _ m))
  refine ⟨x, not_le.1 fun q => lt.not_ge (min ?_), k.trans_eq (norm_mul ..), e.stays⟩
  refine e.eq.ge ((lat_eq_of_det (e.eq.ge.trans sub) ?_).1.ge (a.eq.le (a.pt_mem z)))
  rw [det_spin z, det_spin ne]
  exact (pow_le_pow_left₀ (norm_nonneg _) q _).trans_lt (lt_two_mul_self (pow_pos (norm_pos_iff.2 z) _))

theorem Half.descend (H : Half B i c s) (L : Long B i c s) (p : Periodic B c π) (o : 1 < ‖π‖) (l : ρ ≤ 2)
    (h : ∀ w ≠ 0, Stays (move c (B.spin i w)) → ∃ j : ℤ, ‖w‖ * ‖π‖ ^ j = ρ) (j : ℕ) (z : w ≠ 0) (e : ‖w‖ * ‖π‖ ^ j = ρ) (t : Stays (move c (B.spin i w))) :
    ∃ w, ‖w‖ = ρ ∧ Stays (move c (B.spin i w)) := by
  induction j generalizing w with
  | zero => exact ⟨w, by simpa using e, t⟩
  | succ j ih =>
    have pos := one_pos.trans o
    obtain ⟨x, a, b, t⟩ := H.exists_before L p (norm_pos_iff.1 pos) z ((le_mul_of_one_le_right (norm_nonneg w) (one_le_pow₀ o.le)).trans (e.trans_le l)) t
    have ne := (norm_nonneg w).trans_lt a
    obtain ⟨m, q⟩ := h x (norm_pos_iff.1 ne) t
    have lo : (j : ℤ) ≤ m := (zpow_le_zpow_iff_right₀ o).1 (le_of_mul_le_mul_left (by rw [q, ← e, zpow_natCast, pow_succ]; nlinarith [pow_pos pos j]) ne)
    have hi : m < (j + 1 : ℕ) := (zpow_lt_zpow_iff_right₀ o).1 (lt_of_mul_lt_mul_left (by rw [q, ← e, zpow_natCast]; gcongr) ne.le)
    obtain rfl : m = j := by omega
    exact ih (norm_pos_iff.1 ne) (mod_cast q) t

theorem Deep.exists_norm (D : Deep B i c s s') (O : Overlaps c) (p : Periodic B c π) (p' : Periodic B.dual c.mirror (toDual π)) (o : 1 < ‖π‖) (l : ρ ∈ Icc 2⁻¹ 2)
    (h : ∀ w ≠ 0, Stays (move c (B.spin i w)) → ∃ j : ℤ, ‖w‖ * ‖π‖ ^ j = ρ) : ∃ w, ‖w‖ = ρ ∧ Stays (move c (B.spin i w)) := by
  obtain ⟨w, z, t⟩ := D.exists_stays O
  obtain ⟨j, e⟩ := h w z t
  obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact D.descend D.long p o l.2 h j z (mod_cast e) t
  have back {x} (z : x ≠ 0) (t : Stays (move c.mirror (B.dual.spin i x))) : ∃ w ≠ 0, ‖w‖ = ‖x‖⁻¹ ∧ Stays (move c (B.spin i w)) :=
    ⟨toDual x⁻¹, toDual_eq_zero.not.2 (inv_ne_zero z), norm_inv x, by have := stays_dual t; rwa [dual_spin z] at this⟩
  obtain ⟨x, q, t⟩ := D.right.descend (ρ := ρ⁻¹) (w := toDual w⁻¹) D.long' p' o (inv_le_of_inv_le₀ two_pos l.1) (fun x z t => by
    obtain ⟨w, z, eq, t⟩ := back z t
    obtain ⟨j, rfl⟩ := h w z t
    exact ⟨-j, by rw [eq, mul_inv, inv_inv, _root_.zpow_neg, norm_toDual]⟩) j (by simpa)
    (by rw [← e, norm_toDual, norm_toDual, norm_inv, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]) (dual_spin z ▸ stays_dual t)
  obtain ⟨w, -, e, t⟩ := back (norm_pos_iff.1 (q ▸ inv_pos.2 (by linarith [l.1]))) t
  exact ⟨w, by rw [e, q, inv_inv], t⟩

def HoroballChainCondition (c : Chain n) : Prop := ∀ N ≠ 0, c.zp N = 0

namespace HoroballChainCondition
variable (I : HoroballChainCondition c)
include I

protected theorem move : HoroballChainCondition (move c g) := by simpa [HoroballChainCondition] using I

theorem saturated (t : Stays c) (R : c.Atomic r) {N : ℤ} (z : N ≠ 0) (m : N • int v ∈ ball c r) : int v ∈ ball c r := by
  obtain rfl | o := eq_or_ne v 0
  · simp
  have z := Int.natAbs_ne_zero.2 z
  have m := zsmul_mem m N.sign
  rwa [smul_smul, Int.sign_mul_self, natCast_zsmul, ← map_nsmul, int_mem_ball t R (smul_ne_zero z o), t.age_nsmul z ((I _ z).trans_lt t.duration_pos) o, I _ z,
    add_zero, ← int_mem_ball t R o] at m

theorem lat_eq (a : At c g r) (b : At c h r') : lat g.1 = lat h.1 := by
  wlog l : r ≤ r' generalizing g h r r'
  · exact (this b a (le_of_not_ge l)).symm
  have l := a.eq.ge.trans ((ball_mono l).trans b.eq.le)
  obtain ⟨A, e, q⟩ := exists_factor l
  refine l.antisymm fun u m => a.eq.le ?_
  obtain ⟨v, rfl⟩ := mem_lat.1 m
  exact ball_move.1 (I.move.saturated b.stays (atomic_smul.2 a.atomic) (N := A.det) (fun z => g.det_ne_zero (by simp [q, z]))
    (ball_move.2 (a.eq.ge (mem_lat.2 ⟨A.cramer v, by rw [e, mulVec_cramer, map_zsmul]⟩))))

variable (t : Stays c) (A : Modular B c)
include t A

theorem mem_block (R : c.Atomic r) (z : y ≠ 0) (o : B.LiesOnLine i y) (o' : B.LiesOnLine i v) (m : int y ∈ ball c r) : int v ∈ ball c r := by
  obtain ⟨a, b, e⟩ := B.spans (i := i) (y := fun a => (y a : ℚ)) (w := fun a => v a) (by simpa [funext_iff] using z) (fun a e => by simp [o a e]) fun a e => by simp [o' a e]
  refine I.saturated t R (N := a.den * b.den) (by simp) ?_
  convert add_mem (zsmul_mem m (a.num * b.den)) (zsmul_mem (A.ball R m) (b.num * a.den))
  simp only [mat_int, ← map_zsmul, ← map_add]
  refine congrArg int (funext fun d => Int.cast_injective (α := ℚ) ?_)
  have q := congrFun (B.map_mulVec (Int.castRingHom ℚ) y) d
  have e := congrFun e d
  simp only [eq_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at q e ⊢
  push_cast
  rw [← e, q, ← a.mul_den_eq_num, ← b.mul_den_eq_num]; ring

theorem age_le (z : y ≠ 0) (z' : v ≠ 0) (o : B.LiesOnLine i y) (o' : B.LiesOnLine i v) : age c y ≤ age c v := by
  obtain ⟨r, R, e⟩ := c.exists_time (t.mem_times ((sub_le_self _ (t.age_nonneg y)).trans_lt t.start_lt))
  linarith [(int_mem_ball t R z').1 (I.mem_block t A R z o o' ((int_mem_ball t R z).2 e.ge))]

theorem age_eq_zero (C : Corner B i c) (ne : ¬B.Off i v) : age c v = 0 := by
  refine (t.age_nonneg v).antisymm' (not_lt.1 fun p => ?_)
  have : ∀ᶠ t in 𝓝 (start c), ∀ a, B.blk a ≠ i → ι (Pi.single a 1) ∈ points c t := by
    simp only [eventually_all]
    exact fun a e => (le_mem_nhds (sub_lt_self _ (C _ (by simp) fun b q => Pi.single_eq_of_ne (by grind) _))).mono fun _ => (t.mem_points (by simp)).2
  obtain ⟨x, l, all, m⟩ := (this.and (le_mem_nhds (sub_lt_self _ p))).exists_lt
  obtain ⟨r, R, rfl⟩ := c.exists_time (t.mem_times (l.trans t.start_lt))
  have H : Half B i c r := ⟨A, R, fun {a} e => int_single a ▸ (mem_points R).1 (all a e)⟩
  have split (v : Fin n → ℤ) : ∃ y, B.Off i y ∧ B.LiesOnLine i (v - y) := ⟨fun a => if B.blk a = i then 0 else v a, fun a e => by simp [e], fun a e => by simp [e]⟩
  have m := (int_mem_ball t R (v := v) fun e => ne fun a _ => congrFun e a).2 m
  refine l.not_ge (t.grid_le_iff.1 ?_)
  rintro _ ⟨u, rfl⟩
  obtain ⟨y, a, b⟩ := split v
  obtain ⟨x, a', b'⟩ := split u
  exact (mem_points (u := int u) R).2 (by simpa using add_mem (I.mem_block t A R (sub_ne_zero.2 fun e : v = y => ne (e ▸ a)) b b' (by simpa using sub_mem m (H.int_mem a))) (H.int_mem a'))

end HoroballChainCondition

theorem HoroballChainCondition.move_mirror (I : HoroballChainCondition c.mirror) : HoroballChainCondition (move c g).mirror := fun N z => (mirror_fibreWeight _ z).2 (I N z)

theorem duration_le (t : Stays (move c g)) (e : lat g.1 = lat h.1) : duration (move c g) ≤ duration (move c h) := by
  have time (g : GL (Fin n) ℝ) {r} (R : c.Atomic r) : (move c g).time 1 r + c.G ((join g⁻¹ 1)⁻¹ • origin n) = c.time 1 r := by
    rw [move, join_inv]; exact (c.carries_smul _).time_eq (preimage_join 1 g⁻¹ 1) R
  have mem {x} (m : x ∈ Ico (start (move c g)) (stop (move c g))) :
      x + c.G ((join g⁻¹ 1)⁻¹ • origin n) - c.G ((join h⁻¹ 1)⁻¹ • origin n) ∈ Ico (start (move c h)) (stop (move c h)) := by
    obtain ⟨r, R, rfl⟩ := Chain.exists_time _ (t.mem_times m.2)
    have a := at_move.1 ⟨t.sharp, R, (mem_stay R).1 (t.mem m.1 m.2)⟩
    have b : At c h r := ⟨a.sharp, a.atomic, a.eq.trans e⟩
    rw [time g a.atomic, ← time h a.atomic, add_sub_cancel_right, ← b.stays.stay_eq]
    exact (mem_stay (at_move.2 b).atomic).2 (at_move.2 b).eq
  refine not_lt.1 fun l => ?_
  have a := mem ⟨le_rfl, t.start_lt⟩
  simp only [duration] at l
  linarith [a.1, (mem (x := start (move c g) + stop (move c h) - start (move c h)) ⟨by linarith [a.1, a.2], by linarith⟩).2]

end
end FormsAsCovers.Graph.Horoball
