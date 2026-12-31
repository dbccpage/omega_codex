import Gln.GaussianModel.TensorProducts.Cycles.Defs
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.BoundedFrames
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.ChangeOfBasis
import Gln.GaussianModel.AllRanks.Zeros.AdelicLatticeMatrix

noncomputable section
namespace GaussianTensorProducts.Cycle.Tube
open Grand Grand.𝔸 Set Ages
open Grand.Chain (join origin)
open FormsAsCovers.Tube (ι diag grid stay start stop Accurate)
open FormsAsCovers.Graph (spanOf)
open scoped Matrix

variable {n q N d e : ℕ} {c : Chain n} {σ t t' : ℝ} {g h : GL (Fin n) 𝔸} {a b : GL (Fin n) ℝ} {k l : GL (Fin n) Zhat} {γ : GL (Fin n) ℚ} {x y : Fin n → 𝔸}
  {v : Fin n → ℤ}

theorem sharp_of_pos (z : 0 < c.zp q) : c.z = 0 := (mul_eq_zero.1 (c.z_mul_fibreWeight q)).resolve_right z.ne'

theorem one_away (pos : 0 < c.zp q) : 1 ∈ away c := Off.away ⟨sharp_of_pos pos, c.leg_prime.not_dvd_one⟩

theorem mul_away (pos : 0 < c.zp q) (a : N ∈ away c) (b : d ∈ away c) : N * d ∈ away c := ((off pos a).mul (off pos b)).away

theorem smul_away : away (g • c) = away c := by simp [away]

theorem join_mul : join a k * join b l = join (a * b) (k * l) := by simp [Chain.join, joinGL_mul]

theorem position_join : position (join a k) = -Real.log |a.1.det| := congrArg (-Real.log ·) (absDet_joinGL a ⟨k, rfl⟩)

theorem position_add : position (g * h) = position g + position h := by simp [FormsAsCovers.Tube.position, Real.log_mul, (absDet_pos _).ne', add_comm]

theorem position_neg : position g⁻¹ = -position g := by simp [FormsAsCovers.Tube.position]

theorem position_rat : position (h * ratGL γ) = position h := by simp [FormsAsCovers.Tube.position]

theorem exists_join (h : GL (Fin n) 𝔸) : ∃ a k γ, h = join a k * ratGL γ := by
  obtain ⟨a, γ, _, ⟨k, rfl⟩, e⟩ := exists_joinGL_mul h; exact ⟨a, k, γ, e⟩

theorem den_join : HasDen 1 (join a k) := fun i j => by
  rw [Nat.cast_one, one_mul, one_mul]; exact ⟨(k.1 i j).2, (k⁻¹.1 i j).2⟩

theorem den_inv (k : HasDen d g) : HasDen d g⁻¹ := fun i j => (k i j).symm

theorem den_mul (k : HasDen d g) (l : HasDen e h) : HasDen (d * e) (g * h) := fun i j => by
  simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Prod.snd_sum, Finset.mul_sum, Prod.snd_mul, Nat.cast_mul]
  exact ⟨sum_mem fun m _ => by convert mul_mem (k i m).1 (l m j).1 using 1; ring, sum_mem fun m _ => by convert mul_mem (l i m).2 (k m j).2 using 1; ring⟩

theorem den_mem (k : HasDen d g) {r} (m : finite x ∈ lattice (Fin n) r) : finite ((d : ℚ) • g.1 *ᵥ x) ∈ lattice (Fin n) r := by
  rw [← Matrix.smul_mulVec, finite_mulVec]
  exact mulVec_mem_of_integral (fun i j => by simpa [Nat.cast_smul_eq_nsmul, -nsmul_eq_mul, ← nsmul_eq_mul] using (k i j).1) m

theorem close_iff : Close N 0 x y ↔ real x = real y ∧ finite (x - y) ∈ lattice (Fin n) N :=
  ⟨fun h => ⟨sub_eq_zero.1 (norm_le_zero_iff.1 h.1), h.2⟩, fun h => ⟨by simp [h.1], h.2⟩⟩

theorem close_smul (z : d ≠ 0) : Close (d * N) 0 ((d : ℚ) • x) ((d : ℚ) • y) ↔ Close N 0 x y := by
  have z' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  rw [close_iff, close_iff, ← smul_sub, map_smul, map_smul, map_smul, smul_mem_lattice_iff z', smul_right_inj z', Nat.cast_mul, inv_mul_cancel_left₀ z']

def Agree (c : Chain n) (x y : Fin n → 𝔸) : Prop := ∀ N ∈ away c, Close N 0 x y

namespace Agree
variable (pos : 0 < c.zp q)
include pos

theorem real (h : Agree c x y) : real x = real y := (close_iff.1 (h 1 (one_away pos))).1

theorem int (h : Agree c x y) : finite x ∈ lattice (Fin n) 1 ↔ finite y ∈ lattice (Fin n) 1 := by
  simpa using add_mem_cancel_left (y := finite y) (h 1 (one_away pos)).2

theorem of_smul (a : d ∈ away c) (h : Agree c ((d : ℚ) • x) ((d : ℚ) • y)) : Agree c x y := fun _ m => (close_smul a.1).1 (h _ (mul_away pos a m))

theorem mulVec (k : HasDen d g) (a : d ∈ away c) (h : Agree c x y) : Agree c (g.1 *ᵥ x) (g.1 *ᵥ y) := .of_smul pos a fun N m =>
  close_iff.2 ⟨by simp only [map_smul, real_mulVec, h.real pos], by rw [← smul_sub, ← Matrix.mulVec_sub]; exact den_mem k (h N m).2⟩

end Agree

structure Holds (c : Chain n) (t : ℝ) (h : GL (Fin n) 𝔸) : Prop where
  den : ∃ d ∈ away c, HasDen d h
  time : t ∈ c.times 1
  ex (v : Fin n → ℚ) : finite (h.1 *ᵥ rat v) ∈ lattice (Fin n) 1 → ∃ x ∈ c.group 1 t, Agree c x (h.1 *ᵥ rat v)
  only : ∀ x ∈ c.group 1 t, finite x ∈ lattice (Fin n) 1 → ∃ v, Agree c x (h.1 *ᵥ rat v)

theorem int_join : finite ((join a k).1 *ᵥ x) ∈ lattice (Fin n) 1 ↔ finite x ∈ lattice (Fin n) 1 := by
  rw [Chain.join, joinGL_mulVec, finite_vec]; exact integralGL_mem_iff ⟨k, rfl⟩

theorem real_join : real ((join a k).1 *ᵥ diag v) = WithLp.toLp 2 (a.1 *ᵥ ι v) := by rw [Chain.join, joinGL_mulVec, real_vec, FormsAsCovers.Tube.real_diag]

theorem join_one : join (1 : GL (Fin n) ℝ) 1 = 1 := by simp [Chain.join]

theorem shift_inv : (g⁻¹ • c).G (g⁻¹ • origin n) = -c.G (g • origin n) := by
  rw [Chain.smul_G, inv_smul_smul, FormsAsCovers.Tube.act_zero, FormsAsCovers.Tube.integral_act, Chain.integral_origin c.dim_ne_zero]; simp [Chain.origin_zero, Chain.G_origin]

namespace Holds
variable (H : Holds c t h) (pos : 0 < c.zp q)
include H

theorem change (e : h = g * ratGL γ) (den : ∃ d ∈ away c, HasDen d g) : Holds c t g := by
  have key (v) : h.1 *ᵥ rat v = g.1 *ᵥ rat (γ.1 *ᵥ v) := by rw [e, ← rationalGL_mulVec, Matrix.mulVec_mulVec, Units.val_mul]
  refine ⟨den, H.time, fun v => ?_, fun x m i => let ⟨v, a⟩ := H.only x m i; ⟨_, key v ▸ a⟩⟩
  simpa only [key, Matrix.mulVec_mulVec, γ.mul_inv, Matrix.one_mulVec] using H.ex (γ⁻¹.1 *ᵥ v)

include pos

theorem smul (k : HasDen d g) (a : d ∈ away c) : Holds (g⁻¹ • c) (t - c.G (g • origin n)) (g⁻¹ * h) := by
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.1
  have same : Agree (g⁻¹ • c) = Agree c := by unfold Agree; rw [smul_away]
  have back (x) : g⁻¹.1 *ᵥ g.1 *ᵥ x = x := FormsAsCovers.Tube.mulVec_inv g⁻¹ x
  obtain ⟨e, m, l⟩ := H.den
  constructor <;> simp only [same, smul_away, k.mem_times pos a, k.mem_group pos a, sub_add_cancel, Units.val_mul, ← Matrix.mulVec_mulVec, H.time]
  · exact ⟨_, mul_away pos a m, den_mul (den_inv k) l⟩
  · intro v i
    obtain ⟨x, m, e⟩ := H.ex ((d : ℚ) • v) (by simpa only [map_smul, Matrix.mulVec_smul, FormsAsCovers.Tube.mulVec_inv] using den_mem k i)
    refine ⟨g⁻¹.1 *ᵥ (d : ℚ)⁻¹ • x, by rw [FormsAsCovers.Tube.mulVec_inv]; exact c.inv_smul_mem_group 1 (sharp_of_pos pos) (off pos a).leg m,
      .mulVec pos (den_inv k) a (.of_smul pos a ?_)⟩
    rwa [smul_inv_smul₀ z, ← Matrix.mulVec_smul, ← map_smul]
  intro x m i
  obtain ⟨v, e⟩ := H.only _ ((off pos a).smul_mem.2 m) (den_mem k i)
  refine ⟨(d : ℚ)⁻¹ • v, back x ▸ Agree.mulVec pos (den_inv k) a (.of_smul pos a ?_)⟩
  rwa [map_smul, Matrix.mulVec_smul, smul_inv_smul₀ z]

omit H in
theorem of_smul (H : Holds (g⁻¹ • c) t h) (k : HasDen d g) (a : d ∈ away c) : Holds c (t + c.G (g • origin n)) (g * h) := by
  simpa [shift_inv] using H.smul (q := q) (by simpa) (den_inv k) (by rwa [smul_away])

theorem points_eq (e : h = join a k * ratGL γ) : (points c t : Set (Euc (Fin n))) = spanOf a.1 := by
  replace H := H.change e ⟨1, one_away pos, den_join⟩
  refine Set.ext fun u => ⟨fun ⟨x, m, r, i⟩ => ?_, fun ⟨v, r⟩ => ?_⟩
  · obtain ⟨v, e⟩ := H.only x m i
    obtain ⟨w, o⟩ := FormsAsCovers.Tube.exists_diag (int_join.1 ((e.int pos).1 i))
    exact ⟨w, by rw [← r, e.real pos, ← o, real_join]⟩
  have i := (int_join (a := a) (k := k)).2 (FormsAsCovers.Tube.finite_diag_mem v)
  obtain ⟨x, m, e⟩ := H.ex _ (FormsAsCovers.Tube.diag_eq ▸ i)
  rw [← FormsAsCovers.Tube.diag_eq] at e
  exact ⟨x, m, ((e.real pos).trans real_join).trans r, (e.int pos).2 i⟩

theorem mem : t ∈ timesAt c (position h) := let ⟨a, k, γ, e⟩ := exists_join h
  ⟨sharp_of_pos pos, H.time, a, by rw [e, position_rat, position_join, neg_neg, Real.exp_log (abs_pos.2 a.det_ne_zero)], H.points_eq pos e⟩

theorem isAt : At c h := by
  obtain ⟨d, a, k⟩ := H.den
  have pos' : 0 < (h⁻¹ • c).zp q := by simpa
  have K := inv_mul_cancel h ▸ H.smul pos k a
  have m : _ ∈ stay (h⁻¹ • c) (grid n) :=
    ⟨K.time, SetLike.ext' ((K.points_eq pos' (a := 1) (k := 1) (γ := 1) (by simp [join_one])).trans FormsAsCovers.Graph.GraphBandOrders.spanOf_one)⟩
  have s : Stays (h⁻¹ • c) := ⟨sharp_of_pos pos', _, m⟩
  refine ⟨H.den, s, fun {N} b v => ?_⟩
  obtain ⟨x, g, r, i⟩ := s.start_mem.2.ge (FormsAsCovers.Tube.ι_mem v)
  obtain ⟨y, g', e⟩ := K.ex (v ·) (by simpa [FormsAsCovers.Tube.diag_eq] using FormsAsCovers.Tube.finite_diag_mem v)
  rw [← FormsAsCovers.Tube.diag_eq, Units.val_one, Matrix.one_mulVec] at e
  rw [← smul_away (g := h⁻¹)] at b
  exact ⟨x, g, r, (((off pos' b).close K.time (Chain.group_mono _ 1 (FormsAsCovers.Tube.start_le m) g) g' (sub_mem i ((e.int pos').2 (FormsAsCovers.Tube.finite_diag_mem v)))
    (by simp [r, e.real pos'])).trans (e N b)).2⟩

end Holds

theorem holds_of_stay (A : At c h) (pos : 0 < c.zp q) (m : t ∈ stay (h⁻¹ • c) (grid n)) : Holds c (t + c.G (h • origin n)) h := by
  obtain ⟨d, a, k⟩ := A.den
  have pos' : 0 < (h⁻¹ • c).zp q := by simpa
  have key {x v} (g : x ∈ (h⁻¹ • c).group 1 t) (r : real x = ι v) (i : finite x ∈ lattice (Fin n) 1) : Agree (h⁻¹ • c) x (diag v) := fun N b => by
    obtain ⟨y, g', r', e⟩ := A.accurate (smul_away ▸ b) v
    simpa using ((off pos' b).close m.1 g (Chain.group_mono _ 1 (FormsAsCovers.Tube.start_le m) g') (sub_mem i (FormsAsCovers.Tube.integral_of_sub e)) (r.trans r'.symm)).trans
      (close_iff.2 ⟨r'.trans FormsAsCovers.Tube.real_diag.symm, e⟩)
  suffices H : Holds (h⁻¹ • c) t 1 by simpa using H.of_smul pos k a
  refine ⟨⟨1, one_away pos', join_one ▸ den_join⟩, m.1, fun v => ?_, fun x g i => ?_⟩ <;> simp only [Units.val_one, Matrix.one_mulVec]
  · intro i
    obtain ⟨w, e⟩ := FormsAsCovers.Tube.exists_diag i
    obtain ⟨x, g, r, i⟩ := m.2.ge (FormsAsCovers.Tube.ι_mem w)
    exact ⟨x, g, e ▸ key g r i⟩
  obtain ⟨w, r⟩ := m.2.le ⟨x, g, rfl, i⟩
  exact ⟨_, FormsAsCovers.Tube.diag_eq ▸ key g r.symm i⟩

theorem finite_join (k : GL (Fin n) Zhat) (v : Fin n → ℤ) (i) : finite ((join a k).1 *ᵥ diag v) i = ((k.1 *ᵥ (v ·)) i).1 := by
  rw [Chain.join, joinGL_mulVec, finite_vec]; simp [Matrix.mulVec, dotProduct]

theorem exists_holds_one (pos : 0 < c.zp q) (m : t ∈ stay c (grid n)) : ∃ k, Holds c t (join 1 k) := by
  choose x mem re int using fun j => m.2.ge (FormsAsCovers.Tube.ι_mem (Pi.single j 1))
  let A : Matrix (Fin n) (Fin n) Zhat := .of fun i j => ⟨_, mem_lattice_one.1 (int j) i⟩
  have ex (v : Fin n → ℤ) : ∃ y ∈ c.group 1 t, real y = ι v ∧ ∀ i, finite y i = ((A *ᵥ (v ·)) i).1 :=
    ⟨∑ j, v j • x j, sum_mem fun j _ => zsmul_mem (mem j) _, by
      simp only [map_sum, map_zsmul, re]; ext i; simp [Pi.single_apply], fun i => by
      simp [A, Matrix.mulVec, dotProduct, mul_comm, Prod.snd_sum]⟩
  choose y mem re fin using ex
  have int (v) : finite (y v) ∈ lattice (Fin n) 1 := mem_lattice_one.2 fun i => fin v i ▸ Subtype.prop _
  let S (N : away c) : Set (GL (Fin n) 𝔸f) := integralGL (Fin n) ∩ ⋂ (i) (j), {k | k.1 i j - A i j ∈ multiples N.1}
  have closed (N : away c) : IsClosed (⋂ (i) (j), {k : GL (Fin n) 𝔸f | k.1 i j - A i j ∈ multiples N.1}) := isClosed_iInter fun i => isClosed_iInter fun j =>
    isCompact_multiples.isClosed.preimage ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  have : Nonempty (away c) := ⟨⟨1, one_away pos⟩⟩
  have anti {N M : away c} (l : N.1 ∣ M) : S M ⊆ S N := inter_subset_inter_right _ (iInter₂_mono fun _ _ _ m => multiples_le_of_dvd l m)
  have ne (N : away c) : (S N).Nonempty := by
    have : NeZero N.1 := ⟨N.2.1⟩
    let W := Window.sym N.1
    have size : W.size = N * N := by simp [W, Window.sym, sq]
    have o : Off c W.size := size ▸ (off pos N.2).mul (off pos N.2)
    have : NeZero W.size := ⟨o.ne_zero⟩
    obtain ⟨u, e⟩ : IsUnit (A.map W.residue) := by
      rw [← Matrix.mulVec_surjective_iff_isUnit, ← Finite.injective_iff_surjective]
      refine (injective_iff_map_eq_zero (A.map W.residue).mulVecLin).2 fun w z => ?_
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective.comp_left w
      have z' : (W.size : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne_zero
      obtain ⟨w, r⟩ := m.2.le ⟨_, c.inv_smul_mem_group 1 o.sharp o.leg (mem v), rfl, by
        rw [map_smul, smul_mem_lattice_iff (inv_ne_zero z'), inv_inv, mul_one]
        refine mem_lattice.2 fun i => fin v i ▸ W.residue_eq_zero.1 ?_
        simpa [Matrix.mulVec, dotProduct] using congrFun z i⟩
      rw [map_smul, re, eq_inv_smul_iff₀ z', Nat.cast_smul_eq_nsmul, ← map_nsmul] at r
      ext i; simp [← FormsAsCovers.Tube.ι_injective r]
    obtain ⟨k, rfl⟩ := Zero.exists_liftGL u
    refine ⟨_, ⟨k, rfl⟩, mem_iInter₂.2 fun i j => multiples_le_of_dvd ⟨_, size⟩ ((W.residue_eq_zero (y := k.1 i j - A i j)).1 ?_)⟩
    rw [map_sub, sub_eq_zero]; exact congrFun₂ e i j
  obtain ⟨_, all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun N M => ⟨⟨_, mul_away pos N.2 M.2⟩, anti (dvd_mul_right ..), anti (dvd_mul_left ..)⟩) ne (fun N => isCompact_integralGL.inter_right (closed N))
    fun N => isCompact_integralGL.isClosed.inter (closed N)
  obtain ⟨k, rfl⟩ := (mem_iInter.1 all this.some).1
  have key (v) : Agree c (y v) ((join 1 k).1 *ᵥ diag v) := fun N a => .symm <| close_iff.2 ⟨by simp [real_join, re], mem_lattice.2 fun i => by
    rw [map_sub, Pi.sub_apply, fin, finite_join]
    convert sum_mem (t := .univ) fun j _ => zsmul_mem (mem_iInter₂.1 (mem_iInter.1 all ⟨N, a⟩).2 i j).out (v j)
    simp [Matrix.mulVec, dotProduct, mul_sub, mul_comm]⟩
  refine ⟨k, ⟨1, one_away pos, den_join⟩, m.1, fun v i => ?_, fun x g i => ?_⟩
  · obtain ⟨w, e⟩ := FormsAsCovers.Tube.exists_diag (int_join.1 i)
    exact ⟨_, mem w, e ▸ key w⟩
  obtain ⟨w, r⟩ := m.2.le ⟨x, g, rfl, i⟩
  exact ⟨(w ·), fun N a => by
    simpa [FormsAsCovers.Tube.diag_eq] using ((off pos a).close m.1 g (mem w) (sub_mem i (int w)) (by rw [re, r])).trans (key w N a)⟩

theorem timesAt_stay (s : Stays c) : timesAt c 0 = stay c (grid n) := (FormsAsCovers.Graph.GraphBandOrders.timesAt_zero s).trans s.stay_eq.symm

theorem exists_holds (pos : 0 < c.zp q) (m : t ∈ timesAt c σ) : ∃ h, Holds c t h ∧ position h = σ := by
  obtain ⟨a, d, e⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_stays m
  have s := FormsAsCovers.Graph.GraphBandOrders.stays_join m.1 m.2.1 e
  obtain ⟨k, H⟩ := exists_holds_one (c := (join a 1)⁻¹ • c) (q := q) (t := t - c.G (join a 1 • origin n)) (by simpa) <| by
    rw [← timesAt_stay s, FormsAsCovers.Tube.join_inv, show 0 = σ - Real.log |a⁻¹.1.det| by simp_all, FormsAsCovers.Graph.GraphBandOrders.timesAt_join]
    simpa [FormsAsCovers.Tube.join_inv]
  exact ⟨_, sub_add_cancel t _ ▸ H.of_smul pos den_join (one_away pos), by rw [join_mul, mul_one, position_join, d, neg_neg]⟩

theorem holds_of_at (A : At c h) (pos : 0 < c.zp q) (m : t ∈ timesAt c (position h)) : Holds c t h := by
  obtain ⟨g, H, e⟩ := exists_holds pos m
  obtain ⟨d, a, k⟩ := A.den
  have := (H.smul pos k a).mem (q := q) (by simpa)
  rw [position_add, position_neg, e, neg_add_cancel, timesAt_stay A.stays] at this
  simpa using holds_of_stay A pos this

theorem Holds.rebase (H : Holds c t h) (pos : 0 < c.zp q) (e : (points c t : Set (Euc (Fin n))) = spanOf b.1) :
    ∃ k γ, h = join b k * ratGL γ ∧ Holds c t (join b k) := by
  obtain ⟨a, k, γ, o⟩ := exists_join h
  rw [H.points_eq pos o] at e
  obtain ⟨A, x⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_int e.le
  obtain ⟨B, y⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_int e.ge
  obtain ⟨U, rfl⟩ : IsUnit A := .of_mul_eq_one B <| Matrix.map_injective (Int.cast_injective (α := ℝ)) <| b.mul_right_inj.1 <| by
    beta_reduce; erw [Matrix.map_mul (f := Int.castRingHom ℝ), ← mul_assoc, x, y]; simp
  have e : h = join b (k * (Matrix.GeneralLinearGroup.map (Int.castRingHom _) U)⁻¹) * ratGL (.map (Int.castRingHom _) U * γ) := by
    rw [map_mul, ← mul_assoc, o, show ratGL (.map (Int.castRingHom _) U) = join (.map (Int.castRingHom _) U) (.map (Int.castRingHom _) U) by
      ext : 2; exact Prod.ext (by simp [ratGL, Chain.join, joinGL]) (by simp [ratGL, Chain.join, joinGL]), join_mul, inv_mul_cancel_right]
    congr; exact Units.ext x.symm
  exact ⟨_, _, e, H.change e ⟨1, one_away pos, den_join⟩⟩

theorem Holds.address (H : Holds c t (join a k)) (pos : 0 < c.zp q) (m : x ∈ c.group 1 t) (i : finite x ∈ lattice (Fin n) 1)
    (r : real x = WithLp.toLp 2 (a.1 *ᵥ ι v)) : Agree c x ((join a k).1 *ᵥ diag v) := by
  obtain ⟨w, e⟩ := H.only x m i
  obtain ⟨u, o⟩ := FormsAsCovers.Tube.exists_diag (int_join.1 ((e.int pos).1 i))
  rw [e.real pos, ← real_join (k := k), FormsAsCovers.Tube.real_inj, ← o, FormsAsCovers.Tube.real_diag, FormsAsCovers.Tube.real_diag] at r
  rwa [← FormsAsCovers.Tube.ι_injective r, o]

theorem level_eq {F} (h : HasLevel N F)
    (e : ∀ j, finite ((join a k).1 *ᵥ diag (Pi.single j 1)) - finite ((join b l).1 *ᵥ diag (Pi.single j 1)) ∈ lattice (Fin n) N) : F (join a k) = F (join a l) := by
  rw [← h (k * l⁻¹) (fun i j => ?_) (join a l), join_mul, one_mul, inv_mul_cancel_right]
  rw [← l.mul_inv, Units.val_mul, ← sub_mul, Matrix.mul_apply]
  refine Finset.dvd_sum fun m _ => Dvd.dvd.mul_right ?_ _
  obtain ⟨z, int, o⟩ := mem_multiples.1 (mem_lattice.1 (e m) i)
  rw [Pi.sub_apply, finite_join, finite_join, Nat.cast_smul_eq_nsmul] at o
  exact ⟨⟨z, int⟩, Subtype.ext (by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using o.symm)⟩

theorem basis_of_det (m : t ∈ timesAt c σ) {A : Matrix (Fin n) (Fin n) ℝ} (sub : spanOf A ⊆ points c t) (z : A.det ≠ 0) (l : σ + Real.log |A.det| ≤ 69 / 100) :
    (points c t : Set (Euc (Fin n))) = spanOf A ∧ σ = -Real.log |A.det| := by
  obtain ⟨-, -, g, d, e⟩ := m
  obtain ⟨M, rfl⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_int (e ▸ sub)
  rw [Matrix.det_mul, ← Int.cast_det] at *
  have p : 0 < |(M.det : ℝ)| := abs_pos.2 (right_ne_zero_of_mul z)
  rw [abs_mul, d, Real.log_mul (Real.exp_ne_zero _) p.ne', Real.log_exp] at l ⊢
  have lt : |(M.det : ℝ)| < 2 := (Real.log_lt_log_iff p two_pos).1 (by linarith [Real.log_two_gt_d9])
  have one : |M.det| = 1 := by
    rw [← Int.cast_abs] at p lt
    have := Int.cast_pos.1 p; have := (Int.cast_lt (R := ℝ) (n := 2)).1 (lt.trans_eq (by simp)); omega
  exact ⟨e.trans (FormsAsCovers.Graph.GraphBandOrders.spanOf_unit (Int.isUnit_iff_abs_eq.2 one)).symm, by rw [← Int.cast_abs, one]; simp⟩

end GaussianTensorProducts.Cycle.Tube
