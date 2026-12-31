import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.LatticeChains

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Tube
open Matrix hiding vec diag
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {c c' : Chain n} {r s s' R : ℝ} {u : Fin n → ℝ} {g : GL (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}

structure Moved (c' c : Chain n) (g : GL (Fin n) ℝ) : Prop where
  sharp : c'.z = 0
  stab (r : ℝ) : c'.fwd.stab r = (move c g).fwd.stab r

theorem moved (z : c.z = 0) : Moved (move c g) c g := ⟨by simpa, fun _ => rfl⟩

theorem moved_mirror (z : c.mirror.z = 0) : Moved (move c g).mirror c.mirror (dual g) := ⟨(mirror_sharp _).2 z, fun _ => move_mirror_stab⟩

theorem commute_dual (h : Commute g.1 (B.mat ℝ)) : Commute (dual g).1 (B.dual.mat ℝ) := by
  have := congrArg transpose h.units_inv_left.eq.symm
  rwa [transpose_mul, transpose_mul] at this

namespace Moved
variable (m : Moved c' c g)
include m

theorem atomic : c'.Atomic r ↔ c.Atomic r := by rw [Atomic, m.stab, ← Atomic, atomic_smul]

theorem ball : u ∈ Horoball.ball c' r ↔ g.1 *ᵥ u ∈ Horoball.ball c r := ball_of_stab fun _ => by rw [m.stab, mem_stab_inv]

theorem modular (A : Modular B c) (h : Commute g.1 (B.mat ℝ)) : Modular B c' := by
  have e (x) : (join g 1).1 *ᵥ B.mat 𝔸 *ᵥ x = B.mat 𝔸 *ᵥ (join g 1).1 *ᵥ x := by
    rw [join_apply, join_apply]
    refine ext_parts (congrArg (WithLp.toLp 2) (.trans ?_ (re_mat (B := B)).symm)) (by simp [finite_mat])
    change g.1 *ᵥ re _ = B.mat ℝ *ᵥ g.1 *ᵥ re x
    rw [re_mat, mulVec_mulVec, h.eq, mulVec_mulVec]
  have core (x) : x ∈ c'.core ↔ (join g 1).1 *ᵥ x ∈ c.core := by simp only [mem_core, m.atomic, m.stab, mem_stab_inv]
  exact ⟨m.sharp, fun {r x} => by simpa only [m.atomic, m.stab, mem_stab_inv, e] using A.stab, fun {x} => by simpa only [core, e] using A.core⟩

theorem periodic {π} (p : Periodic B c π) (h : Commute g.1 (B.mat ℝ)) : Periodic B c' π := fun r R => (p r (m.atomic.1 R)).imp fun _ => .imp_right fun l u k =>
  m.ball.2 (by simpa only [mulVec_mulVec, (B.commute_rot h π).eq] using l _ (m.ball.1 k))

end Moved

theorem eventually_near {δ : ℝ} (p : 0 < δ) : ∀ᶠ T : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ∀ u, ‖T *ᵥ u - u‖ ≤ δ * ‖u‖ := by
  have h : Continuous fun T : Matrix (Fin n) (Fin n) ℝ => (toLin' T).toContinuousLinearMap := continuous_clm_apply.2 fun u => continuous_id.matrix_mulVec continuous_const
  filter_upwards [(h.tendsto 1).eventually (Metric.closedBall_mem_nhds _ p)] with T l u
  simpa using ContinuousLinearMap.le_of_opNorm_le _ (mem_closedBall_iff_norm.1 l) u

variable (B) in
structure IsNear (T : Matrix (Fin n) (Fin n) ℝ) : Prop where
  le (u : Fin n → ℝ) : ‖T *ᵥ u - u‖ ≤ 2⁻¹ * ‖u‖
  comm (a) : ‖(T * B.mat ℝ - B.mat ℝ * T) *ᵥ Pi.single a 1‖ < 2⁻¹
  det : T.det ≠ 0

variable (B) in
theorem eventually_isNear : ∀ᶠ T in 𝓝 1, IsNear B T := by
  have this (a : Fin n) : ∀ᶠ T : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, ‖(T * B.mat ℝ - B.mat ℝ * T) *ᵥ Pi.single a 1‖ < 2⁻¹ :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by rw [one_mul, mul_one, sub_self, zero_mulVec]; simp)
  filter_upwards [eventually_near (δ := 2⁻¹) (by simp), eventually_all.2 this, continuous_id.matrix_det.continuousAt.eventually_ne (y := 0) (by simp)] with T using .mk

namespace IsNear
variable (h : IsNear B T)
include h

theorem eq_zero {v} (l : ∀ b, v b ≠ 0 → |(T *ᵥ int v) b| < 2⁻¹) : v = 0 := funext fun a => by_contra fun z => by
  have : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨b, max⟩ := Finite.exists_max fun b => |v b|
  have one := (Int.one_le_abs z).trans (max a)
  have x : ‖int v‖ ≤ |(v b : ℝ)| := (pi_norm_le_iff_of_nonempty _).2 fun a => by rw [int_apply, Real.norm_eq_abs]; exact_mod_cast max a
  have y : |(T *ᵥ int v) b - v b| ≤ _ := (norm_le_pi_norm _ b).trans (h.le (int v))
  have o : (1 : ℝ) ≤ |(v b : ℝ)| := by exact_mod_cast one
  linarith [l b (abs_pos.1 one), abs_sub_abs_le_abs_sub (v b : ℝ) ((T *ᵥ int v) b), abs_sub_comm (v b : ℝ) ((T *ᵥ int v) b)]

theorem tiny {v} (l : ‖T *ᵥ int v‖ < 2⁻¹) : T *ᵥ int v = 0 := by simp [h.eq_zero fun b _ => (norm_le_pi_norm _ b).trans_lt l]

omit h in
theorem commute_of (e : ∀ a, (T * B.mat ℝ - B.mat ℝ * T) *ᵥ Pi.single a 1 = 0) : Commute T (B.mat ℝ) :=
  sub_eq_zero.1 (ext_of_mulVec_single fun a => by rw [e, zero_mulVec])

end IsNear

theorem Modular.commute (A : Modular B c) (h : IsNear B g.1) (s : Stays (move c g)) : Commute g.1 (B.mat ℝ) := IsNear.commute_of fun a => by
  obtain ⟨r, t⟩ := stays_move.1 s
  have m (v) : g.1 *ᵥ int v ∈ Horoball.ball c r := t.eq.ge (mem_lat.2 ⟨v, rfl⟩)
  obtain ⟨v, e⟩ := mem_lat.1 (t.eq.le (sub_mem (m (B.mat ℤ *ᵥ Pi.single a 1)) (A.ball t.atomic (m (Pi.single a 1)))))
  rw [← Blocks.mat_int, int_single, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec] at e
  exact e ▸ h.tiny (e ▸ h.comm a)

variable (B i) in
structure Short (R : ℝ) (c : Chain n) (T : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Prop extends Modular B c where
  atomic : c.Atomic s
  mem {v} : B.Off i v → T *ᵥ int v ∈ Horoball.ball c s
  other {a} : B.blk a = i → T *ᵥ Pi.single a 1 = Pi.single a 1
  span : ∀ u ∈ Horoball.ball c s, ‖u‖ ≤ R → ∃ v, B.Off i v ∧ T *ᵥ int v = u

theorem mulVec_congr {T' : Matrix (Fin n) (Fin n) ℝ} (e : ∀ a, u a ≠ 0 → T *ᵥ Pi.single a 1 = T' *ᵥ Pi.single a 1) : T *ᵥ u = T' *ᵥ u := by
  rw [pi_eq_sum_univ' u, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases z : u a = 0
  · simp [z]
  · rw [mulVec_smul, mulVec_smul, e a z]

namespace Short
variable (S : Short B i R c T s)
include S

theorem eq_zero (h : IsNear B T) (m : u ∈ Horoball.ball c s) (l : ‖u‖ ≤ R) (o : ∀ b, B.blk b ≠ i → |u b| < 2⁻¹) : u = 0 := by
  obtain ⟨v, f, rfl⟩ := S.span u m l
  simp [h.eq_zero fun b z => o b (mt (f b) z)]

theorem tiny (h : IsNear B T) (one : 1 ≤ R) (m : u ∈ Horoball.ball c s) (l : ‖u‖ < 2⁻¹) : u = 0 :=
  S.eq_zero h m (by linarith) fun b _ => (norm_le_pi_norm u b).trans_lt l

theorem commute (h : IsNear B T) (one : 1 ≤ R) : Commute T (B.mat ℝ) := IsNear.commute_of fun a => S.tiny h one (by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  by_cases e : B.blk a = i
  · rw [S.other e, mulVec_congr (T' := 1) fun b z => (S.other ((by_contra fun q => z (by simpa using B.mat_block ℝ q) : B.blk b = B.blk a).trans e)).trans (one_mulVec _).symm]
    simp
  · have o : B.Off i (Pi.single a (1 : ℤ)) := fun b q => Pi.single_eq_of_ne (by grind) _
    rw [← int_single, Blocks.mat_int]
    exact sub_mem (S.mem fun b q => B.mulVec_eq_zero fun d e => o d (e.trans q)) (S.ball S.atomic (S.mem o))) (h.comm a)

theorem half (m : Moved c' c g) (h : IsNear B g.1) (comm : Commute g.1 (B.mat ℝ)) (e : ∀ a, B.blk a ≠ i → g.1 *ᵥ Pi.single a 1 = T *ᵥ Pi.single a 1)
    (l : ∀ w, ‖w‖ ≤ 2 → 2 * ‖B.pt i w‖ ≤ R) : Half B i c' s ∧ Long B i c' s := by
  have eq {v} (o : B.Off i v) : g.1 *ᵥ int v = T *ᵥ int v := mulVec_congr fun a z => e a (mt (o.int a) z)
  refine ⟨⟨m.modular S.toModular comm, m.atomic.2 S.atomic, fun {a} e => ?_⟩, fun w le k => ?_⟩
  · have o : B.Off i (Pi.single a (1 : ℤ)) := fun b q => Pi.single_eq_of_ne (by grind) _
    rw [m.ball, ← int_single, eq o]; exact S.mem o
  obtain ⟨v, o, q⟩ := S.span _ (m.ball.1 k) (by linarith [l w le, h.le (B.pt i w), norm_sub_norm_le (g.1 *ᵥ B.pt i w) (B.pt i w), norm_nonneg (B.pt i w)])
  have q := mulVec_injective_of_isUnit g.isUnit ((eq o).trans q)
  exact (Blocks.rot_eq_zero.1 (funext fun a => (eq_or_ne (B.blk a) i).elim (fun e => (congrFun q a).symm.trans (o.int a e)) ((B.on_gen i).rot w a))).resolve_right (B.gen_ne_zero i)

end Short

variable (B i)

def combinedFrame (T : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := T.1 * (1 - B.proj i) + T.2⁻¹ᵀ * B.proj i

theorem continuousAt_dual (z : T.det ≠ 0) : ContinuousAt (fun T : Matrix (Fin n) (Fin n) ℝ => T⁻¹ᵀ) T :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAt_matrix_inv T (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ z))

theorem continuousAt_combinedFrame {T : _ × Matrix (Fin n) (Fin n) ℝ} (z : T.2.det ≠ 0) : ContinuousAt (combinedFrame B i) T :=
  (continuousAt_fst.mul continuousAt_const).add (((continuousAt_dual z).comp continuousAt_snd).mul continuousAt_const)

theorem tendsto_combinedFrame : Tendsto (combinedFrame B i) (𝓝 1) (𝓝 1) := by simpa [combinedFrame] using (continuousAt_combinedFrame B i (T := 1) (by simp)).tendsto

theorem eventually_pt : ∀ᶠ R in atTop, ∀ w, ‖w‖ ≤ 2 → 2 * ‖B.pt i w‖ ≤ R := by
  obtain ⟨C, h⟩ := (isCompact_closedBall (0 : B.field) 2).exists_bound_of_continuousOn (f := B.pt i) (by unfold Blocks.pt; fun_prop)
  filter_upwards [eventually_ge_atTop (2 * C)] with R l w m using by linarith [h w (mem_closedBall_zero_iff.2 m)]

theorem eventually_horo : ∀ᶠ R in atTop, ∀ᶠ T in 𝓝 1, ∀ {c s r s'}, Short B i R c T.1 s → Short B i R c T.1 r → s < r → Short B.dual i R c.mirror T.2 s' →
    ∃ g : GL (Fin n) ℝ, g.1 = combinedFrame B i T ∧ Commute g.1 (B.mat ℝ) ∧ Deep B i (move c g) s s' ∧
      ∀ a, B.blk a ≠ i → g.1 *ᵥ Pi.single a 1 = T.1 *ᵥ Pi.single a 1 ∧ (dual g).1 *ᵥ Pi.single a 1 = T.2 *ᵥ Pi.single a 1 := by
  obtain ⟨a, rfl⟩ := B.exists_mem i
  obtain ⟨R₀, long⟩ := exists_long a (δ := 2⁻¹) (by simp)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop R₀, eventually_pt B (B.blk a), eventually_pt B.dual (B.blk a)] with R one big l l'
  have t := tendsto_combinedFrame B (B.blk a)
  have t' : Tendsto (fun T => (combinedFrame B (B.blk a) T)⁻¹ᵀ) (𝓝 1) (𝓝 1) := by simpa [Function.comp_def] using (continuousAt_dual (by simp)).tendsto.comp t
  filter_upwards [(eventually_isNear B).prod_nhds (eventually_isNear B.dual), t.eventually (eventually_isNear B), t'.eventually (eventually_isNear B.dual),
    (Continuous.tendsto' (f := fun T : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => T.2ᵀ * T.1) (by fun_prop) 1 1 (by simp)).eventually (eventually_isNear B)]
  rintro ⟨T, T'⟩ ⟨h, h'⟩ N N' prod c s r s' S U lt S'
  let g := GeneralLinearGroup.mkOfDetNeZero _ N.det
  have lt : s + s' < 0 := by
    linarith [long c r s' S.sharp S'.sharp U.atomic S'.atomic (fun u m l o => U.eq_zero h m (l.trans big) fun b e => o b (by grind)) fun _ => S'.tiny h' one]
  have comm : Commute g.1 (B.mat ℝ) := ((S.commute h one).mul_left ((Commute.one_left _).sub_left (B.commute_proj _))).add_left
    (.mul_left (by simpa [dual] using commute_dual (g := .mkOfDetNeZero _ h'.det) (S'.commute h' one)) (B.commute_proj _))
  have col (b d) : g.1 d b = if B.blk b = B.blk a then T'⁻¹ b d else T d b := by
    change combinedFrame B (B.blk a) (T, T') d b = _
    by_cases e : B.blk b = B.blk a <;> simp [combinedFrame, mul_sub, Blocks.proj, e]
  have left (b) (e : B.blk b ≠ B.blk a) : g.1 *ᵥ Pi.single b 1 = T *ᵥ Pi.single b 1 := by ext; simp [col, e]
  have right (b) (e : B.blk b ≠ B.blk a) : (dual g).1 *ᵥ Pi.single b 1 = T' *ᵥ Pi.single b 1 := by
    suffices g.1ᵀ *ᵥ T' *ᵥ Pi.single b 1 = Pi.single b 1 by
      conv_lhs => rw [← this, mulVec_mulVec, show (dual g).1 * g.1ᵀ = 1 from (dual g).mul_inv, one_mulVec]
    ext d
    rw [mulVec_single_one]
    by_cases q : B.blk d = B.blk a
    · simpa [mulVec, dotProduct, col, q, mul_apply, one_apply, Pi.single_apply] using congrFun₂ (nonsing_inv_mul T' h'.det.isUnit) d b
    have o {b} (e : B.blk b ≠ B.blk a) : B.Off (B.blk a) (Pi.single b (1 : ℤ)) := fun _ q => Pi.single_eq_of_ne (by grind) _
    obtain ⟨m, eq⟩ := exists_dot lt (S.mem (o q)) (S'.mem (o e))
    refine sub_eq_zero.1 (int_eq_zero_of_lt ⟨m - (Pi.single b 1 : Fin n → ℤ) d, ?_⟩ ?_)
    · simp only [int_single, mulVec_single_one] at eq
      simp [eq, mulVec, dotProduct, col, q, mul_comm, Pi.single_apply]
    have := (norm_le_pi_norm _ b).trans (prod.le (Pi.single d 1))
    rw [mulVec_single_one, Pi.norm_single] at this
    exact lt_of_le_of_lt (by simpa [mulVec, dotProduct, col, q, mul_apply, mul_comm, Pi.single_apply, eq_comm (a := b)] using this) two_inv_lt_one
  obtain ⟨H, L⟩ := S.half (moved S.sharp) N comm left l
  obtain ⟨H', L'⟩ := S'.half (moved_mirror (g := g) S'.sharp) (by simpa [dual, g] using N') (commute_dual comm) right l'
  exact ⟨g, rfl, comm, ⟨⟨H, H', lt⟩, L, L'⟩, fun b e => ⟨left b e, right b e⟩⟩

end
end FormsAsCovers.Graph.Horoball
