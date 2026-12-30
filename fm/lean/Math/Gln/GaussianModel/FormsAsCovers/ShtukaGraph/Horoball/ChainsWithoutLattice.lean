import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.BallRealPoints
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.IntegralMatrixBlocks

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory Tube
open Matrix hiding vec diag
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {c : Chain n} {r s s' : ℝ} {u w : Fin n → ℝ} {x y : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

variable (B) in
structure Modular (c : Chain n) : Prop where
  sharp : c.z = 0
  stab {r : ℝ} {x : Fin n → 𝔸} : c.Atomic r → x ∈ c.fwd.stab r → B.mat 𝔸 *ᵥ x ∈ c.fwd.stab r
  core {x : Fin n → 𝔸} : x ∈ c.core → B.mat 𝔸 *ᵥ x ∈ c.core

theorem re_mat : re (B.mat 𝔸 *ᵥ x) = B.mat ℝ *ᵥ re x := B.map_mulVec (RingHom.fst ℝ 𝔸f) x

theorem finite_mat : finite (B.mat 𝔸 *ᵥ x) = B.mat 𝔸f *ᵥ finite x := B.map_mulVec (RingHom.snd ℝ 𝔸f) x

theorem mat_mem {q} (m : finite x ∈ lattice (Fin n) q) : finite (B.mat 𝔸 *ᵥ x) ∈ lattice (Fin n) q :=
  finite_mat (B := B) ▸ mulVec_mem_of_integral (fun _ _ => intCast_mem _ _) m

theorem Modular.ball (A : Modular B c) (R : c.Atomic r) (m : u ∈ ball c r) : B.mat ℝ *ᵥ u ∈ ball c r := by
  rw [mem_ball] at m
  obtain ⟨x, m, rfl⟩ := m
  exact mem_ball.2 ⟨_, ⟨A.stab R m.1, mat_mem m.2⟩, re_mat⟩

variable (B i) in
def Blocks.LiesOnLine {R : Type*} [Zero R] (u : Fin n → R) : Prop := ∀ a, B.blk a ≠ i → u a = 0

variable (B i) in
def Blocks.Off {R : Type*} [Zero R] (u : Fin n → R) : Prop := ∀ a, B.blk a = i → u a = 0

variable (B i) in
structure Half (c : Chain n) (s : ℝ) : Prop extends Modular B c where
  atomic : c.Atomic s
  mem {a} : B.blk a ≠ i → Pi.single a 1 ∈ ball c s

variable (B i) in
structure Horo (c : Chain n) (s s' : ℝ) : Prop extends Half B i c s where
  right : Half B.dual i c.mirror s'
  lt : s + s' < 0

theorem Half.int_mem (H : Half B i c s) {v} (o : B.Off i v) : int v ∈ Horoball.ball c s := by
  rw [pi_eq_sum_univ' v, map_sum]
  refine sum_mem fun a _ => ?_
  by_cases e : B.blk a = i
  · simp [o a e]
  · rw [map_zsmul, int_single]; exact zsmul_mem (H.mem e) _

variable (B i) in
theorem exists_off (h : ∀ a, B.blk a ≠ i → ∃ m : ℤ, m = u a) : ∃ v, B.Off i v ∧ B.LiesOnLine i (u - int v) :=
  ⟨fun a => if B.blk a = i then 0 else ⌊u a⌋, fun a e => ite_eq_left e, fun a e => let ⟨m, q⟩ := h a e; by simp only [Pi.sub_apply, int_apply, e, ← q]; simp⟩

theorem residue_eq {v w : Fin n → ℤ} {m : ℤ} (a : finite (x - diag v) ∈ lattice (Fin n) (3 : ℕ)) (b : finite (y - diag w) ∈ lattice (Fin n) (3 : ℕ))
    (o : psi (y ⬝ᵥ (3 : ℚ)⁻¹ • x) = 1) (e : re y ⬝ᵥ re x = m) : (fun a => (w a : ZMod 3)) ⬝ᵥ (fun a => (v a : ZMod 3)) = m := by
  have ix : finite x ∈ lattice (Fin n) 1 := by simpa using add_mem (lattice_le_one a) (finite_diag_mem v)
  have p := dotProduct_mem b ix
  have q := dotProduct_mem (finite_diag_mem w) a
  rw [mul_one] at p; rw [one_mul] at q
  have d : finite (diag w) ⬝ᵥ finite (diag v) = algebraMap ℚ 𝔸f (w ⬝ᵥ v : ℤ) := by simp [dotProduct]
  have l := (mem_multiples_iff (by simp)).1 (add_mem p q)
  rw [map_sub, map_sub, sub_dotProduct, dotProduct_sub, sub_add_sub_cancel, d, smul_sub, Algebra.smul_def _ (algebraMap _ _ _), ← map_mul] at l
  rw [dotProduct_smul, psi_eq (q := (3 : ℚ)⁻¹ * (w ⬝ᵥ v : ℤ)) (by rw [𝔸.dotProduct_eq]; exact l), 𝔸.fourierChar_eq_one, Prod.smul_fst, re_dot, e] at o
  obtain ⟨j, h⟩ := o
  have : m = w ⬝ᵥ v + 3 * j := Int.cast_injective (α := ℝ) (by rw [Rat.smul_def] at h; push_cast at h ⊢; linarith)
  simp [this, dotProduct, show (3 : ZMod 3) = 0 from rfl]

namespace Horo
variable (H : Horo B i c s s')
include H

theorem mirror : Horo B.dual i c.mirror s' s := ⟨H.right, H.toHalf, by linarith [H.lt]⟩

theorem exists_int (l : r + s' < 0) (m : u ∈ Horoball.ball c r) (a) (e : B.blk a ≠ i) : ∃ m : ℤ, m = u a := by
  simpa using exists_dot l m (H.right.mem e)

theorem mem_three {S T : Set (Fin n → 𝔸)} (l : ↑(c.fwd.stab s) ⊆ S) (l' : ↑(c.mirror.fwd.stab s') ⊆ T) (o : ∀ x ∈ S, ∀ y ∈ T, psi (y ⬝ᵥ (3 : ℚ)⁻¹ • x) = 1)
    (hx : x ∈ S) (hm : B.mat 𝔸 *ᵥ x ∈ S) (hy : y ∈ T) (rx : re x = 0) (ry : re y = 0) (ix : finite x ∈ lattice (Fin n) 1) (iy : finite y ∈ lattice (Fin n) 1) :
    finite x ∈ lattice (Fin n) (3 : ℕ) ∨ finite y ∈ lattice (Fin n) (3 : ℕ) := by
  have (x : Fin n → 𝔸) (m : finite x ∈ lattice (Fin n) 1) : ∃ v, finite (x - diag v) ∈ lattice (Fin n) (3 : ℕ) := by
    choose v h using fun a => exists_int_sub_mem (mem_lattice.1 m a) three_ne_zero
    exact ⟨v, mem_lattice.2 fun a => by simpa using h a⟩
  choose! v hv using this
  choose! t ht et using fun a e => mem_ball.1 (H.mem (a := a) e)
  choose! q hq eq using fun a (e : B.blk a ≠ i) => mem_ball.1 (H.right.mem e)
  let f (x) (a) : ZMod 3 := v x a
  have zero {x} (m : finite x ∈ lattice (Fin n) 1) (z : f x = 0) : finite x ∈ lattice (Fin n) (3 : ℕ) := by
    have : finite (diag (v x)) ∈ lattice (Fin n) (3 : ℕ) := by
      rw [diag_eq, finite_rat, ratToFinite_mem_lattice]
      exact fun a => ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (congrFun z a)).imp fun _ e => mod_cast e.symm
    simpa using add_mem (hv x m) this
  have orth {y} (m : y ∈ T) (iy : finite y ∈ lattice (Fin n) 1) : f y ⬝ᵥ f x = 0 ∧ f y ⬝ᵥ B.mat (ZMod 3) *ᵥ f x = 0 := by
    refine ⟨(residue_eq (m := 0) (hv x ix) (hv y iy) (o _ hx _ m) (by simp [rx])).trans Int.cast_zero, ?_⟩
    have := mat_mem (B := B) (hv x ix)
    rw [mulVec_sub, show B.mat 𝔸 *ᵥ diag (v x) = diag (B.mat ℤ *ᵥ v x) from (B.map_mulVec (Int.castRingHom 𝔸) _).symm] at this
    exact (congrArg _ (B.map_mulVec (Int.castRingHom (ZMod 3)) (v x)).symm).trans
      ((residue_eq (m := 0) this (hv y iy) (o _ hm _ m) (by simp [re_mat, rx])).trans Int.cast_zero)
  have d : B.IsDual i (f <| t ·) (f <| q ·) := fun a b ha hb =>
    (residue_eq (m := if a = b then 1 else 0) (hv _ (ht b hb).2) (hv _ (hq a ha).2) (o _ (l (ht b hb).1) _ (l' (hq a ha).1))
      (by simp [et b hb, eq a ha, Pi.single_apply, eq_comm])).trans (by simp)
  exact or_iff_not_imp_left.2 fun z => zero iy <| d.eq_zero (by decide) (mt (zero ix) z) (fun a e => (orth (l' (hq a e).1) (hq a e).2).1)
    (fun a e => (orth (l' (hq a e).1) (hq a e).2).2)
    (fun a e => (residue_eq (m := 0) (hv _ (ht a e).2) (hv y iy) (o _ (l (ht a e).1) _ hy) (by simp [ry])).trans Int.cast_zero |> (dotProduct_comm ..).trans)
    (orth hy iy).1 (orth hy iy).2

variable (N : ¬Overlaps c)
include N

omit H in
theorem lt_neg {a b} (A : c.Atomic a) (A' : c.mirror.Atomic b) : b < -a := not_le.1 fun l => N ⟨a, A, A'.mono l⟩

theorem off (R : c.Atomic r) (m : x ∈ c.fwd.stab r) : B.Off i (re x) := fun a e => by
  wlog l : s ≤ r generalizing r
  · exact this H.atomic (c.stab_mono (le_of_not_ge l) m) le_rfl
  obtain ⟨d, z, m⟩ := exists_nsmul_mem m
  obtain ⟨v, o, on⟩ := exists_off B i (H.exists_int (by linarith [lt_neg N R H.right.atomic]) m)
  have m := sub_mem m (ball_mono l (H.int_mem o))
  have sp {u} (m : u ∈ Horoball.ball c r) : WithLp.toLp 2 u ∈ realSpan (c.fwd.stab r) :=
    let ⟨x, m, e⟩ := mem_ball.1 m; Submodule.subset_span ⟨x, m.1, e ▸ rfl⟩
  by_contra ne
  refine N (overlaps_of_span H.sharp R ((Submodule.eq_top_iff_forall_basis_mem (PiLp.basisFun 2 ℝ (Fin n))).2 fun b => ?_))
  rw [PiLp.basisFun_apply]
  change WithLp.toLp 2 (Pi.single b 1) ∈ _
  by_cases q : B.blk b = i
  · obtain ⟨p, t, h⟩ := B.spans (w := Pi.single b 1) (Function.ne_iff.2 ⟨a, by simp [o a e, z, ne]⟩) on fun a e => Pi.single_eq_of_ne (by grind) _
    rw [← h]
    exact add_mem (Submodule.smul_mem _ p (sp m)) (Submodule.smul_mem _ t (sp (H.ball R m)))
  · exact sp (ball_mono l (H.mem q))

theorem exists_torsion (p : c.zp 3 ≠ 0) : ∃ r, c.Atomic r ∧ ∃ x ∈ c.fwd.stab r, re x = 0 ∧ finite x ∈ lattice (Fin n) 1 ∧ finite x ∉ lattice (Fin n) (3 : ℕ) := by
  by_contra! h
  have e : c.times 3 = c.times 1 := image_congr fun r R => le_antisymm
    ((latticeParameter_box_zero H.sharp 3).le (latticeParameter_box_zero H.sharp 1) R fun x _ m => ⟨m.1, lattice_le_one m.2⟩)
    ((latticeParameter_box_zero H.sharp 1).le (latticeParameter_box_zero H.sharp 3) R fun x k m => ⟨m.1, h r R x k (re_eq_zero.2 (mem_box_zero.1 m).1) m.2⟩)
  obtain ⟨t, m⟩ := c.nonempty_times 1
  have all (j : ℕ) : t + j • c.zp 3 ∈ c.times 1 := by
    induction j with
    | zero => simpa
    | succ j ih => rw [succ_nsmul, ← add_assoc]; exact anomaly_eq H.sharp three_ne_zero ▸ (c.mem_times_mul 1 three_ne_zero).1 (anomaly_eq H.sharp three_ne_zero ▸ e.ge ih)
  have d := c.dense_iUnion_group 1 H.sharp (eq_univ_of_forall fun u =>
    let ⟨j, l⟩ := Archimedean.arch (u - t) ((c.fibreWeight_nonneg 3).lt_of_ne' p); c.isLowerSet_times 1 (sub_le_iff_le_add'.1 l) (all j))
  obtain ⟨a, q⟩ := B.exists_mem i
  obtain ⟨x, m, z⟩ := d.exists_mem_open (U := {x | (x a).1 ≠ 0}) (isOpen_ne_fun (by fun_prop) continuous_const) ⟨1, by simp⟩
  obtain ⟨u, m⟩ := mem_iUnion.1 m
  obtain ⟨j, l⟩ := Archimedean.arch (u - t) ((c.fibreWeight_nonneg 3).lt_of_ne' p)
  exact z (H.off N (c.atomic_radius (all j)) (c.group_of_mem (all j) ▸ c.group_mono 1 (sub_le_iff_le_add'.1 l) m) a q)

theorem zp_three_eq_zero_or_mirror : c.zp 3 = 0 ∨ c.mirror.zp 3 = 0 := by
  by_contra! h
  obtain ⟨r, R, x, m, z, l, o⟩ := H.exists_torsion N h.1
  obtain ⟨r', R', y, m', z', l', o'⟩ := H.mirror.exists_torsion (mt .mirror N) h.2
  refine (H.mem_three (S := {x | ∃ r, c.Atomic r ∧ x ∈ c.fwd.stab r}) (T := {x | ∃ r, c.mirror.Atomic r ∧ x ∈ c.mirror.fwd.stab r})
    (fun _ m => ⟨_, H.atomic, m⟩) (fun _ m => ⟨_, H.right.atomic, m⟩) ?_ ⟨r, R, m⟩ ⟨r, R, H.stab R m⟩ ⟨r', R', m'⟩ z z' l l').elim o o'
  rintro x ⟨r, R, m⟩ y ⟨r', R', m'⟩
  have q := c.carries_scale (k := 3⁻¹) (by simp)
  simpa only [scalarGL_mulVec] using orthogonal (lt_neg N (q.atomic.2 R) R') (q.mem_stab m) m'

omit N in
theorem line_of_real (o : ∀ x ∈ c.core, ∀ y ∈ c.mirror.fwd.stab s', psi (y ⬝ᵥ x) = 1) (h : HasRealLine c.core) (m : B.LiesOnLine i w) : vec (WithLp.toLp 2 w) 0 ∈ c.core := by
  obtain ⟨⟨u⟩, z, l⟩ := h
  have on : B.LiesOnLine i u := fun a e => by
    obtain ⟨y, m, q⟩ := mem_ball.1 (H.right.mem e)
    by_contra ne
    have := o _ (l (2 * u a)⁻¹) y m.1
    rw [psi_of_mem (by simp [𝔸.dotProduct_eq]), 𝔸.fourierChar_eq_one, re_dot, q, single_one_dotProduct] at this
    obtain ⟨j, e⟩ := this
    have : 2 * j = 1 := Int.cast_injective (α := ℝ) (by push_cast; rw [e]; change 2 * ((2 * u a)⁻¹ * u a) = 1; field_simp)
    omega
  obtain ⟨p, t, rfl⟩ := B.spans (by simpa using z) on m
  convert add_mem (l p) (H.core (l t))
  refine ext_parts (congrArg (WithLp.toLp 2) ?_) (by simp [finite_mat])
  change p • u + t • B.mat ℝ *ᵥ u = re (_ + _)
  rw [map_add, re_mat, ← mulVec_smul]; rfl

theorem line : (∀ w, B.LiesOnLine i w → vec (WithLp.toLp 2 w) 0 ∈ c.core) ∨ ∀ w, B.LiesOnLine i w → vec (WithLp.toLp 2 w) 0 ∈ c.mirror.core := by
  obtain h | ⟨e, A, q, -⟩ := c.atomic_cases
  · simp [h.2.1]
  obtain h | ⟨e', A', q', -⟩ := c.mirror.atomic_cases
  · simp [h.2.1]
  obtain l | l := le_or_gt (-e) e'
  · refine .inl fun w m => q ▸ c.mem_stab_of_forall_gt fun a k => ?_
    have R := (A' (-a)).2 (by linarith)
    simpa using mem_mirror_stab (w := w) H.right.sharp R fun u ⟨x, k, e⟩ => Finset.sum_eq_zero fun b _ =>
      mul_eq_zero.2 ((ne_or_eq (B.blk b) i).imp (m b) (e ▸ H.mirror.off (mt .mirror N) R k.1 b))
  have o (x) (m : x ∈ c.core) (y) (k : y ∈ c.mirror.core) := orthogonal l (q ▸ m) (q' ▸ k)
  obtain h | h := c.hasLine_core
  · exact .inl fun _ => H.line_of_real (fun x m y k => o x m y (H.right.atomic.stab_le_core k)) h
  obtain h' | h' := c.mirror.hasLine_core
  · exact .inr fun _ => H.mirror.line_of_real (fun x m y k => dotProduct_comm x y ▸ o y (H.atomic.stab_le_core k) x m) h'
  obtain ⟨x, a, b, m⟩ := (hasLineAt_iff Nat.prime_three).1 (h 3 Nat.prime_three)
  obtain ⟨y, a', b', m'⟩ := (hasLineAt_iff Nat.prime_three).1 (h' 3 Nat.prime_three)
  have m : vec 0 x ∈ c.core := by simpa using m 1
  have m' : vec 0 y ∈ c.mirror.core := by simpa using m' 1
  exact ((H.mem_three (S := c.core) (T := c.mirror.core) H.atomic.stab_le_core H.right.atomic.stab_le_core (fun x m => o _ (c.smul_mem_core _ m)) m (H.core m) m' rfl rfl
    (a 1 (by decide)) (a' 1 (by decide))).elim b b').elim

theorem G_eq_zero (z : ∀ x, B.Off i (re x) → φ x = 0) (z' : ∀ x, B.Off i (re x) → Test.mirror φ x = 0) : c.G φ = 0 := by
  wlog l : ∀ w, B.LiesOnLine i w → vec (WithLp.toLp 2 w) 0 ∈ c.core generalizing B c s s' φ
  · refine (c.mirror.mirror_G φ).trans (this H.mirror (mt .mirror N) z' (fun x o => ?_) ((H.line N).resolve_left l))
    rw [Test.mirror_mirror, z x o, z (-x) fun a e => by simp [o a e]]; simp
  have int : ∫ x, φ x = 0 := by simpa using z' 0 fun _ _ => rfl
  have mass (t) : c.mass 1 t φ = 0 := by
    by_cases m : t ∈ c.times 1
    · exact integral_eq_zero_of_ae ((c.ae_mem_group 1 H.sharp t).mono fun x k => z x (H.off N (c.atomic_radius m) (c.group_of_mem m ▸ k)))
    · rw [mass_apply, c.measure_of_notMem 1 m, integral_zero_measure]
  have perp (ξ) (o : ∀ u ∈ c.core, psi (ξ ⬝ᵥ u) = 1) : Test.mirror φ ξ = 0 := z' ξ fun a e => by
    by_contra ne
    have := o _ (l (Pi.single a (2 * re ξ a)⁻¹) fun b q => Pi.single_eq_of_ne (by grind) _)
    rw [psi_of_mem (by simp [𝔸.dotProduct_eq]), 𝔸.fourierChar_eq_one, re_dot] at this
    obtain ⟨j, e⟩ := this
    have : 2 * j = 1 := Int.cast_injective (α := ℝ) (by push_cast; rw [e.trans (dotProduct_single ..)]; field_simp)
    omega
  have late : c.late φ = 0 := le_antisymm (by simpa using c.tailPart_nonneg (φ := -φ) (by simp [integral_neg, int]) fun ξ o => by simp [perp ξ o])
    (c.tailPart_nonneg int fun ξ o => (perp ξ o).ge)
  simp [c.G_eq 1 0 int, before, mass, late, z 0 fun _ _ => rfl]

end Horo
end
end FormsAsCovers.Graph.Horoball
