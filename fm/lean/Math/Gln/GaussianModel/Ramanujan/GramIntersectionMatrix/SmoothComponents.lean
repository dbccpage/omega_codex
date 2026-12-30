import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ComponentIntersection
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount

noncomputable section
namespace RamanujanBound
open Finset Sum Gram

namespace Variety
variable {k Φ : Type} [Field k] {X : Variety k} [X.Projective] {R : Subalgebra k (Φ → k)} {x : X.Point} {Z : Set X.Point}

theorem Point.mem_of_closedPoints (c : IsClosed Z) (h : ∀ y, x ≤ y → IsMax y → y ∈ Z) : x ∈ Z := by_contra fun n =>
  let ⟨y, l, m, n⟩ := x.exists_isMax_mem c.isOpen_compl n
  n (h y l m)

theorem Placing.mem_of_val (U : X.Placing R) (h : ∀ y, x ≤ y → IsMax y → ∃ w, U.pt w = y) (s : X.Form) (z : ∀ w, U.val w s.val = 0) :
    s.val ∈ x.ideal := by_contra fun n => by
  obtain ⟨y, l, m, n⟩ := Point.exists_isMax_notMem n
  obtain ⟨w, rfl⟩ := h y l m
  exact n ((U.mem_pt w s).2 (z w))

theorem Placing.exists_generic [IsDomain R] (U : X.Placing R) (c : IsClosed Z) (h : ∀ x, (∃ w, U.pt w = x) ↔ x ∈ Z ∧ IsMax x) :
    ∃ η : X.Point, ∀ x, η ≤ x ↔ x ∈ Z := by
  obtain ⟨w, -⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (zero_ne_one' R))
  have := RingHom.ker_isPrime U.hom
  let η : X.Point := .of (RingHom.ker U.hom) fun l => (U.pt w).relevant (le_of_forms fun s m => (U.mem_pt w s).2 (congrArg (·.1 w) (l m)))
  have mem (s : X.Form) : s.val ∈ η.ideal ↔ ∀ w, U.val w s.val = 0 := (mem_core s.mem).trans (Subtype.ext_iff.trans funext_iff)
  rw [← zeros_vanishing c] at h ⊢
  refine ⟨η, fun x => ⟨fun l => le_of_forms fun s m => l ((mem s).2 fun w => U.val_eq_zero (((h _).1 ⟨w, rfl⟩).1 m)), fun z => ?_⟩⟩
  exact Point.le_def.2 (le_of_forms fun s m => U.mem_of_val (fun y l top => (h y).2 ⟨fun _ a => l (z a), top⟩) s ((mem s).1 m))
end Variety

namespace Lat.Window
variable {F : Local} {n : ℕ} {A B : Lat F.O F.K n}

theorem exists_meet (h : A.Window B) : ∃ C D, (C ⊔ D).scale 1 = A ∧ C ⊓ D = B :=
  have l : B ≤ A.scale (-1) := scale_le_scale (a := 1) |>.1 (by simpa using h.scale)
  ⟨B, A.scale (-1), by simp [l], by simp [l]⟩

theorem left (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) : (A.scale 1).Window A :=
  ⟨scale_le_self, le_rfl, (level_mono (scale_le_scale.2 le_sup_left)).trans h.low, h.high.trans (level_mono inf_le_left)⟩
theorem symm (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) : ((B ⊔ A).scale 1).Window (B ⊓ A) := by rwa [sup_comm, inf_comm]

theorem exists_smaller (h : A.Window B) (big : A.level + 1 < B.level) : ∃ A' B' C D : Lat F.O F.K n, A'.Window B' ∧ C.Window D ∧
    (A ≤ A' ∧ B' ≤ B) ∧ (A ≤ C ∧ D ≤ B) ∧ B'.level - A'.level + 1 = B.level - A.level ∧ (0 < (A' ⊔ C).level ∨ (B' ⊓ D).level < 1) := by
  have sub {C D} (a : A ≤ C) (l : C ≤ D) (b : D ≤ B) : C.level ≤ 0 → 1 ≤ D.level → C.Window D :=
    mk l ((scale_le_scale.2 b).trans (h.scale.trans a))
  have lt {i j : ℕ} (l : i < j) : qBinom (residues F.O) i 1 < qBinom (residues F.O) j 1 := by
    simp only [qBinom_one]
    exact sum_lt_sum_of_subset (range_mono l.le) (mem_range.2 l) (by simp) (pow_pos Nat.card_pos _) (by simp)
  have := h.low
  have := h.high
  obtain ⟨d, e⟩ : ∃ d : ℕ, B.level = A.level + (d + 1 : ℕ) := ⟨(B.level - A.level - 1).toNat, by omega⟩
  by_cases neg : A.level < 0
  · obtain ⟨C, a, b, c⟩ := exists_level h.le (l := 0) h.low (by omega)
    obtain ⟨A', m, out⟩ := exists_mem_notMem_of_card_lt_card (s := between A C (A.level + (1 : ℕ))) (t := between A B (A.level + (1 : ℕ))) <| by
      rw [card_between_eq_qBinom h.le h.scale e rfl,
        card_between_eq_qBinom a ((scale_le_scale.2 b).trans h.scale) (d := (-A.level).toNat) (by omega) rfl]
      exact lt (by omega)
    rw [mem_between] at m out
    exact ⟨A', B, C, B, sub m.1 m.2.1 le_rfl (by omega) h.high, sub a b le_rfl c.le h.high, ⟨m.1, le_rfl⟩, ⟨a, le_rfl⟩, by omega,
      .inl (c ▸ level_strictMono (right_lt_sup.2 (by tauto)))⟩
  · obtain ⟨D, a, b, c⟩ := exists_level h.le (l := 1) (by omega) h.high
    obtain ⟨B', m, out⟩ := exists_mem_notMem_of_card_lt_card (s := between D B (A.level + d)) (t := between A B (A.level + d)) <| by
      rw [card_between_eq_qBinom h.le h.scale e rfl, card_between_eq_qBinom b (h.scale.trans a) (d := d) (j := d - 1) (by omega) (by omega),
        qBinom_symm _ (i := d - 1) (j := 1) (by omega), qBinom_symm _ (i := d) (j := 1) rfl]
      exact lt (by omega)
    rw [mem_between] at m out
    exact ⟨A, B', A, D, sub le_rfl m.1 m.2.1 h.low (by omega), sub le_rfl a b h.low c.ge, ⟨le_rfl, m.2.1⟩, ⟨le_rfl, b⟩, by omega,
      .inr (c ▸ level_strictMono (inf_lt_right.2 (by tauto)))⟩
end Lat.Window

namespace Tube.Setup
open Variety
variable {𝔖 : Setup} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin (𝔖.m + 1)) 𝔖.F.K)} (C : 𝔖.Carrier Γ) {I : Finset 𝔖.N}
  {A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)} {x : C.X.Point} {z : Pair 𝔖.F 𝔖.k (𝔖.m + 1)}

theorem Carrier.exists_pair_iff (l : B.scale 1 ≤ A) : (∃ z, z.Between A B ∧ C.unif.pt z = x) ↔ x ∈ C.unif.image A B ∧ IsMax x := by
  refine ⟨fun ⟨z, b, e⟩ => ⟨subset_closure ⟨z, b, e⟩, e ▸ C.unif.isMax_pt z⟩, fun ⟨m, top⟩ => ?_⟩
  obtain ⟨z, rfl⟩ := C.unif.range.2 ⟨C.unif.image_subset m, top⟩
  obtain ⟨γ, b⟩ := (C.unif.pt_mem_image l).1 m
  exact ⟨_, b, C.unif.pt_smul⟩

namespace Cross
variable (c : 𝔖.Cross A B) {w : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀}

theorem val_universal (f) : (C.val c.P (c.fits.frame (universal (k := 𝔖.k))) f).1 = fun w => C.val c.P (c.fits.frame w) f :=
  funext fun w => (C.val_map c.P (value w) _ f).symm.trans (by rw [c.fits.frame_map, ← frameOf, frameOf_value])

@[simps] def placing : C.X.Placing (Frame.funs 𝔖.k 𝔖.F.p 𝔖.r' c.I₀) where
  val w := C.val c.P (c.fits.frame w)
  pt w := C.unif.pt (c.P.pair (c.fits.frame w))
  scale w w' := C.rescale (c.fits.frame w) (c.fits.frame w')
  regular f := c.val_universal C f ▸ SetLike.coe_mem _
  mem_pt _ := C.mem_pt_pair c.P
  val_scale := (C.placing c.P).val_scale

theorem embeds : (c.placing C).Embeds := by
  refine ⟨(C.pt_pair_eq c.P).trans c.fits.same_frame, fun {w θ} e z => ?_⟩
  rw [← c.fits.same_frame, ← c.fits.frame_map]
  refine C.same_of_val c.P (by rw [c.fits.frame_map]; exact congrArg _ (entry_ext (by simp [e, entry_universal]))) fun s m => ?_
  rw [← c.fits.frame_map, C.val_map, ← z s m]; exact congrArg θ (Subtype.ext (c.val_universal C _))

instance : IsDomain (Frame.funs 𝔖.k 𝔖.F.p 𝔖.r' c.I₀) := Frame.isDomain_functionRing 𝔖.F 𝔖.p_mul_r' c.zero

theorem range_pt (x) : (∃ w, (c.placing C).pt w = x) ↔ x ∈ C.unif.image ((A ⊔ B).scale 1) (A ⊓ B) ∧ IsMax x := by
  rw [← C.exists_pair_iff (Lat.scale_le_scale.2 inf_le_sup)]
  simp [Lat.scale_sup, Pair.between_sup_inf, ← c.range_pair]

theorem agree : C.val c.P' (c.fits'.frame w) = C.val c.P (c.fits.frame w) ∧ C.derivs c.P' (c.fits'.frame w) = C.derivs c.P (c.fits.frame w) := by
  refine (C.meet c.P (c.fits.frame w) c.P' (c.fits'.frame w) rfl rfl (c.e.surjective.forall.2 ?_) fun i j => ?_).imp_right fun h => by
    simp only [Carrier.derivs, h.1, h.2]
  · rintro (i | t)
    exacts [.inl ((c.fits.mem i).trans (c.fits'.mem i).symm), .inr (c.fits.splits t)]
  · rw [c.basis, Units.val_mul, show ∀ t : 𝔖.N → 𝔖.F.Kˣ, (Lat.torus t).1 = .diagonal (t ·) from fun _ => rfl, Matrix.mul_diagonal]
    split_ifs <;> simp

theorem agree_pt : C.unif.pt (c.P'.pair (c.fits'.frame w)) = (c.placing C).pt w := (C.unif.isMax_pt _).eq_of_le <| Point.le_def.2 <|
  le_of_forms fun s m => by rwa [C.mem_pt_pair, (c.agree C).1, ← C.mem_pt_pair] at m
end Cross

namespace Carrier

@[irreducible] def generic (A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) : C.X.Point :=
  @Classical.epsilon _ ⟨C.X.generic⟩ fun η => ∀ x, η ≤ x ↔ x ∈ C.unif.image A B

abbrev ideal (A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) : Ideal C.X.A := (C.generic (A.scale 1) A).ideal

theorem generic_le_iff (h : A.Window B) : C.generic A B ≤ x ↔ x ∈ C.unif.image A B := by
  obtain ⟨A, B, rfl, rfl⟩ := h.exists_meet
  obtain ⟨c⟩ := nonempty_cross h
  rw [generic]
  exact Classical.epsilon_spec ((c.placing C).exists_generic C.unif.isClosed_image (c.range_pt C)) x

theorem generic_le_pt (h : A.Window B) (b : z.Between A B) : C.generic A B ≤ C.unif.pt z := (C.generic_le_iff h).2 (subset_closure ⟨z, b, rfl⟩)

theorem generic_mono {A' B'} (h : A.Window B) (h' : A'.Window B') (a : A ≤ A') (b : B' ≤ B) : C.generic A B ≤ C.generic A' B' :=
  (C.generic_le_iff h).2 (closure_mono (Set.image_mono fun _ m => Pair.Between.mono m a b) ((C.generic_le_iff h').1 le_rfl))

theorem le_dim_generic (h : A.Window B) : B.level - A.level - 1 ≤ (C.generic A B).dim := by
  have := C.small
  induction e : (C.generic A B).dim using Nat.strong_induction_on generalizing A B with | _ n ih
  by_cases big : A.level + 1 < B.level; swap
  · omega
  obtain ⟨A', B', D, E, h', w, l, m, size, apart⟩ := h.exists_smaller big
  have lt := Point.dim_lt <| (C.generic_mono h h' l.1 l.2).lt_of_ne fun eq => by
    obtain ⟨z, b⟩ := Pair.exists_between 𝔖.k w.le w.low w.high
    obtain ⟨γ, b'⟩ := (C.unif.pt_mem_image h'.scale).1 ((C.generic_le_iff h').1 (eq ▸ C.generic_le_pt h (b.mono m.1 m.2)))
    rw [((b'.mono l.1 l.2).on h.scale).unique (δ := 1) (by simpa using (b.mono m.1 m.2).on h.scale) γ.2 Γ.one_mem, one_smul] at b'
    have both := Pair.between_sup_inf.2 ⟨b', b⟩
    have := both.level_le
    have := both.le_level
    omega
  have := ih _ (e ▸ lt) h' rfl
  omega

theorem mem_zeros_sup (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) : x ∈ C.X.zeros (C.ideal A ⊔ C.ideal B) ↔ C.generic ((A ⊔ B).scale 1) (A ⊓ B) ≤ x := by
  have := C.small
  refine ⟨fun m => (C.generic_le_iff h).2 (Point.mem_of_closedPoints C.unif.isClosed_image fun y l top => ?_), fun l => sup_le (c := x.ideal)
    ((C.generic_mono h.left h (by simp) (by simp)).trans l) ((C.generic_mono h.symm.left h (by simp) (by simp)).trans l)⟩
  obtain ⟨onA, b⟩ := sup_le_iff.1 (le_trans (α := Ideal C.X.A) m l)
  obtain ⟨z, a, rfl⟩ := (C.exists_pair_iff le_rfl).2 ⟨(C.generic_le_iff h.left).1 onA, top⟩
  obtain ⟨γ, b⟩ := (C.unif.pt_mem_image le_rfl).1 ((C.generic_le_iff h.symm.left).1 b)
  obtain ⟨w, c⟩ := Pair.exists_between 𝔖.k h.le h.low h.high
  refine subset_closure ⟨z, ?_, rfl⟩
  simp only [Lat.scale_sup, Pair.between_sup_inf] at c ⊢
  exact ⟨a, by rwa [Pair.eq_one_of_on γ.2 c.1 c.2 a b, one_smul] at b⟩

theorem mem_ideal (h : (A.scale 1).Window A) {P : 𝔖.Part I} (e : P.g • Lat.std .. = A) (s : C.X.Form) :
    (∀ w : 𝔖.Frames I 𝔖.k, C.val P w s.val = 0) → s.val ∈ C.ideal A := (C.placing P).mem_of_val (fun y l top => by
  obtain ⟨z, a, rfl⟩ := (C.exists_pair_iff le_rfl).2 ⟨(C.generic_le_iff h).1 l, top⟩
  exact (P.range_pair.2 (e ▸ a)).imp fun _ => congrArg C.unif.pt) s
end Carrier

namespace Cross
variable (c : 𝔖.Cross A B) (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) (w : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀)

def tangent : C.X.A →ₗ[𝔖.k] Fin c.d → 𝔖.k :=
  LinearMap.funLeft _ _ (fun j : Fin c.d => (decide (j.succ ∉ c.I₀), c.e (inl j.succ))) ∘ₗ C.derivs c.P (c.fits.frame w)

theorem leibniz : (c.placing C).Leibniz w (c.tangent C w) := fun a b => by simp [tangent, C.leibniz_derivs c.P a b]

include h
variable {w} in
theorem mem_right {f : C.X.Form} (z : C.val c.P (c.fits.frame w) f.val = 0) (d : ∀ i, C.derivs c.P (c.fits.frame w) f.val (i ∉ c.I', i) = 0) :
    f.val ∈ ((c.placing C).pt w).locally (C.ideal B ⊔ ((c.placing C).pt w).ideal ^ 2) :=
  c.agree_pt C ▸ C.mem_locally c.P' (C.mem_ideal h.symm.left c.right) (by rwa [(c.agree C).1]) (by rwa [(c.agree C).2])

theorem spans : (c.placing C).Spans w (c.tangent C w) (C.ideal A ⊔ C.ideal B) := fun f z d => by
  obtain ⟨g, z', e⟩ := C.exists_derivs c.P (c.fits.frame w) (v := fun i => if i.1 = (i.2 ∈ c.I) then C.derivs c.P (c.fits.frame w) f.val i else 0)
    (by simp)
  obtain ⟨s, t, a, b, deg⟩ := (c.placing C).exists_units w f.deg g.deg
  rw [← Point.mul_mem_locally (b := s.val) (by rw [Placing.mem_pt, a]; simp), ← sub_add_cancel (f.val * _) (g.val * t.val)]
  simp only [placing_val] at z a b
  refine add_mem (Point.locally_mono (sup_le_sup_right le_sup_right _) <|
      c.mem_right C h (f := ⟨_, _, sub_mem (C.X.mul_mem f.mem s.mem deg) (C.X.mul_mem g.mem t.mem)⟩) (by simp [z, z']) ?_)
    (Ideal.mul_mem_right _ _ (Point.locally_mono (sup_le_sup_right le_sup_left _) (C.mem_locally c.P (C.mem_ideal h.left c.left) z' (by simp [e]))))
  simp only [map_sub, C.leibniz_derivs c.P _ _, Carrier.placing_val, z, z', a, b, e, c.e.surjective.forall]
  rintro (i | t)
  · induction i using Fin.cases with
    | zero => simp [c.fits.zero]
    | succ j => simpa [tangent, c.fits.mem, c.fits'.mem] using congrFun d j
  · simp [c.opposite]

theorem dim_eq : (C.generic ((A ⊔ B).scale 1) (A ⊓ B)).dim = c.d := by
  obtain ⟨x, l, top⟩ := (C.generic ((A ⊔ B).scale 1) (A ⊓ B)).exists_isMax
  obtain ⟨w, rfl⟩ := (c.range_pt C x).2 ⟨(C.generic_le_iff h).1 l, top⟩
  have := ((c.spans C h w).mono ((C.mem_zeros_sup h).2 le_rfl)).dim_le (c.leibniz C w) l
  rw [Module.finrank_fin_fun] at this
  have := C.le_dim_generic h
  have := c.low
  have := c.high
  omega
end Cross

namespace Carrier
theorem dim_generic (h : A.Window B) : (C.generic A B).dim = B.level - A.level - 1 := by
  obtain ⟨A, B, rfl, rfl⟩ := h.exists_meet
  obtain ⟨c⟩ := nonempty_cross h
  rw [c.dim_eq C h, c.low, c.high]; ring

theorem smooth_meet (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) {W : Variety 𝔖.k} [W.Projective] (f : Map W C.X) [f.Onto]
    (a : C.ideal A ⊔ C.ideal B ≤ RingHom.ker f.ring) (b : RingHom.ker f.ring ≤ (C.generic ((A ⊔ B).scale 1) (A ⊓ B)).ideal) : W.SmoothAlong ⊥ := by
  obtain ⟨c⟩ := nonempty_cross h
  refine (c.placing C).smooth_of_spans (T := Fin c.d → 𝔖.k) f rfl b (by simp [c.dim_eq C h]) fun x m top => ?_
  have l := (C.mem_zeros_sup h).1 (a.trans m)
  obtain ⟨w, e⟩ := (c.range_pt C x).2 ⟨(C.generic_le_iff h).1 l, top⟩
  exact ⟨l, w, _, e, c.leibniz C w, (c.spans C h w).mono a⟩

theorem smooth_generic (h : A.Window B) : (C.X.cut (C.generic A B).ideal).SmoothAlong ⊥ := by
  obtain ⟨A, B, rfl, rfl⟩ := h.exists_meet
  exact C.smooth_meet h (C.X.cutMap _) (le_of_le_of_eq ((C.mem_zeros_sup h).2 le_rfl) Ideal.mk_ker.symm) Ideal.mk_ker.le

theorem smooth_sup (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) : (C.X.cut (C.ideal A ⊔ C.ideal B)).SmoothAlong ⊥ :=
  C.smooth_meet h (C.X.cutMap _) Ideal.mk_ker.ge (Ideal.mk_ker.trans_le ((C.mem_zeros_sup h).2 le_rfl))

theorem meet_reduced (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) (l : C.generic ((A ⊔ B).scale 1) (A ⊓ B) ≤ x) :
    ∀ a ∈ (C.generic ((A ⊔ B).scale 1) (A ⊓ B)).ideal, ∃ b ∉ x.ideal,
      b * a ∈ (C.generic (A.scale 1) A).ideal ⊔ (C.generic (B.scale 1) B).ideal := fun _ m =>
  Point.mem_locally.1 (Point.le_locally_of_smooth (C.smooth_sup h) (fun _ => (C.mem_zeros_sup h).1) ((C.mem_zeros_sup h).2 l) m)
end Carrier
end Tube.Setup
end RamanujanBound
