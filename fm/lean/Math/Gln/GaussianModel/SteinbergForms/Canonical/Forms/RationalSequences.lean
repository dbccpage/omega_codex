import Gln.GaussianModel.SteinbergForms.Canonical.Forms.CommonConstants
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Pencils

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)

set_option linter.unusedSectionVars false

theorem exists_errors {P : ℝ → ℕ → Prop} (h : ∃ᶠ ε in 𝓝[>] 0, ∀ᶠ k in 𝒰, P ε k) :
    ∃ (t : ℕ → ℝ) (j : ℕ → ℕ), Tendsto t 𝒰 (𝓝 0) ∧ (∀ᶠ k in 𝒰, j k = k) ∧ ∀ k, 0 < t k ∧ P (t k) (j k) := by
  classical
  obtain ⟨e, t, l⟩ := (h.and_eventually eventually_mem_nhdsWithin) |> exists_seq_forall_of_frequently
  obtain ⟨n, s, u⟩ := ((slowly (.of_forall (l · |>.1))).and <|
    tendsto_slow (fun _ => tendsto_const_nhds) ((t.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds)).exists
  refine ⟨_, fun k => if P (e (n k)) k then k else (l (n k)).1.exists.choose, u, s.mono (by simp +contextual), fun k => ⟨(l _).2, ?_⟩⟩
  dsimp; split; exacts [‹_›, (l _).1.exists.choose_spec]

theorem ChartWithDepth.gauss_smul {m a b} [Fintype a] [Fintype b] {τ} (C : ChartWithDepth m τ) (g : Laurent.Sym) (v) (f : Matrix a b C.Fn) : C.gauss.len v (g • f) = C.gauss.len v f := by
  choose s e using C.cls_surjective
  rw [show f = (f.map s).map C.cls from Matrix.ext (by simp [e]), gauss_cls]
  refine (C.gauss_cls v (g • f.map s)).trans ?_
  rw [seqLen_eq, seqLen_eq]; congr 1; ext z; exact slab_sym_smul_eq g ((f.map s).map (·.1 z.1 z.2))

namespace Setting
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι] [Nonempty ι] (X : Setting m ι) {S : Set Site} {ε : ℝ} {w : Width}

theorem lies_tuple {f : Tuple X.C} : Lies S f ↔ f.HasValuesOnCountablePart S := ⟨fun h => h.exists_countable.imp fun _ ⟨l, c, h⟩ => ⟨l, c, fun p y => lies_iff_on.1 (h.of fun _ e => congr($e p y))⟩,
  .imp fun _ ⟨l, c, h⟩ => ⟨l, c, fun _ e => funext₂ fun p y => (h p y).fixed e⟩⟩

def Near (f : ℕ → Tuple X.C) : Prop := Lies .univ f ∧ ∀ ε > 0, ∀ᶠ k in 𝒰, X.Q.Near ε (f k) ∧ ∀ p y, Low (-ε) (f k p y)

theorem near_const (c : ℕ → X.integers) : X.Near fun k p _ => X.op p (c k) :=
  ⟨lies_pi.2 fun k => (Laurent.Nominal.lies (X.strict · (c k))).of fun _ e => funext fun p => (congrArg Subtype.val (congrFun e p) :),
    fun ε z => .of_forall fun k => ⟨X.Q.const _ (fun p _ => X.graph_op p _) ε z, fun p _ => (X.low_op p (c k)).mono⟩⟩

variable {X} in
theorem Near.ops {f g} (h : X.Near f) (k : X.Near g) : X.Near (f + g) ∧ X.Near (f * g) := by
  constructor <;> refine ⟨(Laurent.lies_prod.2 ⟨h.1, k.1⟩).of fun _ e => ?_, fun ε z => ((h.2 _ (half_pos z)).and (k.2 _ (half_pos z))).mono fun _ ⟨h, k⟩ => ?_⟩
  · rw [Prod.smul_mk, Prod.mk.injEq] at e; rw [smul_add, e.1, e.2]
  · exact ⟨add_halves ε ▸ X.Q.add h.1 k.1, fun p y => ((h.2 p y).add (k.2 p y)).mono⟩
  · rw [Prod.smul_mk, Prod.mk.injEq] at e; rw [smul_mul', e.1, e.2]
  · exact ⟨add_halves ε ▸ X.Q.mul h.1 k.1, fun p y => ((h.2 p y).mul (k.2 p y)).mono⟩

def near : Subring (ℕ → Tuple X.C) where
  carrier := {f | X.Near f}
  zero_mem' := by simpa using! X.near_const 0
  one_mem' := by simpa using! X.near_const 1
  add_mem' h k := (h.ops k).1
  mul_mem' h k := (h.ops k).2
  neg_mem' {f} h := mul_neg_one f ▸ (h.ops (g := -1) (by simpa using! X.near_const (-1))).2

instance : Nonempty X.near := ⟨0⟩

instance : IsInvariantSubring Laurent.Sym X.near :=
  ⟨fun g _ h => ⟨(h.1.image g).mono (by simp), fun ε z => (h.2 ε z).mono fun _ h => ⟨X.Q.perm g h.1, fun p y => (h.2 p y).perm g⟩⟩⟩

def toSeq (p) : X.near →+* (X.slab p).seq := (((Pi.evalRingHom _ p).compLeft ℕ).comp X.near.subtype).codRestrict _ fun f =>
  ⟨f.2.1.of fun _ e => funext fun k => congr($e k p), fun ε z => eventually_curry_iff.2 ((f.2.2 ε z).mono fun _ h => .of_forall (h.2 p))⟩

def toFn : X.near →+* ∀ p, (X.slab p).Fn := RingHom.pi fun p => (X.slab p).cls.comp (X.toSeq p)

theorem near_of {f : ℕ → Tuple X.C} {t : ℕ → ℝ} (z : Tendsto t 𝒰 (𝓝 0)) (h : ∀ k, X.Q.Near (t k) (f k) ∧ (f k).Above (-t k) ∧ (f k).HasValuesOnCountablePart .univ) : f ∈ X.near :=
  ⟨lies_pi.2 fun k => X.lies_tuple.2 (h k).2.2, fun _ p => (z.eventually_le_const p).mono fun k l => ⟨X.Q.mono (h k).1 l, fun p y => Low.mono ⟨(h k).2.1 p y⟩⟩⟩

theorem _root_.SteinbergForms.Canonical.Forms.ChartWithDepth.unit_of {τ} (C : ChartWithDepth m τ) {f : C.seq} {t : ℕ → ℝ} (z : Tendsto t 𝒰 (𝓝 0)) (h : ∀ k, C.θ - t k ≤ C.size C.θ (f.1 k)) : IsUnit (C.cls f) :=
  C.isUnit (by simpa [C.pos] using le_of_tendsto_of_tendsto' (z.const_sub _) (C.tendsto_norm f) h)

theorem _root_.SteinbergForms.Canonical.Forms.ChartWithDepth.eq_of {τ} (C : ChartWithDepth m τ) {f g : C.seq} {t : ℕ → ℝ} (z : Tendsto t 𝒰 (𝓝 0)) (h : ∀ᶠ k in 𝒰, C.size C.θ (f.1 k - g.1 k) ≤ t k) :
    C.cls f = C.cls g := C.cls_eq.2 (C.norm_cls _ ▸ nonpos_of_mul_nonpos_left (le_of_tendsto_of_tendsto (C.tendsto_norm (f - g)) z h) C.pos)

theorem _root_.SteinbergForms.Canonical.Forms.ChartWithDepth.of_unit {τ} (C : ChartWithDepth m τ) {f : C.seq} (h : IsUnit (C.cls f)) (z : 0 < ε) : ∀ᶠ k in 𝒰, C.θ - ε ≤ C.size C.θ (f.1 k) :=
  (C.tendsto_norm f).eventually_const_le (by rw [← one_mul (C.cls f), C.norm_unit _ h]; simpa)

theorem exists_integral (f : X.near) : ∃ z : X.near, (∀ p, IsUnit (X.toFn z p)) ∧ ∀ᶠ k in 𝒰, ((z * f).1 k).Above 0 := by
  obtain ⟨t, j, z, e, h⟩ := exists_errors (Lim.pos f.2.2).frequently
  exact ⟨⟨_, X.near_const (X.power <| t ·)⟩, fun p => ChartWithDepth.unit_of _ z fun k => X.size_power p (h k).1.le,
    e.mono fun k e p y => (((X.low_power p (h k).1.le).mul ((e ▸ h k).2.2 p y)).mono (s := 0)).1⟩

theorem exists_flip {I : Type} [Finite I] (g : Laurent.Sym) (f : I → X.near) :
    ∃ c, 1 ≤ γ (X.constant c) ∧ ∀ i, X.toFn (⟨_, X.near_const c⟩ * f i) = X.toFn (g • f i * ⟨_, X.near_const c⟩) := by
  have θ := X.pos
  obtain ⟨t, j, z, e, h⟩ := exists_errors (P := fun ε k => ∃ c d : X.integers, c * d = 1 ∧
      ∀ i p, (X.C p).size X.θ (fun y => X.op p c * (f i).1 k p y - g • (f i).1 k p y * X.op p c) ≤ (X.θ + 1) / 2 * ε) <| Eventually.frequently <| Lim.pos fun ε p => by
    obtain ⟨δ, d, h⟩ := X.Q.flip I ε p
    filter_upwards [eventually_all.2 fun i => (f i).2.2 δ d] with k near
    obtain ⟨Θ, u, q, l⟩ := h (f · |>.1 k) g fun i => ⟨(near i).1, X.lies_tuple.1 ((f i).2.1.apply k)⟩
    obtain ⟨c, d, inv, e⟩ := X.exists_turn u q
    refine ⟨c, d, inv, fun i p => ?_⟩
    grw [← l i p, ← Weight.const_mul]
    refine (X.C p).mean.mono fun y => (Filling.FilledFibreForms.len_inf_ball_le ..).trans_eq ?_
    rw [e, abs_of_pos (by linarith), Bop.span_lattice, Bop.rank]; ring
  choose _ c d inv l using h
  refine ⟨c, ?_, fun i => funext fun p => ChartWithDepth.eq_of _ (mul_zero ((X.θ + 1) / 2) ▸ z.const_mul _) (e.mono fun k e => by simpa only [e] using! l k i p)⟩
  have := γ_mul_le 1 (X.constant c) (X.constant d)
  rwa [one_mul, ← map_mul, show c * d = 1 from funext inv, map_one, γ_one] at this

instance : Forms.Common X.A where
  R := ∀ p, (X.slab p).Fn
  emb := RingHom.pi fun p => (X.slab p).ore.ring.subtype.comp (Pi.evalRingHom _ p)
  injective _ _ e := funext fun p => Subtype.ext (congrFun e p)
  emb_smul _ _ := rfl
  eq_zero {x} h := funext fun p => Subtype.ext <| ChartWithDepth.eq_zero _ <| not_lt.1 fun l => h.not_gt <|
    Finset.lt_expect (fun p _ => γ_nonneg (x p)) ⟨p, by simp, l⟩
  isUnit {x} h := Pi.isUnit_iff.2 fun p => ChartWithDepth.isUnit _ (full_at h p)
  inverse {x} h l := by
    choose y k a b using fun p => (X.slab p).ore.inverse (h p) (ChartWithDepth.isUnit _ (full_at l p)); exact ⟨y, k, funext a, funext b⟩
  rat := X.toFn.range
  smul_rat g := by rintro _ ⟨f, rfl⟩; exact ⟨g • f, rfl⟩
  const_rat := by rintro _ ⟨c, rfl⟩; exact ⟨⟨_, X.near_const c⟩, rfl⟩
  inv_rat := by
    rintro _ y ⟨f, rfl⟩ inv
    obtain ⟨z, u, low⟩ := X.exists_integral f
    have full p : IsUnit (X.toFn (z * f) p) := (u p).mul (ChartWithDepth.isUnit _ (by simpa [show X.toFn f p * y p = 1 from congrFun inv p] using ChartWithDepth.norm_mul _ 1 (X.toFn f p) (y p)))
    obtain ⟨t, j, t0, e, h⟩ := exists_errors (P := fun ε k => ∃ g, X.Q.Near ε g ∧ g.Above (-ε) ∧ g.HasValuesOnCountablePart .univ ∧ ∀ p, (X.C p).size X.θ (g p * (z * f).1 k p - 1) ≤ ε) <|
      Eventually.frequently <| Lim.pos fun ε p => by
        obtain ⟨δ, d, k⟩ := X.Q.inverse _ X.pos ε p
        filter_upwards [low, (z * f).2.2 δ d, eventually_all.2 fun p => ChartWithDepth.of_unit _ (full p) d] with i a b c using k _ b.1 a (X.lies_tuple.1 ((z * f).2.1.apply i)) c
    choose _ g a b c d using h
    let G : X.near := ⟨g, X.near_of t0 fun k => ⟨a k, b k, c k⟩⟩
    have : X.toFn (G * (z * f)) = X.toFn 1 := funext fun p => ChartWithDepth.eq_of _ t0 (e.mono fun k e => by simpa only [e] using! d k p)
    exact ⟨G * z, left_inv_eq_right_inv (by simpa only [map_mul, map_one, mul_assoc] using this) inv⟩
  flip g _ h := by
    choose f e using h
    obtain ⟨c, l, k⟩ := X.exists_flip g f
    exact ⟨_, ⟨c, rfl⟩, l, fun i => e i ▸ k i⟩
  kernel v Y _ _ e := Finset.expect_le_expect fun p _ => (X.slab p).formLen_kernel v (Y.map (· p)) (Matrix.ext fun i j => by simpa [Matrix.mul_apply] using congr($e i j p))
  loss v _ _ _ y q h := by
    have := Finset.expect_le_expect (s := .univ) fun p _ => ((X.slab p).formLen_loss v fun i => ⟨(h i).1 p, (h i).2.1 p, congrFun (h i).2.2 p⟩).trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ((congrArg _ (congrFun (show (fun p => (y p).1) = q⁻¹.1 * (q.1 * (y · |>.1) * q⁻¹.1) * q.1 by
        simp [mul_assoc]) p)).trans_le (ChartWithDepth.norm_mul ..)) _) (vol_nonneg ..)) _
    rwa [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const] at this
  lim := slow.map fun n x p => (X.slab p).lim n (x · p)
  lim_add x y := (eventually_all.2 fun p => (X.slab p).lim_ops (x · p) (y · p)).mono fun _ h => funext (h · |>.1)
  lim_mul x y := (eventually_all.2 fun p => (X.slab p).lim_ops (x · p) (y · p)).mono fun _ h => funext (h · |>.2)
  lim_const h := (eventually_all.2 fun p => (X.slab p).lim_const (h.mono fun _ e => congrFun e p)).mono fun _ h => funext h
  lim_rat {x} h := by
    choose! f e using h
    refine eventually_map.2 ?_
    filter_upwards [eventually_all.2 fun p => (X.slab p).lim_cls (x := (x · p)) (X.toSeq p <| f ·) (Lim.pos fun ε z => congrFun (e ε z) p),
      all_pos (l := slow) (P := fun ε n => ∀ᶠ k in 𝒰, X.Q.Near ε ((f (tiny (n k))).1 k) ∧ ∀ p y, Low (-ε) ((f (tiny (n k))).1 k p y))
        (fun ε z => slowly (.of_forall fun n => (f (tiny n)).2.2 ε z)) fun l h => h.mono fun _ h => ⟨X.Q.mono h.1 l, fun p y => (h.2 p y).mono⟩] with n a b
    exact ⟨⟨_, lies_pi.2 fun k => (f _).2.1.apply k, b⟩, funext fun p => have ⟨_, i, j⟩ := a p; (j.trans (congrArg _ (Subtype.ext i))).symm⟩
  lim_lies h := (eventually_all.2 fun p => (X.slab p).lim_lies (h.mono fun _ h => h.of fun _ e => congrFun e p)).mono fun _ h => lies_all h
  lim_form {_ _ _ _ x _} v h := (eventually_all.2 fun p => (X.slab p).lim_form (x := fun ε => (x ε).map (· p)) v (h · · · · p)).mono fun _ h => by
    choose y k t using h
    exact ⟨fun i j p => y p i j, fun i j => ⟨(k · i j |>.1), funext (k · i j |>.2)⟩,
      .of_comp tendsto_tiny ((tendsto_finsetSum _ fun p _ => t p).const_smul _).mapClusterPt⟩

end Setting
end SteinbergForms.Canonical.Forms
