import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Basic
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

instance : Unbounded remote := ⟨_, tendsto_nat_floor_atTop.comp tendsto_comap⟩

theorem infinity_le : ↑infinity ≤ remote := Ultrafilter.of_le _

namespace Closure
variable {L : Lin} [World L] {Θ : Integers.Theta L} {ι κ : Type} [Finite ι] [Finite κ] (C : Closure Θ) {F : SubField L} {A B : L.Sub ι}
  {a b : LogLeg → C.G → L.Sub ι} {X Y : (FieldUltrapower infinity L).Sub ι} {ε : ℝ}

def far : PartialFieldEmb C.field (FieldUltrapower infinity L) := .ulim infinity (C.move · 1)

theorem far_apply : C.far B = C.germ fun t g => C.move t g B := rfl
theorem germ_const : C.germ (fun _ _ => A) = udiag infinity L A := ulim_const_eq_ultrapowerDiagonal A

namespace IsFunction
variable {C} (h : C.IsFunction F a)
include h

theorem hasLim {I : Type} (t : I → LogLeg) (g : I → C.G) : HasLim fun i => a (t i) (g i) := h.1.elim fun _ h => .of_on h.1 fun _ => h.2 ..
theorem mem : C.germs F (C.germ a) := SubField.sInf_apply.2 fun _ k => k ι a h
theorem germ_map (f : Mat ι κ) : C.germ (fun t g => (a t g).map f) = (C.germ a).map f := have := h.hasLim (·) fun _ => 1; ultralimit_map₂ ..
theorem germ_comap (f : Mat κ ι) : C.germ (fun t g => (a t g).comap f) = (C.germ a).comap f := have := h.hasLim (·) fun _ => 1; ultralimit_comap ..
theorem germ_perm (π) : C.germ (fun t g => perm π (a t g)) = perm π (C.germ a) := have := h.hasLim (·) fun _ => 1; ultralimit_perm ..

theorem germ_inf {F'} (k : C.IsFunction F' b) : C.germ (fun t g => a t g ⊓ b t g) = C.germ a ⊓ C.germ b :=
  have := h.hasLim (·) fun _ => 1; have := k.hasLim (·) fun _ => 1; ultralimit_inf ..

theorem germ_sup {F'} (k : C.IsFunction F' b) : C.germ (fun t g => a t g ⊔ b t g) = C.germ a ⊔ C.germ b :=
  have := h.hasLim (·) fun _ => 1; have := k.hasLim (·) fun _ => 1; ultralimit_sup ..

theorem dist_le {F'} (k : C.IsFunction F' b) (d : ∀ᶠ t in remote, dist (a t 1) (b t 1) ≤ ε) : dist (C.germ a) (C.germ b) ≤ ε :=
  have := h.hasLim (·) fun _ => 1; have := k.hasLim (·) fun _ => 1; dist_ultralimit_le (infinity_le d)

end IsFunction

variable [C.Has F]

theorem isFunction_expr (x : C.field A) (y : F B) (f : Mat ι κ) : C.IsFunction F fun t g => (A ⊓ C.move t g B).map f :=
  ((IsFunction.const x).inf (.move y)).map f

theorem germ_expr (x : C.field A) (y : F B) (f : Mat ι κ) :
    C.germ (fun t g => (A ⊓ C.move t g B).map f) = (udiag infinity L A ⊓ C.far B).map f := by
  rw [((IsFunction.const x).inf (.move y)).germ_map, (IsFunction.const (F := F) x).germ_inf (.move y), germ_const, far_apply]

omit [C.Has F] in
theorem udiag_mem (x : C.field A) : C.germs F (udiag infinity L A) := C.germ_const (A := A) ▸ (IsFunction.const x).mem

theorem far_mem (y : F B) : C.germs F (C.far B) := (IsFunction.move y).mem

theorem germs_le {E} : C.germs F ≤ E ↔ (∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, C.field A → E (udiag infinity L A)) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃B : L.Sub ι⦄, F B → E (C.far B) := by
  refine ⟨fun l => ⟨fun _ _ _ x => l (C.udiag_mem x), fun _ _ _ y => l (C.far_mem y)⟩, fun l => sInf_le fun ι _ a h => ?_⟩
  refine (E.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨κ, _, f, A, B, x, y, d⟩ := h.2 _ (half_pos p)
  exact ⟨_, C.germ_expr x y f ▸ E.map (E.inf (l.1 x) (l.2 y)), (h.dist_le (C.isFunction_expr x y f) (d.mono fun _ d => d 1)).trans_lt (half_lt_self p)⟩

theorem germs_mono : C.germs F ≤ C.germs C.field := sInf_le fun _ _ _ h => h.algebraic.mem

variable [Large L]

namespace IsFunction
variable {C} (h : C.IsFunction F a)
include h

theorem tendsto_rk : Tendsto (fun p : LogLeg × C.G => rk (a p.1 p.2)) (Filter.comap Prod.fst remote) (𝓝 (rk (C.germ a))) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have p : 0 < ε / 3 := by positivity
  obtain ⟨κ, _, f, A, B, x, y, d⟩ := h.algebraic.2 _ p
  obtain ⟨r, t⟩ := C.distant x y
  obtain ⟨r', t'⟩ := C.distant (A := A ⊓ ker f) (by in_class) y
  have k := C.isFunction_expr x y f
  replace t : Tendsto (fun p : LogLeg × C.G => rk ((A ⊓ C.move p.1 p.2 B).map f)) (Filter.comap Prod.fst remote) (𝓝 (r - r')) :=
    (t.sub t').congr fun p => by rw [inf_right_comm, ← rk_exact f (A ⊓ _)]; ring
  have := k.hasLim (·) fun _ => 1
  have e : rk (C.germ fun t g => (A ⊓ C.move t g B).map f) = r - r' := rk_ultralimit_eq (t.comp (f := (·, 1)) (tendsto_comap_iff.2 infinity_le))
  have l := (abs_rk_sub_le _ _).trans (h.dist_le k (d.mono fun _ d => d 1))
  filter_upwards [d.comap Prod.fst, Metric.tendsto_nhds.1 t _ p] with q d t
  replace d := (abs_rk_sub_le _ _).trans (d q.2)
  rw [← move_apply] at d
  rw [Real.dist_eq] at t ⊢; grind

theorem tendsto_dist (k : C.IsFunction F b) :
    Tendsto (fun p : LogLeg × C.G => dist (a p.1 p.2) (b p.1 p.2)) (Filter.comap Prod.fst remote) (𝓝 (dist (C.germ a) (C.germ b))) := by
  simpa only [dist_eq_rk, h.germ_sup k, h.germ_inf k] using (h.sup k).tendsto_rk.sub (h.inf k).tendsto_rk

theorem tendsto_excess₂ (k : C.IsFunction F b) :
    Tendsto (fun p : LogLeg × C.G => exc (a p.1 p.2) (b p.1 p.2)) (Filter.comap Prod.fst remote) (𝓝 (exc (C.germ a) (C.germ b))) := by
  simpa only [exc, h.germ_sup k] using (h.sup k).tendsto_rk.sub k.tendsto_rk

theorem eventually_rk (p : 0 < ε) : ∀ᶠ t in remote, ∀ g, |rk (a t g) - rk (C.germ a)| < ε :=
  (eventually_comap.1 (Metric.tendsto_nhds.1 h.tendsto_rk ε p)).mono fun t k g => k (t, g) rfl

theorem eventually_dist (k : C.IsFunction F b) (d : dist (C.germ a) (C.germ b) < ε) : ∀ᶠ t in remote, ∀ g, dist (a t g) (b t g) < ε :=
  (eventually_comap.1 ((h.tendsto_dist k).eventually_lt_const d)).mono fun t k g => k (t, g) rfl

end IsFunction

theorem isClosed_germs : IsClosed {X : (FieldUltrapower infinity L).Sub ι | ∃ a, C.IsFunction F a ∧ C.germ a = X} := isClosed_of_closure_subset fun X m => by
  have (n : ℕ) : ∃ a, C.IsFunction F a ∧ dist X (C.germ a) < 1 / (n + 1) := by
    obtain ⟨_, ⟨a, h, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m (1 / (n + 1)) (by positivity); exact ⟨a, h, d⟩
  choose a h d using this
  have (n : ℕ) : ∀ᶠ t in remote, ∀ k ∈ Set.Iic n, ∀ g, dist (a n t g) (a k t g) < 2 * (1 / (k + 1)) :=
    (Set.finite_Iic n).eventually_all.2 fun k (l : k ≤ n) => (h n).eventually_dist (h k) <| by
      linarith [dist_triangle_left (C.germ (a n)) (C.germ (a k)) X, d n, d k, Nat.one_div_le_one_div (α := ℝ) l]
  obtain ⟨N, big, slow⟩ := exists_slow this
  have near (k : ℕ) : ∀ᶠ t in remote, ∀ g, dist (a (N t) t g) (a k t g) ≤ 2 * (1 / (k + 1)) := by
    filter_upwards [slow, big.eventually_ge_atTop k] with t s l g using (s _ le_rfl k l g).le
  choose S c o using fun n => (h n).1
  have f : C.IsFunction F fun t => a (N t) t := .of_near ⟨_, Set.countable_iUnion c, fun t g => On.mono (o _ t g) (Set.subset_iUnion ..)⟩ fun ε p =>
    (exists_nat_one_div_lt (half_pos p)).elim fun k l => ⟨_, h k, (near k).mono fun t d g => by linarith [d g]⟩
  refine ⟨_, f, eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  exact (dist_triangle_right _ _ (C.germ (a k))).trans (by linarith [d k, f.dist_le (h k) ((near k).mono fun _ d => d 1)])

theorem germs_iff : C.germs F X ↔ ∃ a, C.IsFunction F a ∧ C.germ a = X := by
  let E : SubField (FieldUltrapower infinity L) :=
    { Mem X := ∃ a, C.IsFunction F a ∧ C.germ a = X
      top := ⟨fun _ _ => ⊤, .top, ultralimit_top₂⟩
      inf := by rintro _ _ _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, h.inf k, h.germ_inf k⟩
      map := by rintro _ _ _ _ f _ ⟨a, h, rfl⟩; exact ⟨_, h.map f, h.germ_map f⟩
      comap := by rintro _ _ _ _ f _ ⟨a, h, rfl⟩; exact ⟨_, h.comap f, h.germ_comap f⟩
      perm_mem := by rintro _ _ π _ ⟨a, h, rfl⟩; exact ⟨_, h.perm π, h.germ_perm π⟩
      closed _ _ := C.isClosed_germs }
  exact ⟨fun m => SubField.sInf_apply.1 m E fun _ _ a h => ⟨a, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h.mem⟩

variable (F) in
theorem germs_isRich : (C.germs F).Rich := by
  have r := Integers.rich (L := L) le_rfl
  have o {ι : Type} [Finite ι] {X : L.Sub ι} : Nullstellensatz.Constants.old (constants L) X := exchangeable_of_constants_le le_rfl X
  refine (r.image (udiag infinity L)).hasPackingsAndSwaps_of_le_of_le ?_ (C.germs_le.2 ⟨fun _ _ _ _ => (r.exchangeable_image_iff _).2 o, fun _ _ _ y => ?_⟩)
  · rintro _ _ _ ⟨X, n, rfl⟩; exact C.udiag_mem (C.constants_le n)
  · exact r.compatible_with_map C.far C.constants_le (fun _ _ X n => ⟨X, n, by simp only [far_apply, C.move_const _ _ n, germ_const]⟩) (Has.le (C := C) y) o

open Classical in
def fn (X : (FieldUltrapower infinity L).Sub ι) : LogLeg → C.G → L.Sub ι := if h : C.germs C.field X then (C.germs_iff.1 h).choose else fun _ _ => ⊤

theorem isFunction_fn (X : (FieldUltrapower infinity L).Sub ι) : C.IsFunction C.field (C.fn X) := by
  unfold fn; split
  exacts [(C.germs_iff.1 ‹_›).choose_spec.1, .top]

theorem germ_fn (h : C.germs C.field X) : C.germ (C.fn X) = X := by rw [fn, dite_eq_left h]; exact (C.germs_iff.1 h).choose_spec.2

section
variable {I : Type} {𝒰 : Ultrafilter I} {t : I → LogLeg} (big : Tendsto t 𝒰 remote) (g : I → C.G)

include big in
theorem ultralimit_fn_germ (h : C.IsFunction F a) : (ulim 𝒰 fun i => C.fn (C.germ a) (t i) (g i)) = ulim 𝒰 fun i => a (t i) (g i) := by
  have k := C.isFunction_fn (C.germ a)
  have := h.hasLim t g; have := k.hasLim t g
  have d := (k.tendsto_dist h.algebraic).comp (f := fun i => (t i, g i)) (tendsto_comap_iff.2 big)
  rw [C.germ_fn h.algebraic.mem, dist_self] at d
  exact ultralimit_eq_iff.2 d

def eval : PartialFieldEmb (C.germs C.field) (FieldUltrapower 𝒰 L) where
  toFun X := ulim 𝒰 fun i => C.fn X (t i) (g i)
  map_inf x y := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x; obtain ⟨b, k, rfl⟩ := C.germs_iff.1 y
    have := h.hasLim t g; have := k.hasLim t g
    rw [← h.germ_inf k, C.ultralimit_fn_germ big g h, C.ultralimit_fn_germ big g k, C.ultralimit_fn_germ big g (h.inf k), ultralimit_inf]
  map_map f _ x := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
    have := h.hasLim t g
    rw [← h.germ_map, C.ultralimit_fn_germ big g h, C.ultralimit_fn_germ big g (h.map f), ultralimit_map₂]
  map_comap f _ x := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
    have := h.hasLim t g
    rw [← h.germ_comap, C.ultralimit_fn_germ big g h, C.ultralimit_fn_germ big g (h.comap f), ultralimit_comap]
  map_perm π _ x := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
    have := h.hasLim t g
    rw [← h.germ_perm, C.ultralimit_fn_germ big g h, C.ultralimit_fn_germ big g (h.perm π), ultralimit_perm]
  rk_eq x := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
    have := h.hasLim t g
    rw [C.ultralimit_fn_germ big g h]
    exact rk_ultralimit_eq (h.tendsto_rk.comp (f := fun i => (t i, g i)) (tendsto_comap_iff.2 big))

theorem eval_apply : C.eval big g X = ulim 𝒰 fun i => C.fn X (t i) (g i) := rfl
theorem eval_germ (h : C.IsFunction F a) : C.eval big g (C.germ a) = ulim 𝒰 fun i => a (t i) (g i) := C.ultralimit_fn_germ big g h
end

def conj (γ : C.G) : PartialFieldEmb (C.germs C.field) (FieldUltrapower infinity L) := C.eval (t := id) infinity_le fun _ => γ

theorem conj_germ (γ) (h : C.IsFunction F a) : C.conj γ (C.germ a) = C.germ fun t g => a t (γ * g) :=
  (C.eval_germ _ _ h).trans (by simp only [germ, mul_one, id])

theorem conj_far (γ) (y : C.field B) : C.conj γ (C.far B) = C.far (C.gal γ B) := by
  simp only [far_apply, C.conj_germ γ (.move y), ← C.move_zero γ y, C.move_move 0 _ _ _ y, zero_add]

theorem conj_fix (γ) (x : C.germs Θ.field X) : C.conj γ X = X := by
  refine (PartialFieldEmb.equalizer_apply.1 ((C.germs_le (E := (C.conj γ).equalizer (.refl ⊤))).2 ⟨fun _ _ A x => ?_, fun _ _ B y => ?_⟩ x)).2
  · exact PartialFieldEmb.equalizer_apply.2 ⟨⟨C.udiag_mem x, trivial⟩, C.germ_const (A := A) ▸ C.conj_germ (F := C.field) γ (.const x)⟩
  · exact PartialFieldEmb.equalizer_apply.2 ⟨⟨C.far_mem (C.le y), trivial⟩, by rw [C.conj_far γ (C.le y), C.gal.fixes γ y]; rfl⟩

def galExt : GalExt (C.germs Θ.field) (C.germs C.field) C.G where
  toFun := C.conj
  mem γ _ x := by obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x; exact C.conj_germ γ h ▸ (h.mul_left γ).mem
  one_apply x := by obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x; simp only [C.conj_germ _ h, one_mul]
  mul_apply γ γ' _ x := by obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x; simp only [C.conj_germ _ h, C.conj_germ _ (h.mul_left γ), mul_assoc]
  continuous x := by
    obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
    refine Metric.continuous_iff'.2 fun γ ε p => ?_
    obtain ⟨δ, q, V, v, d⟩ := h.uniform (half_pos p)
    filter_upwards [(continuous_mul_const γ⁻¹).tendsto' γ 1 (by simp) v] with γ' v
    rw [C.conj_germ _ h, C.conj_germ _ h]
    exact ((h.mul_left γ').dist_le (h.mul_left γ) (d.mono fun t d => by simpa using d 0 (by simpa) _ v γ)).trans_lt (half_lt_self p)
  faithful γ h := C.gal.faithful γ fun ι _ B y => (C.far.eq_iff (C.gal.mem γ y) y).1 (C.conj_far γ y ▸ h ι _ (C.far_mem y))
  fixed_iff {ι _ X} := by
    refine ⟨fun x => ⟨C.germs_mono x, (C.conj_fix · x)⟩, fun ⟨x, h⟩ => ?_⟩
    obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := (C.isClosure.1.hasRoots (Integers.rich Θ.constants_le) C.far fun _ _ _ => C.far_mem).isGaloisExt (C.germs_isRich Θ.field).1
    obtain ⟨f, -, e⟩ := C.gal.exists_restriction E C.far (fun _ _ _ => C.far_mem) le_sup_right
    have k γ : (E γ).equalizer (C.conj (f γ)) X := by
      refine C.germs_le.2 ⟨fun _ _ A x => ?_, fun _ _ B y => ?_⟩ x <;> rw [PartialFieldEmb.equalizer_apply]
      · exact ⟨⟨E.le (C.udiag_mem x), C.udiag_mem x⟩, by rw [E.fixes _ (C.udiag_mem x), C.conj_fix _ (C.udiag_mem x)]⟩
      · exact ⟨⟨SubField.sup_right (C.far.range_self y), C.far_mem y⟩, by rw [e _ y, C.conj_far _ y]⟩
    simp only [PartialFieldEmb.equalizer_apply] at k
    exact E.fixed_iff.2 ⟨(k 1).1.1, fun γ => (k γ).2.trans (h _)⟩

theorem galExt_germ (γ) (h : C.IsFunction F a) : C.galExt γ (C.germ a) = ulim infinity (a · γ) := C.eval_germ (t := id) infinity_le _ h

theorem eval_galExt {I : Type} {𝒰 : Ultrafilter I} {t : I → LogLeg} (big : Tendsto t 𝒰 remote) (g γ) (x : C.germs C.field X) :
    C.eval big g (C.galExt γ X) = C.eval big (fun i => γ * g i) X := by
  obtain ⟨a, h, rfl⟩ := C.germs_iff.1 x
  rw [C.eval_germ _ _ h, ← C.eval_germ big g (h.mul_left γ), ← C.conj_germ γ h]; rfl

end Closure
end RankTwoForms.Arithmetic
