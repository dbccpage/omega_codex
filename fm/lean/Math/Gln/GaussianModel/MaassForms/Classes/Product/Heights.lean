import Gln.GaussianModel.MaassForms.Classes.Product.Basic
import Gln.GaussianModel.MaassForms.Classes.HilbertFunction
import Gln.GaussianModel.MaassForms.Curve.Hom

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {C C' : AnyCurve Ω} {ι κ μ : Type} [Finite μ] {E F : SubField Ω} {A : Ω.Sub μ} {X : Sys Ω}

namespace Axis.Generic
variable {x : Axis C} (h : x.Generic E) (h' : x.Generic F) (l : E ≤ F) {T : Frame Ω C.G C.P}
include l

theorem var_le : h.var.Le h'.var.toGround := ⟨l, x.frames_mono l⟩

variable (a : x.adjoin E A)
include a

theorem h0_eq : h'.var.h0 A = h.var.h0 A := have := C.rich; Curve.Var.h0_of_le (h.var_le h' l) rfl a
theorem subbundle_iff_groundField : h'.var.Subbundle₃ A ↔ h.var.Subbundle₃ A := have := C.rich; Curve.Var.bdl_iff_bdl_of_field (h.var_le h' l) rfl a
theorem ht_eq : h'.var.ht A = h.var.ht A := have := C.rich; Curve.Var.ht_of_le (h.var_le h' l) rfl a
theorem step_eq : h'.var.step A = h.var.step A := have := C.rich; Curve.Var.step_of_le (h.var_le h' l) rfl a
theorem val_eq (y) : h'.var.val y A = h.var.val y A := have := C.rich; Curve.Var.val_of_le (h.var_le h' l) rfl a y

theorem Γ_eq (m : T ∈ x.frames E) (o : On T.sitesᶜ A) : h'.var.Γ T A = h.var.Γ T A :=
  have := C.rich; Curve.Var.Γ_of_le (h.var_le h' l) rfl m ⟨a, o⟩

end Axis.Generic

namespace Product
variable (V : Product Ω ι) {R R' : Set ι} {i j : ι} {T : Frame Ω (V.curve i).G (V.curve i).P}

abbrev ground (i) : (V.curve i).out.Ground := (V.defined i).ground

theorem exists_frame (i) (w : ℝ) {S : Set Site} (c : S.Countable) : ∃ T ∈ V.frames i, T.width = w ∧ Disjoint T.sites S := (V.ground i).exists_frame w c

theorem const_K_zero (m : T ∈ V.frames i) : V.const (T.K 0) := (V.ground i).const_K_zero m

theorem fieldOn_K (m : T ∈ V.frames i) (h : i ∈ R) (ψ : Profile _) : V.fieldOn R (T.K (ψ.about (V.pt i))) :=
  V.fieldOn_mono (Set.singleton_subset_iff.2 h) (V.fieldOn_singleton i ▸ Axis.adjoin_K m ψ)

theorem fieldOn_le_iff : V.fieldOn R ≤ F ↔ V.const ≤ F ∧ ∀ i ∈ R, V.fieldOn {i} ≤ F := by simp only [fieldOn_singleton]; simp [fieldOn]

theorem fieldOn_le_const (h : i ∉ R) : V.fieldOn R ≤ (V.var i).const := V.fieldOn_mono (by simpa)

theorem const_le_var (i) : V.const ≤ (V.var i).const := V.const_le_fieldOn _

theorem dom_iff : (V.var i).dom T A ↔ V.field A ∧ On T.sitesᶜ A := by rw [Curve.Var.dom_iff, var_field]

abbrev varOn (h : i ∉ R) : (V.curve i).out.Var := (V.generic_fieldOn h).var

theorem varOn_field (h : i ∉ R) : (V.varOn h).field = V.fieldOn (insert i R) := V.adjoin_fieldOn i R

section
variable (h : i ∉ R) (a : V.fieldOn (insert i R) A)
include a

theorem varOn_h0 : (V.varOn h).h0 A = (V.var i).h0 A := (Axis.Generic.h0_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a)).symm

theorem varOn_step : (V.varOn h).step A = (V.var i).step A := (Axis.Generic.step_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a)).symm

theorem varOn_val (y) : (V.varOn h).val y A = (V.var i).val y A :=
  (Axis.Generic.val_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a) y).symm

theorem varOn_Γ (m : T ∈ V.frames i) (o : On T.sitesᶜ A) : (V.varOn h).Γ T A = (V.var i).Γ T A :=
  (Axis.Generic.Γ_eq _ (V.generic i) (V.fieldOn_le_const h) ((V.varOn_field h).ge a) (Axis.frames_mono _ (V.const_le_fieldOn R) m) o).symm

end

theorem var_of_eq {α : Sort*} {x : Axis C} (f : ∀ {C : AnyCurve Ω}, C.out.Var → α) (e : V.axis i = x.any) :
    f (V.var i) = f (V.generic_of_eq e (R := {i}ᶜ) (by simp)).var := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e; obtain rfl := eq_of_heq e; rfl

theorem fieldOn_le_of_K (c : V.const ≤ F) (h : ∀ i ∈ R, ∀ T ∈ V.frames i, T.Over F (V.pt i)) : V.fieldOn R ≤ F :=
  sup_le c (iSup₂_le fun i m => (V.ground i).adjoin_le.2 ⟨c, h i m⟩)

theorem fieldOn_Γ (m : T ∈ V.frames i) (a : V.fieldOn R A) (o : On T.sitesᶜ A) : V.fieldOn (R \ {i}) ((V.var i).Γ T A) := by
  rw [← V.varOn_Γ (R := R \ {i}) (by simp) (V.fieldOn_mono (by simp) a) m o]; exact (V.varOn (by simp)).const_Γ T A

theorem field_Γ (T) (A : Ω.Sub μ) : V.field ((V.var i).Γ T A) := V.fieldOn_le _ ((V.var i).const_Γ T A)

theorem fieldOn_step (i) (a : V.fieldOn R A) (w) : V.fieldOn R ((V.var i).step A w) := by
  by_cases h : i ∈ R
  · have n : i ∉ R \ {i} := by simp
    have e : (V.varOn n).field = V.fieldOn R := by rw [varOn_field]; simp [h]
    rw [← V.varOn_step n (V.fieldOn_mono (by simp) a), ← e]; exact ((V.varOn n).subbundle_step (e ▸ a) w).1
  · have c := V.fieldOn_le_const h a
    have b := (V.var i).subbundle_step ((V.var i).const_le c) w
    obtain p | p := le_or_gt w 0
    · rw [le_bot_iff.1 ((V.var i).step_le_of_h0 ((V.var i).const_le c) (Class.bot _) bot_le (by simp [Curve.Var.h0_of_nonpos, p]))]; exact Class.bot _
    · have := (V.var i).h0_eq_step ((V.var i).const_le c) w
      rw [(V.var i).h0_const c, max_eq_left p.le] at this
      rwa [eq_of_le_of_rk_le ((V.var i).step_le ((V.var i).const_le c) w) (by nlinarith [(V.var i).ht_nonneg b])]

theorem fieldOn_val {y} (r : (V.ground i).Rational y) (a : V.fieldOn R A) : V.fieldOn (R \ {i}) ((V.var i).val y A) := by
  have := (V.curve i).rich
  have n : i ∉ R \ {i} := by simp
  have a := V.fieldOn_mono (T := insert i (R \ {i})) (by simp) a
  rw [← V.varOn_val n a]
  exact (V.varOn n).const_val (Curve.Ground.Le.rational (F := V.ground i) (F' := (V.varOn n).toGround)
    ⟨V.const_le_fieldOn _, Axis.frames_mono _ (V.const_le_fieldOn _)⟩ r) (V.varOn_field n ▸ a)

theorem fieldOn_of_const [Finite ι] (a : V.field A) (h : ∀ i ∉ R, (V.var i).const A) : V.fieldOn R A := by
  rw [← compl_compl R]
  refine Rᶜ.toFinite.induction_on_subset (motive := fun S _ => V.fieldOn Sᶜ A) _ (by simpa) fun {i S} m _ _ b => ?_
  have := (V.curve i).rich
  have := V.fieldOn_val (V.ground i).rational_base b
  rw [(V.var i).val_const _ (h i m)] at this
  exact V.fieldOn_mono (by intro; simp; tauto) this

theorem fieldOn_inter [Finite ι] (R R' : Set ι) : V.fieldOn (R ∩ R') = V.fieldOn R ⊓ V.fieldOn R' := by
  refine le_antisymm (le_inf (V.fieldOn_mono Set.inter_subset_left) (V.fieldOn_mono Set.inter_subset_right)) fun μ _ A a => ?_
  exact V.fieldOn_of_const (V.fieldOn_le _ a.1) fun i n => (not_and_or.1 n).elim (V.fieldOn_le_const · a.1) (V.fieldOn_le_const · a.2)

theorem var_bdl_of_notMem (a : V.fieldOn R A) (h : i ∉ R) : (V.var i).Subbundle₃ A := ((V.var i).const_iff.1 (V.fieldOn_le_const h a)).1

theorem ht_eq_zero (a : V.fieldOn R A) (h : i ∉ R) : V.ht i A = 0 := ((V.var i).const_iff.1 (V.fieldOn_le_const h a)).2

theorem fieldOn_iff [Finite ι] : V.fieldOn R A ↔ V.field A ∧ ∀ i ∉ R, (V.var i).Subbundle₃ A ∧ V.ht i A = 0 :=
  ⟨fun a => ⟨V.fieldOn_le _ a, fun i n => (V.var i).const_iff.1 (V.fieldOn_le_const n a)⟩, fun h => V.fieldOn_of_const h.1 fun i n => (V.var i).const_iff.2 (h.2 i n)⟩

theorem const_iff [Finite ι] : V.const A ↔ V.FiniteHeight₂ A ∧ ∀ i, V.ht i A = 0 := by rw [← fieldOn_empty, fieldOn_iff, finiteHeight_iff₂]; simp [forall_and, and_assoc]

theorem bdl_iff_forall_var_of_fieldOn (a : V.fieldOn R A) : V.FiniteHeight₂ A ↔ ∀ i ∈ R, (V.var i).Subbundle₃ A :=
  V.finiteHeight_iff₂.trans ⟨fun h i _ => h.2 i, fun h => ⟨V.fieldOn_le _ a, fun i => (em _).elim (h i) (V.var_bdl_of_notMem a)⟩⟩

theorem finiteHeight_of_const₂ (a : V.const A) : V.FiniteHeight₂ A := (V.bdl_iff_forall_var_of_fieldOn (V.const_le_fieldOn ∅ a)).2 (by simp)

@[simp] theorem finiteHeight_perm (g) : V.FiniteHeight₂ (perm g A) ↔ V.FiniteHeight₂ A := by simp only [finiteHeight_iff₂, SubField.perm_iff, Curve.Var.subbundle_perm]

theorem finiteHeight_kernel (m : T ∈ V.frames i) (ψ : Profile _) : V.FiniteHeight₂ (T.K (ψ.about (V.pt i))) :=
  (V.bdl_iff_forall_var_of_fieldOn (V.fieldOn_K m (Set.mem_singleton i) ψ)).2 (by rintro _ rfl; exact (V.var _).subbundle_kernel (V.frames_subset _ m) ψ)

theorem exists_finiteHeight_dist_lt {ε : ℝ} (a : V.fieldOn R A) (p : 0 < ε) : ∃ B, V.fieldOn R B ∧ V.FiniteHeight₂ B ∧ dist A B < ε := by
  let N : SubField Ω := ⟨((V.fieldOn R).toClass ⊓ V.FiniteHeight₂).closure, fun _ _ => isClosed_closure, fun g _ h =>
    map_mem_closure (perm g).continuous h fun _ h => ⟨(V.fieldOn R).perm_mem g h.1, (V.finiteHeight_perm g).2 h.2⟩⟩
  have : V.fieldOn R ≤ N := V.fieldOn_le_of_K (fun _ _ _ c => subset_closure ⟨V.const_le_fieldOn R c, V.finiteHeight_of_const₂ c⟩)
    fun i h T m ψ => subset_closure ⟨V.fieldOn_K m h ψ, V.finiteHeight_kernel m ψ⟩
  exact (Metric.mem_closure_iff.1 (this a) ε p).imp fun _ h => and_assoc.1 h

theorem degree_of_notMem (x : X.Over V.const (V.fieldOn R)) (h : i ∉ R) : (V.var i).degree X = 0 :=
  div_eq_zero_iff.2 (.inl (V.ht_eq_zero (Class.inf _ (V.const_le_fieldOn R x.1) x.2) h))

structure IsSubproduct (V : Product Ω κ) (W : Product Ω ι) (e : κ ↪ ι) : Prop where
  axis (a) : W.axis (e a) = V.axis a
  const : V.const ≤ W.fieldOn (Set.range e)ᶜ

theorem IsSubproduct.of_const {V : Product Ω κ} {W : Product Ω ι} {e : κ ↪ ι} (h : ∀ a, W.axis (e a) = V.axis a) (l : V.const ≤ W.const) : V.IsSubproduct W e :=
  ⟨h, l.trans (W.const_le_fieldOn _)⟩

theorem restrict_le (e : κ ↪ ι) : (V.restrict e).IsSubproduct V e := .of_const (fun _ => rfl) le_rfl

theorem fibre_le (e : κ ↪ ι) : (V.fibre e).IsSubproduct V e := ⟨fun _ => rfl, le_rfl⟩

@[simp] theorem restrict_refl : V.restrict (.refl ι) = V := rfl

@[simp] theorem restrict_restrict {ν : Type} (e : κ ↪ ι) (e' : ν ↪ κ) : (V.restrict e).restrict e' = V.restrict (e'.trans e) := rfl

namespace IsSubproduct
variable {V : Product Ω κ} {W : Product Ω ι} {e : κ ↪ ι} (h : V.IsSubproduct W e)
include h

theorem fieldOn_le (R : Set κ) : V.fieldOn R ≤ V.const ⊔ W.fieldOn (e '' R) :=
  sup_le le_sup_left <| iSup₂_le fun a m => (Axis.adjoin_mono _ (le_sup_left (b := W.const))).trans <| by
    rw [(W.generic_const (h.axis a)).adjoin_eq le_sup_right
      (W.rich.hasPackingsAndSwaps_of_le_of_le le_sup_right ((sup_le (h.const.trans (W.fieldOn_le _)) W.const_le).trans W.field_le_overfield_const)), W.adjoin_const (h.axis a), sup_assoc]
    exact sup_le_sup_left (sup_le (W.const_le_fieldOn _) (W.fieldOn_mono (by simpa))) _
theorem field_le : V.field ≤ W.field := (h.fieldOn_le _).trans (sup_le (h.const.trans (W.fieldOn_le _)) (W.fieldOn_le _))
theorem var_const_le (b) : (V.var b).const ≤ (W.var (e b)).const :=
  (h.fieldOn_le _).trans (sup_le (h.const.trans (W.fieldOn_le_const (by simp))) (W.fieldOn_le_const (by simp)))
theorem h0_eq (b) (a : V.field A) : (W.var (e b)).h0 A = (V.var b).h0 A :=
  (W.var_of_eq (·.h0 A) (h.axis b)).trans ((V.generic b).h0_eq _ (h.var_const_le b) ((V.var_field b).ge a))
theorem var_finiteHeight_iff (b) (a : V.field A) : (W.var (e b)).Subbundle₃ A ↔ (V.var b).Subbundle₃ A := by
  simp only [Curve.Var.subbundle_iff₂, var_field, a, h.field_le a, h.h0_eq b a]
theorem ht_eq (b) (a : V.field A) : W.ht (e b) A = V.ht b A :=
  (W.var_of_eq (·.ht A) (h.axis b)).trans ((V.generic b).ht_eq _ (h.var_const_le b) ((V.var_field b).ge a))
theorem step_eq (b) (a : V.field A) : (W.var (e b)).step A = (V.var b).step A :=
  (W.var_of_eq (·.step A) (h.axis b)).trans ((V.generic b).step_eq _ (h.var_const_le b) ((V.var_field b).ge a))
theorem finiteHeight_of_subproduct (a : V.field A) (b : W.FiniteHeight₂ A) : V.FiniteHeight₂ A := V.finiteHeight_iff₂.2 ⟨a, fun i => (h.var_finiteHeight_iff i a).1 ((W.finiteHeight_iff₂.1 b).2 _)⟩
theorem degree_eq (b) (x : X.Over V.const V.field) : (W.var (e b)).degree X = (V.var b).degree X :=
  congrArg (· / _) (h.ht_eq b (Class.inf _ (V.const_le x.1) x.2))
theorem fixed (x : X.Over V.const V.field) (f : W.Fixed X) : V.Fixed X := ⟨x, h.finiteHeight_of_subproduct (Class.inf _ (V.const_le x.1) x.2) f.2⟩
theorem finiteHeight_iff_of_const_le (l : V.const ≤ W.const) (a : V.field A) : W.FiniteHeight₂ A ↔ V.FiniteHeight₂ A :=
  ⟨h.finiteHeight_of_subproduct a, fun b => (W.bdl_iff_forall_var_of_fieldOn (sup_le (l.trans (W.const_le_fieldOn _)) le_rfl (h.fieldOn_le _ a))).2 <| by
    rintro _ ⟨i, -, rfl⟩; exact (h.var_finiteHeight_iff i a).2 ((V.finiteHeight_iff₂.1 b).2 i)⟩

end IsSubproduct

theorem bdl_restrict_iff (e : κ ↪ ι) : (V.restrict e).FiniteHeight₂ A ↔ V.fieldOn (Set.range e) A ∧ V.FiniteHeight₂ A := by
  rw [← restrict_field, and_congr_right ((V.restrict_le e).finiteHeight_iff_of_const_le le_rfl)]; exact (and_iff_right_of_imp And.left).symm

theorem restrict_fixed (e : κ ↪ ι) : (V.restrict e).Fixed X ↔ X.Over V.const (V.fieldOn (Set.range e)) ∧ V.Fixed X := by
  rw [← restrict_field]; exact ⟨fun x => ⟨x.1, x.1.mono le_rfl (V.restrict_le e).field_le, ((V.bdl_restrict_iff e).1 x.2).2⟩, fun x => (V.restrict_le e).fixed x.1 x.2⟩

theorem restrict_Γ (e : κ ↪ ι) {b} {T} (m : T ∈ V.frames (e b)) (a : V.fieldOn (Set.range e) A) (o : On T.sitesᶜ A) :
    ((V.restrict e).var b).Γ T A = (V.var (e b)).Γ T A :=
  (((V.restrict e).generic b).Γ_eq (V.generic (e b)) ((V.restrict_le e).var_const_le b)
    ((((V.restrict e).var_field b).trans (V.restrict_field e)).ge a) ((V.restrict e).frames_subset b m) o).symm

theorem restrict_push (e : κ ↪ ι) {b} {T} (m : T ∈ V.frames (e b)) (x : X.Over V.const (V.fieldOn (Set.range e))) :
    ((V.restrict e).var b).push T X = (V.var (e b)).push T X := by
  obtain ⟨N, A, S, -, d, n, a, rfl⟩ := X.exists_off T.countable
  refine (Curve.Var.push_sys _ (On.compl n d) (On.compl a d)).trans (.trans ?_ (Curve.Var.push_sys _ (On.compl n d) (On.compl a d)).symm)
  exact congrArg _ (V.restrict_Γ e m (Sys.over_sys.1 x).2.1 (On.compl a d))

theorem Fixed.fibre {V : Product Ω ι} (x : V.Fixed X) (e : κ ↪ ι) : (V.fibre e).Fixed X :=
  ⟨x.1.mono (V.const_le_fieldOn _) (V.fibre_field e).ge, (finiteHeight_iff₂ _).2 ⟨(V.fibre_field e).ge x.2.1, fun a => V.fibre_var e a ▸ (V.finiteHeight_iff₂.1 x.2).2 (e a)⟩⟩

end Product

namespace Surface
variable {S S' : Surface C C'}

theorem fixed_iff : S.Fixed X ↔ X.Over S.const S.field ∧ S.FiniteHeightOnBothFactors (X.source ⊓ X.kernel) := by
  rw [← bdl_toProduct_iff, ← toProduct_field]; exact ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩⟩

@[simp] theorem swap_fixed : S.swap.Fixed X ↔ S.Fixed X := by rw [fixed_iff, fixed_iff, swap_field]; exact and_congr .rfl and_comm

theorem toProduct_in (S : Surface C C') : S.In S.toProduct 0 1 := ⟨by simp, rfl, rfl⟩

theorem toProduct_le (l : S.const ≤ S'.const) (ex : S'.x = S.x) (ey : S'.y = S.y) : S.toProduct.IsSubproduct S'.toProduct (.refl _) :=
  .of_const (Fin.forall_fin_two.2 ⟨congrArg Axis.any ex, congrArg Axis.any ey⟩) l

namespace In
variable {V : Product Ω ι} {i j : ι} {R : Set ι} (h : S.In V i j R)

def idx : Fin 2 ↪ ι := ⟨![i, j], by simp [Injective, Fin.forall_fin_two, h.ne, h.ne.symm]⟩

@[simp] theorem idx_zero : h.idx 0 = i := rfl
@[simp] theorem idx_one : h.idx 1 = j := rfl
@[simp] theorem range_idx : Set.range h.idx = {i, j} := by ext; simp [Fin.exists_fin_two, eq_comm]

theorem le : S.toProduct.IsSubproduct V h.idx :=
  ⟨Fin.forall_fin_two.2 ⟨h.left, h.right⟩, h.const.trans_le (V.fieldOn_mono (by rw [range_idx]; rintro _ m (rfl | rfl); exacts [h.notMem m, h.swap.notMem m]))⟩

include h

theorem field_le : S.field ≤ V.field := h.field.trans_le (V.fieldOn_le _)
theorem ht_left (a : S.field A) : V.ht i A = S.left.ht A := (h.le.ht_eq 0 (S.toProduct_field.ge a)).trans (congrArg (Curve.Var.ht · A) S.toProduct_var_zero)
theorem ht_right (a : S.field A) : V.ht j A = S.right.ht A := h.swap.ht_left (S.swap_field.ge a)
theorem degree_left (x : S.Fixed X) : (V.var i).degree X = S.left.degree X := congrArg (· / _) (h.ht_left (S.toProduct_field.le x.2.1))
theorem degree_right (x : S.Fixed X) : (V.var j).degree X = S.right.degree X := h.swap.degree_left (swap_fixed.2 x)

theorem fixed_of_fixed (x : V.Fixed X) (k : S.field X.kernel) : S.Fixed X :=
  h.le.fixed ⟨h.const.ge (V.const_le_fieldOn R x.1.1), S.toProduct_field.ge k, x.1.3⟩ x

end In

namespace In
variable {V : Product Ω ι} {i j : ι} (h : S.In V i j)

theorem toProduct_eq : S.toProduct = V.restrict h.idx := Product.ext (h.const.trans V.fieldOn_empty) (funext h.le.axis).symm

theorem toProduct_eq_fibre (h : S.In V i j {i, j}ᶜ) : S.toProduct = V.fibre h.idx := Product.ext (by simp [h.const]) (funext h.le.axis).symm

include h

theorem const_eq : S.const = V.const := h.const.trans V.fieldOn_empty
theorem field_eq : S.field = V.fieldOn {i, j} := by simpa using h.field
theorem fixed_iff : S.Fixed X ↔ X.Over V.const (V.fieldOn {i, j}) ∧ V.Fixed X := by rw [Surface.Fixed, h.toProduct_eq, V.restrict_fixed, range_idx]
theorem fixed (x : S.Fixed X) : V.Fixed X := (h.fixed_iff.1 x).2

theorem degree_of_ne {l} (x : S.Fixed X) (a : l ≠ i) (b : l ≠ j) : (V.var l).degree X = 0 :=
  V.degree_of_notMem (h.fixed_iff.1 x).1 (by simp [a, b])

end In
end Surface
end Maass
