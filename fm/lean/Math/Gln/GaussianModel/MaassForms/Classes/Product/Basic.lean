import Gln.GaussianModel.MaassForms.Classes.Product
import Gln.GaussianModel.MaassForms.Curve.Values

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {C C' : AnyCurve Ω} {ι κ μ : Type} {E F : SubField Ω}

theorem _root_.GaussianFoundations.Galois.SubField.Rich.swaps_of_rich_of_le_exchangeable (r : E.Rich) (l : F ≤ old E) : E.Swaps F := fun g _ c f _ _ _ x _ e =>
  (r.exists_swap_family (fun _ : Unit => l x) g c f e).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 ()⟩

namespace Axis
variable {x : Axis C} {y : Axis C'}

theorem Defined.adjoin_eq (h : x.Defined E) (l : E ≤ F) (r : F.Rich) : x.adjoin F = F ⊔ x.adjoin E :=
  have := C.rich; (h.ground.le_enlarge F l r).adjoin_eq x.pt

theorem Generic.anti (h : x.Generic F) (d : x.Defined E) (l : E ≤ F) : x.Generic E := ⟨d, h.generic.anti ⟨l, x.frames_mono l⟩⟩

theorem Generic.rich_adjoin_of_generic (h : x.Generic E) : (x.adjoin E).Rich := h.var.rich_field

theorem Generic.var_congr (h : x.Generic E) (h' : x.Generic F) (e : E = F) : h.var = h'.var := by subst e; rfl

theorem adjoin_K {T} (m : T ∈ x.frames E) (ψ : Profile C.G) : x.adjoin E (T.K (ψ.about x.pt)) :=
  SubField.sup_right (SubField.mem_iSup T (SubField.mem_iSup m (SubField.mem_iSup ψ (SubField.single_self _))))

theorem Generic.not_le (h : x.Generic F) (d : x.Defined E) : ¬x.adjoin E ≤ F := fun l =>
  have := C.rich
  let ⟨_, m, w, o⟩ := d.wide 1
  h.var.not_rational (h.ground.rational_of_frame (x.frames_mono ((x.le_adjoin E).trans l) ⟨m, o⟩) (one_pos.trans_le w) fun ψ => l (adjoin_K ⟨m, o⟩ ψ))

theorem Generic.excess_le_of_rational_values [Finite μ] {A X : Ω.Sub μ} {r : ℝ} (h : x.Generic E) (a : x.adjoin E A) (c : E X)
    (l : ∀ z, h.var.Rational z → exc (h.var.val z A) X ≤ r) : exc A X ≤ r :=
  have := C.rich
  le_of_tendsto_of_frequently (h.var.tendsto_excess_value a (x.le_adjoin E c)) <| (Points.unbounded x.base).mono <| by
    rintro _ ⟨g, rfl⟩; rw [h.var.val_const _ c]; exact l _ (h.var.rational_base.smul g)

theorem Generic.iff (h : x.Generic E) (l : E ≤ F) (r : F.Rich) : x.Generic F ↔
    ∀ (μ : Type) [Finite μ] (A X : Ω.Sub μ), x.adjoin E A → F X → ∀ z, h.var.Rational z → exc (h.var.val z A) X ≤ exc A X := by
  have := C.rich
  have d := h.toDefined.mono l r
  have k := h.var.generic_enlarge_iff (y := x.pt) (F := d.ground) ⟨l, x.frames_mono l⟩
  refine ⟨fun g μ _ A X a c z _ => le_of_forall_pos_le_add fun ε p => ?_, fun s => ⟨d, k.2 fun μ _ A X a c => le_antisymm ?_ ?_⟩⟩
  · obtain ⟨B, b, n⟩ := h.var.exists_subbundle_dist_lt₃ a (half_pos p)
    linarith [k.1 g.generic μ B X b c, h.var.excess_le_genericExcess b.1 X z, (h.var.val z).exc_value_le₂ a b.1, excess_triangle₄ B A X, exc_nonneg A B, exc_nonneg B A,
      excess_triangle₄ (h.var.val z A) (h.var.val z B) X, dist_eq_excess_add_excess A B, congrArg (exc · X) (show h.var.val x.pt B = B from h.var.val_pt b.1)]
  · exact h.var.excess_le_genericExcess a.1 X _
  · rw [show h.var.val x.pt A = A from h.var.val_pt a.1]
    refine le_of_tendsto_of_frequently (h.var.tendsto_farExc a.1 X) ((Points.unbounded x.base).mono ?_)
    rintro _ ⟨g, rfl⟩; exact s μ A X a.1 c _ (h.var.rational_base.smul g)

theorem Generic.symm (hx : x.Generic E) (d : y.Defined E) (hy : y.Generic (x.adjoin E)) : x.Generic (y.adjoin E) := by
  have := C.rich
  have gy := hy.anti d (x.le_adjoin E)
  refine (hx.iff (y.le_adjoin E) gy.rich_adjoin_of_generic).2 fun μ _ A B a b z r => ?_
  have key : exc B (hx.var.val z A) ≤ exc B A := gy.excess_le_of_rational_values b (hx.var.const_val r a) fun t r' => by
    have c := gy.var.const_val r' b
    have := (hx.var.val z).exc_value_le₂ (x.le_adjoin E c) a
    rw [hx.var.val_const z c] at this
    exact this.trans ((gy.iff (x.le_adjoin E) hy.rich).1 hy μ B A b a t r')
  rw [excess_swap₂ B A, excess_swap₂ B, (hx.var.val z).rk_eq a]; linarith

end Axis

namespace Surface

@[simps] def of {x : Axis C} {y : Axis C'} (hx : x.Generic E) (d : y.Defined E) (hy : y.Generic (x.adjoin E)) : Surface C C' :=
  ⟨E, x, y, hx.toDefined, d, hx.symm d hy, hy⟩

variable (S : Surface C C')

theorem generic_const : S.x.Generic S.const := S.generic_x.anti S.defined_x (Axis.le_adjoin ..)

@[simp] theorem left_field : S.left.field = S.field := (S.defined_x.adjoin_eq (Axis.le_adjoin ..) S.generic_x.rich).trans (sup_comm ..)

@[simp] theorem right_field : S.right.field = S.field := S.swap.left_field.trans S.swap_field

@[simp] theorem toProduct_field : S.toProduct.field = S.field := by
  rw [Product.field, show (Set.univ : Set (Fin 2)) = {0} ∪ {1} by ext i; fin_cases i <;> simp, Product.fieldOn_union]
  simp only [Product.fieldOn_singleton]; rfl
@[simp] theorem toProduct_var_zero : S.toProduct.var 0 = S.left := Axis.Generic.var_congr _ S.generic_x <| by
  rw [show ({0}ᶜ : Set (Fin 2)) = {1} by ext i; fin_cases i <;> simp, Product.fieldOn_singleton]; rfl
@[simp] theorem toProduct_var_one : S.toProduct.var 1 = S.right := Axis.Generic.var_congr _ S.generic_y <| by
  rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp, Product.fieldOn_singleton]; rfl
@[simp] theorem bdl_toProduct_iff [Finite μ] {A : Ω.Sub μ} : S.toProduct.FiniteHeight₂ A ↔ S.FiniteHeightOnBothFactors A := by
  rw [Product.finiteHeight_iff₂, Fin.forall_fin_two, toProduct_var_zero, toProduct_var_one, toProduct_field]
  exact and_iff_right_of_imp fun h => S.left_field ▸ S.left.mem_field_of_bdl h.1

end Surface

namespace Product
variable (V : Product Ω ι)

theorem field_le_overfield_const : V.field ≤ old V.const :=
  sup_le (fun _ _ _ c => exchangeable_of_dist_turn_perm_lt fun g ε e => (V.rich.swaps g ∅ Set.countable_empty (by simp) c ε e).imp fun _ h => ⟨h.1, h.2.2.2⟩)
    (iSup₂_le fun i _ => have := (V.curve i).rich; (V.defined i).ground.adjoin_le_overfield_const _)

theorem rich_fieldOn (R) : (V.fieldOn R).Rich := V.rich.hasPackingsAndSwaps_of_le_of_le (V.const_le_fieldOn R) ((V.fieldOn_le R).trans V.field_le_overfield_const)
theorem swaps : V.const.Swaps V.field := V.rich.swaps_of_rich_of_le_exchangeable V.field_le_overfield_const
theorem generic_fieldOn {i} {R : Set ι} (h : i ∉ R) : (V.axis i).2.Generic (V.fieldOn R) :=
  (V.generic i).anti ((V.defined i).mono (V.const_le_fieldOn R) (V.rich_fieldOn R)) (V.fieldOn_mono (by simpa))
theorem adjoin_fieldOn (i) (R : Set ι) : (V.axis i).2.adjoin (V.fieldOn R) = V.fieldOn (insert i R) := by
  rw [(V.defined i).adjoin_eq (V.const_le_fieldOn R) (V.rich_fieldOn R), ← Set.union_singleton, fieldOn_union, fieldOn_singleton]
@[simp] theorem var_field (i) : (V.var i).field = V.field := (V.adjoin_fieldOn i _).trans (congrArg _ (by simp [Set.insert_eq, -Set.singleton_union]))

theorem generic_of_eq {i} {x : Axis C} (e : V.axis i = x.any) {R : Set ι} (h : i ∉ R) : x.Generic (V.fieldOn R) := by
  have := V.generic_fieldOn h; rwa [e] at this

theorem generic_const {i} {x : Axis C} (e : V.axis i = x.any) : x.Generic V.const := V.fieldOn_empty ▸ V.generic_of_eq e (Set.notMem_empty i)

theorem adjoin_of_eq {i} {x : Axis C} (e : V.axis i = x.any) (R) : x.adjoin (V.fieldOn R) = V.fieldOn (insert i R) := by rw [← adjoin_fieldOn, e]

theorem adjoin_const {i} {x : Axis C} (e : V.axis i = x.any) : x.adjoin V.const = V.fieldOn {i} := by rw [fieldOn_singleton, e]

theorem sup_iSup_eq (f : κ → ι) (R : Set κ) : V.const ⊔ ⨆ a ∈ R, (V.axis (f a)).2.adjoin V.const = V.fieldOn (f '' R) := by rw [fieldOn, iSup_image]

theorem fieldOn_sup_iSup_eq (f : κ → ι) (S) (R : Set κ) : V.fieldOn S ⊔ ⨆ a ∈ R, (V.axis (f a)).2.adjoin (V.fieldOn S) = V.fieldOn (S ∪ f '' R) := by
  refine le_antisymm (sup_le (V.fieldOn_mono Set.subset_union_left) (iSup₂_le fun a m => ?_)) ?_
  · rw [adjoin_fieldOn]; exact V.fieldOn_mono (Set.insert_subset (.inr ⟨a, m, rfl⟩) Set.subset_union_left)
  · rw [fieldOn_union, ← sup_iSup_eq]
    exact sup_le le_sup_left (sup_le_sup (V.const_le_fieldOn S) (iSup₂_mono fun _ _ => Axis.adjoin_mono _ (V.const_le_fieldOn S)))

@[simps] def restrict (f : κ ↪ ι) : Product Ω κ := ⟨V.const, fun a => V.axis (f a), V.rich, fun _ => V.defined _,
  fun a => by rw [V.sup_iSup_eq]; exact V.generic_fieldOn (by simp)⟩

@[simps] def fibre (f : κ ↪ ι) : Product Ω κ :=
  ⟨V.fieldOn (Set.range f)ᶜ, fun a => V.axis (f a), V.rich_fieldOn _, fun _ => (V.defined _).mono (V.const_le_fieldOn _) (V.rich_fieldOn _),
    fun a => by rw [V.fieldOn_sup_iSup_eq]; exact V.generic_fieldOn (by simp)⟩

@[simp] theorem restrict_fieldOn (f : κ ↪ ι) (R) : (V.restrict f).fieldOn R = V.fieldOn (f '' R) := V.sup_iSup_eq f R
@[simp] theorem restrict_field (f : κ ↪ ι) : (V.restrict f).field = V.fieldOn (Set.range f) := by rw [field, restrict_fieldOn, Set.image_univ]
@[simp] theorem fibre_fieldOn (f : κ ↪ ι) (R) : (V.fibre f).fieldOn R = V.fieldOn ((Set.range f)ᶜ ∪ f '' R) := V.fieldOn_sup_iSup_eq f _ R
@[simp] theorem fibre_field (f : κ ↪ ι) : (V.fibre f).field = V.field := by rw [field, fibre_fieldOn]; simp
@[simp] theorem fibre_var (f : κ ↪ ι) (a) : (V.fibre f).var a = V.var (f a) := Axis.Generic.var_congr _ (V.generic (f a)) <|
  (V.fibre_fieldOn f _).trans (congrArg V.fieldOn (by ext i; by_cases h : i ∈ Set.range f <;> aesop))

variable {i j : ι}

@[simps] def surface (h : i ≠ j) : Surface (V.curve i) (V.curve j) :=
  ⟨V.const, (V.axis i).2, (V.axis j).2, V.defined i, V.defined j, V.fieldOn_singleton j ▸ V.generic_fieldOn h,
    V.fieldOn_singleton i ▸ V.generic_fieldOn h.symm⟩

@[simps] def fibreSurface (h : i ≠ j) : Surface (V.curve i) (V.curve j) :=
  ⟨V.fieldOn {i, j}ᶜ, (V.axis i).2, (V.axis j).2, (V.generic_fieldOn (by simp)).1, (V.generic_fieldOn (by simp)).1,
    by rw [adjoin_fieldOn]; exact V.generic_fieldOn (by simpa), by rw [adjoin_fieldOn]; exact V.generic_fieldOn (by simpa using h.symm)⟩

theorem surface_in (h : i ≠ j) : (V.surface h).In V i j := ⟨by simp, rfl, rfl⟩
theorem fibreSurface_in (h : i ≠ j) : (V.fibreSurface h).In V i j {i, j}ᶜ := ⟨rfl, rfl, rfl⟩

end Product

namespace Surface.In
variable {V : Product Ω ι} {i j : ι} {R : Set ι} {S : Surface C C'} (h : S.In V i j R)
include h

theorem swap : S.swap.In V j i R := ⟨h.const, h.right, h.left⟩
theorem ne : i ≠ j := by
  rintro rfl
  exact S.generic_x.not_le S.defined_x (congrArg (fun x : AnyAxis Ω => x.2.adjoin S.const) (h.left.symm.trans h.right)).le
theorem notMem : i ∉ R := fun m => S.generic_const.not_le S.defined_x <| by
  rw [h.const, V.adjoin_of_eq h.left, Set.insert_eq_of_mem m]
theorem field : S.field = V.fieldOn (insert i (insert j R)) := by
  rw [Surface.field, h.const, V.adjoin_of_eq h.left, V.adjoin_of_eq h.right, ← V.fieldOn_union]; congr 1; ext; simp; tauto

end Surface.In
end Maass
