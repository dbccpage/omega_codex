import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.Twist
import Gln.GaussianModel.Ramanujan.Pairing.Class
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Variety Covering
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {k : Type} [Field k] {X : Variety k} [X.Projective] [Algebra X.A B] {Γ Ω : Type} [Group Γ] {C : X.Covering Γ}
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {R : Type} [Ring R] [BigLength R]

variable (𝔸 C 𝒞) in
structure ColouredBase₂ extends 𝔸.Base X where
  flat : 𝔸.FlatAlong C.Z
  Rep (x : X.Point) (c : 𝒞) (s : X.Form) (a : B) : Prop
  rep_mem {x c s a} : Rep x c s a → a ∈ 𝒜 (deg s.deg)
  exists_rep {x} (c) (y : X.Point) : x ∈ C.Z → ∃ s a, s.val ∉ y.ideal ∧ Rep x c s a
  agree {x y c s t a b} : x ∈ C.Z → x ≤ y → Rep x (C.move x y • c) s a → Rep y c t b → 𝔸.Vanishes y.ideal (t.val • a - s.val • b)

namespace ColouredBase₂

variable (t : 𝔸.ColouredBase₂ C 𝒞) {E F K : 𝔸.Large R} {x : X.Point} {U V W : X.Mod}

abbrev setting : 𝔸.Setting X := ⟨t.toBase, C.Z, X.dim, t.flat⟩

def colourSectionsAt (z : x ∈ C.Z) : t.ColourSections x.ideal 𝒞 :=
  ⟨t.Rep x, t.rep_mem, fun c y => t.exists_rep c y z, fun a => t.agree z le_rfl (by rwa [C.move_self z, one_smul])⟩

def Near (E : 𝔸.Large R) : Prop := ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → isFin _ (t.setting.tensor V E)

open Classical in
def cls (E : 𝔸.Large R) (x : X.Point) (V : X.Mod) : 𝒞 → ℝ := if h : x ∈ C.Z ∧ V.Over x then t.setting.cls (t.colourSectionsAt h.1) V E else 0

omit [X.Projective] in
theorem cls_eq_zero_of_not_over (E : 𝔸.Large R) (h : ¬ (x ∈ C.Z ∧ V.Over x)) : t.cls E x V = 0 := by simp only [cls, h, dite_false]

omit [X.Projective] in
theorem cls_eq (E : 𝔸.Large R) (z : x ∈ C.Z) (o : V.Over x) : t.cls E x V = t.setting.cls (t.colourSectionsAt z) V E := by simp only [cls, z, o, and_self, dite_true]

variable [C.Smooth]

theorem _root_.RamanujanBound.Variety.Covering.Smooth.tame (l : X.supp V ⊆ C.Z) : Pairing.Tame V C.Z X.dim :=
  ⟨flatOn_of_disjoint (Set.disjoint_compl_left_iff_subset.2 l), projDimLE_of_supp (((Smooth.out (C := C)).regular.projDimLE V).mono (fun _ h => l h.2) le_rfl)⟩

theorem admits (z : x ∈ C.Z) (o : V.Over x) : t.setting.Admits x.ideal V :=
  ⟨o.finite, Smooth.tame (supp_subset_zeros fun a m => Module.mem_annihilator.2 (o.kills a (z m))), o.kills⟩

theorem near (E : 𝔸.Mod R) : t.Near E.obj := fun _ z _ o => (t.admits z o).fin E.property

abbrev short (E : 𝔸.Large R) {f : U ⟶ V} {g : V ⟶ W} (e : Function.Exact f g) : ShortComplex (GradedComplex 𝒜 R) :=
  .mk (((t.timesMap R f).mapHomologicalComplex _).app (t.setting.res E)) (((t.timesMap R g).mapHomologicalComplex _).app (t.setting.res E))
    (HomologicalComplex.hom_ext _ _ fun _ => (t.timesShort _ e.apply_apply_eq_zero).zero)

theorem short_short (E : 𝔸.Large R) (l : X.supp V ⊆ C.Z) {f : U ⟶ V} {g : V ⟶ W} (i : Function.Injective f) (e : Function.Exact f g)
    (s : Function.Surjective g) (n) : 𝔸.Short ((t.short E e).map (HomologicalComplex.eval _ _ n)) :=
  t.toBase.short ((t.setting.presents E).acyclic n) i e s (Smooth.tame fun _ m => l (Module.support_subset_of_injective f.hom i m))
    (Smooth.tame fun _ m => l (Module.support_subset_of_surjective g.hom s m)).flat

omit [C.Smooth] [X.Projective] in
theorem isZero_tensor (E : 𝔸.Large R) (n : X.Null V) : IsZero (t.setting.tensor V E) :=
  isZero_Q fun _ => negligible_of_torsion <| torsion_of_irrelevant fun z i =>
    have : t.el _ V z ∈ X.torsion _ := by
      induction t.el _ V z with
      | add _ _ a b => exact add_mem a b
      | tmul m v => exact fun a h => (n v a h).imp fun _ e => by rw [← TensorProduct.tmul_smul, e, TensorProduct.tmul_zero]
    (t.irrelevant this i).imp fun _ e => (t.el _ V).map_eq_zero_iff.1 ((t.elementMap_smul ..).trans e)

theorem isClass (h : t.Near E) : C.IsClass (t.cls E) := by
  have fin {x} {V : X.Mod} (z : x ∈ C.Z) (o : V.Over x) := (t.admits z o).finOn (t.colourSectionsAt z) (t.setting.presents E) (h x z V o)
  refine ⟨fun z o n => funext fun c => ?_, fun f g z o i e s => ?_, fun {x y V} c z l o => ?_, fun z o d => ?_⟩
  · rw [t.cls_eq E z o]
    exact abs_nonpos_iff.1 (((t.colourSectionsAt z).abs_chi_le (fin z o) c).trans_eq (congrArg _ (esize_eq_zero.2 (t.isZero_tensor E n))))
  · have a := o.left ⟨f, g, i, e, s⟩
    have b := o.right ⟨f, g, i, e, s⟩
    rw [t.cls_eq E z o, t.cls_eq E z a, t.cls_eq E z b]
    have s := t.short_short E (supp_subset_zeros fun a m => Module.mem_annihilator.2 (o.kills a (z m))) i e s
    have := (t.colourSectionsAt z).chi_short (S := t.short E e) s (fin z a) (fin z o) (fin z b)
    dsimp only [Setting.cls] at this ⊢
    exact this
  · have w : y ∈ C.Z := le_trans (α := Ideal X.A) z l
    rw [t.cls_eq E w o, t.cls_eq E z ⟨o.finite, fun a m => o.kills a (l m)⟩]
    exact (t.colourSectionsAt z).chi_congr (t.colourSectionsAt w) l (𝒞.orderIso (C.move x y)) (fin w o) (t.agree z l) c
  · rw [t.cls_eq E z o]; exact (t.colourSectionsAt z).chi_sup (fin z o) d

theorem cls_ext (x : IsExt E F K) (h : t.Near E) (h' : t.Near K) : t.Near F ∧ t.cls F = t.cls E + t.cls K := by
  have e y z V o := (t.admits z o).cls_ext (t.colourSectionsAt z) x (h y z V o) (h' y z V o)
  refine ⟨fun y z V o => (e y z V o).1, funext₂ fun y V => ?_⟩
  by_cases m : y ∈ C.Z ∧ V.Over y
  · simpa only [Pi.add_apply, t.cls_eq _ m.1 m.2] using (e y m.1 V m.2).2
  · simp [t.cls_eq_zero_of_not_over _ m]

theorem cls_additive : TriAdditive fun E : 𝔸.Mod R => t.cls E.obj := fun E _ K x => (t.cls_ext (FinPart.isExt_iff.1 x) (t.near E) (t.near K)).2

theorem cls_twist (E : 𝔸.Mod R) (g : X.G) (x V) : t.cls ((𝔸.twist R (t.deg g)).obj E.obj) x V = t.cls E.obj x (V.twist g) := by
  by_cases m : x ∈ C.Z ∧ V.Over x
  · obtain ⟨z, o⟩ := m
    rw [t.cls_eq _ z o, t.cls_eq (V := V.twist g) _ z ⟨o.1, o.2⟩,
      ((t.admits z o).compute _ ((t.setting.presents E.obj).twist (t.deg g))).2 ((t.admits z o).fin (KeepsFin.fin E.property))]
    exact (t.colourSectionsAt z).chi_iso ((NatIso.mapHomologicalComplex
      ((t.exists_twist_times R V _).choose ≪≫ (t.nonempty_times_twist R V g).some.symm) _).app (t.setting.res E.obj))
  · rw [t.cls_eq_zero_of_not_over _ m, t.cls_eq_zero_of_not_over (V := V.twist g) _ fun h => m ⟨h.1, h.2.1, h.2.2⟩]

theorem exists_cls_le : ∃ b : X.Point → X.Mod → ℝ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Mod R) (x V c), |t.cls E.obj x V c| ≤ b x V * ‖E‖ := by
  have this x V : ∃ b : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Mod R) (c), |t.cls E.obj x V c| ≤ b * ‖E‖ := by
    by_cases m : x ∈ C.Z ∧ V.Over x
    · simpa only [t.cls_eq _ m.1 m.2] using (t.admits m.1 m.2).exists_cls_le (t.colourSectionsAt m.1)
    · exact ⟨0, by simp [t.cls_eq_zero_of_not_over _ m]⟩
  choose b h using this
  exact ⟨fun x V => b x V, fun R _ _ E x V => h x V R E⟩

end ColouredBase₂
end RamanujanBound.Axes
