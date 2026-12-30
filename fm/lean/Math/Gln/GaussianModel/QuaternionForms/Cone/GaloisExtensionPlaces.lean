import Gln.GaussianModel.QuaternionForms.Statement.LocalGroups
import Gln.GaussianModel.QuaternionForms.Cone.PeriodicPlaces
import Gln.GaussianModel.QuaternionForms.Cover.Theorems
import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.SpecialisationTheorems
import Gln.GaussianModel.QuaternionForms.Specialisation.Main

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Cone
open GaussianFoundations (Flow)
variable {K L E E' G : Type} [CField K] [CField L] [OpField E] [OpField E'] [Group G] [TopologicalSpace G] {α : Translations K Flow.line} {Z : Flow}
  {β : Translations L G} {i : K →ₒ L} {q : G →* Flow.line} {z : Special L E} {σ τ : G}

theorem line_injective : Injective Flow.line.pos := fun _ _ => id

variable (β) in
abbrev shift (σ : G) (z : Special L E) : Special L E := z.comp (β σ) fun _ m => (β.const σ m).symm ▸ z.finite.const_mem m

theorem mem_periods_shift : τ ∈ β.periods (β.shift σ z) ↔ σ⁻¹ * τ * σ ∈ β.periods z :=
  ⟨fun h a => by simpa [β.mul_apply] using h (β σ⁻¹ a), fun h a => by simpa [β.mul_apply] using h (β σ a)⟩

theorem periods_congr {y : Special L E'} (e : z.finite = y.finite) : β.periods z = β.periods y := by
  have {E} [OpField E] (z : Special L E) (σ) : σ ∈ β.periods z ↔ ∀ a : Entire L, z.tp.rank (Entire.map (β σ) (fun _ m => (β.const σ m).symm ▸ m) a - a) = 0 := by
    simp only [Special.tp, RankType.rank_type_hom, map_sub, norm_eq_zero, sub_eq_zero]
    exact ⟨fun h a => h a, fun h a => congr($(Special.ext_entire (z := β.shift σ z) (z' := z) fun a m => by simpa using h (.mk a m)) a) |> (Special.comp_apply z).symm.trans⟩
  ext; rw [this, this, (Special.type_eq_iff_finite_eq z).2 e]

theorem Place.mem_smul {β : Translations L Z} {o : β.Place} {σ : Z} {a} : a ∈ (σ • o).z.finite ↔ β σ a ∈ o.z.finite := Special.mem_comp o.z

theorem Place.ext_finite {β : Translations L Z} {o o' : β.Place} (e : o.z.finite = o'.z.finite) : o = o' := by
  obtain ⟨j, f⟩ := o.z.exists_map_of_type_eq (fun c => ⟨c, o.const c⟩) ((Special.type_eq_iff_finite_eq _).2 e.symm)
  exact Place.ext fun a => by rw [← o'.const (o.z a), ← f]; simp

theorem sameConstants (h : ∀ c ∈ consts L, c ∈ range i) : i.SameConstants := fun g T x c f => by
  obtain ⟨_, m, u, l, e⟩ := CField.swaps_const g T x c f
  obtain ⟨θ, rfl⟩ := h _ m
  exact ⟨θ, (SubAux.isUnit_map i).1 u, i.lies_iff.1 l, e⟩

variable [IsTopologicalGroup G]

variable (β) in
def action (H : Subgroup G) : OpAction H L :=
  ⟨fun g => β g.1⁻¹, by simp, by simp [β.mul_apply], fun a => (β.continuous a).comp continuous_subtype_val.inv⟩

@[simp] theorem action_apply {H : Subgroup G} (g : H) : β.action H g = β g.1⁻¹ := rfl

namespace Extends
variable (x : β.Extends α i q)
include x

omit [IsTopologicalGroup G] in
theorem compactSpace : CompactSpace q.ker := isCompact_iff_compactSpace.1 x.compact

theorem galois : (β.action q.ker).Over i :=
  ⟨⟨by rintro ⟨a, rfl⟩ g; simp [x.apply_map, MonoidHom.mem_ker.1 g.2], fun h => x.fixed fun σ e => by simpa using h (⟨σ, e⟩ : q.ker)⁻¹⟩,
    sameConstants fun _ m => (x.mem_consts.1 m).imp fun _ => And.right⟩

theorem conjugate (e f : L →ₒ E) (h : ∀ a, f (i a) = e (i a)) : ∃ g, q g = 1 ∧ ∀ a, f a = e (β g a) := by
  have := x.compactSpace
  obtain ⟨g, rfl⟩ := x.galois.conjugate e f (OpHom.ext h)
  exact ⟨_, g⁻¹.2, fun _ => rfl⟩

theorem conjugate_special (y z : Special L E) (t) (h : ∀ a, z (i a) = y (i (α t a))) : ∃ g, q g = t ∧ z = β.shift g y := by
  have := x.compactSpace
  obtain ⟨σ, rfl⟩ := x.surjective t
  obtain ⟨g, e⟩ := x.galois.conjugate_special (Subring.ext fun _ => x.mem_consts) (β.shift σ y) z (by simpa [x.apply_map])
  exact ⟨g.1⁻¹ * σ, by simp [MonoidHom.mem_ker.1 g.2], Special.ext fun a => by simpa [β.mul_apply] using (e a).2⟩

abbrev restrict (z : Special L E) : Special K E := z.comp i fun c m => z.finite.const_mem (x.mem_consts.2 ⟨c, m, rfl⟩)

theorem map_periods (z : Special L E) : (β.periods z).map q = α.periods (x.restrict z) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun σ h a => by simpa [x.apply_map] using h (i a)) fun t h => ?_
  obtain ⟨g, e, f⟩ := x.conjugate_special z z t fun a => by simpa using (h a).symm
  exact ⟨g, fun a => by simpa using congrArg (· a) f.symm, e⟩

end Extends

variable (α) in
def self : α.Extension .line :=
  ⟨K, α, .id K, surjective_id, (subsingleton_of_forall_eq 1 fun _ => id).isCompact, by simp, fun _ _ => rfl, fun _ => ⟨_, rfl⟩⟩

variable (α) in
class Integral : Prop where
  out : ∀ {Z} (X : α.Extension Z), ∃ κ, Arithmetic X.β κ

variable [α.Integral]

variable (α) in
theorem arithmetic : ∃ κ, Arithmetic α κ := Integral.out α.self

namespace Extension
variable (X : α.Extension Z) {o : X.β.Place} {o₀ : α.Place} {v : Spot}

def Above (o : X.β.Place) (o₀ : α.Place) : Prop := (X.out.restrict o.z).finite = o₀.z.finite

variable {X}

omit [α.Integral] in
theorem Above.map (h : X.Above o o₀) : o.D.map (lineHom Z) = o₀.D := (X.out.map_periods o.z).trans (periods_congr h)

omit [α.Integral] in
theorem Above.isOver (h : X.Above o o₀) : o.IsOver v ↔ o₀.IsOver v := Eq.congr_left <| subset_antisymm
  (range_subset_iff.2 fun σ => ⟨⟨_, h.map.le ⟨σ, σ.2, rfl⟩⟩, rfl⟩) (range_subset_iff.2 fun t => let ⟨σ, m, e⟩ := h.map.ge t.2; ⟨⟨σ, m⟩, e⟩)

variable (X) in
theorem exists_above (o₀ : α.Place) : ∃ o, X.Above o o₀ := by
  obtain ⟨_, A⟩ := α.arithmetic
  obtain ⟨v, h⟩ := A.exists_spot o₀
  obtain ⟨o, k⟩ := (Integral.out X).choose_spec.exists_place v
  have := A.closed
  obtain ⟨o₁, e⟩ := A.curve.some.exists_place (z := X.out.restrict o.z) fun e =>
    let ⟨σ, m, p⟩ := Cocompact.exists_pos (D := o.D); p.ne' (((X.out.map_periods o.z).trans e).le ⟨σ, m, rfl⟩)
  have a : X.Above o o₁ := (congrArg Special.finite e.symm).trans (Special.finite_map ..)
  obtain ⟨t, rfl⟩ := A.conjugate (a.isOver.1 k) h
  obtain ⟨σ, rfl⟩ := X.out.surjective t
  exact ⟨σ • o, CSubring.ext fun b => by
    simpa [Place.mem_smul, X.out.apply_map] using! SetLike.ext_iff.1 a (α ((lineHom Z) σ) b)⟩

end Extension
end QuaternionForms.Translations
