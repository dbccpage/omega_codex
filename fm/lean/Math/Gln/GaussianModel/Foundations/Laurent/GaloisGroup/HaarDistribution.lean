import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory Label
variable {R R' : Type} [OpField R] [OpField R'] {G H K : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] [Group K] [TopologicalSpace K] [MeasurableSpace K] [CGroup K]
  {T : Type*} [MeasurableSpace T] {Y Y' : Cover R G} {Z : Cover R H} {φ : R →ₒ R'} {a b : Frame} {u u' : Frame →[Sym] Label R G} {m : Link R G}
set_option linter.unusedSectionVars false

theorem Label.law_frame (s : Frame →[Sym] Label R T) (a b) : (s a).law = (s b).law := by obtain ⟨g, rfl⟩ := a.exists_smul_eq b; simp

theorem Link.law_ratio (ab : a ⫫ b) : (Link.ratio u u' a b).law = ((u a).law.prod (u' b).law).map fun p => p.1 * p.2⁻¹ := by
  have k : u a ⫫ u' b := by apart
  obtain ⟨P, x, y⟩ := k.labels.exists_pair
  rw [← law_pair k]; simp [ab, ← x, ← y]

theorem Link.haar_ratio (ab : a ⫫ b) (h : (u a).law = haarLaw G) : (Link.ratio u u' a b).law = haarLaw G := by
  rw [law_ratio ab, h]; exact map_prod_of_slices (by fun_prop) fun y => map_mul_right_eq_self _ y⁻¹

namespace Cover

@[simp] theorem isHaar_image : (Y.image φ).IsHaar ↔ Y.IsHaar := .rfl

theorem Solves.isHaar_iff (h : Y.Solves u) (a) : Y.IsHaar ↔ (u a).law = haarLaw G := by
  rw [IsHaar, solves_iff.1 h]
  refine ⟨fun k => ?_, fun k _ _ ab => Link.haar_ratio ab ((law_frame ..).trans k)⟩
  obtain ⟨b, f⟩ := Frame.exists_fresh a
  exact eq_haarLaw_of_ratio (by rw [← k f, Link.law_ratio f, law_frame u b a])

theorem Connected.isHaar (h : Y.Connected) : Y.IsHaar := by
  obtain ⟨f, u, k⟩ := Y.exists_hom
  exact (k.2.isHaar_iff default).2 (eq_haarLaw_of_right (((HasHom.connected_iff ⟨u, k⟩).1 h).forall.2 fun d => congr(($(k.3 d default)).law).symm))

theorem law_prod (ab : a ⫫ b) : (Y.prod Z a b).law = (Y a.fst b.fst).law.prod (Z a.snd b.snd).law := by
  rw [toLink_prod, Link.prod_apply ab, law_pair (by apart)]

namespace IsHaar
variable (h : Y.IsHaar)
include h

theorem image (φ : R →ₒ R') : (Y.image φ).IsHaar := h
theorem reframe (f) : (Y.reframe f).IsHaar := fun a b ab => by simpa [ab] using h (by apart : f a ⫫ f b)
theorem prod (k : Z.IsHaar) : (Y.prod Z).IsHaar := fun _ _ ab => by rw [law_prod ab, h (by apart), k (by apart), prod_haarLaw]
theorem push {π : G →ₜ* H} (s : Surjective π) : (Y.push π).IsHaar := fun _ _ ab => by simp [h ab, map_haarLaw π s]

theorem prod_push (Z : Cover R H) {π : G × H →ₜ* K} (s : Surjective fun g => π (g, 1)) : ((Y.prod Z).push π).IsHaar := fun _ _ ab => by
  rw [toLink_push, Link.push_apply, law_map, law_prod ab, h (by apart)]
  refine map_prod_of_slices π.continuous.measurable fun y => ?_
  rw [← map_mul_right_eq_self (haarLaw K) (π (1, y)), ← map_haarLaw (π.comp (.inl G H)) s, Measure.map_map (by fun_prop) (map_continuous _).measurable]
  congr; ext; simp [← map_mul]

theorem apply_ne_zero (ab : a ⫫ b) {B} (o : IsOpen B) (n : B.Nonempty) : Y a b B ≠ 0 := by
  rw [Ne, eq_zero_iff _ o.measurableSet, h ab]; exact o.measure_ne_zero _ n

theorem law_solution {u} (s : (Y.image φ).Solves u) (a) : (u a).law = haarLaw G := (s.isHaar_iff a).1 h

theorem law_isIso (i : Y.IsIso Y' m) (ab : a ⫫ b) : (m a b).law = haarLaw G := by
  obtain ⟨f, u', k⟩ := Y'.exists_hom
  obtain ⟨u, j, e⟩ := k.of_isIso i
  exact congr(($e a b).law).trans (Link.haar_ratio ab (h.law_solution j.2 a))

theorem law_isIso' (i : Y'.IsIso Y m) (ab : a ⫫ b) : (m a b).law = haarLaw G := by
  rw [← inv_inv (m a b), ← Link.inv_apply, inv_def, law_map, h.law_isIso i.inv ab.symm]; exact Measure.map_inv_eq_self _

variable [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T] [MulAction.IsPretransitive G T] {s : Frame →[Sym] Label R T}

theorem law_section (k : Y.IsSection s) (t : T) (a) : (s a).law = (haarLaw G).map (· • t) := by
  obtain ⟨f, u, j⟩ := Y.exists_hom
  obtain ⟨t', -, e⟩ := j.exists_point k
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G t t'
  rw [← map_mul_right_eq_self (haarLaw G) g, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [h.law_solution j.2, comp_def, mul_smul] using congr(($(e a)).law)

theorem section_ne_zero [TopologicalSpace T] [OpensMeasurableSpace T] [ContinuousSMul G T] (k : Y.IsSection s) {B} (o : IsOpen B) (n : B.Nonempty) :
    s a B ≠ 0 := by
  rw [Ne, eq_zero_iff _ o.measurableSet, h.law_section k n.some, Measure.map_apply (by fun_prop) o.measurableSet]
  exact (o.preimage (by fun_prop)).measure_ne_zero _ ⟨1, by simpa using n.some_mem⟩

end IsHaar
end Cover
end GaussianFoundations.Laurent
