import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Sections
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.CompactGroups

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory Label
variable {R R' L L' : Type} [OpField R] [OpField R'] [OpField L] [OpField L'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ'] [TopologicalSpace Δ']
  {T U : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T] [MeasurableSpace U]
  {φ : R →ₒ L} {ρ : OpAction Δ L} {u u' : Frame →[Sym] Label L G} {f f' : Δ →ₜ* G} {Y Y' : Cover R G} {m : Link R G}
set_option linter.unusedSectionVars false

theorem Label.mul_translate {c d : Label R G} (h : c.Commute d) (t : G) : c * d.map (· * t) = (c * d).map (· * t) := by
  obtain ⟨P, rfl, rfl⟩ := h.exists_pair; simp [mul_assoc]

namespace OpAction

theorem Over.label_in (h : ρ.Over φ) {v : Label L U} (e : ∀ d, v.image (ρ d) = v) : v.In (range φ) := fun B => h.mem_range.2 fun d => congr($(e d) B)

theorem Moves.unique (h : ρ.Moves u f) (k : ρ.Moves u f') : f = f' :=
  ContinuousMonoidHom.ext fun d => map_mul_right_inj.1 ((h d default).symm.trans (k d _))

theorem Moves.ratio_in (h : ρ.Moves u f) (k : ρ.Moves u' f) (o : ρ.Over φ) (a b) (ab : a ⫫ b) : (Link.ratio u u' a b).In (range φ) :=
  o.label_in fun d => by
    obtain ⟨P, x, y⟩ := (Apart.labels (by apart : u a ⫫ u' b)).exists_pair
    rw [Link.ratio_apply ab, Label.image_mul, Label.image_inv, h, k]; simp [← x, ← y, mul_assoc]

theorem Moves.exists_cover (h : ρ.Moves u f) (o : ρ.Over φ) : ∃ Y : Cover R G, Y.Monodromy φ ρ u f :=
  let ⟨Y, e⟩ := Cover.exists_preimage φ (X := .ofSolution u) (h.ratio_in h o); ⟨Y, o, e ▸ Cover.solves_ofSolution, h⟩

end OpAction

namespace Cover

theorem Solves.exists_moves {X : Cover L G} (h : X.Solves u) (ρ : OpAction Δ L) (k : ∀ d, X.image (ρ d) = X) : ∃ f, ρ.Moves u f := by
  choose f e using fun d => h.exists_translate (k d ▸ h.image (ρ d))
  simp only [imageOn_apply] at e
  refine ⟨⟨.mk' f fun x y => ?_, continuous_iff_continuousAt.2 fun d N n => show ∀ᶠ x in 𝓝 d, f x ∈ N from ?_⟩, e⟩
  · have := e (x * y) default
    rw [ρ.mul_eq, ← Label.image_image] at this; symm; simpa [-Label.image_image, e, map_eq_map, mul_assoc] using this
  obtain ⟨t, p⟩ := (u default).law.nonempty_support (NeZero.ne _)
  obtain ⟨A, B, a, x, b, y, l⟩ := mem_nhds_prod_iff'.1 <|
    (by fun_prop : Continuous fun p : G × G => (p.1 * (f d)⁻¹)⁻¹ * p.2).tendsto' (t * f d, t * f d) (f d) (by simp) n
  have m := (a.inter b).measurableSet
  have v x : ρ x (u default (A ∩ B)) = u default ((· * f x) ⁻¹' (A ∩ B)) := by rw [← Label.image_apply, e, map_apply _ m]
  have z : ρ d (u default (A ∩ B)) * ρ d (u default (A ∩ B)) ≠ 0 := by
    rw [v, idem, Ne, eq_zero_iff _ (measurable_mul_const _ m)]
    exact ((Measure.mem_support_iff_forall _).1 p _ (((a.inter b).preimage (continuous_mul_const _)).mem_nhds ⟨x, y⟩)).ne'
  filter_upwards [((ρ.continuous _).const_mul _).continuousAt.eventually_ne z] with x z
  rw [v, v, Label.mul _ (measurable_mul_const _ m) (measurable_mul_const _ m)] at z
  obtain ⟨s, i, j⟩ := nonempty_iff_ne_empty.2 (ne_of_apply_ne (u default) (z.trans_eq (Label.empty _).symm))
  simpa using l (mk_mem_prod i.1 j.2)

theorem Solves.exists_monodromy (h : (Y.image φ).Solves u) (o : ρ.Over φ) : ∃ f, Y.Monodromy φ ρ u f :=
  (h.exists_moves ρ (by simp [o.comp_eq])).imp fun _ => .mk o h

namespace Monodromy
variable (h : Y.Monodromy φ ρ u f)
include h

theorem translate (t : G) : Y.Monodromy φ ρ (mapOn u (· * t)) ((conjHom t).comp f) := ⟨h.1, h.2.translate t, fun d a => by simp [h.3 d a, mul_assoc]⟩

theorem push (π : G →ₜ* H) : (Y.push π).Monodromy φ ρ (mapOn u π π.continuous.measurable) (π.comp f) :=
  ⟨h.1, by simpa using h.2.push π, fun d a => by simp [h.3 d a]⟩

theorem prod {Z : Cover R H} {v g} (k : Z.Monodromy φ ρ v g) : (Y.prod Z).Monodromy φ ρ (pairOn u v) (f.prod g) := by
  refine ⟨h.1, by simpa using h.2.prod k.2, fun d a => ?_⟩
  obtain ⟨P, x, y⟩ := (Apart.labels (by apart : u a.fst ⫫ v a.snd)).exists_pair
  rw [pairOn_apply, Label.image_pair, h.3, k.3]; simp [← x, ← y, Prod.mul_def]

theorem image {ψ : R →ₒ R'} {τ : L →ₒ L'} {φ'} {ρ' : OpAction Δ' L'} (o : ρ'.Over φ') (e : τ.comp φ = φ'.comp ψ) {r : Δ' →ₜ* Δ}
    (k : ∀ d x, ρ' d (τ x) = τ (ρ (r d) x)) : (Y.image ψ).Monodromy φ' ρ' (imageOn u τ) (f.comp r) :=
  ⟨o, by simpa [e] using h.2.image τ, fun d a => by
    simpa [show (ρ' d).comp τ = τ.comp (ρ (r d)) from OpHom.ext (k d)] using congr(($(h.3 (r d) a)).image τ)⟩

theorem exists_section {t : T} (e : ∀ d, f d • t = t) : ∃ s, Y.IsSection s ∧ ∀ a, (s a).image φ = (u a).map (· • t) :=
  let ⟨s, q⟩ := exists_preimageOn φ (v := mapOn u (· • t)) fun a => h.1.label_in fun d => by simp [h.3 d a, mul_smul, e]
  ⟨s, (isSection_image φ).1 (q ▸ h.2.isSection t), fun a => congr($q a)⟩

theorem exists_point {s} (k : Y.IsSection s) : ∃ t : T, (∀ d, f d • t = t) ∧ ∀ a, (s a).image φ = (u a).map (· • t) := by
  obtain ⟨t, e⟩ := (k.image φ).exists_point h.2
  refine ⟨t, fun d => ?_, e⟩
  simp only [imageOn_apply] at e
  have := congr(($(e default)).image (ρ d))
  rw [Label.image_image, h.1.comp_eq] at this; symm; simpa [e, h.3 d _, map_eq_map, mul_smul] using this

theorem reduces_iff {K : Subgroup G} (c : IsClosed (K : Set G)) : Y.Reduces K ↔ ConjLE (f : Δ →* G).range K := by
  rw [ConjLE.iff_fixed]
  exact ⟨fun ⟨_, _, k⟩ => (h.exists_point k).imp fun _ e => forall_mem_range.2 e.1,
    fun ⟨_, e⟩ => ⟨c, (h.exists_section (forall_mem_range.1 e)).imp fun _ => And.left⟩⟩

theorem hasGroup [CompactSpace Δ] : Y.HasGroup (f : Δ →* G).range :=
  ⟨(h.reduces_iff (isCompact_range f.continuous).isClosed).2 (.refl _), fun k => (h.reduces_iff k.1).1 k⟩

theorem of_isIso (k : Y'.IsIso Y m) : ∃ u', Y'.Monodromy φ ρ u' f ∧ m.image φ = .ratio u' u := by
  refine ((k.image φ).exists_solution h.2).imp fun u' ⟨s, e⟩ => ⟨⟨h.1, s, fun d a => ?_⟩, e⟩
  obtain ⟨b, ba⟩ := Frame.exists_fresh a
  have := IsMul.div_right ⟨Apart.labels (by apart), (congr($e a b).trans (Link.ratio_apply ba.symm)).symm⟩
  rw [inv_inv] at this
  rw [← this.eq, ← mul_translate this.commute]; simp [h.1.comp_eq, h.3 d b]

theorem exists_isIso (k : Y'.Monodromy φ ρ u' f) : ∃ m, Y.IsIso Y' m ∧ m.image φ = .ratio u u' :=
  let ⟨m, e⟩ := Link.exists_preimage φ (h.3.ratio_in k.3 h.1); ⟨m, (isIso_image φ).1 (e ▸ h.2.isIso k.2), e⟩

theorem exists_translate (k : Y.Monodromy φ ρ u' f') : ∃ t, u' = mapOn u (· * t) ∧ f' = (conjHom t).comp f :=
  (h.2.exists_translate k.2).imp fun t e => have e : u' = mapOn u (· * t) := MulActionHom.ext e; ⟨e, k.3.unique (e ▸ (h.translate t).3)⟩

theorem iso_iff (k : Y'.Monodromy φ ρ u' f') : Y ≋ Y' ↔ ∃ t, f' = (conjHom t).comp f :=
  ⟨fun ⟨_, i⟩ => let ⟨_, j, _⟩ := h.of_isIso i.inv; (j.exists_translate k).imp fun _ => And.right,
    fun ⟨t, e⟩ => ((h.translate t).exists_isIso (e ▸ k)).imp fun _ => And.left⟩

theorem iso_of_commute {ψ : R →ₒ R} {τ : L →ₒ L} (e : τ.comp φ = φ.comp ψ) (k : ∀ d x, ρ d (τ x) = τ (ρ d x)) : Y.image ψ ≋ Y :=
  ((h.image h.1 e (r := .id Δ) k).exists_isIso h).imp fun _ => And.left

end Monodromy
end Cover
end GaussianFoundations.Laurent
