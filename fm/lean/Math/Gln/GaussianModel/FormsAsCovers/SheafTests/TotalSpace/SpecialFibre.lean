import Gln.GaussianModel.FormsAsCovers.Period.FarTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.FormalSheafVanishing

namespace FormsAsCovers.Tests.Box
open Filter Space Sheaves

variable {P P' : Type} {i : P' → P} {Y : Space P} {T : Sheaves P} {T' : Sheaves P'} {S Z Z' U V D : P → ℝ} {ρ : T.Ob → T'.Ob} {a c : ℝ}

variable (i T T' S ρ) in
structure Local : Prop extends Period.Restricts i T T' S ρ where
  kills {U : P → ℝ} {M : T.Ob} : T.LiesOn S M → T.Kills U M → T'.Kills (U ∘ i) (ρ M)
  cone {U : P → ℝ} {M : T.Ob} : T.Eff U → T.LiesOn S M → ρ (T.cone U M) = T'.cone (U ∘ i) (ρ M)
  mass : ∃ c ≥ 0, ∀ M, T.LiesOn S M → T'.mass (ρ M) ≤ c * T.mass M

theorem Local.of_localises {F ι : Type} [Field F] [NumberField F] {X : GaussianFoundations.Flow} {B : Period.Boxes F X ι} {𝒯} {D : Period.Base B Y 𝒯} {χ χ₀}
    (h : D.Localises i T T' ρ χ χ₀) (𝔭) : Local i T T' (D.z 𝔭 ⊓ D.z' 𝔭) ρ := ⟨h.restricts 𝔭, h.kills 𝔭, h.cone 𝔭, h.mass 𝔭⟩

theorem Local.isTest (h : Local i T T' S ρ) : ∃ c ≥ 0, ∀ ⦃a t⦄, T'.IsTest (T'.LiesOn (S ∘ i)) a t → T.IsTest (T.LiesOn S) (c * a) (t ∘ ρ) :=
  h.mass.imp fun c ⟨p, l⟩ => ⟨p, fun a t k => ⟨fun _ _ _ e x y z => k.additive (h.ext e x z) (h.liesOn x x) (h.liesOn y y) (h.liesOn z z), mul_nonneg p k.nonneg,
    fun m => (k.le (h.liesOn m m)).trans (by nlinarith [l _ m, k.nonneg])⟩⟩

theorem Local.slight (h : Local i T T' S ρ) (e : T.Eff V) {t} (s : T'.Slight (S ∘ i) (V ∘ i) (U ∘ i) t) : T.Slight S V U (t ∘ ρ) := fun n => by
  obtain ⟨⟨c, _, s⟩, b, _, mass⟩ := And.intro (s n) h.mass
  refine ⟨c * b, by positivity, fun M on k => ?_⟩
  grw [Function.comp_apply, s _ (h.liesOn on on) (h.kills on k), ← h.cone e on, mass _ ((thick_liesOn _).cone e on), mul_assoc]

theorem test_cone (f : T.Flat S V) (p : 0 ≤ V) {t M} (k : T.IsTest (T.LiesOn S) a t) (m : T.LiesOn S M) : t (T.cone V M) = 0 := by
  linarith [f.neg.test_twist k m, k.additive (T.ext_cone ⟨f.div, p⟩ M) ((thick_liesOn _).twist _ m) m ((thick_liesOn _).cone ⟨f.div, p⟩ m)]

variable (Y Z Z') in
structure Legs : Prop where
  div : Z ∈ Y.Div
  div' : Z' ∈ Y.Div
  nonneg : 0 ≤ Z
  nonneg' : 0 ≤ Z'
  flat : Y.FlatOn {p | 0 < (Z ⊓ Z') p} Z
  flat' : Y.FlatOn {p | 0 < (Z ⊓ Z') p} Z'

namespace Legs
variable (h : Legs Y Z Z')
include h

theorem flats : ∀ᶠ T in Y.rich, T.Flat (Z ⊓ Z') Z ∧ T.Flat (Z ⊓ Z') Z' :=
  (Flat.eventually (inf_div h.div h.div') h.div h.flat).and (Flat.eventually (inf_div h.div h.div') h.div' h.flat')

theorem liesOn : ∀ᶠ T in Y.rich, ∀ M, T.LiesOn (Z ⊓ Z') (T.cone Z' (T.cone Z M)) := by
  filter_upwards [h.flats, Space.eventually_inf h.div h.div'] with T ⟨z, z'⟩ inf M
  exact inf _ ((thick_liesOn _).cone ⟨z'.div, h.nonneg'⟩ (liesOn_cone ⟨z.div, h.nonneg⟩ _)) (liesOn_cone ⟨z'.div, h.nonneg'⟩ _)

theorem isTest : ∀ᶠ T in Y.rich, ∃ c ≥ 0, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (Z ⊓ Z')) a t → T.IsTest (fun _ => True) (c * a) fun M => t (T.cone Z' (T.cone Z M)) := by
  filter_upwards [h.flats, h.liesOn] with T ⟨z, z'⟩ on
  have e : T.Eff Z := ⟨z.div, h.nonneg⟩
  have e' : T.Eff Z' := ⟨z'.div, h.nonneg'⟩
  obtain ⟨⟨c, _, l⟩, c', _, l'⟩ := And.intro (exists_mass_cone e) (exists_mass_cone e')
  refine ⟨c' * c, by positivity, fun a t k => ?_⟩
  have := k.nonneg
  exact ⟨fun _ _ _ x _ _ _ => k.additive (T.cone_ext e' (T.cone_ext e x)) (on _) (on _) (on _), by positivity, fun _ => by grw [k.le (on _), l', l]; linarith⟩

theorem generic (d : D ∈ Y.Div) (hc : 0 ≤ c) : ∀ᶠ T in Y.rich, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (Z ⊓ Z')) a t →
    (∀ M, T.LiesOn (Z ⊓ Z') M → T.LiesOn ((D - c • Z) ⊓ (Z - c • Z') ⊓ Z') M → t M = 0) → ∀ M, T.LiesOn D M → t (T.cone Z' (T.cone Z M)) = 0 := by
  obtain ⟨dZ, dZ', pZ, pZ', -⟩ := id h
  have d₁ : D - c • Z ∈ Y.Div := by divisor
  have d₂ : Z - c • Z' ∈ Y.Div := by divisor
  have cover (p) (pos : 0 < D p) : ∃ j, D p ≤ 2 * ![c • Z, D - c • Z] j p :=
    (le_total (D p) (2 * (c * Z p))).elim (fun l => ⟨0, l⟩) fun l => ⟨1, by simp; linarith⟩
  filter_upwards [h.flats, h.liesOn, h.isTest, Space.eventually_inf dZ dZ', Space.eventually_inf d₁ d₂, Space.eventually_inf (inf_div d₁ d₂) dZ',
    eventually_div (inf_div dZ (Y.Div.smul_mem c dZ')), eventually_cover ![c • Z, D - c • Z] d (Fin.forall_fin_two.2 ⟨Y.Div.smul_mem c dZ, d₁⟩) 2 cover]
    with T ⟨z, z'⟩ on ⟨_, _, test⟩ inf inf₁ inf₂ div cover a t k zero
  have e : T.Eff Z := ⟨z.div, pZ⟩
  have e' : T.Eff Z' := ⟨z'.div, pZ'⟩
  refine cover _ ((test k).additive.mono fun _ _ => trivial) (Fin.forall_fin_two.2 ⟨fun M m => ?_, fun M m => ?_⟩)
  · rw [T.cone_comm e' e]
    exact test_cone z pZ k (inf _ ((thick_liesOn _).cone e' ((m.mono (D' := c • Z) fun _ _ => inf_le_right).of_smul hc)) (liesOn_cone e' _))
  have x : T.Eff (Z ⊓ c • Z') := ⟨div, le_inf pZ (smul_nonneg hc pZ')⟩
  have y : T.Eff (Z - Z ⊓ c • Z') := ⟨sub_mem z.div div, sub_nonneg.2 inf_le_left⟩
  have ext := T.cone_ext e' (T.cone_add x y M)
  rw [add_sub_cancel] at ext
  have first := (thick_liesOn _).twist (-(Z - Z ⊓ c • Z')) (inf _ ((liesOn_cone x M).mono fun _ _ => inf_le_left) ((liesOn_cone x M).of_le c fun _ _ => inf_le_right))
  have last := (thick_liesOn _).ext₃ ext ((thick_liesOn _).cone e' first) (on M)
  rw [k.additive ext ((thick_liesOn _).cone e' first) (on M) last, test_cone z' pZ' k first, zero_add]
  refine zero _ last (inf₂ _ ((thick_liesOn _).cone e' (inf₁ _ ((thick_liesOn _).cone y (m.mono fun _ _ => inf_le_right))
    ((liesOn_cone y M).mono fun p l => ?_))) (liesOn_cone e' _))
  simp only [Pi.sub_apply, Pi.inf_apply] at l ⊢
  grind

end Legs
end FormsAsCovers.Tests.Box
