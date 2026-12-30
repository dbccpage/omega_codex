import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Motives
variable {L : Lin} [World L] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Site} (τ : Aut L) (y z : L.SubspaceFlag)

theorem isEmb_aut : (Aut.toMap τ).IsEmb := ⟨⟨Aut.rk_smul τ⟩, Aut.smul_inf τ⟩

@[simp] theorem law_aut : (τ • y).law = y.law := (isEmb_aut τ).law y
@[simp] theorem mean_aut : (τ • y).mean = y.mean := (isEmb_aut τ).mean y
@[simp] theorem norm_aut : ‖τ • y‖ = ‖y‖ := (isEmb_aut τ).norm y
@[simp] theorem joint_aut : joint (τ • y) (τ • z) = joint y z := (isEmb_aut τ).joint y z
@[simp] theorem pair_aut : pair (τ • y) (τ • z) = pair y z := (isEmb_aut τ).pair y z
@[simp] theorem d2_aut : d2 (τ • y) (τ • z) = d2 y z := (isEmb_aut τ).d2 y z
@[simp] theorem dist_aut : dist (τ • y) (τ • z) = dist y z := (isEmb_aut τ).dist y z
@[simp] theorem cost_diffMean_aut_smul (φ) : cost φ (τ • y) (τ • z) = cost φ y z := (isEmb_aut τ).cost φ y z
@[simp] theorem momentDist_aut_smul (k) : dk k (τ • y) (τ • z) = dk k y z := (isEmb_aut τ).dk k y z

@[simp] theorem aut_zero : τ • (0 : L.SubspaceFlag) = 0 := Flag.map_zero _
theorem aut_add : τ • (y + z) = τ • y + τ • z := (isEmb_aut τ).map_add y z
theorem aut_mid : τ • mid y z = mid (τ • y) (τ • z) := (isEmb_aut τ).map_mid y z
theorem aut_comp {φ} (h : Score φ) : τ • y.comp φ h = (τ • y).comp φ h := map_comp ..
theorem aut_smul (c : ℝ) : τ • c • y = c • τ • y := map_comp ..
theorem aut_shift (c) : τ • y.shift c = (τ • y).shift c := map_comp ..

theorem Random.aut {y : Ω → L.SubspaceFlag} (h : Random μ y) (τ : Aut L) : Random μ fun ω => τ • y ω := h.map (isEmb_aut τ).toIsSpec

theorem Random.aut_bary [IsProbabilityMeasure μ] {y : Ω → L.SubspaceFlag} (h : Random μ y) (τ : Aut L) : τ • bary μ y = bary μ fun ω => τ • y ω :=
  (h.bary_map (isEmb_aut τ)).symm

theorem Converges.aut {ι : Type*} {l : Filter ι} {y : ι → L.SubspaceFlag} {z} (h : Converges y l z) (τ : Aut L) : Converges (fun i => τ • y i) l (τ • z) :=
  h.map (isEmb_aut τ).toIsSpec

@[simp] theorem eht_smul (X : L.Sub Unit) : extendedHeight (τ • X) = extendedHeight X :=
  have h (τ : Aut L) (X : L.Sub Unit) : extendedHeight (τ • X) ≤ extendedHeight X :=
    le_eheight fun b => ⟨Bdl.relImage τ.2.1.1 b, (ht_relImage_le τ.2.1.1 b).trans (by rw [τ.2.1.2, add_zero])⟩
  (h τ X).antisymm (by simpa using h τ⁻¹ (τ • X))

@[simp] theorem height_aut : (τ • y).height = y.height := by simp [height]

variable {y}

theorem in_neutral_aut : (τ • y).In (fun X => Neutral X) ↔ y.In fun X => Neutral X := by simp only [← height_eq_zero, height_aut]

theorem Simple.aut (h : y.Simple) (τ : Aut L) : (τ • y).Simple :=
  ⟨h.scores.imp fun _ k => k.map _, fun t => eheight_ne_top.1 (by simpa using eheight_ne_top.2 (h.bdl t))⟩

protected theorem Simple.perm (h : y.Simple) (g) : (y.map (.ofEmb (perm g))).Simple := ⟨h.scores.imp fun _ k => k.map _, by simpa using h.bdl⟩

theorem In.aut {P : Class L} {τ : Aut L} (h : y.In fun X => P X) (k : P (Aut.graph τ)) : (τ • y).In fun X => P X := fun t => P.relImage k (h t)

theorem In.exists_countable (h : y.In fun X => On S X) : ∃ T ⊆ S, T.Countable ∧ y.In fun X => On T X :=
  let ⟨T, l, c, o⟩ := On.exists_countable_family fun q : ℚ => h q
  ⟨T, l, c, y.in_of_dense (On.closed T _) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 o))⟩

theorem exists_sites (y : L.SubspaceFlag) : ∃ S : Set Site, S.Countable ∧ y.In fun X => On S X :=
  (In.exists_countable (y := y) fun _ => GaussianFoundations.on_univ _).imp fun _ h => h.2

theorem In.perm_eq (h : y.In fun X => On S X) {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) : y.map (.ofEmb (perm g)) = y :=
  ext fun t => On.fixed (h t) e

theorem In.on_image (h : y.In fun X => On S X) (g : Equiv.Perm Site) : (y.map (.ofEmb (perm g))).In fun X => On (g '' S) X := fun t => On.image (h t) g

end GaussianFoundations.Flag
