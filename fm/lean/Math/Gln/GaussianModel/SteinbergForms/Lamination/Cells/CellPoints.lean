import Gln.GaussianModel.SteinbergForms.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section
namespace SteinbergForms.Lam
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Function Set
open scoped NNReal Pointwise
variable [Datum] {S S' : Set Gd} {B B' : ℝ≥0} {x y : Point} {u : Gd} {g g' : LeafGroup} {z z' : Hs₂} {δ : D'ˣ}

theorem place_eq_iff : place g z = place g' z' ↔ ∃ γ : Γ, γ • g = g' ∧ γ • z = z' := by
  refine ⟨fun h => ?_, by rintro ⟨γ, rfl, rfl⟩; rw [place_smul]⟩
  obtain ⟨δ, a, b⟩ := smul_point_eq_iff.1 h
  obtain ⟨γ, rfl, e⟩ := exists_gamma (δ := δ) (g := g' * g⁻¹) (by simp [a])
  exact ⟨γ, by simp [smul_G, e], by rwa [smul_eq_unitMat]⟩

theorem onLeaf_smul (e : u • x = point z) (g) : onLeaf u g • x = place g z := by rw [onLeaf, mul_smul, e, place]

theorem eventually_far (B) : ∀ᶠ v : Gd in 𝓝 1, ∀ b δ, b⁻¹ * toTranslationGroup δ * b = v → δ ≠ 1 → ∀ z : Hs₂, ∃ j, B ≤ spread (z j) (unitMat δ j • z j) := by
  obtain ⟨A, r⟩ := pow_unbounded_of_one_lt B one_lt_ell
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  obtain ⟨R, cover⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 n⟩
  have k (γ : Γ) (o : γ ≠ 1) : ∀ᶠ v : LeafGroup in 𝓝 1, ∀ g ∈ C, γ • g ≠ g * v := c.eventually_forall_of_forall_eventually fun g _ =>
    (isOpen_ne_fun (continuous_snd.const_smul γ) (continuous_snd.mul continuous_fst)).mem_nhds fun e =>
      o (IsLamination.free (P := Hs₂) (e.trans (mul_one g)))
  have f := (IsLamination.proper (P := Hs₂) (Γ := Γ) (A + R) (c.mul c)).eventually_all.2 fun γ _ => eventually_imp_distrib_left.2 (k γ)
  filter_upwards [LeafGroup.isOpenEmbedding_groupInclusion.image_mem_nhds.2 (inter_mem n f)]
  rintro _ ⟨v, ⟨h, f⟩, rfl⟩ b δ e o z
  obtain ⟨β, g, rfl, a, q⟩ : ∃ β g, toTranslationGroup β * LeafGroup.toTranslationGroup g = b ∧ g ∈ C ∧ (unitMat β)⁻¹ • z ∈ region _ R := by
    obtain ⟨β, g, rfl⟩ := exists_mul_groupInclusion_eq b
    obtain ⟨γ, a, b⟩ := cover g ((unitMat β)⁻¹ • z)
    exact ⟨β * γ.1⁻¹, γ • g, by simp [smul_G, mul_assoc], interior_subset a, by simpa [smul_eq_unitMat, mul_smul] using b⟩
  obtain ⟨γ, d, w⟩ := exists_gamma (δ := β⁻¹ * δ * β) (g := g * v * g⁻¹) (by simp [← e, mul_assoc])
  replace w : γ • g = g * v := by simp [smul_G, w]
  by_contra! l
  refine f γ ⟨⟨g, subset_mul_left C (mem_of_mem_nhds n) a, w ▸ mul_mem_mul a h⟩, _, region_mono le_add_self q, mem_region_pi.2 fun j => ?_⟩
    (by rintro rfl; exact o (by simpa [mul_assoc, eq_inv_mul_iff_mul_eq] using d)) g a w
  grw [mem_region_iff_height, height_le_spread (((unitMat β)⁻¹ • z) j), mem_region_iff_height.1 (mem_region_pi.1 q j), pow_add, ← r, ← l j,
    ← spread_smul (unitMat β j)⁻¹ (z j)]
  simp [smul_eq_unitMat, d, mul_smul]

theorem eventually_sparse (B) : ∀ᶠ S in (𝓝 (1 : Gd)).smallSets, Sparse B S := by
  have := (Continuous.tendsto' (f := fun p : Gd × Gd => p.1⁻¹ * p.2) (by fun_prop) (1, 1) 1 (by simp)).eventually (eventually_far B)
  rw [nhds_prod_eq] at this
  obtain ⟨V, n, h⟩ := eventually_prod_self_iff'.1 this
  refine eventually_smallSets.2 ⟨V, n, fun S l a b δ p ε q o z => ?_⟩
  refine (h _ (l p) _ (l q) b (δ⁻¹ * ε) (by simp [mul_assoc]) (by rwa [Ne, inv_mul_eq_one]) z).imp fun j k => ?_
  rw [← spread_smul (unitMat δ j)⁻¹]; simpa [mul_smul] using k

def cellPoints (x : Point) (S : Set Gd) (g : LeafGroup) : Set Hs₂ := {z | ∃ u ∈ S, u • x = place g z}

@[gcongr] theorem cellPoints_mono (l : S ⊆ S') : cellPoints x S g ⊆ cellPoints x S' g := fun _ ⟨u, m, e⟩ => ⟨u, l m, e⟩

theorem smul_smul_point_eq_place {v : Gd} :
    v • u • point z = place g z' ↔ ∃ δ, v = (LeafGroup.toTranslationGroup g)⁻¹ * toTranslationGroup δ * u⁻¹ ∧ unitMat δ • z = z' := by
  simp only [place, smul_smul, smul_point_eq_iff, eq_mul_inv_iff_mul_eq]

theorem cellPoints_eq (u : Gd) (z S g) : cellPoints (u • point z) S g = (unitMat · • z) '' {δ | (LeafGroup.toTranslationGroup g)⁻¹ * toTranslationGroup δ * u⁻¹ ∈ S} := by
  ext; simp only [cellPoints, smul_smul_point_eq_place]
  exact ⟨fun ⟨_, m, δ, a, b⟩ => ⟨δ, by rwa [a] at m, b⟩, fun ⟨δ, m, b⟩ => ⟨_, m, δ, rfl, b⟩⟩

theorem exists_smul_point_region : ∃ R, ∀ x : Point, ∃ u : Gd, ∃ z ∈ region Hs₂ R, u • point z = x := by
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) (H := LeafGroup) isOpen_univ univ_nonempty
  refine ⟨R, fun x => ?_⟩
  obtain ⟨g, z, rfl⟩ := exists_place x
  obtain ⟨γ, -, m⟩ := h g z
  exact ⟨_, _, m, place_smul γ g z⟩

theorem finite_units (c : IsCompact S) (R) : {δ : D'ˣ | toTranslationGroup δ ∈ S ∧ ∃ z ∈ region Hs₂ R, unitMat δ • z ∈ region Hs₂ R}.Finite := by
  refine c.induction_on (by simp) (fun _ _ l f => f.subset fun _ m => ⟨l m.1, m.2⟩)
    (fun _ _ a b => (a.union b).subset fun _ m => m.1.imp (⟨·, m.2⟩) (⟨·, m.2⟩)) fun u _ => ?_
  obtain ⟨β, g, rfl⟩ := exists_mul_groupInclusion_eq u
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds g
  obtain ⟨R', r⟩ := (isFn_pair_smul (𝕜 := ⊥) isFn_id (unitMat β)⁻¹).exists_mapsTo R
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((Homeomorph.mulLeft (toTranslationGroup β)).isOpenEmbedding.comp LeafGroup.isOpenEmbedding_groupInclusion).image_mem_nhds.2 n),
    ((IsLamination.proper (P := Hs₂) (Γ := Γ) (R ⊔ R') (c.insert 1)).image (β * ·.1)).subset ?_⟩
  rintro δ ⟨⟨h, m, e : toTranslationGroup β * _ = _⟩, z, a, b⟩
  obtain ⟨γ, d, rfl⟩ := exists_gamma (δ := β⁻¹ * δ) (g := h) (by simp [← e])
  exact ⟨γ, ⟨⟨1, .inl rfl, .inr (by simpa [smul_G])⟩, z, region_mono le_sup_left a,
    region_mono le_sup_right (by simpa [smul_eq_unitMat, d, mul_smul] using r b)⟩, by simp [d]⟩

theorem finite_reps (x : Point) (c : IsCompact S) {C : Set LeafGroup} (k : IsCompact C) (R) :
    {p : Gd × Hs₂ | p.1 • x = point p.2 ∧ p.2 ∈ region Hs₂ R ∧ ∃ g ∈ C, onLeaf p.1 g ∈ S}.Finite := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  obtain ⟨R', r⟩ := exists_region z
  refine ((finite_units (((k.image LeafGroup.isOpenEmbedding_groupInclusion.continuous).mul c).mul (isCompact_singleton (x := u))) (R ⊔ R')).image
    fun δ => (toTranslationGroup δ * u⁻¹, unitMat δ • z)).subset ?_
  rintro ⟨v, y⟩ ⟨e, m, g, a, b⟩
  obtain ⟨δ, rfl, rfl⟩ := (smul_smul_point_eq_place (v := v) (g := 1) (z' := y)).1 (by simpa [place] using e)
  exact ⟨δ, ⟨⟨_, ⟨_, ⟨g, a, rfl⟩, _, b, rfl⟩, u, rfl, by simp [onLeaf]⟩, z, region_mono le_sup_right r, region_mono le_sup_left m⟩, by simp⟩

theorem mem_cellPoints : z ∈ cellPoints x S g ↔ ∃ u : Gd, u • x = point z ∧ onLeaf u g ∈ S :=
  ⟨fun ⟨u, m, e⟩ => ⟨LeafGroup.toTranslationGroup g * u, by simp [mul_smul, e, place], by simpa [onLeaf]⟩, fun ⟨_, e, m⟩ => ⟨_, m, onLeaf_smul e g⟩⟩

theorem finite_cellPoints (x) (c : IsCompact S) {C : Set LeafGroup} (k : IsCompact C) (R) : {z ∈ region Hs₂ R | ∃ g ∈ C, z ∈ cellPoints x S g}.Finite :=
  ((finite_reps x c k R).image Prod.snd).subset fun z ⟨r, g, a, b⟩ => let ⟨u, e, m⟩ := mem_cellPoints.1 b; ⟨(u, z), ⟨e, r, g, a, m⟩, rfl⟩

theorem eventually_has_cellPoints (x) : ∀ᶠ 𝕜 : Coef in atTop, ∀ S g, ∀ z ∈ cellPoints x S g, 𝕜.Has z := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  filter_upwards [Coef.eventually_has z] with 𝕜 h S g
  rw [cellPoints_eq]; exact forall_mem_image.2 fun δ _ => (isFn_pair_smul isFn_id _).has h

namespace Sparse

theorem mono (h : Sparse B S) (l : B' ≤ B) (s : S' ⊆ S) : Sparse B' S' := fun a b _ p _ q n z => (h a b (s p) (s q) n z).imp fun _ => l.trans

theorem translate (h : Sparse B S) (a b : Gd) : Sparse B {u | a * u * b ∈ S} := fun c d => by simpa [mul_assoc] using h (a * c) (d * b)

theorem pairwise (h : Sparse B S) (x g) : (cellPoints x S g).Pairwise fun y z => ∃ j, B ≤ spread (y j) (z j) := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  rw [cellPoints_eq]; exact ((h _ _).mono' fun _ _ k => k z).image

theorem injOn (h : Sparse B S) (l : 1 < B) (x : Point) : S.InjOn (· • x) := by
  obtain ⟨u, z, rfl⟩ := exists_smul_point x
  intro a p b q e
  obtain ⟨δ, c, d⟩ := smul_point_eq_iff.1 (by simpa only [smul_smul] using e)
  obtain rfl := (h (b * u) u⁻¹).eq (a := δ) (b := 1) (by simpa [← c]) (by simpa) fun k => l.not_ge (by simpa [← Pi.smul_apply', d] using k z)
  simpa using c

end Sparse

theorem haarRatio_pos : 0 < haarRatio := Measure.haarScalarFactor_pos_of_isHaarMeasure ..

theorem volume_image (Z : Set LeafGroup) : volume.real Z = haarRatio * volume.real (LeafGroup.toTranslationGroup '' Z) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul volume (volume.comap LeafGroup.toTranslationGroup)]
  simp [haarRatio, Measure.real, LeafGroup.isOpenEmbedding_groupInclusion.measurableEmbedding.comap_apply]


theorem isOpenEmbedding_onLeaf (u : Gd) : IsOpenEmbedding (onLeaf u) :=
  ((Homeomorph.inv Gd).trans (.mulRight u)).isOpenEmbedding.comp LeafGroup.isOpenEmbedding_groupInclusion

@[fun_prop] theorem continuous_onLeaf (u : Gd) : Continuous (onLeaf u) := (isOpenEmbedding_onLeaf u).continuous
@[fun_prop] theorem measurable_onLeaf (u : Gd) : Measurable (onLeaf u) := (continuous_onLeaf u).measurable

theorem volume_onLeaf (u : Gd) (Z : Set LeafGroup) : volume.real Z = haarRatio * volume.real (onLeaf u '' Z) := by
  have : onLeaf u '' Z = (· * u) '' (LeafGroup.toTranslationGroup '' Z⁻¹) := by simp only [← image_inv_eq_inv, image_image, map_inv]; rfl
  rw [this, image_mul_right, Measure.real, Measure.real, measure_preimage_mul_right, ← Measure.measure_inv]; exact volume_image _

end SteinbergForms.Lam
