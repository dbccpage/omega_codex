import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.JointAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Near.Diagonal (scale)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S₀ S : Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S} (g : T₀.Hom T) (full₀ : T₀.IsFull)
  (full : T.IsFull) {F : CoverField L} (le : F.field ≤ S.F.field) (𝓣 : F.Two)

namespace Hom

abbrev marking : Marked F (g.link full₀ full).base.counted := marked (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣)

theorem eventually_marked {Y} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 Y) : ∀ᶠ A in (g.link full₀ full).base.counted.aligned, IsBase (g.marking full₀ full le 𝓣) B A := by
  classical
  refine ⟨fun _ => Finset.univ.image full.holds.half, (eventually_suits _ B (scales_self (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣))).mono fun A s h => ?_⟩
  have m (j) := h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact ⟨s, ⟨0, m⟩, vol_poles (marked (W := (g.link full₀ full).base.counted) full.holds) m (vol_box full)⟩

theorem eventually_flowed {F : CoverField L} (le : F.field ≤ S.F.field) {𝓣 : F.Two} {V} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 V) {r : Fin 2 → ℚ} (pos : ∀ j, 0 < r j) :
    ∀ᶠ A in (g.link full₀ full).base.counted.aligned, IsBase ((g.marking full₀ full le 𝓣).flow r) B A :=
  ((g.eventually_marked full₀ full le 𝓣 B).and (Counted.aligned_le (eventually_suits _ B (scales_flow (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣) pos)))).mono
    fun _ h => h.1.scaled (scales_flow _ pos) h.2

abbrev equation (χ : ℕ →₀ ℝ) : (g.link full₀ full).base.counted.E := Pi.single none (0, χ)

theorem mono_equation {x : ℕ → InvertibleMatrixClass F.Sq} {χ} (h : ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) :
    (g.link full₀ full).base.counted.monos.Mono (g.equation full₀ full χ) fun i => Laurent.OpHom.ofFEmb (g.marking full₀ full le 𝓣).emb (Volume.ofMap (x i).rep.1) := by
  have mono : S.factor.monos.Mono (0, χ) fun i => Laurent.OpHom.ofFEmb (sqMap le) (Volume.ofMap (x i).rep.1) := ⟨fun i => Auto.hom (sqMap le).toHom (x i).rep, fun H m => by
    simp only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep]
    exact (h H m).trans (by simpa using! (S.two.isUnits_sq.agrees_one H m).mul (S.isUnits.agrees_rep χ H m)), funext fun i => Laurent.Op.graph_inj.1 (by simp [Auto.val_hom])⟩
  have same {Ω} [Tensor Ω] [Complete Ω] [Products Ω] (τ : SitedFieldEmbedding S.F.Sq Ω) (a : Op F.Sq) :
    Laurent.OpHom.ofFEmb (τ.comp (sqMap le)) a = Laurent.OpHom.ofFEmb τ (Laurent.OpHom.ofFEmb (sqMap le) a) := Laurent.Op.graph_inj.1 (by simp)
  exact (congrArg _ (funext fun _ => same (full.source.𝓚.emb none) _)).mpr (full.source.𝓚.mono_op full.source.𝓢 (j := none) mono)

theorem eventually_absorbs_all (le : F.field ≤ S.F.field) (𝓣 : F.Two) {ι : Type} [Countable ι] {x : ι → ℕ → InvertibleMatrixClass F.Sq} {χ : ι → ℕ →₀ ℝ}
    (h : ∀ i, ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x i ·) (S.unit (χ i))) :
    ∀ᶠ A in (g.link full₀ full).base.counted.aligned, ∀ i, Absorbs (g.marking full₀ full le 𝓣) A (g.equation full₀ full (χ i)) (x i) := by
  obtain ⟨e, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range χ)
  refine ⟨fun n => {g.equation full₀ full (e n)}, (eventually_countable_forall.2 fun i => eventually_matrices (g.mono_equation full₀ full le 𝓣 (h i))).mono fun A k m i => ?_⟩
  obtain ⟨n, eq⟩ := sub ⟨i, rfl⟩
  replace m := eq ▸ m n _ (Finset.mem_singleton_self _)
  exact ⟨n, m, k i n m⟩

theorem val_square (r χ) (p : (g.link full₀ full).base.Place) :
    (g.link full₀ full).base.counted.val p (Pi.single none (r, χ)) = -((T.place p.1).1.chain.val (legs n r) + extra (T.place p.1).2 χ) := by
  refine (congrArg (T.val p.1) (expMap_single (𝓕 := Over.factors 𝓖 𝓗 S.factor) (g := lower) none (r, χ))).trans ((map_neg (Over.val _) _).trans (congrArg _ ?_))
  change (T.place p.1).1.chain.val (0 + legs n r) + (T.place p.1).1.det.val 0 + _ = _
  rw [zero_add, map_zero, add_zero]; rfl

theorem poles_marking (v) (p : (g.link full₀ full).base.Place) : letI H := g.marking full₀ full le 𝓣; letI c := (T.place p.1).1.det
    Yoneda.poles H v p = v.1 * ((g.link full₀ full).base.counted.val p (H.half 0) + Real.log 2 * c.z) + v.2 * ((g.link full₀ full).base.counted.val p (H.half 1) + Real.log 2 * c.mirror.z) := by
  have k (j) : (g.link full₀ full).base.counted.val p ((g.marking full₀ full le 𝓣).half j) = (T.place p.1).1.chain.val (legs n (Pi.single j 1)) :=
    (map_neg ..).trans (neg_eq_iff_eq_neg.2 ((g.val_square full₀ full _ 0 p).trans (by simp)))
  simp only [Yoneda.poles, k, (legs_poles _).1, (legs_poles _).2]

theorem divisor_spec {χ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) 
    (eff : ∀ p : (g.link full₀ full).base.Place, 0 ≤ extra (T.place p.1).2 χ + (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z)) :
    letI D (p : (g.link full₀ full).base.Place) := extra (T.place p.1).2 χ + (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z); letI θ := (scale L * a, scale L * b)
    0 ≤ θ ∧ (∀ p, 0 ≤ D p ∧ -(g.link full₀ full).base.counted.val p (g.equation full₀ full χ) ≤ D p) ∧ Yoneda.poles (g.marking full₀ full le 𝓣) θ - D ∈ Limit.units _ := by
  have s := (FormsAsCovers.Near.Diagonal.scale_pos (L := L)).le
  have k (p) : (g.link full₀ full).base.counted.val p (g.equation full₀ full χ) = -extra (T.place p.1).2 χ := (g.val_square full₀ full 0 χ p).trans (by simp)
  have unit (ψ) := ((g.link full₀ full).base.counted.mem_units _).2 ⟨ψ, rfl⟩
  refine ⟨⟨mul_nonneg s a0, mul_nonneg s b0⟩, fun p => ⟨eff p, ?_⟩, Set.mem_of_eq_of_mem (funext fun p => ?_) (add_mem (unit (g.equation full₀ full χ))
    (add_mem (Submodule.smul_mem _ (scale L * a) (unit ((g.marking full₀ full le 𝓣).half 0)))
      (Submodule.smul_mem _ (scale L * b) (unit ((g.marking full₀ full le 𝓣).half 1)))))⟩
  · rw [k, neg_neg]; exact le_add_of_nonneg_right (add_nonneg (mul_nonneg a0 (Chain.z_nonneg _)) (mul_nonneg b0 (Chain.z_nonneg _)))
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination g.poles_marking full₀ full le 𝓣 (scale L * a, scale L * b) p - k p +
    (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z) * FormsAsCovers.Near.Diagonal.scale_mul_log L

end FormsAsCovers.Summit.Total.Hom
