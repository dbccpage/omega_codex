import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.LongBoxLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.GenericBoxComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase
import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.FibreClasses

set_option backward.isDefEq.respectTransparency false
noncomputable section

open GaussianFoundations GaussianFoundations.Places Lin.Sub Grand FormsAsCovers.Powers FormsAsCovers.Graph.Base in
theorem FormsAsCovers.Near.Diagonal.scale_mul_log (L : Lin) [World L] [Arith L] : scale L * Real.log 2 = 1 := by
  obtain ⟨E, h⟩ := hasDivisor (L := L) one_pos
  have s := scale_pos (L := L); have l := Real.log_pos one_lt_two
  have tilt {Λ} (p : 0 ≤ Λ) := (FormsAsCovers.Powers.Cover.isRay_two L).tilt (scale L) p
  simp only [FormsAsCovers.Powers.Cover.two, InvertibleMatrixClass.tilt_matrixClass, abs_of_pos s] at tilt
  rw [one_mul, one_smul] at h
  generalize numPow (matrices L) 2 (scale L) = a at h tilt
  have size := h.size; rw [ddeg_pole_eq_one] at size
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε p => ?_)
  · have := size.tiltHt_le zero_le_two
    rw [tilt zero_le_two] at this; grind
  obtain ⟨B, bdl, low, near⟩ := hasSize_tiltHt (X := a.1.graph) (Λ := scale L * Real.log 2 / (ε / 2)) (s := scale L * Real.log 2) (by positivity) (by rw [tilt (by positivity)]; grind)
  rw [div_div_cancel₀ (by positivity)] at near
  have x := lenAt_liouville .snd (pole L) bdl; have y := lenAt_le_of_dist .snd h.nonneg near
  have full : rk (a.1.graph.map .snd) = 1 := by
    rw [show a.1.graph.map .snd = ⊤ from top_unique fun v _ => ⟨Sum.elim (a⁻¹.1 v) v, Lin.Map.mem_graph.2 congr($(a.mul_inv) v), by simp⟩]; simp
  have z := (excess_map_le₃ (f := .snd) (X := a.1.graph) (Y := B)).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near))
  rw [ddeg_pole_eq_one] at x y; rw [excess_eq_rank_sub_rank_inf₂] at z
  linarith [h.zeros, Degrees.ht_nonneg (X := B ⊓ ker .snd) (by in_class), Degrees.ht_nonneg (X := B.map .snd) (by in_class), rk_mono (inf_le_right (a := a.1.graph.map .snd) (b := B.map .snd))]

namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Near.Diagonal (scale)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull) {F : CoverField L} (le : F.field ≤ S.F.field) (𝓣 : F.Two)

abbrev marking : Marked F (T.toBase full).counted := marked (W := (T.toBase full).counted) (full.holds.restrict le 𝓣)

theorem eventually_marked {Y} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 Y) : ∀ᶠ A in (T.toBase full).counted.aligned, IsBase (T.marking full le 𝓣) B A := by
  classical
  refine ⟨fun _ => Finset.univ.image full.holds.half, (eventually_suits _ B (scales_self (W := (T.toBase full).counted) (full.holds.restrict le 𝓣))).mono fun A s h => ?_⟩
  have m (j) := h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact ⟨s, ⟨0, m⟩, vol_poles (marked (W := (T.toBase full).counted) full.holds) m (vol_box full)⟩

abbrev equation (χ : ℕ →₀ ℝ) : (T.toBase full).counted.E := Pi.single none (0, χ)

theorem mono_equation {x : ℕ → InvertibleMatrixClass F.Sq} {χ} (h : ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) :
    (T.toBase full).counted.monos.Mono (T.equation full χ) fun i => Laurent.OpHom.ofFEmb (T.marking full le 𝓣).emb (Volume.ofMap (x i).rep.1) := by
  have mono : S.factor.monos.Mono (0, χ) fun i => Laurent.OpHom.ofFEmb (sqMap le) (Volume.ofMap (x i).rep.1) := ⟨fun i => Auto.hom (sqMap le).toHom (x i).rep, fun H m => by
    simp only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep]
    exact (h H m).trans (by simpa using! (S.two.isUnits_sq.agrees_one H m).mul (S.isUnits.agrees_rep χ H m)), funext fun i => Laurent.Op.graph_inj.1 (by simp [Auto.val_hom])⟩
  have same {Ω} [Tensor Ω] [Complete Ω] [Products Ω] (τ : SitedFieldEmbedding S.F.Sq Ω) (a : Op F.Sq) :
    Laurent.OpHom.ofFEmb (τ.comp (sqMap le)) a = Laurent.OpHom.ofFEmb τ (Laurent.OpHom.ofFEmb (sqMap le) a) := Laurent.Op.graph_inj.1 (by simp)
  exact (congrArg _ (funext fun _ => same (full.source.𝓚.emb none) _)).mpr (full.source.𝓚.mono_op full.source.𝓢 (j := none) mono)

theorem eventually_absorbs {x : ℕ → InvertibleMatrixClass F.Sq} {χ} (h : ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) :
    ∀ᶠ A in (T.toBase full).counted.aligned, Absorbs (T.marking full le 𝓣) A (T.equation full χ) x :=
  ⟨fun _ => {T.equation full χ}, (eventually_matrices (T.mono_equation full le 𝓣 h)).mono fun _ k m => have m := m 0 _ (Finset.mem_singleton_self _); ⟨0, m, k 0 m⟩⟩

theorem eventually_inverse {x : ℕ → InvertibleMatrixClass F.Sq} {χ} (h : ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) :
    ∀ᶠ A in (T.toBase full).counted.aligned, Absorbs (T.marking full le 𝓣) A (T.equation full (-χ)) x⁻¹ := T.eventually_absorbs full le 𝓣 fun H m => by
  have k : S.isUnits.Agrees χ fun i => Auto.hom (sqMap le).toHom (x i).rep := fun H m => by simpa only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep] using h H m
  simpa only [Pi.inv_apply, ← map_inv, ← InvertibleMatrixClass.emb_matrixClass, matrixClass_inv, InvertibleMatrixClass.matrixClass_rep] using k.inv H m

theorem val_square (r χ) (p : (T.toBase full).Place) :
    (T.toBase full).counted.val p (Pi.single none (r, χ)) = -((T.place p.1).1.chain.val (legs n r) + extra (T.place p.1).2 χ) := by
  refine (congrArg (T.val p.1) (expMap_single (𝓕 := Over.factors 𝓖 𝓗 S.factor) (g := lower) none (r, χ))).trans ((map_neg (Over.val _) _).trans (congrArg _ ?_))
  change (T.place p.1).1.chain.val (0 + legs n r) + (T.place p.1).1.det.val 0 + _ = _
  rw [zero_add, map_zero, add_zero]; rfl

theorem legs_poles (p : FormsAsCovers.Graph.Pair n) : letI u (j) := p.chain.val (legs n (Pi.single j 1))
    max (u 0) 0 = u 0 + Real.log 2 * p.det.z ∧ max (u 1) 0 = u 1 + Real.log 2 * p.det.mirror.z := by
  obtain ⟨x, y⟩ := FormsAsCovers.Infinity.Pole.legs_det p
  have a := FormsAsCovers.Cover.Thick.poles_two p.fixed; have b := FormsAsCovers.Cover.Thick.poles_two p.fixed.isFixed_fieldMirror
  rw [Chain.fieldMirror_z] at b
  rw [x, y, ← a, ← b]
  simp only [legs, Fintype.linearCombination_apply_single, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, FormsAsCovers.Graph.val_anomalyExponent, FormsAsCovers.Graph.val_fmirror_anomalyExponent]
  clear * -; grind

theorem poles_marking (v) (p : (T.toBase full).Place) : letI H := T.marking full le 𝓣; letI c := (T.place p.1).1.det
    Yoneda.poles H v p = v.1 * ((T.toBase full).counted.val p (H.half 0) + Real.log 2 * c.z) + v.2 * ((T.toBase full).counted.val p (H.half 1) + Real.log 2 * c.mirror.z) := by
  have k (j) : (T.toBase full).counted.val p ((T.marking full le 𝓣).half j) = (T.place p.1).1.chain.val (legs n (Pi.single j 1)) :=
    (map_neg ..).trans (neg_eq_iff_eq_neg.2 ((T.val_square full _ 0 p).trans (by simp)))
  simp only [Yoneda.poles, k, (legs_poles _).1, (legs_poles _).2]

theorem divisor_spec {χ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (eff : ∀ p, 0 ≤ extra (T.place p).2 χ + (a * (T.place p).1.det.z + b * (T.place p).1.det.mirror.z)) :
    letI D (p : (T.toBase full).Place) := extra (T.place p.1).2 χ + (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z); letI θ := (scale L * a, scale L * b)
    0 ≤ θ ∧ (∀ p, 0 ≤ D p ∧ -(T.toBase full).counted.val p (T.equation full χ) ≤ D p) ∧ Yoneda.poles (T.marking full le 𝓣) θ - D ∈ Limit.units _ := by
  have s := (FormsAsCovers.Near.Diagonal.scale_pos (L := L)).le
  have k (p) : (T.toBase full).counted.val p (T.equation full χ) = -extra (T.place p.1).2 χ := (T.val_square full 0 χ p).trans (by simp)
  have unit (ψ) := ((T.toBase full).counted.mem_units _).2 ⟨ψ, rfl⟩
  refine ⟨⟨mul_nonneg s a0, mul_nonneg s b0⟩, fun p => ⟨eff p.1, ?_⟩, Set.mem_of_eq_of_mem (funext fun p => ?_) (add_mem (unit (T.equation full χ))
    (add_mem (Submodule.smul_mem _ (scale L * a) (unit ((T.marking full le 𝓣).half 0)))
      (Submodule.smul_mem _ (scale L * b) (unit ((T.marking full le 𝓣).half 1)))))⟩
  · rw [k, neg_neg]; exact le_add_of_nonneg_right (add_nonneg (mul_nonneg a0 (Chain.z_nonneg _)) (mul_nonneg b0 (Chain.z_nonneg _)))
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination T.poles_marking full le 𝓣 (scale L * a, scale L * b) p - k p +
    (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z) * FormsAsCovers.Near.Diagonal.scale_mul_log L

open Model Grand.Variety in
theorem _root_.FormsAsCovers.Summit.LieCover.Obeys.totalSpace_comparison {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {C : LieCover Λ} {τ} (obeys : C.Obeys T τ (IsTied L n))
    {L₂ : Lin} [World L₂] [GaussianFoundations.Sheaves L₂] [GaussianFoundations.Places L₂] (R : Integers.Realisation (absolute L) L₂) :
    ∃ (le : _) (𝓣 : (CoverField.of C.cover).Two) (V : _) (B : FormsAsCovers.Near.Diagonal.Base 𝓣 V) (c : ℝ), letI H := T.marking full le 𝓣
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [Products Ω] ⦃k : SubField Ω⦄ [Volume.Exact k] ⦃σ⦄ (hosts : ContainsCurveConstants R k σ), 0 < c ∧
    ∀ ⦃G : Type⦄ [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (z : Zone (Weil L) G) ⦃ψ⦄ (m : ℕ) (φ : C(z.Space, ℝ)), Profile ψ → 0 < ∫ y, ψ y →
      c • lifted C.labels ψ ≤ (m + 1 : ℝ) • z.ψ → (∀ u, c * lifted C.labels ψ u.1 = (m + 1) * z.ψ u.1 * φ u) → ∃ N : (hosts.banded z).Rep Ω, N.IsBox m φ ∧
    ∀ ε > 0, ∃ χ a b, Summit.Cover.IsTight (fun p => (T.place p).1.det) τ ψ ε (fun p => extra (T.place p).2 χ) a b ∧
      letI D (p : (T.toBase full).Place) := extra (T.place p.1).2 χ + (a * (T.place p.1).1.det.z + b * (T.place p.1).1.det.mirror.z); letI θ := (scale L * a, scale L * b)
      Yoneda.poles H θ - D ∈ Limit.units _ ∧ ∀ᶠ A in (T.toBase full).counted.aligned, ∃ h : IsBase H B A,
    ∀ {P : Type} [Limit.Divisors P] {d} {X : Model P d} {pull} {f : A.model.Lower X pull} {Y : X.Over} (U : ConstantCompositum (toFn H f Y)) (_ : Order Y.C U.F) {j}
      (guest : IsLegSwappedEmbedding U.change k σ 1 j) {K : (convex (T.toBase full).Place).Convex} (dom : ∀ v, Yoneda.poles H v ∈ Deg K), A.model.IsBig K →
    ∀ {E : (f.under Y).Sheaf K} {r}, E.IsTidy (CategoryTheory.CategoryStruct.id E.M) → HasSectionRanks E r → (∀ {v}, 0 ≤ v → r * A.model.vol (Yoneda.poles H v) = area v) →
    ∀ (flat : Model.Over.Flat fun _ => E.M) {y : Subring.center (f.under Y).Ring}, IsUnit y → y.1 ∈ (f.under Y).all.sec (Yoneda.poles H θ - D) →
    ∀ u ≥ 0, ∃ M : ℕ, ∀ m ≥ M, ∀ s : ℝ, M ≤ s → ∀ᶠ p in atTop,
      (h.lowDegrees dom).Follows (Y := f.under Y) flat (guest.boxed N.ρ) U.ι y θ m u (p, s) (p * (scale L * ∫ y, ψ y)) (p * (3 * scale L * ε)) := by
  obtain ⟨le, s, ⟨𝓣, V, B, fixes, ties⟩, near, -⟩ := obeys
  obtain ⟨c, ties⟩ := ties R
  refine ⟨le, 𝓣, V, B, c, fun Ω _ _ _ k _ σ hosts => ⟨(ties hosts).1, fun G _ _ _ z ψ m φ prof pos top same => ?_⟩⟩
  obtain ⟨N, box, bal, kills⟩ := ((ties hosts).2 z).box m φ prof pos top same
  refine ⟨N, box, fun ε e => ?_⟩
  obtain ⟨x, χ, a, b, mem, agree, tight⟩ := near ψ prof ε e
  obtain ⟨θ0, low, unit⟩ := T.divisor_spec full le 𝓣 tight.1 tight.2.1 tight.2.2.1
  refine ⟨χ, a, b, tight, unit, ((T.eventually_marked full le 𝓣 B).and (T.eventually_absorbs full le 𝓣 agree)).mono fun A ⟨h, absorbs⟩ => ⟨h, ?_⟩⟩
  intro P _ d X pull f Y U 𝒪 j guest K dom big E r tidy fair size flat y inv sec u u0
  have s := FormsAsCovers.Near.Diagonal.scale_pos (L := L)
  have small : |scale L * b - scale L * ∫ y, ψ y| ≤ scale L * ε := by rw [← mul_sub, abs_mul, abs_of_pos s]; gcongr; exact tight.2.2.2.1
  have := NearSectionPair.IsBoxed.exists_follows (h.isBoxed fixes bal (mul_pos s pos) (kills _ mem le_rfl) (scales_self _) absorbs U 𝒪 guest dom big tidy fair size flat inv sec θ0 low
    Classical.ofNonempty) u0    (ε := 3 * scale L * ε - 2 * |scale L * b - scale L * ∫ y, ψ y|) (by linarith [mul_pos s e])
  rwa [Pi.one_apply, Rat.cast_one, div_one, add_sub_cancel] at this

end FormsAsCovers.Summit.Total
