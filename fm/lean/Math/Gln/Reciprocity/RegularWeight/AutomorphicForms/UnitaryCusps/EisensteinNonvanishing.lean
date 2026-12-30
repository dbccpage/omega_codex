import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
open UniformisedCompactification.EisensteinNonvanishing (blim summable_inv_norm_pow_of_limit tendsto_concentration_at_minimum ev_ne vanish)
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def termA (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F)
    (q : Γ ⧸ subspaceStabiliser Γ (spanL L)) : ℂ := planeFramePairing (q.out.1.val * L) Z

theorem poincareEisensteinSeries_eq_tsum (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (Z : InfiniteFrame F) :
    poincareEisensteinSeries Γ L k Z = ∑' q, (termA Γ L Z q ^ k)⁻¹ := rfl

def IsConcentratedFamily {ι : Type*} (a : ι → ℂ) (i₀ : ι) (k₀ : ℕ) : Prop :=
  a i₀ ≠ 0 ∧ (Summable fun i => ‖a i‖⁻¹ ^ k₀) ∧ ∀ i, i ≠ i₀ → ‖a i₀‖ < ‖a i‖

theorem tendsto_of_isConcentratedFamily {ι : Type*} {a : ι → ℂ} {i₀ : ι} {k₀ : ℕ} (h : IsConcentratedFamily a i₀ k₀) :
    Tendsto (fun k : ℕ => a i₀ ^ k * ∑' i, (a i ^ k)⁻¹) atTop (𝓝 1) := by
  have := tendsto_concentration_at_minimum a Set.univ i₀ k₀ (Set.mem_univ _) h.1 (by simpa [Set.indicator_univ] using h.2.1)
    (fun i _ hi => h.2.2 i hi)
  simpa [Set.indicator_univ] using this

def InteriorConcentrationData (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ k₀ q₀, IsConcentratedFamily (termA Γ L Z) q₀ k₀) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ k₀ q₀ p₀, ∃ s : ℝ, 0 < s ∧
        IsConcentratedFamily (termA Γ L Z) q₀ k₀ ∧ IsConcentratedFamily (termA Γ L' Z') p₀ k₀ ∧
        (Summable fun q => ‖termA Γ L Z' q‖⁻¹ ^ k₀) ∧ (Summable fun p => ‖termA Γ L' Z p‖⁻¹ ^ k₀) ∧
        (∀ q, ‖termA Γ L Z q₀‖ < s * ‖termA Γ L Z' q‖) ∧ ∀ p, s * ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z p‖

def BoundaryConcentrationData (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧
      ∃ (b : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ) (P : Set (Γ ⧸ subspaceStabiliser Γ (spanL L))) (q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L)),
        q₀ ∈ P ∧
        (∀ q ∈ P, b q ≠ 0 ∧ Tendsto (fun m => termA Γ L (actF g.val (standardFrame (ζ m))) q) atTop (𝓝 (b q))) ∧
        (∀ q ∉ P, Tendsto (fun m => ‖termA Γ L (actF g.val (standardFrame (ζ m))) q‖) atTop atTop) ∧
        (∀ k, IsWt k → ∃ B : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable B ∧
          ∀ᶠ m in atTop, ∀ q, ‖(termA Γ L (actF g.val (standardFrame (ζ m))) q ^ k)⁻¹‖ ≤ B q) ∧
        ∀ q ∈ P, q ≠ q₀ → ‖b q₀‖ < ‖b q‖

theorem sep_tendsto {ι κ : Type*} (a c : ι → ℂ) (b d : κ → ℂ) (q₀ : ι) (p₀ : κ) (k₀ : ℕ) (s : ℝ)
    (hs : 0 < s) (ha : IsConcentratedFamily a q₀ k₀) (hb : IsConcentratedFamily b p₀ k₀) (hc : Summable fun q => ‖c q‖⁻¹ ^ k₀)
    (hd : Summable fun p => ‖d p‖⁻¹ ^ k₀) (hac : ∀ q, ‖a q₀‖ < s * ‖c q‖)
    (hbd : ∀ p, s * ‖b p₀‖ < ‖d p‖) :
    Tendsto (fun k : ℕ => (a q₀ * b p₀) ^ k * ((∑' q, (a q ^ k)⁻¹) * (∑' p, (b p ^ k)⁻¹) -
      (∑' q, (c q ^ k)⁻¹) * (∑' p, (d p ^ k)⁻¹))) atTop (𝓝 1) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h1 := (tendsto_of_isConcentratedFamily ha).mul (tendsto_of_isConcentratedFamily hb)
  have h2 := (vanish c (a q₀ / s) k₀ hc (fun q => by
    rw [norm_div, hns, div_lt_iff₀ hs, mul_comm]; exact hac q)).mul
    (vanish d (s * b p₀) k₀ hd (fun p => by rw [norm_mul, hns]; exact hbd p))
  have h3 := h1.sub h2
  simp only [mul_one, mul_zero, sub_zero] at h3
  refine h3.congr (fun k => ?_)
  have e : (a q₀ / s) ^ k * ((s : ℂ) * b p₀) ^ k = a q₀ ^ k * b p₀ ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  linear_combination (-((∑' q, (c q ^ k)⁻¹) * (∑' p, (d p ^ k)⁻¹))) * e

theorem interior_nonvanishing_of_data : InteriorConcentrationData F → InteriorNonvanishingSeparation F := by
  intro hD Γ Λ n hA Z hZ
  obtain ⟨⟨L, hL, k₀, q₀, hc⟩, hsep⟩ := hD Γ Λ n hA Z hZ
  refine ⟨⟨L, hL, ?_⟩, fun Z' hZ' hne => ?_⟩
  · obtain ⟨K, hK⟩ := ev_ne _ _ (tendsto_of_isConcentratedFamily hc)
    exact ⟨K, fun k hk _ => by rw [poincareEisensteinSeries_eq_tsum]; exact hK k hk⟩
  · obtain ⟨L, L', hL, hL', k₀, q₀, p₀, s, hs, ha, hb, hc, hd, hac, hbd⟩ := hsep Z' hZ' hne
    obtain ⟨K, hK⟩ := ev_ne _ _ (sep_tendsto _ _ _ _ q₀ p₀ k₀ s hs ha hb hc hd hac hbd)
    refine ⟨L, L', hL, hL', K, fun k hk _ => ?_⟩
    rw [poincareEisensteinSeries_eq_tsum, poincareEisensteinSeries_eq_tsum, poincareEisensteinSeries_eq_tsum, poincareEisensteinSeries_eq_tsum]
    exact sub_ne_zero.1 (hK k hk)

def wtK : ℕ := 2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 2

theorem baseWeight_isWeight : IsWt wtK := ⟨⟨(2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1, by unfold wtK; ring⟩, by unfold wtK; omega⟩

theorem baseWeight_pos : 0 < wtK := by unfold wtK; omega

theorem nonvanishing_of_boundaryConcentrationData : BoundaryConcentrationData F → TNz F := by
  intro hD Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, b, P, q₀, hq₀, hP, hn, hdom, hmin⟩ := hD Γ Λ n hA g hg ζ δ hζ
  obtain ⟨B, hB, hBd⟩ := hdom wtK baseWeight_isWeight
  have hsum := summable_inv_norm_pow_of_limit _ b P wtK B hB hBd hP
  obtain ⟨K, hK⟩ := ev_ne _ _ (tendsto_concentration_at_minimum b P q₀ wtK hq₀ (hP q₀ hq₀).1 hsum hmin)
  refine ⟨L, K, hL, hrad, fun k hk hw h0 => ?_⟩
  obtain ⟨B', hB', hBd'⟩ := hdom k hw
  have hk1 : 0 < k := by have := hw.2; omega
  have hlim := blim _ b P k hk1 B' hB' hBd' hP hn
  simp only [← poincareEisensteinSeries_eq_tsum] at hlim
  exact hK k hk (tendsto_nhds_unique hlim h0)

end UnitaryCusps.SeriesNonvanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_pos_of_neg_frame {Z : InfiniteFrame F} (h : IsNeg Z) : 0 < petF Z := by
  unfold petF
  refine Finset.prod_pos fun pl _ => ?_
  have := (h pl).det_pos
  simpa using (Complex.lt_def.1 this).1

theorem semi_act {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {γ : GL BlockIndex₅ F} (hγ : IsUni γ) :
    IsSemi (γ.val * L) := by
  refine ⟨fun v v' h => hL.1 ?_, fun w => ?_⟩
  · have h' := congrArg (fun x => γ⁻¹.val *ᵥ x) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, FrameStability.val_inv_mul] using h'
  · have e1 : ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding =
        (L.map w.embedding)ᴴ * ((γ.val.map w.embedding)ᴴ * Sfm ℂ * γ.val.map w.embedding) *
          L.map w.embedding := by
      rw [Matrix.map_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, FrameStability.uni_place hγ w]
    exact hL.2 w

theorem term_ne_zero_and_summable (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n)
    {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {Z : InfiniteFrame F} (hZ : IsNeg Z) (k : ℕ) (hw : IsWt k) :
    (∀ q, termA Γ L Z q ≠ 0) ∧ Summable (fun q => ‖termA Γ L Z q‖⁻¹ ^ k) := by
  obtain ⟨c, hc, hE⟩ := h1
  obtain ⟨hpos, hs'⟩ := h2 Γ Λ n hA L hL k hw Z hZ
  have hp := peterssonFactor_pos_of_neg_frame hZ
  have key : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L),
      c * petF Z * gdet Z (q.out.1.val * L) ≤ ‖termA Γ L Z q‖ ^ 2 := by
    intro q
    have := hE Z hZ _ (semi_act hL (hA.uni _ q.out.2))
    unfold termA; rw [mul_right_comm]; exact this
  refine ⟨fun q h0 => ?_, ?_⟩
  · have h3 := key q
    rw [h0, norm_zero] at h3
    have : 0 < c * petF Z * gdet Z (q.out.1.val * L) := mul_pos (mul_pos hc hp) (hpos q)
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · refine (hs'.mul_left ((c * petF Z) ^ (k / 2))⁻¹).of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    have hk := key q
    have hX : 0 < c * petF Z * gdet Z (q.out.1.val * L) := mul_pos (mul_pos hc hp) (hpos q)
    calc ‖termA Γ L Z q‖⁻¹ ^ k = ((‖termA Γ L Z q‖ ^ 2) ^ (k / 2))⁻¹ := by
          rw [← pow_mul, inv_pow, Nat.two_mul_div_two_of_even hw.1]
      _ ≤ ((c * petF Z * gdet Z (q.out.1.val * L)) ^ (k / 2))⁻¹ := by
          apply inv_anti₀ (by positivity); exact pow_le_pow_left₀ hX.le hk _
      _ = ((c * petF Z) ^ (k / 2))⁻¹ * (gdet Z (q.out.1.val * L) ^ (k / 2))⁻¹ := by
          rw [mul_pow, mul_inv]

def InteriorGeometry (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ q₀, ∀ q, q ≠ q₀ → ‖termA Γ L Z q₀‖ < ‖termA Γ L Z q‖) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ q₀ p₀, ∃ s : ℝ, 0 < s ∧
        (∀ q, q ≠ q₀ → ‖termA Γ L Z q₀‖ < ‖termA Γ L Z q‖) ∧
        (∀ p, p ≠ p₀ → ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z' p‖) ∧
        (∀ q, ‖termA Γ L Z q₀‖ < s * ‖termA Γ L Z' q‖) ∧ ∀ p, s * ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z p‖

theorem interiorConcentrationData_of_geometry (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (hG : InteriorGeometry F) : InteriorConcentrationData F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨⟨L, hL, q₀, hm⟩, hsep⟩ := hG Γ Λ n hA Z hZ
  refine ⟨⟨L, hL, wtK, q₀, ?_⟩, fun Z' hZ' hne => ?_⟩
  · obtain ⟨hnz, hs⟩ := term_ne_zero_and_summable h1 h2 hA hL hZ wtK baseWeight_isWeight
    exact ⟨hnz q₀, hs, hm⟩
  · obtain ⟨L, L', hL, hL', q₀, p₀, s, hs, hm, hm', hac, hbd⟩ := hsep Z' hZ' hne
    obtain ⟨n1, s1⟩ := term_ne_zero_and_summable h1 h2 hA hL hZ wtK baseWeight_isWeight
    obtain ⟨n2, s2⟩ := term_ne_zero_and_summable h1 h2 hA hL' hZ' wtK baseWeight_isWeight
    exact ⟨L, L', hL, hL', wtK, q₀, p₀, s, hs, ⟨n1 q₀, s1, hm⟩, ⟨n2 p₀, s2, hm'⟩,
      (term_ne_zero_and_summable h1 h2 hA hL hZ' wtK baseWeight_isWeight).2,
      (term_ne_zero_and_summable h1 h2 hA hL' hZ wtK baseWeight_isWeight).2, hac, hbd⟩

end UnitaryCusps.SeriesNonvanishing

namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem interior_nonvanishing_of_estimates {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F)
    (hG : SeriesNonvanishing.InteriorGeometry F) : InteriorNonvanishingSeparation F :=
  SeriesNonvanishing.interior_nonvanishing_of_data (SeriesNonvanishing.interiorConcentrationData_of_geometry h1 h2 hG)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem det_emb (w : InfinitePlace F) {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m F) :
    (a.map w.embedding).det = w.embedding a.det := by
  rw [RingHom.map_det]; rfl

def prodEmbeddings (x : F) : ℂ := ∏ w : InfinitePlace F, w.embedding x

theorem cols_lmul (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (A B : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols (g * A) (g * B) = g * fromCols A B := by
  ext i (j | j) <;> simp [mul_apply, fromCols]

theorem pair_act (g : Matrix BlockIndex₅ BlockIndex₅ F) (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) :
    planeFramePairing (g * M) (actF g Z) = prodEmbeddings g.det * planeFramePairing M Z := by
  simp only [planeFramePairing, prodEmbeddings, actF, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, cols_lmul, det_mul, det_emb]

theorem dom_one : InDom (fun _ : InfinitePlace F => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) := by
  intro w
  have e : -((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)ᴴ) = 1 + 1 := by
    rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
  rw [e]; exact PosDef.one.add PosDef.one

def StandardSequenceEventuallyInRegion (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ζ : ℕ → PlacewiseMatrix F) δ, IsStandardBoundarySequence ζ δ → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ w,
    (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C

theorem dom_b (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) (hR : StandardSequenceEventuallyInRegion F) {Γ : Subgroup (GL BlockIndex₅ F)}
    {Λ n} (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hζ : IsStandardBoundarySequence ζ δ) {k : ℕ} (hk : IsWt k) :
    ∃ B : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable B ∧
      ∀ᶠ m in atTop, ∀ q, ‖(termA Γ L (actF g.val (standardFrame (ζ m))) q ^ k)⁻¹‖ ≤ B q := by
  obtain ⟨c, C, hc, hev⟩ := hR ζ δ hζ
  obtain ⟨κ, hκ, hE4⟩ := h4 c C hc
  have hZ₀ : IsNeg (actF g.val (standardFrame (fun _ : InfinitePlace F => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)))) :=
    FrameStability.act_neg hg (FrameStability.std_neg dom_one)
  obtain ⟨hnz, hs⟩ := term_ne_zero_and_summable h1 h2 hA hL hZ₀ k hk
  refine ⟨fun q => κ⁻¹ ^ k * ‖termA Γ L (actF g.val (standardFrame fun _ => -1)) q‖⁻¹ ^ k, hs.mul_left _, ?_⟩
  filter_upwards [hev] with m hm q
  have key : κ * ‖termA Γ L (actF g.val (standardFrame fun _ => -1)) q‖ ≤
      ‖termA Γ L (actF g.val (standardFrame (ζ m))) q‖ := by
    have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) :=
      semi_act (semi_act hL (hA.uni _ q.out.2)) (FrameStability.uni_inverse hg)
    have eM : q.out.1.val * L = g.val * (g⁻¹.val * (q.out.1.val * L)) := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    have h := hE4 (ζ m) (FrameStability.std_dom hζ m) hm _ hM
    unfold termA
    rw [eM, pair_act, pair_act, norm_mul, norm_mul]
    calc κ * (‖prodEmbeddings g.val.det‖ * ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame fun _ => -1)‖) =
        ‖prodEmbeddings g.val.det‖ * (κ * ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame fun _ => -1)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hp : 0 < κ * ‖termA Γ L (actF g.val (standardFrame fun _ => -1)) q‖ := mul_pos hκ (norm_pos_iff.2 (hnz q))
  rw [norm_inv, norm_pow, ← inv_pow, ← mul_pow, ← mul_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hp key) k

def BoundaryCosetGeometry (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧
      ∃ (b : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ) (P : Set (Γ ⧸ subspaceStabiliser Γ (spanL L))) (q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L)),
        q₀ ∈ P ∧
        (∀ q ∈ P, b q ≠ 0 ∧ Tendsto (fun m => termA Γ L (actF g.val (standardFrame (ζ m))) q) atTop (𝓝 (b q))) ∧
        (∀ q ∉ P, Tendsto (fun m => ‖termA Γ L (actF g.val (standardFrame (ζ m))) q‖) atTop atTop) ∧
        ∀ q ∈ P, q ≠ q₀ → ‖b q₀‖ < ‖b q‖

theorem boundaryConcentrationData_of_geometry (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) (hR : StandardSequenceEventuallyInRegion F) (hG : BoundaryCosetGeometry F) :
    BoundaryConcentrationData F := by
  intro Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, b, P, q₀, h0, hP, hn, hmin⟩ := hG Γ Λ n hA g hg ζ δ hζ
  exact ⟨L, hL, hrad, b, P, q₀, h0, hP, hn, fun k hk => dom_b h1 h2 h4 hR hA hL hg hζ hk, hmin⟩

end UnitaryCusps.SeriesNonvanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem regB : StandardSequenceEventuallyInRegion F := by
  intro ζ δ hζ
  obtain ⟨C, hC⟩ := hζ.bdd
  choose κ hκ ev using fun w => FrameStability.low_q hζ w
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min κ
  refine ⟨κ w₀ / 2, C, half_pos (hκ w₀), ?_⟩
  filter_upwards [Filter.eventually_all.2 ev] with m hm w
  refine ⟨?_, fun i j => (hC m w i j).1⟩
  have hH : (-(ζ m w + (ζ m w)ᴴ)).IsHermitian := (isHermitian_add_transpose_self _).neg
  refine (FrameStability.posdef_of_quad (FrameStability.herm_sub_smul hH _) fun x hx => ?_).posSemidef
  have hn : 0 < FrameStability.euclideanNormSq x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 := FrameStability.norm_sq_le_euclideanNormSq x i
    have h2 : 0 < ‖x i‖ := norm_pos_iff.2 hi
    nlinarith
  have h3 := hm w x
  have h4 := mul_le_mul_of_nonneg_right (hw₀ w) hn.le
  have h5 := mul_pos (hκ w₀) hn
  rw [FrameStability.quad_sub_smul]
  linarith

end UnitaryCusps.SeriesNonvanishing

namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem nzA {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F)
    (h4 : TermDominationOnRegion F) (hG : SeriesNonvanishing.BoundaryCosetGeometry F) : TNz F :=
  SeriesNonvanishing.nonvanishing_of_boundaryConcentrationData (SeriesNonvanishing.boundaryConcentrationData_of_geometry h1 h2 h4 SeriesNonvanishing.regB hG)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def TermLim (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F, IsSemi M → ∀ k : ℕ, 0 < k → ∀ g : GL BlockIndex₅ F, IsUni g →
    ∃ ℓ : CuspBoundaryDatum F → ℂ, (∀ ζ δ, IsStandardBoundarySequence ζ δ →
        Tendsto (fun m => ((planeFramePairing M (actF g.val (standardFrame (ζ m)))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → cuspSubspace g δ.1 ≤ spanL M

def BoundaryLimitGeometry (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ →
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∃ q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖

theorem boundaryCosetGeometry_of_limitGeometry (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (hT : TermLim F) (hU : BoundaryLimitGeometry F) : BoundaryCosetGeometry F := by
  intro Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, q₀, hq⟩ := hU Γ Λ n hA g hg ζ δ hζ
  have hlim : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), ∃ tq : ℂ,
      Tendsto (fun m => (termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop (𝓝 tq) := by
    intro q
    obtain ⟨ℓ, hℓ, -⟩ := hT _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
    exact ⟨ℓ δ, by simpa [termA] using hℓ ζ δ hζ⟩
  choose t ht using hlim
  obtain ⟨h0, hmax⟩ := hq t ht
  have hnz : ∀ m q, termA Γ L (actF g.val (standardFrame (ζ m))) q ≠ 0 := fun m q =>
    (term_ne_zero_and_summable h1 h2 hA hL (FrameStability.act_neg hg (FrameStability.std_neg (FrameStability.std_dom hζ m))) wtK baseWeight_isWeight).1 q
  refine ⟨L, hL, hrad, fun q => (t q)⁻¹, {q | t q ≠ 0}, q₀, h0, fun q hq => ⟨inv_ne_zero hq, ?_⟩,
    fun q hq => ?_, fun q hq hne => ?_⟩
  · simpa using (ht q).inv₀ hq
  · have htq : t q = 0 := by simpa using hq
    have h3 : Tendsto (fun m => ‖(termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have := (ht q).norm; rwa [htq, norm_zero] at this
      · exact norm_pos_iff.2 (inv_ne_zero (hnz m q))
    have h4 := h3.inv_tendsto_nhdsGT_zero
    refine h4.congr fun m => ?_
    simp only [Pi.inv_apply, norm_inv, inv_inv]
  · have hq' : t q ≠ 0 := hq
    rw [norm_inv, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.2 hq') (hmax q hne)

end UnitaryCusps.SeriesNonvanishing

namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem nonvanishing_of_boundaryLimitGeometry {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F)
    (h4 : TermDominationOnRegion F) (hT : SeriesNonvanishing.TermLim F) (hU : SeriesNonvanishing.BoundaryLimitGeometry F) : TNz F :=
  nzA h1 h2 h4 (SeriesNonvanishing.boundaryCosetGeometry_of_limitGeometry h1 h2 hT hU)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def standardIsotropicPlane (F : Type) [Field F] : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F := Matrix.of fun i j => if i = Sum.inl j then 1 else 0

theorem standardIsotropicPlane_col (j : Fin IwahoriModel.Rank.r) : (standardIsotropicPlane F).col j = Pi.single (Sum.inl j) 1 := by
  ext i; simp [Matrix.col, standardIsotropicPlane, Pi.single_apply]

theorem standardIsotropicPlane_form : ((standardIsotropicPlane F).map (cmConjugation F))ᵀ * Sfm F * standardIsotropicPlane F = 0 := by
  ext a b
  simp [standardIsotropicPlane, Sfm, Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type]

theorem standardIsotropicPlane_form_at_place (w : InfinitePlace F) :
    ((standardIsotropicPlane F).map w.embedding)ᴴ * Sfm ℂ * (standardIsotropicPlane F).map w.embedding = 0 := by
  ext a b
  simp [standardIsotropicPlane, Sfm, Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type, conjTranspose_apply]

theorem standardIsotropicPlane_semidefinite : IsSemi (standardIsotropicPlane F) := by
  refine ⟨fun v v' h => ?_, fun w => ?_⟩
  · funext j
    have := congrFun h (Sum.inl j)
    simpa [standardIsotropicPlane, mulVec, dotProduct] using this
  · rw [standardIsotropicPlane_form_at_place]; exact PosSemidef.zero

theorem columnSpan_mul (A : Matrix BlockIndex₅ BlockIndex₅ F) (M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    spanL (A * M) = (spanL M).map A.mulVecLin := by
  simp [spanL, Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem columnSpan_standardIsotropicPlane {c : Fin IwahoriModel.Rank.r} (hc : c.val + 1 = IwahoriModel.Rank.r) : spanL (standardIsotropicPlane F) = standardIsotropicSubspace F c := by
  rw [spanL, Matrix.range_mulVecLin, standardIsotropicSubspace]
  congr 1
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, Fin.le_def.2 (by have := j.2; omega), standardIsotropicPlane_col j⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, standardIsotropicPlane_col i⟩

theorem span_mul_basePlane_eq_cusp_subspace (g : GL BlockIndex₅ F) {c : Fin IwahoriModel.Rank.r} (hc : c.val + 1 = IwahoriModel.Rank.r) :
    spanL (g.val * standardIsotropicPlane F) = cuspSubspace g c := by
  rw [columnSpan_mul, columnSpan_standardIsotropicPlane hc, cuspSubspace]

theorem rad_cusp {g : GL BlockIndex₅ F} (hg : IsUni g) {c : Fin IwahoriModel.Rank.r} (hc : c.val + 1 = IwahoriModel.Rank.r) :
    planeRadical (g.val * standardIsotropicPlane F) = cuspSubspace g c := by
  have hf : (((g.val * standardIsotropicPlane F).map (cmConjugation F))ᵀ * Sfm F * (g.val * standardIsotropicPlane F)) = 0 := by
    have hg' : (g.val.map (cmConjugation F))ᵀ * Sfm F * g.val = Sfm F := hg
    rw [Matrix.map_mul, transpose_mul]
    calc ((standardIsotropicPlane F).map (cmConjugation F))ᵀ * (g.val.map (cmConjugation F))ᵀ * Sfm F * (g.val * standardIsotropicPlane F) =
        ((standardIsotropicPlane F).map (cmConjugation F))ᵀ * ((g.val.map (cmConjugation F))ᵀ * Sfm F * g.val) * standardIsotropicPlane F := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hg', standardIsotropicPlane_form]
  rw [planeRadical, hf, ← span_mul_basePlane_eq_cusp_subspace g hc]
  simp [spanL]

theorem pair_bas (ζ : PlacewiseMatrix F) : planeFramePairing (standardIsotropicPlane F) (standardFrame ζ) = 1 := by
  unfold planeFramePairing
  refine Finset.prod_eq_one fun w _ => ?_
  have e : fromCols ((standardIsotropicPlane F).map w.embedding) (standardFrame ζ w) = fromBlocks 1 (ζ w) 0 1 := by
    ext (i | i) (j | j) <;> simp [standardIsotropicPlane, standardFrame, fromCols, fromBlocks, Matrix.one_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
  rw [e, det_fromBlocks_zero₂₁]; simp

theorem prodEmbeddings_ne (g : GL BlockIndex₅ F) : prodEmbeddings g.val.det ≠ 0 := by
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  exact Finset.prod_ne_zero_iff.2 fun w _ => (map_ne_zero _).2 hd

end UnitaryCusps.SeriesNonvanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.SeriesNonvanishing
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def KlingenUniqueLargestTerm (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ g : GL BlockIndex₅ F, IsUni g →
    ∀ (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F), δ.1.val + 1 < IwahoriModel.Rank.r → IsStandardBoundarySequence ζ δ →
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∃ q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖

theorem stab_of_map {W : Submodule F (BlockIndex₅ → F)} (γ : GL BlockIndex₅ F) (heq : W = W.map γ.val.mulVecLin)
    (v : BlockIndex₅ → F) : γ.val *ᵥ v ∈ W ↔ v ∈ W := by
  constructor
  · intro hv
    rw [heq] at hv
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.1 hv
    simp only [Matrix.mulVecLin_apply] at huv
    have : u = v := by
      have := congrArg (fun x => (γ⁻¹).val *ᵥ x) huv
      simpa [Matrix.mulVec_mulVec, Units.inv_mul] using this
    rw [← this]; exact hu
  · intro hv
    rw [heq]; exact Submodule.mem_map_of_mem hv

theorem siegel (hT : TermLim F) (h5 : SeriesTermInvariance F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n)
    {g : GL BlockIndex₅ F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hc : δ.1.val + 1 = IwahoriModel.Rank.r)
    (hs : IsStandardBoundarySequence ζ δ) :
    ∃ L, IsSemi L ∧ planeRadical L = cuspSubspace g δ.1 ∧ ∃ q₀ : Γ ⧸ subspaceStabiliser Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖ := by
  have hL : IsSemi (g.val * standardIsotropicPlane F) := semi_act standardIsotropicPlane_semidefinite hg
  refine ⟨g.val * standardIsotropicPlane F, hL, rad_cusp hg hc, (QuotientGroup.mk 1 : Γ ⧸ subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F))),
    fun t ht => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F))) (1 : Γ)
  have hnorm : ∀ m, ‖termA Γ (g.val * standardIsotropicPlane F) (actF g.val (standardFrame (ζ m)))
      (QuotientGroup.mk 1 : Γ ⧸ subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F)))‖ = ‖prodEmbeddings g.val.det‖ := by
    intro m
    have e5 := (h5 Γ Λ n hA _ hL wtK baseWeight_isWeight).1 1 h h.2 (actF g.val (standardFrame (ζ m)))
    have e7 : planeFramePairing (g.val * standardIsotropicPlane F) (actF g.val (standardFrame (ζ m))) = prodEmbeddings g.val.det := by
      rw [pair_act, pair_bas, mul_one]
    have e6 : termA Γ (g.val * standardIsotropicPlane F) (actF g.val (standardFrame (ζ m)))
        (QuotientGroup.mk 1 : Γ ⧸ subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F))) ^ wtK = prodEmbeddings g.val.det ^ wtK := by
      unfold termA; rw [hh, ← e7]; simpa using e5
    have := congrArg norm e6
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) baseWeight_pos.ne').1 this
  have ht0 : ‖t (QuotientGroup.mk 1)‖ = ‖prodEmbeddings g.val.det‖⁻¹ := by
    have h1 := (ht (QuotientGroup.mk 1)).norm
    have h2 : (fun m => ‖(termA Γ (g.val * standardIsotropicPlane F) (actF g.val (standardFrame (ζ m)))
        (QuotientGroup.mk 1 : Γ ⧸ subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F))))⁻¹‖) =
        fun _ => ‖prodEmbeddings g.val.det‖⁻¹ := by
      funext m; rw [norm_inv, hnorm]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hN : 0 < ‖prodEmbeddings g.val.det‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (prodEmbeddings_ne g))
  refine ⟨fun h0 => by rw [h0, norm_zero] at ht0; linarith, fun q hq => ?_⟩
  rw [ht0]
  suffices t q = 0 by rw [this, norm_zero]; exact hN
  obtain ⟨ℓ, hℓ, hℓc⟩ := hT _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
  have htq : t q = ℓ δ := tendsto_nhds_unique (ht q) (by simpa [termA] using hℓ ζ δ hs)
  rw [htq]
  by_contra hne
  have hle : cuspSubspace g δ.1 ≤ spanL (q.out.1.val * (g.val * standardIsotropicPlane F)) := hℓc δ hne
  rw [columnSpan_mul, ← span_mul_basePlane_eq_cusp_subspace g hc] at hle
  have heq := Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)
  have hmem : q.out ∈ subspaceStabiliser Γ (spanL (g.val * standardIsotropicPlane F)) := by
    show ∀ v, q.out.1.val *ᵥ v ∈ spanL (g.val * standardIsotropicPlane F) ↔ v ∈ spanL (g.val * standardIsotropicPlane F)
    exact stab_of_map q.out.1 heq
  apply hq
  rw [← QuotientGroup.out_eq' q]
  exact QuotientGroup.eq.2 (by simpa using hmem)

theorem uniqueLargestTerm_of_klingen (hT : TermLim F) (h5 : SeriesTermInvariance F) (hK : KlingenUniqueLargestTerm F) : BoundaryLimitGeometry F := by
  intro Γ Λ n hA g hg ζ δ hζ
  rcases Nat.lt_or_ge (δ.1.val + 1) IwahoriModel.Rank.r with hc | hc
  · exact hK Γ Λ n hA g hg ζ δ hc hζ
  · exact siegel hT h5 hA hg (le_antisymm (by have := δ.1.2; omega) hc) hζ

end UnitaryCusps.SeriesNonvanishing

namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem series_nonvanishing_of_klingen {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F)
    (h4 : TermDominationOnRegion F) (h5 : SeriesTermInvariance F) (hT : SeriesNonvanishing.TermLim F) (hK : SeriesNonvanishing.KlingenUniqueLargestTerm F) : TNz F :=
  nonvanishing_of_boundaryLimitGeometry h1 h2 h4 hT (SeriesNonvanishing.uniqueLargestTerm_of_klingen hT h5 hK)
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

variable {Γ : Subgroup (GL BlockIndex₅ F)} {k : ℕ} {f : InfiniteFrame F → ℂ}

lemma per_red {ψ : ℂ → ℂ} (hper : ∀ w, ψ (w + 1) = ψ w) (u : ℂ) :
    ∃ u' : ℂ, ψ u' = ψ u ∧ u'.im = u.im ∧ 0 ≤ u'.re ∧ u'.re ≤ 1 := by
  have hp : Function.Periodic ψ 1 := hper
  refine ⟨u - (⌊u.re⌋ : ℂ), ?_, by simp, ?_, ?_⟩
  · have := hp.sub_zsmul_eq (x := u) ⌊u.re⌋
    simp at this ⊢
    exact this
  · simpa using Int.fract_nonneg u.re
  · have : u.re - ⌊u.re⌋ ≤ 1 := (Int.fract_lt_one u.re).le
    simpa using this

theorem decay_line (hf : IsUnitaryModularForm Γ k f) {Z : ℂ → InfiniteFrame F} {P Q : InfiniteFrame F} (isAffineOpen_coverInter : ∀ u, Z u = P + u • Q)
    (hneg : ∀ u : ℂ, -1 ≤ u.im → IsNeg (Z u)) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ)
    (hinv : ∀ u, actF γ.val (Z u) = Z (u + 1))
    (hlim : ∀ v : ℕ → ℂ, (∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1) →
      Tendsto (fun m => (v m).im) atTop atTop → Tendsto (fun m => f (Z (v m))) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → ‖f (Z (y * Complex.I))‖ ≤ M * Real.exp (-2 * Real.pi * (y + 1)) := by
  classical
  let ψ : ℂ → ℂ := fun u => if -1 ≤ u.im then f (Z u) else 0
  have hψ : ∀ u : ℂ, -1 ≤ u.im → ψ u = f (Z u) := fun u h => if_pos h
  have hper : ∀ w, ψ (w + 1) = ψ w := by
    intro w
    by_cases h : -1 ≤ w.im
    · have h' : -1 ≤ (w + 1).im := by simpa using h
      rw [hψ _ h', hψ _ h, ← hinv, hf.inv γ hγ _ (hneg w h)]
    · have h' : ¬ -1 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hZP : ∀ w, f (Z w) = f (P + w • Q) := fun w => by rw [isAffineOpen_coverInter]
  have hdiff : DifferentiableOn ℂ ψ {w | -1 < w.im} := by
    have h1 := ArcDecayEstimates.comp_aff f hf.hol P Q {w | -1 < w.im} fun w hw => by
      rw [← isAffineOpen_coverInter]; exact hneg w (le_of_lt hw)
    exact h1.congr fun w hw => by rw [hψ w (le_of_lt hw), hZP]
  have hcont : ContinuousOn ψ {w | -1 ≤ w.im} := by
    have h1 := ArcDecayEstimates.cont_aff f hf.hol P Q {w | -1 ≤ w.im} fun w hw => by
      rw [← isAffineOpen_coverInter]; exact hneg w hw
    exact h1.congr fun w hw => by rw [hψ w hw, hZP]
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ {(-1 : ℝ)}) := isCompact_Icc.reProdIm isCompact_singleton
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := ψ) (hcont.mono fun w hw => by
    have := (Complex.mem_reProdIm.1 hw).2
    exact (le_of_eq (Set.mem_singleton_iff.1 this).symm))
  have hM' : ∀ w : ℂ, w.im = -1 → ‖ψ w‖ ≤ M := by
    intro w hw
    obtain ⟨u', e1, e2, e3, e4⟩ := per_red hper w
    rw [← e1]
    exact hM u' (Complex.mem_reProdIm.2 ⟨⟨e3, e4⟩, by rw [e2, hw]; rfl⟩)
  have ht : Tendsto ψ (comap Complex.im atTop) (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have him : Tendsto (fun m => (u m).im) atTop atTop := tendsto_comap_iff.1 hu
    choose r r1 r2 r3 r4 using fun m => per_red hper (u m)
    let v : ℕ → ℂ := fun m => if 0 ≤ (r m).im then r m else Complex.I
    have hv : ∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1 := by
      intro m
      by_cases h : 0 ≤ (r m).im
      · simp only [v, if_pos h]; exact ⟨h, r3 m, r4 m⟩
      · simp only [v, if_neg h]; simp
    have hev : ∀ᶠ m in atTop, v m = r m ∧ 0 ≤ (r m).im := by
      filter_upwards [him.eventually_ge_atTop 0] with m hm
      have h : 0 ≤ (r m).im := by rw [r2]; exact hm
      exact ⟨if_pos h, h⟩
    have hvt : Tendsto (fun m => (v m).im) atTop atTop := by
      refine him.congr' ?_
      filter_upwards [hev] with m hm
      rw [hm.1, r2]
    refine (hlim v hv hvt).congr' ?_
    filter_upwards [hev] with m hm
    show f (Z (v m)) = ψ (u m)
    rw [hm.1, ← r1, hψ _ (by linarith [hm.2])]
  have hdec := ArcDecayEstimates.decayA_aux ψ 1 M one_pos hper hdiff hcont hM' ht
  refine ⟨M, fun y hy => ?_⟩
  have him : (((y : ℂ) * Complex.I)).im = y := by simp
  have h1 := hdec (y * Complex.I) (by rw [him]; linarith)
  rw [him, hψ _ (by rw [him]; linarith)] at h1
  exact h1

end SeriesFamilyConstruction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

def aL (t : ℝ) (u : ℂ) : ℂ := -(1 + (t : ℂ)) + u * (Complex.I * t)

lemma line_coefficient_re (t : ℝ) (u : ℂ) : (aL t u).re = -(1 + t) - t * u.im := by
  simp [aL]; ring

lemma line_coefficient_im (t : ℝ) (u : ℂ) : (aL t u).im = t * u.re := by
  simp [aL]; ring

def boundaryCoordInclusion (c : Fin IwahoriModel.Rank.r) : Matrix (BIx c) (Fin IwahoriModel.Rank.r) ℂ := fun i j => if i.1 = j then 1 else 0

def boundaryExtendByZero (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (boundaryCoordInclusion c)ᴴ * Y * boundaryCoordInclusion c

lemma ext_apply (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) (i j : BIx c) : boundaryExtendByZero c Y i.1 j.1 = Y i j := by
  simp [boundaryExtendByZero, boundaryCoordInclusion, Matrix.mul_apply, conjTranspose_apply, Subtype.val_inj]

lemma emb_zero {c i : Fin IwahoriModel.Rank.r} (hi : i ≤ c) (a : BIx c) : boundaryCoordInclusion c a i = 0 :=
  if_neg fun h => absurd a.2 (by rw [h]; exact not_lt.2 hi)

lemma ext_left (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) {i : Fin IwahoriModel.Rank.r} (hi : i ≤ c)
    (j : Fin IwahoriModel.Rank.r) : boundaryExtendByZero c Y i j = 0 := by
  simp [boundaryExtendByZero, Matrix.mul_apply, conjTranspose_apply, emb_zero hi]

lemma ext_right (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) (i : Fin IwahoriModel.Rank.r) {j : Fin IwahoriModel.Rank.r}
    (hj : j ≤ c) : boundaryExtendByZero c Y i j = 0 := by
  simp [boundaryExtendByZero, Matrix.mul_apply, emb_zero hj]

lemma boundaryExtendByZero_conjTranspose (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) : (boundaryExtendByZero c Y)ᴴ = boundaryExtendByZero c Yᴴ := by
  simp [boundaryExtendByZero, conjTranspose_mul, Matrix.mul_assoc]

lemma ext_add (c : Fin IwahoriModel.Rank.r) (Y Y' : Matrix (BIx c) (BIx c) ℂ) :
    boundaryExtendByZero c (Y + Y') = boundaryExtendByZero c Y + boundaryExtendByZero c Y' := by
  simp [boundaryExtendByZero, Matrix.mul_add, Matrix.add_mul]

lemma ext_neg (c : Fin IwahoriModel.Rank.r) (Y : Matrix (BIx c) (BIx c) ℂ) : boundaryExtendByZero c (-Y) = -boundaryExtendByZero c Y := by
  simp [boundaryExtendByZero, Matrix.mul_neg, Matrix.neg_mul]

lemma ext_smul (c : Fin IwahoriModel.Rank.r) (s : ℂ) (Y : Matrix (BIx c) (BIx c) ℂ) :
    boundaryExtendByZero c (s • Y) = s • boundaryExtendByZero c Y := by
  simp [boundaryExtendByZero]

lemma posSemidef_extM (c : Fin IwahoriModel.Rank.r) {Y : Matrix (BIx c) (BIx c) ℂ} (hY : Y.PosSemidef) :
    (boundaryExtendByZero c Y).PosSemidef := hY.conjTranspose_mul_mul_same _

lemma proj_zero {c i j : Fin IwahoriModel.Rank.r} (h : c < i ∨ c < j) : initialProjector c i j = 0 := by
  by_cases hij : i = j
  · subst hij
    have : ¬ i ≤ c := not_le.2 (by tauto)
    simp [initialProjector, this]
  · simp [initialProjector, hij]

lemma proj_norm (c i j : Fin IwahoriModel.Rank.r) : ‖initialProjector c i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    by_cases h : i ≤ c <;> simp [initialProjector, h]
  · simp [initialProjector, hij]

lemma conjTranspose_projC (c : Fin IwahoriModel.Rank.r) : (initialProjector c)ᴴ = initialProjector c := by
  simp [initialProjector, diagonal_conjTranspose, Pi.star_def, apply_ite]

lemma posSemidef_projC (c : Fin IwahoriModel.Rank.r) : (initialProjector c).PosSemidef := by
  refine PosSemidef.diagonal fun i => ?_
  split_ifs <;> simp

lemma blk_pos (c : Fin IwahoriModel.Rank.r) {s : ℝ} (hs : 0 < s) {Y : Matrix (BIx c) (BIx c) ℂ} (hY : Y.PosDef) :
    ((s : ℂ) • initialProjector c + boundaryExtendByZero c Y).PosDef := by
  obtain ⟨μ, hμ, h⟩ := ComplexMatrixInequalities.exists_low hY
  have e1 : boundaryExtendByZero c (1 : Matrix (BIx c) (BIx c) ℂ) = 1 - initialProjector c := by
    ext i j
    by_cases hi : c < i
    · by_cases hj : c < j
      · have := ext_apply c 1 ⟨i, hi⟩ ⟨j, hj⟩
        simp only at this
        rw [this, Matrix.sub_apply, proj_zero (Or.inl hi), sub_zero]
        simp [Matrix.one_apply]
      · have hj' := not_lt.1 hj
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        rw [ext_right c _ i hj', Matrix.sub_apply, proj_zero (Or.inl hi), Matrix.one_apply_ne hij, sub_zero]
    · have hi' := not_lt.1 hi
      rw [ext_left c _ hi' j]
      by_cases hij : i = j
      · subst hij
        simp [initialProjector, hi']
      · simp [initialProjector, hij]
  have e : (s : ℂ) • initialProjector c + boundaryExtendByZero c Y = diagonal (fun i => (((if i ≤ c then s else μ) : ℝ) : ℂ)) +
      boundaryExtendByZero c (Y - (μ : ℂ) • (1 : Matrix (BIx c) (BIx c) ℂ)) := by
    rw [sub_eq_add_neg, ext_add, ext_neg, ext_smul, e1]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ≤ c <;> simp [initialProjector, hi]
    · simp [initialProjector, hij]
  rw [e]
  refine PosDef.add_posSemidef ((posDef_diagonal_iff).2 fun i => ?_) (posSemidef_extM c h.posSemidef)
  refine Complex.zero_lt_real.2 ?_
  split_ifs <;> assumption

lemma blk_form (a : ℂ) (c : Fin IwahoriModel.Rank.r) (z : Matrix (BIx c) (BIx c) ℂ) :
    -(a • initialProjector c + boundaryExtendByZero c z + (a • initialProjector c + boundaryExtendByZero c z)ᴴ) =
      ((-2 * a.re : ℝ) : ℂ) • initialProjector c + boundaryExtendByZero c (-(z + zᴴ)) := by
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_projC, boundaryExtendByZero_conjTranspose, ext_neg, ext_add]
  have e : ((-2 * a.re : ℝ) : ℂ) = -(a + star a) := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [e]
  simp only [neg_smul, add_smul]
  abel

lemma skew_apply (a : ℂ) (c : Fin IwahoriModel.Rank.r) (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (i j : Fin IwahoriModel.Rank.r) :
    (a • initialProjector c + X - (a • initialProjector c + X)ᴴ) i j = (a - star a) * initialProjector c i j + (X i j - star (X j i)) := by
  by_cases hij : i = j
  · subst hij
    by_cases h : i ≤ c <;> simp [initialProjector, conjTranspose_apply, h] <;> ring
  · simp [initialProjector, conjTranspose_apply, hij, Ne.symm hij]

def lineTowardsBoundary (b : InfinitePlace F → ℝ) (δ : CuspBoundaryDatum F) (u : ℂ) : PlacewiseMatrix F :=
  fun w => aL (b w) u • initialProjector δ.1 + boundaryExtendByZero δ.1 (δ.2 w)

lemma translationBlock_map_embedding {β : F} {t : ℂ} {w : InfinitePlace F} (hb : w.embedding β = t) (c : Fin IwahoriModel.Rank.r) :
    (TranslationBlock c β).map w.embedding = t • initialProjector c := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h : i ≤ c <;> simp [TranslationBlock, initialProjector, h, hb]
  · simp [TranslationBlock, initialProjector, hij]

lemma boundaryLine_add {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (δ : CuspBoundaryDatum F) (u v : ℂ) (w : InfinitePlace F) :
    lineTowardsBoundary b δ (u + v) w = lineTowardsBoundary b δ u w + v • (TranslationBlock δ.1 β).map w.embedding := by
  rw [translationBlock_map_embedding (hb w)]
  have e : aL (b w) (u + v) = aL (b w) u + v * (Complex.I * b w) := by simp only [aL]; ring
  simp only [lineTowardsBoundary, e, add_smul, mul_smul]
  abel

lemma std_add (ζ D : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (v : ℂ) :
    fromRows (ζ + v • D) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = fromRows ζ 1 + v • fromRows D 0 := by
  ext i j
  rcases i with i | i <;> simp

lemma blocks_rows (D ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromBlocks 1 D 0 1 : Matrix BlockIndex₅ BlockIndex₅ ℂ) * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) = fromRows (ζ + D) 1 := by
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.add_apply]

lemma act_mul (A B : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) : actF (A * B) Z = actF A (actF B Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

lemma act_one (Z : InfiniteFrame F) : actF (1 : Matrix BlockIndex₅ BlockIndex₅ F) Z = Z := by
  funext w
  simp [actF, Matrix.map_one]

lemma frame_aff {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (g : Matrix BlockIndex₅ BlockIndex₅ F) (δ : CuspBoundaryDatum F) (u : ℂ) :
    actF g (standardFrame (lineTowardsBoundary b δ u)) = actF g (standardFrame (lineTowardsBoundary b δ 0)) +
      u • (fun w : InfinitePlace F => g.map w.embedding * fromRows ((TranslationBlock δ.1 β).map w.embedding) 0 :
        InfiniteFrame F) := by
  funext w
  have e := boundaryLine_add hb δ 0 u w
  rw [zero_add] at e
  simp only [actF, standardFrame, Pi.add_apply, Pi.smul_apply]
  rw [e, std_add, Matrix.mul_add, Matrix.mul_smul]
  rfl

lemma frame_step {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (δ : CuspBoundaryDatum F) (u : ℂ) : actF (CentralUnipotentMatrix δ.1 β) (standardFrame (lineTowardsBoundary b δ u)) = standardFrame (lineTowardsBoundary b δ (u + 1)) := by
  funext w
  have e := boundaryLine_add hb δ u 1 w
  rw [one_smul] at e
  simp only [actF, standardFrame]
  rw [e, ← blocks_rows]
  congr 1
  simp [CentralUnipotentMatrix, fromBlocks_map]

lemma frame_inv {β : F} {b : InfinitePlace F → ℝ} (hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w)
    (g : GL BlockIndex₅ F) (δ : CuspBoundaryDatum F) (u : ℂ) :
    actF (g * CentralUnipotentUnit δ.1 β * g⁻¹).val (actF g.val (standardFrame (lineTowardsBoundary b δ u))) = actF g.val (standardFrame (lineTowardsBoundary b δ (u + 1))) := by
  have e : (g * CentralUnipotentUnit δ.1 β * g⁻¹).val = g.val * CentralUnipotentMatrix δ.1 β * g⁻¹.val := rfl
  rw [e, ← act_mul, Matrix.mul_assoc, FrameStability.val_inv_mul, Matrix.mul_one, act_mul, frame_step hb]

variable {b : InfinitePlace F → ℝ} {δ : CuspBoundaryDatum F}

lemma a_neg {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : -1 ≤ u.im) : (aL t u).re < 0 := by
  rw [line_coefficient_re]
  nlinarith [mul_nonneg ht.le (by linarith : 0 ≤ 1 + u.im)]

lemma boundaryLine_mem_domain (hb : ∀ w, 0 < b w) (hδ : InBoundaryDomain δ.2) {u : ℂ} (hu : -1 ≤ u.im) :
    InDom (lineTowardsBoundary b δ u) := by
  intro w
  simp only [lineTowardsBoundary]
  rw [blk_form]
  exact blk_pos _ (by linarith [a_neg (hb w) hu]) (hδ w)

lemma a_top {t : ℝ} (ht : 0 < t) {v : ℕ → ℂ} (hv : Tendsto (fun m => (v m).im) atTop atTop) :
    Tendsto (fun m => (aL t (v m)).re) atTop atBot := by
  have h1 : Tendsto (fun m => (-t) * (v m).im) atTop atBot := hv.const_mul_atTop_of_neg (by linarith)
  have h2 := tendsto_atBot_add_const_left atTop (-(1 + t)) h1
  refine h2.congr fun m => ?_
  rw [line_coefficient_re]; ring

lemma line_std (hb : ∀ w, 0 < b w) (hδ : InBoundaryDomain δ.2) {v : ℕ → ℂ}
    (hv : ∀ m, 0 ≤ (v m).im ∧ 0 ≤ (v m).re ∧ (v m).re ≤ 1) (ht : Tendsto (fun m => (v m).im) atTop atTop) :
    IsStandardBoundarySequence (fun m => lineTowardsBoundary b δ (v m)) δ := by
  have hdom : ∀ m, InDom (lineTowardsBoundary b δ (v m)) := fun m => boundaryLine_mem_domain hb hδ (by linarith [(hv m).1])
  obtain ⟨C, hC⟩ := FrameStability.finite_bound b
  have him : ∀ m w, |(aL (b w) (v m)).im| ≤ C := by
    intro m w
    rw [line_coefficient_im, abs_of_nonneg (mul_nonneg (hb w).le (hv m).2.1)]
    have := hC w
    nlinarith [hb w, (hv m).2.2]
  obtain ⟨E, hE⟩ := (Set.finite_range (fun p : InfinitePlace F × Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r =>
    ‖boundaryExtendByZero δ.1 (δ.2 p.1) p.2.1 p.2.2‖)).bddAbove
  have hE' : ∀ w i j, ‖boundaryExtendByZero δ.1 (δ.2 w) i j‖ ≤ E := fun w i j => hE ⟨(w, i, j), rfl⟩
  refine ⟨hdom, hδ, fun w i j => ?_, ⟨2 * C + 2 * E, fun m w i j => ?_⟩, fun w R => ?_⟩
  · have e : ∀ m, lineTowardsBoundary b δ (v m) w i.1 j.1 = δ.2 w i j := fun m => by
      simp only [lineTowardsBoundary, Matrix.add_apply, Matrix.smul_apply, proj_zero (Or.inl i.2), ext_apply, smul_eq_mul,
        mul_zero, zero_add]
    exact Tendsto.congr (fun m => (e m).symm) tendsto_const_nhds
  · have hC0 : 0 ≤ C := (hb w).le.trans (hC w)
    have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE' w i j)
    constructor
    · simp only [lineTowardsBoundary]
      rw [skew_apply]
      have h1 : ‖aL (b w) (v m) - star (aL (b w) (v m))‖ ≤ 2 * C := by
        rw [Complex.star_def, Complex.sub_conj]
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have := him m w
        norm_num
        linarith
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        calc _ ≤ 2 * C * 1 := mul_le_mul h1 (proj_norm _ _ _) (norm_nonneg _) (by linarith)
          _ = 2 * C := mul_one _
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_star]
        linarith [hE' w i j, hE' w j i]
    · intro hij
      simp only [lineTowardsBoundary, Matrix.add_apply, Matrix.smul_apply, proj_zero hij, smul_eq_mul, mul_zero, zero_add]
      linarith [hE' w i j]
  · have h1 := (a_top (hb w) ht).eventually (eventually_lt_atBot (-R / 2))
    filter_upwards [h1] with m hm
    have e : -(lineTowardsBoundary b δ (v m) w + (lineTowardsBoundary b δ (v m) w)ᴴ) - (R : ℂ) • initialProjector δ.1 =
        ((-2 * (aL (b w) (v m)).re - R : ℝ) : ℂ) • initialProjector δ.1 + boundaryExtendByZero δ.1 (-(δ.2 w + (δ.2 w)ᴴ)) := by
      simp only [lineTowardsBoundary]
      rw [blk_form]
      push_cast
      rw [sub_smul]
      abel
    rw [e]
    exact blk_pos _ (by linarith) (hδ w)

lemma peterssonFactor_line_le_pow (hb : ∀ w, 0 < b w) (hδ : InBoundaryDomain δ.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
      petF (standardFrame (lineTowardsBoundary b δ ((y : ℂ) * Complex.I))) ≤
        C * (1 + y) ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)) := by
  let B : InfinitePlace F → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := fun w =>
    ((2 * (1 + b w) : ℝ) : ℂ) • initialProjector δ.1 + boundaryExtendByZero δ.1 (-(δ.2 w + (δ.2 w)ᴴ))
  have hB : ∀ w, (B w).PosDef := fun w => blk_pos _ (by linarith [hb w]) (hδ w)
  have hp : ∀ (y : ℝ), 0 ≤ y → ∀ w, 0 ≤ (-(lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w + (lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re ∧
      (-(lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w + (lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re ≤
        (B w).det.re * (1 + y) ^ IwahoriModel.Rank.r := by
    intro y hy w
    have hbw := hb w
    have hd := boundaryLine_mem_domain hb hδ (u := (y : ℂ) * Complex.I) (by simp; linarith) w
    refine ⟨(Complex.lt_def.1 hd.det_pos).1.le, ?_⟩
    have ha : (aL (b w) ((y : ℂ) * Complex.I)).re = -(1 + b w) - b w * y := by rw [line_coefficient_re]; simp
    have e : ((1 + y : ℝ) : ℂ) • B w - -(lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w + (lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w)ᴴ) =
        ((2 * y : ℝ) : ℂ) • initialProjector δ.1 + (y : ℂ) • boundaryExtendByZero δ.1 (-(δ.2 w + (δ.2 w)ᴴ)) := by
      simp only [lineTowardsBoundary]
      rw [blk_form, ha]
      ext i j
      simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h2 := ComplexMatrixInequalities.det_mono hd.posSemidef (B := ((1 + y : ℝ) : ℂ) • B w) (by
      rw [e]
      refine PosSemidef.add ((posSemidef_projC _).smul (Complex.zero_le_real.2 (by linarith))) ?_
      exact (posSemidef_extM _ (hδ w).posSemidef).smul (Complex.zero_le_real.2 hy))
    refine h2.trans (le_of_eq ?_)
    rw [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
  refine ⟨∏ w, (B w).det.re, Finset.prod_nonneg fun w _ => (Complex.lt_def.1 (hB w).det_pos).1.le, fun y hy => ?_⟩
  rw [peterssonFactor_standardFrame]
  calc ∏ w, (-(lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w + (lineTowardsBoundary b δ ((y : ℂ) * Complex.I) w)ᴴ)).det.re
      ≤ ∏ w, ((B w).det.re * (1 + y) ^ IwahoriModel.Rank.r) :=
        Finset.prod_le_prod₀ (fun w _ => (hp y hy w).1) (fun w _ => (hp y hy w).2)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]

end SeriesFamilyConstruction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

variable {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}

theorem exists_not_tendsto_zero_at_boundary (hA : Arith Γ Λ n) {M K : ℕ} {f : Fin M → InfiniteFrame F → ℂ} (hmf : ∀ i, IsUnitaryModularForm Γ K (f i))
    (hbv : ∀ i, HasBoundaryValuesVariant (f i)) {c : ℝ} (hc : 0 < c) (hlow : ∀ Z, IsNeg Z → ∃ i, c ≤ szF (f i) K Z)
    {g : GL BlockIndex₅ F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) :
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0) := by
  by_contra hcon
  push Not at hcon
  have hδ : InBoundaryDomain δ.2 := hs.neg
  obtain ⟨β, hcj, hp, hγ⟩ := exists_gamma hA hg δ.1
  set b : InfinitePlace F → ℝ := fun w => (w.embedding β).im with hbdef
  have hb : ∀ w : InfinitePlace F, w.embedding β = Complex.I * b w := by
    intro w
    have h1 := FrameStability.conj_place w β
    rw [hcj, map_neg, Complex.star_def] at h1
    have h2 : (w.embedding β).re = 0 := by
      have := congrArg Complex.re h1
      simp only [Complex.neg_re, Complex.conj_re] at this
      linarith
    apply Complex.ext
    · simp [h2, hbdef]
    · simp [hbdef]
  have hneg : ∀ u : ℂ, -1 ≤ u.im → IsNeg (actF g.val (standardFrame (lineTowardsBoundary b δ u))) := fun u hu =>
    FrameStability.act_neg hg (FrameStability.std_neg (boundaryLine_mem_domain hp hδ hu))
  have hdec : ∀ i, ∃ Mi : ℝ, ∀ y : ℝ, 0 ≤ y →
      ‖f i (actF g.val (standardFrame (lineTowardsBoundary b δ ((y : ℂ) * Complex.I))))‖ ≤ Mi * Real.exp (-2 * Real.pi * (y + 1)) := by
    intro i
    refine decay_line (Z := fun u => actF g.val (standardFrame (lineTowardsBoundary b δ u))) (hmf i) (frame_aff hb g.val δ) hneg hγ
      (frame_inv hb g δ) fun v hv ht => ?_
    obtain ⟨val, -, hval⟩ := hbv i g hg
    have h0 : val δ = 0 := tendsto_nhds_unique (hval ζ δ hs) (hcon i)
    have := hval _ δ (line_std hp hδ hv ht)
    rwa [h0] at this
  choose Mi hMi using hdec
  obtain ⟨C, hC0, hC⟩ := peterssonFactor_line_le_pow hp hδ
  set d := IwahoriModel.Rank.r * Fintype.card (InfinitePlace F) with hd
  have hev : ∀ i, ∀ᶠ t : ℝ in atTop, (Mi i) ^ 2 * C ^ K * (t ^ (d * K) * Real.exp (-t)) < c := by
    intro i
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * K)).const_mul ((Mi i) ^ 2 * C ^ K)
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hc)
  obtain ⟨t, ht, ht1⟩ := ((eventually_all.2 hev).and (eventually_ge_atTop 1)).exists
  have hy : 0 ≤ t - 1 := by linarith
  have him : -1 ≤ (((t - 1 : ℝ) : ℂ) * Complex.I).im := by simp; linarith
  obtain ⟨i, hi⟩ := hlow _ (hneg _ him)
  have a1 := hMi i (t - 1) hy
  rw [sub_add_cancel] at a1
  have a2 : ‖f i (actF g.val (standardFrame (lineTowardsBoundary b δ (((t - 1 : ℝ) : ℂ) * Complex.I))))‖ ^ 2 ≤ Mi i ^ 2 * Real.exp (-t) := by
    calc _ ≤ (Mi i * Real.exp (-2 * Real.pi * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      _ = Mi i ^ 2 * (Real.exp (-2 * Real.pi * t)) ^ 2 := mul_pow _ _ _
      _ ≤ Mi i ^ 2 * Real.exp (-t) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [sq, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [Real.pi_gt_three]
  have a3 : petF (actF g.val (standardFrame (lineTowardsBoundary b δ (((t - 1 : ℝ) : ℂ) * Complex.I)))) ^ K ≤ C ^ K * t ^ (d * K) := by
    have h1 := hC (t - 1) hy
    have h2 : 1 + (t - 1) = t := by ring
    rw [h2] at h1
    rw [peterssonFactor_unitary_invariant hg, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (ArcDecayEstimates.peterssonFactor_pos (FrameStability.std_neg (boundaryLine_mem_domain hp hδ him))).le h1 K
  have a4 := mul_le_mul a2 a3 (pow_nonneg (ArcDecayEstimates.peterssonFactor_pos (hneg _ him)).le K) (by positivity)
  have a5 := ht i
  have a6 : Mi i ^ 2 * Real.exp (-t) * (C ^ K * t ^ (d * K)) =
      Mi i ^ 2 * C ^ K * (t ^ (d * K) * Real.exp (-t)) := by ring
  unfold szF at hi
  linarith

lemma size_pow_weight_div {k K : ℕ} {f : InfiniteFrame F → ℂ} (hk : k ∣ K) (Z : InfiniteFrame F) :
    szF (fun Z => f Z ^ (K / k)) K Z = szF f k Z ^ (K / k) := by
  have := sz_pow (f := f) (k := k) (K / k) Z
  rwa [Nat.mul_div_cancel' hk] at this

lemma isModularForm_pow_weight_div {k K : ℕ} {f : InfiniteFrame F → ℂ} (hf : IsUnitaryModularForm Γ k f) (hk : k ∣ K) :
    IsUnitaryModularForm Γ K (fun Z => f Z ^ (K / k)) := by
  have := isUnitaryModularForm_pow hf (K / k)
  rwa [Nat.mul_div_cancel' hk] at this

lemma moderateGrowth_pow_weight_div {k K : ℕ} {f : InfiniteFrame F → ℂ} (hf : HasLatticeModerateGrowth Λ k f) (hk : k ∣ K) :
    HasLatticeModerateGrowth Λ K (fun Z => f Z ^ (K / k)) := by
  have := mod_pow hf (K / k)
  rwa [Nat.mul_div_cancel' hk] at this

end SeriesFamilyConstruction

open SeriesFamilyConstruction in
theorem exists_family_products_of_series (F : Type) [Field F] [NumberField F] [IsCMField F] :
    EisensteinModerateGrowth F → SeriesBoundaryValues F → TNz F → InteriorNonvanishingSeparation F → TStd F → WittIsotropicSubspaceIsCusp F → FreeProperlyDiscontinuousAction F → ExistsSeriesProductFamily F := by
  intro hEis hBV hNz hNzI _ _ _ hSieg Γ Λ n hA K₀ hK₀
  classical
  obtain ⟨G₀, 𝔖, hS⟩ := hSieg Γ Λ n hA
  have hE := hEis hSieg Γ Λ n hA
  obtain ⟨S, c, hc, hSp, hlow⟩ := low_exists hA hS (fun L hL k hk => (hE L hL k hk).1) hNz hNzI
  have hKpos : 0 < K₀ * ∏ p ∈ S, p.2 := Nat.mul_pos hK₀ (Finset.prod_pos fun p hp => by
    have := (hSp p hp).2.2
    omega)
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ * ∏ p ∈ S, p.2 := ⟨_, rfl⟩
  rw [← hK] at hKpos
  have hdiv : ∀ p ∈ S, p.2 ∣ K := fun p hp => by
    rw [hK]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
  let idx : Fin S.card ≃ S := S.equivFin.symm
  have hp : ∀ i, (idx i).1 ∈ S := fun i => (idx i).2
  refine ⟨S.card, K, fun i => (idx i).1.1, fun i => (idx i).1.2, hKpos, ⟨_, hK⟩,
    fun i => ⟨(hSp _ (hp i)).1, (hSp _ (hp i)).2, hdiv _ (hp i)⟩, ?_⟩
  have hmf : ∀ i, IsUnitaryModularForm Γ K (fun Z => poincareEisensteinSeries Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) := fun i =>
    isModularForm_pow_weight_div (hE _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).1 (hdiv _ (hp i))
  have hbv : ∀ i, HasBoundaryValuesVariant (fun Z => poincareEisensteinSeries Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) := fun i =>
    hasBoundaryValues_pow (hBV Γ Λ n hA _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).1 _
  have hc' : 0 < (min c 1) ^ K := pow_pos (lt_min hc one_pos) K
  have hlow' : ∀ Z, IsNeg Z → ∃ i, (min c 1) ^ K ≤
      szF (fun Z => poincareEisensteinSeries Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)) K Z := by
    intro Z hZ
    obtain ⟨p, hpS, hle⟩ := hlow Z hZ
    refine ⟨S.equivFin ⟨p, hpS⟩, ?_⟩
    have e : idx (S.equivFin ⟨p, hpS⟩) = ⟨p, hpS⟩ := Equiv.symm_apply_apply _ _
    rw [e, size_pow_weight_div (hdiv p hpS)]
    have h0 : 0 ≤ min c 1 := (lt_min hc one_pos).le
    calc (min c 1) ^ K ≤ (min c 1) ^ (K / p.2) :=
          pow_le_pow_of_le_one h0 (min_le_right _ _) (Nat.div_le_self _ _)
      _ ≤ _ := pow_le_pow_left₀ h0 ((min_le_left _ _).trans hle) _
  refine ⟨hmf, ⟨Λ, hA.fg, hA.span, fun i => moderateGrowth_pow_weight_div (hE _ (hSp _ (hp i)).1 _ (hSp _ (hp i)).2).2
    (hdiv _ (hp i))⟩, hbv, fun Z hZ => ?_, fun g hg ζ δ hs => exists_not_tendsto_zero_at_boundary hA hmf hbv hc' hlow' hg hs,
    ⟨_, hc', fun Z hZ => hlow' Z hZ⟩⟩
  obtain ⟨i, hi⟩ := hlow' Z hZ
  refine ⟨i, fun h0 => ?_⟩
  have hz : ‖poincareEisensteinSeries Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)‖ = 0 := norm_eq_zero.2 h0
  have hi' : (min c 1) ^ K ≤ ‖poincareEisensteinSeries Γ (idx i).1.1 (idx i).1.2 Z ^ (K / (idx i).1.2)‖ ^ 2 * petF Z ^ K := hi
  rw [hz] at hi'
  have : (0 : ℝ) ^ 2 * petF Z ^ K = 0 := by simp
  linarith

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def dhL (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : ℝ :=
  ∏ w : InfinitePlace F, ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).det.re

def nuL (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) : ℝ := ‖planeFramePairing L Z‖ ^ 2 / (dhL L * petF Z)

theorem planeDet_unitary_mul (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) {γ : GL BlockIndex₅ F} (hγ : IsUni γ) : dhL (γ.val * L) = dhL L := by
  unfold dhL
  refine Finset.prod_congr rfl fun w _ => ?_
  have e1 : ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding =
      (L.map w.embedding)ᴴ * ((γ.val.map w.embedding)ᴴ * Sfm ℂ * γ.val.map w.embedding) *
        L.map w.embedding := by
    rw [Matrix.map_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, FrameStability.uni_place hγ w]

theorem sq_term (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) (h : dhL L * petF Z ≠ 0) :
    ‖planeFramePairing L Z‖ ^ 2 = dhL L * petF Z * nuL L Z := by
  unfold nuL; rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ h).symm

theorem stab_fac {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {σ : GL BlockIndex₅ F}
    (hσ : ∀ v, σ.val *ᵥ v ∈ spanL L ↔ v ∈ spanL L) : ∃ h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, σ.val * L = L * h := by
  have hm : ∀ j : Fin IwahoriModel.Rank.r, ∃ x : Fin IwahoriModel.Rank.r → F, L *ᵥ x = σ.val *ᵥ (L *ᵥ Pi.single j 1) := by
    intro j
    have := (hσ (L *ᵥ Pi.single j 1)).2 ⟨Pi.single j 1, rfl⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  choose x hx using hm
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext i j
  have := congrFun (hx j) i
  rw [Matrix.mulVec_mulVec] at this
  simp only [mulVec_single_one] at this
  simpa [mul_apply, mulVec, dotProduct, col] using this.symm

theorem cols_rmul (A Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    fromCols (A * h) Z = fromCols A Z * fromBlocks h 0 0 1 := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, one_apply]

theorem pair_rmul (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F) :
    planeFramePairing (L * h) Z = planeFramePairing L Z * ∏ w : InfinitePlace F, (h.map w.embedding).det := by
  simp only [planeFramePairing, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, cols_rmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem planeDet_mul_right (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) :
    dhL (L * h) = dhL L * ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ ^ 2 := by
  simp only [dhL, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  set m := (L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding
  set d := (h.map w.embedding).det
  have e1 : ((L * h).map w.embedding)ᴴ * Sfm ℂ * (L * h).map w.embedding =
      (h.map w.embedding)ᴴ * m * h.map w.embedding := by
    rw [Matrix.map_mul, conjTranspose_mul]
    simp only [m, Matrix.mul_assoc]
  rw [e1, det_mul, det_mul, det_conjTranspose]
  have e2 : star d * m.det * d = m.det * (d * (starRingEnd ℂ) d) := by
    rw [show star d = (starRingEnd ℂ) d from rfl]; ring
  rw [e2, Complex.mul_conj, Complex.mul_re, Complex.sq_norm]
  simp

theorem nu_stab {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {σ : GL BlockIndex₅ F} (hu : IsUni σ)
    (hσ : ∀ v, σ.val *ᵥ v ∈ spanL L ↔ v ∈ spanL L) (hd : dhL L ≠ 0) (Z : InfiniteFrame F) :
    ‖planeFramePairing (σ.val * L) Z‖ = ‖planeFramePairing L Z‖ := by
  obtain ⟨h, hh⟩ := stab_fac hσ
  have h1 := planeDet_unitary_mul L hu
  rw [hh, planeDet_mul_right] at h1
  have hc : ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ ^ 2 = 1 := by
    have := mul_left_cancel₀ hd (h1.trans (mul_one _).symm)
    exact this
  rw [hh, pair_rmul, norm_mul, norm_prod]
  have hx : (∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact hc
  have hn : 0 ≤ ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ :=
    Finset.prod_nonneg fun w _ => norm_nonneg _
  have : ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ = 1 := by
    nlinarith [sq_nonneg (∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ - 1)]
  rw [this, mul_one]

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]
open UnitaryCusps.SeriesNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def NuGe (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (Z : InfiniteFrame F), IsSemi L → 0 < dhL L → IsNeg Z → 1 ≤ nuL L Z
def RationalPlaneWeakApproximation (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ Z : InfiniteFrame F, IsNeg Z → ∀ ε : ℝ, 0 < ε → ∃ L, IsSemi L ∧ 0 < dhL L ∧ nuL L Z < 1 + ε
def PdI (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ Z : InfiniteFrame F, IsNeg Z → ∃ δ : ℝ, 0 < δ ∧
    ∀ L, IsSemi L → 0 < dhL L → ∀ γ ∈ Γ, nuL L Z < 1 + δ → nuL (γ.val * L) Z < 1 + δ → γ = 1
def PdS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ Z Z' : InfiniteFrame F, IsNeg Z → IsNeg Z' →
    (¬ ∃ γ ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ Z' = changeFrame₂ (actF γ.val Z) h) → ∃ δ : ℝ, 0 < δ ∧
    ∀ L, IsSemi L → 0 < dhL L → nuL L Z' < 1 + δ → ∀ γ ∈ Γ, 1 + δ ≤ nuL (γ.val * L) Z

def cosetOne (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : Γ ⧸ subspaceStabiliser Γ (spanL L) :=
  QuotientGroup.mk 1

theorem out_stab (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    (cosetOne Γ L).out ∈ subspaceStabiliser Γ (spanL L) := by
  have h : (QuotientGroup.mk (cosetOne Γ L).out : Γ ⧸ subspaceStabiliser Γ (spanL L)) = QuotientGroup.mk 1 :=
    QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.1 h
  simpa using h2

theorem term_one {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    (hd : dhL L ≠ 0) (Z : InfiniteFrame F) : ‖termA Γ L Z (cosetOne Γ L)‖ = ‖planeFramePairing L Z‖ :=
  nu_stab (hA.uni _ (cosetOne Γ L).out.2) (out_stab Γ L) hd Z

theorem term_sq {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    {Z : InfiniteFrame F} (h : dhL L * petF Z ≠ 0) (q : Γ ⧸ subspaceStabiliser Γ (spanL L)) :
    ‖termA Γ L Z q‖ ^ 2 = dhL L * petF Z * nuL (q.out.1.val * L) Z := by
  have hu := planeDet_unitary_mul L (hA.uni _ q.out.2)
  have := sq_term (q.out.1.val * L) Z (by rwa [hu])
  rw [hu] at this
  exact this

theorem out_ne {Γ : Subgroup (GL BlockIndex₅ F)} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {q : Γ ⧸ subspaceStabiliser Γ (spanL L)}
    (hq : q ≠ cosetOne Γ L) : q.out.1 ≠ 1 := by
  intro h
  apply hq
  have h1 : q.out = 1 := Subtype.ext h
  have h2 : (QuotientGroup.mk q.out : Γ ⧸ subspaceStabiliser Γ (spanL L)) = q := QuotientGroup.out_eq' _
  rw [← h2, h1]; rfl

theorem uniq {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F}
    {Z : InfiniteFrame F} (hZ : IsNeg Z) (hL : IsSemi L) (hd : 0 < dhL L) {δ : ℝ} (hlt : nuL L Z < 1 + δ)
    (hP : ∀ L, IsSemi L → 0 < dhL L → ∀ γ ∈ Γ, nuL L Z < 1 + δ → nuL (γ.val * L) Z < 1 + δ → γ = 1)
    (q : Γ ⧸ subspaceStabiliser Γ (spanL L)) (hq : q ≠ cosetOne Γ L) :
    ‖termA Γ L Z (cosetOne Γ L)‖ < ‖termA Γ L Z q‖ := by
  have hp := peterssonFactor_pos_of_neg_frame hZ
  have hne : dhL L * petF Z ≠ 0 := (mul_pos hd hp).ne'
  have h1 : nuL L Z < nuL (q.out.1.val * L) Z := by
    by_contra h
    exact out_ne hq (hP L hL hd _ q.out.2 hlt (lt_of_le_of_lt (not_lt.1 h) hlt))
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [term_one hA hd.ne', term_sq hA hne, sq_term L Z hne]
  exact mul_lt_mul_of_pos_left h1 (mul_pos hd hp)

theorem geoI_of (h1 : NuGe F) (h2 : RationalPlaneWeakApproximation F) (h3 : PdI F) (h4 : PdS F) : InteriorGeometry F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨δ, hδ, hP⟩ := h3 Γ Λ n hA Z hZ
  refine ⟨?_, fun Z' hZ' hne => ?_⟩
  · obtain ⟨L, hL, hd, hlt⟩ := h2 Z hZ δ hδ
    exact ⟨L, hL, cosetOne Γ L, uniq hA hZ hL hd hlt hP⟩
  obtain ⟨δ', hδ', hP'⟩ := h3 Γ Λ n hA Z' hZ'
  obtain ⟨d, hdp, hS⟩ := h4 Γ Λ n hA Z Z' hZ hZ' hne
  set ε : ℝ := min d 1 / 3 with hε
  have hε0 : 0 < ε := div_pos (lt_min hdp one_pos) (by norm_num)
  have hε1 : ε ≤ d / 3 := by have := min_le_left d 1; rw [hε]; linarith
  have hε2 : ε ≤ 1 / 3 := by have := min_le_right d 1; rw [hε]; linarith
  obtain ⟨L, hL, hd, hlt⟩ := h2 Z hZ (min δ ε) (lt_min hδ hε0)
  obtain ⟨L', hL', hd', hlt'⟩ := h2 Z' hZ' (min δ' ε) (lt_min hδ' hε0)
  have a1 : nuL L Z < 1 + δ := lt_of_lt_of_le hlt (by have := min_le_left δ ε; linarith)
  have a2 : nuL L Z < 1 + ε := lt_of_lt_of_le hlt (by have := min_le_right δ ε; linarith)
  have b1 : nuL L' Z' < 1 + δ' := lt_of_lt_of_le hlt' (by have := min_le_left δ' ε; linarith)
  have b2 : nuL L' Z' < 1 + ε := lt_of_lt_of_le hlt' (by have := min_le_right δ' ε; linarith)
  have hp := peterssonFactor_pos_of_neg_frame hZ
  have hp' := peterssonFactor_pos_of_neg_frame hZ'
  set s : ℝ := Real.sqrt (petF Z * (1 + ε) / petF Z') with hs
  have hpos : 0 < petF Z * (1 + ε) / petF Z' := div_pos (mul_pos hp (by linarith)) hp'
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 * petF Z' = petF Z * (1 + ε) := by
    rw [hs, Real.sq_sqrt hpos.le]; field_simp
  refine ⟨L, L', hL, hL', cosetOne Γ L, cosetOne Γ L', s, hs0, uniq hA hZ hL hd a1 hP,
    uniq hA hZ' hL' hd' b1 hP', fun q => ?_, fun p => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hs0.le (norm_nonneg _)) ?_
    have hne : dhL L * petF Z ≠ 0 := (mul_pos hd hp).ne'
    have hne' : dhL L * petF Z' ≠ 0 := (mul_pos hd hp').ne'
    have hu := planeDet_unitary_mul L (hA.uni _ q.out.2)
    have hge := h1 _ Z' (semi_act hL (hA.uni _ q.out.2)) (by rw [hu]; exact hd) hZ'
    rw [term_one hA hd.ne', mul_pow, term_sq hA hne', sq_term L Z hne]
    have e : s ^ 2 * (dhL L * petF Z' * nuL (q.out.1.val * L) Z') =
        dhL L * petF Z * ((1 + ε) * nuL (q.out.1.val * L) Z') := by
      calc _ = dhL L * (s ^ 2 * petF Z') * nuL (q.out.1.val * L) Z' := by ring
        _ = _ := by rw [hs2]; ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos hd hp)
    nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have hne : dhL L' * petF Z ≠ 0 := (mul_pos hd' hp).ne'
    have hne' : dhL L' * petF Z' ≠ 0 := (mul_pos hd' hp').ne'
    have hge := hS L' hL' hd' (by linarith) _ p.out.2
    rw [mul_pow, term_one hA hd'.ne', term_sq hA hne, sq_term L' Z' hne']
    have e : s ^ 2 * (dhL L' * petF Z' * nuL L' Z') =
        dhL L' * petF Z * ((1 + ε) * nuL L' Z') := by
      calc _ = dhL L' * (s ^ 2 * petF Z') * nuL L' Z' := by ring
        _ = _ := by rw [hs2]; ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos hd' hp)
    have : (1 + ε) * nuL L' Z' < (1 + ε) * (1 + ε) :=
      mul_lt_mul_of_pos_left b2 (by linarith)
    nlinarith

end UnitaryCusps.InteriorPlaneRigidity
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.InteriorPlaneRigidity
variable [IwahoriModel.Rank]

structure IsOrthonormalSplitting (p z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : Prop where
  pp : pᴴ * Sfm ℂ * p = 1
  normEqNegOne : zᴴ * Sfm ℂ * z = -1
  pz : pᴴ * Sfm ℂ * z = 0

theorem hermitian_splitForm_conjTranspose₂ : (Sfm ℂ)ᴴ = Sfm ℂ := by
  ext (i | i) (j | j) <;> simp [Sfm, one_apply, eq_comm]

theorem splitForm_mul_fromRows₂ (c d : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Sfm ℂ * fromRows c d = fromRows d c := by
  ext (i | i) j <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]

theorem form_rows (a b c d : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (fromRows a b)ᴴ * Sfm ℂ * fromRows c d = aᴴ * d + bᴴ * c := by
  rw [Matrix.mul_assoc, splitForm_mul_fromRows₂]
  ext i j
  simp [mul_apply, Fintype.sum_sum_type]

theorem form_mul (x y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (b c : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    (x * b)ᴴ * Sfm ℂ * (y * c) = bᴴ * (xᴴ * Sfm ℂ * y) * c := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem pos_factor {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) :
    ∃ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ, Q = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  exact ⟨B, hB⟩

theorem low_det {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (z.toRows₂).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hz2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hz.dotProduct_mulVec_pos hv
  have e : z = fromRows z.toRows₁ z.toRows₂ := (fromRows_toRows z).symm
  have h2 : (zᴴ * Sfm ℂ * z) *ᵥ v = (z.toRows₂)ᴴ *ᵥ (z.toRows₁ *ᵥ v) := by
    conv_lhs => rw [e, form_rows]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz2, mulVec_zero, zero_add]
  rw [Matrix.neg_mulVec, h2, dotProduct_neg, Matrix.dotProduct_mulVec, ← star_mulVec] at h1
  rw [hz2] at h1
  simp at h1

theorem adapt {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ (p : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (k : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ), k.det ≠ 0 ∧ IsOrthonormalSplitting p (z * k) := by
  set z₁ := z.toRows₁
  set z₂ := z.toRows₂
  have hd : z₂.det ≠ 0 := low_det hz
  have hu : IsUnit z₂.det := isUnit_iff_ne_zero.mpr hd
  set ζ := z₁ * z₂⁻¹ with hζ
  have e1 : z * z₂⁻¹ = fromRows ζ 1 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul, Matrix.mul_nonsing_inv _ hu]
  have hinj : Function.Injective (z₂⁻¹).mulVec := by
    intro a b hab
    have := congrArg (fun x => z₂ *ᵥ x) hab
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at this
    exact this
  have hQ : (-(ζ + ζᴴ)).PosDef := by
    have := hz.conjTranspose_mul_mul_same hinj
    have e2 : (z₂⁻¹)ᴴ * (-(zᴴ * Sfm ℂ * z)) * z₂⁻¹ = -(ζ + ζᴴ) := by
      have : (z₂⁻¹)ᴴ * (zᴴ * Sfm ℂ * z) * z₂⁻¹ = ζᴴ * 1 + 1ᴴ * ζ := by
        rw [← form_rows, ← e1, form_mul]
      rw [Matrix.mul_neg, Matrix.neg_mul, this]
      simp [add_comm]
    rwa [e2] at this
  obtain ⟨B, hB⟩ := pos_factor hQ
  have hBd : B.det ≠ 0 := by
    intro h0
    have := hQ.det_pos
    rw [hB, det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBd
  have e3 : (B⁻¹)ᴴ * Bᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hBu, conjTranspose_one]
  have e4 : (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, e3, Matrix.one_mul, Matrix.mul_nonsing_inv _ hBu]
  refine ⟨fromRows (-ζᴴ) 1 * B⁻¹, z₂⁻¹ * B⁻¹, ?_, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero (by simpa [Matrix.det_nonsing_inv] using hd) (by simpa [Matrix.det_nonsing_inv] using hBd)
  have e5 : z * (z₂⁻¹ * B⁻¹) = fromRows ζ 1 * B⁻¹ := by rw [← Matrix.mul_assoc, e1]
  rw [e5]
  refine ⟨?_, ?_, ?_⟩
  · rw [form_mul, form_rows]
    have : (-ζᴴ)ᴴ * 1 + 1ᴴ * (-ζᴴ) = Bᴴ * B := by
      rw [← hB]; simp [add_comm, neg_add_rev]
    rw [this, e4]
  · rw [form_mul, form_rows]
    have : ζᴴ * 1 + 1ᴴ * ζ = -(Bᴴ * B) := by
      rw [← hB]; simp [add_comm]
    rw [this, Matrix.mul_neg, Matrix.neg_mul, e4]
  · rw [form_mul, form_rows]
    have : (-ζᴴ)ᴴ * 1 + 1ᴴ * ζ = 0 := by simp
    rw [this]; simp

end UnitaryCusps.InteriorPlaneRigidity
end
end
