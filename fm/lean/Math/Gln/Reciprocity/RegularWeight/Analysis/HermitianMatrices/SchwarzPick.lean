import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.InteriorSummability
section
set_option linter.unusedSectionVars false
open Metric Set
noncomputable section
namespace UnitaryCusps.DiscMajorantBound
variable [IwahoriModel.Rank]

def reflectHorizontalLine (c : ℝ) (w : ℂ) : ℂ := ⟨w.re, 2 * c - w.im⟩

theorem normId (a p : ℂ) : ‖a + (starRingEnd ℂ) p‖ ^ 2 - ‖a - p‖ ^ 2 = 4 * a.re * p.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem sqRefl (c : ℝ) (u w : ℂ) :
    ‖u - reflectHorizontalLine c w‖ ^ 2 = (u.re - w.re) ^ 2 + (u.im + w.im - 2 * c) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reflectHorizontalLine]
  ring

theorem sqDiff (c : ℝ) (u w : ℂ) :
    ‖u - reflectHorizontalLine c w‖ ^ 2 - ‖u - w‖ ^ 2 = 4 * (u.im - c) * (w.im - c) := by
  rw [sqRefl, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem imInv {y : ℝ} (hy : 0 < y) {t : ℂ} (ht : ‖t‖ < 1) :
    y < (((2 * y : ℝ) * Complex.I : ℂ) / (1 - t)).im := by
  have h1 : t.re ^ 2 + t.im ^ 2 < 1 := by
    have : ‖t‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hs : 0 < Complex.normSq (1 - t) := by
    rw [Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg t.im, sq_nonneg t.re]
  rw [Complex.div_im]
  have e : Complex.normSq (1 - t) = (1 - t.re) ^ 2 + t.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  simp
  rw [lt_div_iff₀ hs, e]
  nlinarith

theorem schwarzPick_halfPlane_re_pos {f : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hp : ∀ u, c < u.im → 0 < (f u).re) {w u : ℂ} (hw : c < w.im) (hu : c < u.im) :
    ‖f u - f w‖ * ‖u - reflectHorizontalLine c w‖ ≤ ‖u - w‖ * ‖f u + (starRingEnd ℂ) (f w)‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = w.im - c := ⟨_, rfl⟩
  have hy0 : 0 < y := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = ((2 * y : ℝ) * Complex.I : ℂ) := ⟨_, rfl⟩
  have hkw : reflectHorizontalLine c w + k = w := by
    apply Complex.ext
    · simp [reflectHorizontalLine, hk]
    · simp [reflectHorizontalLine, hk, hy]; ring
  have hk0 : k ≠ 0 := by
    rw [hk]
    simp
    exact hy0.ne'
  let φ : ℂ → ℂ := fun t => reflectHorizontalLine c w + k / (1 - t)
  have him : ∀ t : ℂ, ‖t‖ < 1 → c < (φ t).im := by
    intro t ht
    have := imInv hy0 ht
    simp only [φ, Complex.add_im, hk]
    have e : (reflectHorizontalLine c w).im = 2 * c - w.im := rfl
    rw [e]
    linarith
  have h1t : ∀ t : ℂ, ‖t‖ < 1 → 1 - t ≠ 0 := by
    intro t ht h
    have : t = 1 := by linear_combination -h
    simp [this] at ht
  obtain ⟨p, hpe⟩ : ∃ p, p = f w := ⟨_, rfl⟩
  have hpp : 0 < p.re := hpe ▸ hp w hw
  let G : ℂ → ℂ := fun t => (f (φ t) - p) / (f (φ t) + (starRingEnd ℂ) p)
  have hden : ∀ t : ℂ, ‖t‖ < 1 → f (φ t) + (starRingEnd ℂ) p ≠ 0 := by
    intro t ht h
    have := congrArg Complex.re h
    simp at this
    have := hp _ (him t ht)
    linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro t ht
    have ht' : ‖t‖ < 1 := by simpa using ht
    have : DifferentiableAt ℂ φ t := by
      have h2 := h1t t ht'
      simp only [φ]
      fun_prop (disch := exact h2)
    exact this.differentiableWithinAt
  have hfφ : DifferentiableOn ℂ (fun t => f (φ t)) (ball 0 1) :=
    hf.comp hφd (fun t ht => him t (by simpa using ht))
  have hd : DifferentiableOn ℂ G (ball 0 1) := by
    apply DifferentiableOn.div
    · exact hfφ.sub (differentiableOn_const _)
    · exact hfφ.add (differentiableOn_const _)
    · exact fun t ht => hden t (by simpa using ht)
  have hm : MapsTo G (ball 0 1) (closedBall 0 1) := by
    intro t ht
    have ht' : ‖t‖ < 1 := by simpa using ht
    have h3 := normId (f (φ t)) p
    have h4 := hp _ (him t ht')
    have h5 : ‖f (φ t) - p‖ ≤ ‖f (φ t) + (starRingEnd ℂ) p‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      nlinarith [mul_pos h4 hpp]
    simp only [mem_closedBall_zero_iff, G, norm_div]
    exact div_le_one_of_le₀ h5 (norm_nonneg _)
  have h0 : G 0 = 0 := by
    have : φ 0 = w := by simp [φ, hkw]
    simp [G, this, hpe]
  have hsq := sqDiff c u w
  have hpos : 0 < 4 * (u.im - c) * (w.im - c) := by
    have := sub_pos.2 hu
    have := sub_pos.2 hw
    positivity
  have hlt : ‖u - w‖ < ‖u - reflectHorizontalLine c w‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    linarith
  have hub : u - reflectHorizontalLine c w ≠ 0 := by
    intro h
    rw [h] at hlt
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  obtain ⟨t, htd⟩ : ∃ t, t = (u - w) / (u - reflectHorizontalLine c w) := ⟨_, rfl⟩
  have ht : ‖t‖ < 1 := by
    rw [htd, norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
    exact hlt
  have hφ : φ t = u := by
    have e1 : 1 - t = k / (u - reflectHorizontalLine c w) := by
      have e0 : u - w = (u - reflectHorizontalLine c w) - k := by linear_combination hkw
      rw [htd, e0, sub_div, div_self hub]
      ring
    simp only [φ]
    rw [e1, div_div_cancel₀ hk0]
    ring
  have hS := Complex.norm_le_norm_of_mapsTo_ball hd hm h0 ht
  have hD := hden t ht
  simp only [G, hφ] at hS hD
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hD), htd, norm_div, div_mul_eq_mul_div,
    le_div_iff₀ (norm_pos_iff.2 hub)] at hS
  rw [← hpe]
  exact hS

theorem schwarzPick_halfPlane_bound {f : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f {u | c < u.im})
    (hp : ∀ u, c < u.im → 0 < (f u).re) {w u : ℂ} (h1 : c + 1 ≤ w.im) (h2 : w.im ≤ u.im)
    (h3 : |u.re - w.re| ≤ 1) :
    (f w).re ≤ 5 * (u.im - c) * (f u).re ∧ ‖f u‖ ≤ 6 * (u.im - c) * ‖f w‖ := by
  have hw : c < w.im := by linarith
  have hu : c < u.im := by linarith
  have hS := schwarzPick_halfPlane_re_pos hf hp hw hu
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = w.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y₀ := by linarith
  have hyy : y₀ ≤ y := by linarith
  have hR := hp u hu
  have hP := hp w hw
  obtain ⟨F, hF⟩ : ∃ F, F = f u := ⟨_, rfl⟩
  obtain ⟨p, hpe⟩ : ∃ p, p = f w := ⟨_, rfl⟩
  rw [← hF, ← hpe] at hS
  rw [← hF, ← hpe, ← hy]
  rw [← hF] at hR
  rw [← hpe] at hP
  have hN := normId F p
  have hD := sqDiff c u w
  have hB := sqRefl c u w
  rw [← hy, ← hy₀] at hD
  have hd2 : (u.re - w.re) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := abs_nonneg (u.re - w.re)
    nlinarith
  have hb5 : ‖u - reflectHorizontalLine c w‖ ^ 2 ≤ 5 * y ^ 2 := by
    rw [hB]
    have : u.im + w.im - 2 * c = y + y₀ := by rw [hy, hy₀]; ring
    rw [this]
    nlinarith
  have hS2 : ‖F - p‖ ^ 2 * ‖u - reflectHorizontalLine c w‖ ^ 2 ≤ ‖u - w‖ ^ 2 * ‖F + (starRingEnd ℂ) p‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  obtain ⟨B, hBd⟩ : ∃ B, B = ‖F + (starRingEnd ℂ) p‖ := ⟨_, rfl⟩
  rw [← hBd] at hS2 hN
  have hB0 : 0 ≤ B := hBd ▸ norm_nonneg _
  have hy0 : 0 < y := by linarith
  have hk : y * y₀ * B ^ 2 ≤ ‖u - reflectHorizontalLine c w‖ ^ 2 * (F.re * p.re) := by nlinarith
  have hk2 : y * y₀ * B ^ 2 ≤ 5 * y ^ 2 * (F.re * p.re) :=
    hk.trans (mul_le_mul_of_nonneg_right hb5 (mul_pos hR hP).le)
  have hk3 : B ^ 2 ≤ 5 * y * (F.re * p.re) := by
    have e : y * (y₀ * B ^ 2) ≤ y * (5 * y * (F.re * p.re)) := by nlinarith
    have := le_of_mul_le_mul_left e hy0
    nlinarith [sq_nonneg B]
  have hreB : F.re + p.re ≤ B := by
    have := Complex.re_le_norm (F + (starRingEnd ℂ) p)
    simpa [hBd] using this
  constructor
  · have h5 : p.re * p.re ≤ 5 * y * F.re * p.re := by nlinarith
    exact le_of_mul_le_mul_right h5 hP
  · have h6 : B ≤ 5 * y * p.re := by
      have hBpos : 0 < B := by linarith
      have : B * B ≤ (5 * y * p.re) * B := by nlinarith [mul_pos hy0 hP]
      exact le_of_mul_le_mul_right this hBpos
    have h7 : ‖F‖ ≤ B + ‖p‖ := by
      have e : F = (F + (starRingEnd ℂ) p) - (starRingEnd ℂ) p := by ring
      calc ‖F‖ = ‖(F + (starRingEnd ℂ) p) - (starRingEnd ℂ) p‖ := by rw [← e]
        _ ≤ ‖F + (starRingEnd ℂ) p‖ + ‖(starRingEnd ℂ) p‖ := norm_sub_le _ _
        _ = B + ‖p‖ := by rw [hBd, Complex.norm_conj]
    have h8 := Complex.re_le_norm p
    have hy1' : 1 ≤ y := by linarith
    nlinarith [norm_nonneg p]
end UnitaryCusps.DiscMajorantBound
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.DiscMajorantBound
variable [IwahoriModel.Rank]

theorem differentiableOn_det_of_entries {A : ℂ → RankSquareMatrix} {H : Set ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun u => A u i j) H) :
    DifferentiableOn ℂ (fun u => (A u).det) H := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (DifferentiableOn.fun_finsetProd fun i _ => hA _ _).const_mul _

theorem differentiableOn_normalForm_entry {Z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {H : Set ℂ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) H)
    (hu : ∀ u ∈ H, IsUnit (Z u).toRows₂.det) (i j : Fin IwahoriModel.Rank.r) :
    DifferentiableOn ℂ (fun u => frameNormalForm₂ (Z u) i j) H := by
  have hdet : DifferentiableOn ℂ (fun u => (Z u).toRows₂.det) H :=
    differentiableOn_det_of_entries fun a b => hd (Sum.inr a) b
  have hinv : ∀ k l, DifferentiableOn ℂ (fun u => ((Z u).toRows₂)⁻¹ k l) H := by
    intro k l
    have hadj : DifferentiableOn ℂ (fun u => ((Z u).toRows₂).adjugate k l) H := by
      simp only [adjugate_apply]
      refine differentiableOn_det_of_entries fun a b => ?_
      simp only [updateRow_apply]
      split_ifs
      · exact differentiableOn_const _
      · exact hd (Sum.inr a) b
    have e : ∀ u ∈ H, ((Z u).toRows₂)⁻¹ k l = ((Z u).toRows₂).adjugate k l / (Z u).toRows₂.det := by
      intro u hU
      rw [inv_def, Ring.inverse_eq_inv']
      simp [div_eq_inv_mul]
    refine DifferentiableOn.congr (hadj.div hdet fun u hU => (hu u hU).ne_zero) e
  have e : ∀ u, frameNormalForm₂ (Z u) i j = ∑ k, Z u (Sum.inl i) k * ((Z u).toRows₂)⁻¹ k j := fun u => rfl
  simp only [e]
  exact DifferentiableOn.fun_sum fun k _ => (hd _ _).fun_mul (hinv _ _)

theorem hq_diff {ζ : ℂ → RankSquareMatrix} {H : Set ℂ} (hd : ∀ i j, DifferentiableOn ℂ (fun u => ζ u i j) H)
    (x : RankVector) : DifferentiableOn ℂ (fun u => hq (ζ u) x) H := by
  simp only [hq, dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).fun_mul
    (DifferentiableOn.fun_sum fun k _ => (hd _ _).fun_mul (differentiableOn_const _))

theorem localBd {Z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {c : ℝ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) {u | c < u.im})
    (hn : ∀ u, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef) {w : ℂ} (hw : c + 1 ≤ w.im) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 → ∀ v : BlockIndex₅ → ℂ,
      majorantNormSq (Z u) v ≤ D * (u.im - c) ^ 3 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ D * (u.im - c) ^ 3 * majorantNormSq (Z u) v := by
  have hw0 : c < w.im := by linarith
  have hun : ∀ u ∈ {u : ℂ | c < u.im}, IsUnit (Z u).toRows₂.det := fun u hU => det_unit _ (hn u hU)
  have hζ := differentiableOn_normalForm_entry hd hun
  have hpos : ∀ u, c < u.im → (negTwiceRealPart (frameNormalForm₂ (Z u))).PosDef := fun u hU => negTwiceRealPart_frameNormalForm_posDef _ (hn u hU)
  have hsc : ∀ x : RankVector, x ≠ 0 → ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 →
      qf (negTwiceRealPart (frameNormalForm₂ (Z w))) x ≤ 5 * (u.im - c) * qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x ∧
      ‖hq (frameNormalForm₂ (Z u)) x‖ ≤ 6 * (u.im - c) * ‖hq (frameNormalForm₂ (Z w)) x‖ := by
    intro x hx u h2 h3
    have hf : DifferentiableOn ℂ (fun u => -hq (frameNormalForm₂ (Z u)) x) {u | c < u.im} :=
      (hq_diff hζ x).neg
    have hp : ∀ u, c < u.im → 0 < (-hq (frameNormalForm₂ (Z u)) x).re := by
      intro u hU
      have h := (hpos u hU).re_dotProduct_pos hx
      have e : qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x = -2 * (hq (frameNormalForm₂ (Z u)) x).re := quadForm_negTwiceRealPart _ _
      have h' : 0 < qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x := h
      rw [Complex.neg_re]
      linarith
    obtain ⟨s1, s2⟩ := schwarzPick_halfPlane_bound hf hp hw h2 h3
    simp only [norm_neg, Complex.neg_re] at s1 s2
    refine ⟨?_, s2⟩
    rw [quadForm_negTwiceRealPart, quadForm_negTwiceRealPart]
    linarith
  obtain ⟨K, hK0, hK⟩ := posLow _ (hpos w hw0)
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, ∑ j, sQ (frameNormalForm₂ (Z w)) i j := ⟨_, rfl⟩
  have hsn : ∀ i j, 0 ≤ sQ (frameNormalForm₂ (Z w)) i j := fun i j => by unfold sQ; positivity
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hsn i j
  have hTij : ∀ i j, sQ (frameNormalForm₂ (Z w)) i j ≤ T := fun i j => by
    rw [hT]
    calc _ ≤ ∑ j, sQ (frameNormalForm₂ (Z w)) i j :=
          Finset.single_le_sum (f := fun j => sQ (frameNormalForm₂ (Z w)) i j) (fun j _ => hsn i j) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, sQ (frameNormalForm₂ (Z w)) i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hsn i j) (Finset.mem_univ i)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + 6 * T + 5 * K := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hR4 : 1 ≤ rr ^ 4 := one_le_pow₀ one_le_rank_real
  refine ⟨76 * rr ^ 4 * B ^ 3, ?_, fun u h2 h3 v => ?_⟩
  · have : 1 ≤ B ^ 3 := one_le_pow₀ hB1
    have h5 : 1 ≤ rr ^ 4 * B ^ 3 := one_le_mul_of_one_le_of_one_le hR4 this
    linarith
  have hu0 : c < u.im := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hL1 : 1 ≤ B * y := one_le_mul_of_one_le_of_one_le hB1 hy1
  have hz : ∀ i j, ‖frameNormalForm₂ (Z u) i j‖ ≤ B * y := by
    intro i j
    refine (polar _ i j).trans ?_
    have t : ∀ x : RankVector, ‖hq (frameNormalForm₂ (Z u)) x‖ ≤ 6 * y * ‖hq (frameNormalForm₂ (Z w)) x‖ := fun x => by
      by_cases hx : x = 0
      · simp [hx, hq]
      rw [hy]
      exact (hsc x hx u h2 h3).2
    have t1 : sQ (frameNormalForm₂ (Z u)) i j ≤ 6 * y * sQ (frameNormalForm₂ (Z w)) i j := by
      unfold sQ
      linarith [t (eB i), t (eB j), t (eB i + eB j), t (eB i + Complex.I • eB j)]
    have t2 : 6 * y * sQ (frameNormalForm₂ (Z w)) i j ≤ 6 * y * T := by
      have := hTij i j
      gcongr
    have : 6 * y * T ≤ B * y := by
      rw [hB]
      nlinarith [mul_pos hK0 (by linarith : (0 : ℝ) < y)]
    linarith
  have hq' : ∀ x, ‖x‖ ^ 2 ≤ B * y * qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, qf, rd]
    have h1 := hK x
    have h2' := (hsc x hx u h2 h3).1
    rw [← hy] at h2'
    have hq0 : 0 < qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x := (hpos u hu0).re_dotProduct_pos hx
    have h3' : K * qf (negTwiceRealPart (frameNormalForm₂ (Z w))) x ≤ K * (5 * y * qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x) := by gcongr
    have h4 : 5 * K ≤ B := by rw [hB]; linarith
    have h5 : 5 * K * (y * qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x) ≤ B * (y * qf (negTwiceRealPart (frameNormalForm₂ (Z u))) x) := by
      gcongr
    nlinarith
  have hdec := frm_dec (Z u) (hun u hu0)
  have hmaj : majorantNormSq (Z u) v = majorantNormSq (frm (frameNormalForm₂ (Z u))) v := by
    conv_lhs => rw [← hdec]
    exact majorantNormSq_mul_of_isUnit _ _ (hun u hu0) v
  have := majorant_two_sided_bound (frameNormalForm₂ (Z u)) (B * y) hL1 (hpos u hu0) hz hq' v
  rw [hmaj, ← hy]
  have e : 76 * rr ^ 4 * (B * y) ^ 3 = 76 * rr ^ 4 * B ^ 3 * y ^ 3 := by ring
  rwa [e] at this

theorem placeCmp {Z : ℂ → Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} {c : ℝ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun u => Z u i j) {u | c < u.im})
    (hn : ∀ u, c < u.im → (-((Z u)ᴴ * Sfm ℂ * Z u)).PosDef) {w : ℂ} (hw : c + 1 ≤ w.im) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ u : ℂ, w.im ≤ u.im → |u.re - w.re| ≤ 1 → ∀ v : BlockIndex₅ → ℂ,
      0 ≤ majorantNormSq (Z u) v ∧ 0 ≤ majorantNormSq (Z w) v ∧ majorantNormSq (Z u) v ≤ E * (u.im - c) ^ 3 * majorantNormSq (Z w) v ∧
        majorantNormSq (Z w) v ≤ E * (u.im - c) ^ 3 * majorantNormSq (Z u) v := by
  obtain ⟨D, hD1, hD⟩ := localBd hd hn hw
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = w.im - c := ⟨_, rfl⟩
  have hy₁ : 1 ≤ y₀ := by linarith
  have hy₃ : 1 ≤ y₀ ^ 3 := one_le_pow₀ hy₁
  refine ⟨D * D * y₀ ^ 3, ?_, fun u h2 h3 v => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hD1) hy₃
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  obtain ⟨a1, a2⟩ := hD u h2 h3 v
  obtain ⟨b1, b2⟩ := hD w le_rfl (by simp) v
  rw [← hy] at a1 a2 ⊢
  rw [← hy₀] at b1 b2
  have hP : 0 < D * y ^ 3 := by positivity
  have hP₀ : 0 < D * y₀ ^ 3 := by positivity
  have m1 : 0 ≤ majorantNormSq (Z u) v := (mul_nonneg_iff_of_pos_left hP).1 ((sq_nonneg _).trans a2)
  have m2 : 0 ≤ majorantNormSq (Z w) v := (mul_nonneg_iff_of_pos_left hP₀).1 ((sq_nonneg _).trans b2)
  refine ⟨m1, m2, ?_, ?_⟩
  · calc majorantNormSq (Z u) v ≤ D * y ^ 3 * ‖v‖ ^ 2 := a1
      _ ≤ D * y ^ 3 * (D * y₀ ^ 3 * majorantNormSq (Z w) v) := by gcongr
      _ = _ := by ring
  · calc majorantNormSq (Z w) v ≤ D * y₀ ^ 3 * ‖v‖ ^ 2 := b1
      _ ≤ D * y₀ ^ 3 * (D * y ^ 3 * majorantNormSq (Z u) v) := by gcongr
      _ = _ := by ring

section Entries
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F]

def frameEntryCLM (w : InfinitePlace F) (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r) : InfiniteFrame F →L[ℂ] ℂ :=
  { toFun := fun Z => Z w i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

theorem differentiableOn_frame_entry {Zf : ℂ → InfiniteFrame F} {s : Set ℂ} (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (i : BlockIndex₅) (j : Fin IwahoriModel.Rank.r) : DifferentiableOn ℂ (fun u => Zf u w i j) s := by
  intro u hu
  exact ((frameEntryCLM w i j).differentiableAt).comp_differentiableWithinAt u (h u hu)
end Entries

end UnitaryCusps.DiscMajorantBound

namespace UnitaryCusps
variable [IwahoriModel.Rank]

theorem majorant_polynomial_growth_along_disc (F : Type) [Field F] [NumberField F] [IsCMField F] : DiscMajorantPolynomialGrowth F := by
  refine ⟨3 * Fintype.card (InfinitePlace F), fun Zf c hd hn u₀ hu₀ => ?_⟩
  have hp := fun pl : InfinitePlace F => DiscMajorantBound.placeCmp (Z := fun u => Zf u pl) (c := c)
    (fun i j => DiscMajorantBound.differentiableOn_frame_entry hd pl i j) (fun u hu => hn u hu pl) hu₀
  choose E hE1 hE using hp
  have hC : 0 < ∏ pl, E pl := Finset.prod_pos fun pl _ => by linarith [hE1 pl]
  refine ⟨∏ pl, E pl, hC, fun u h2 h3 v => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = u.im - c := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have key : ∀ m m₀ : InfinitePlace F → ℝ, (∀ pl, 0 ≤ m pl) →
      (∀ pl, m pl ≤ E pl * y ^ 3 * m₀ pl) →
      ∏ pl, m pl ≤ (∏ pl, E pl) * y ^ (3 * Fintype.card (InfinitePlace F)) * ∏ pl, m₀ pl := by
    intro m m₀ h0 h1
    calc ∏ pl, m pl ≤ ∏ pl, E pl * y ^ 3 * m₀ pl :=
          Finset.prod_le_prod₀ (fun pl _ => h0 pl) (fun pl _ => h1 pl)
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, pow_mul,
            Finset.card_univ]
  have hE' := fun pl => hE pl u h2 h3 fun i => pl.embedding (v i)
  rw [← hy]
  simp only [← hy] at hE'
  have up := key (fun pl => majorantNormSq (Zf u pl) fun i => pl.embedding (v i))
    (fun pl => majorantNormSq (Zf u₀ pl) fun i => pl.embedding (v i))
    (fun pl => (hE' pl).1) (fun pl => (hE' pl).2.2.1)
  have lo := key (fun pl => majorantNormSq (Zf u₀ pl) fun i => pl.embedding (v i))
    (fun pl => majorantNormSq (Zf u pl) fun i => pl.embedding (v i))
    (fun pl => (hE' pl).2.1) (fun pl => (hE' pl).2.2.2)
  refine ⟨?_, up⟩
  have hP : 0 < (∏ pl, E pl) * y ^ (3 * Fintype.card (InfinitePlace F)) := by positivity
  rw [_root_.zpow_neg, zpow_natCast, ← mul_inv, inv_mul_le_iff₀ hP]
  exact lo
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_inv {a : GL BlockIndex₅ F} (ha : IsUni a) : IsUni a⁻¹ := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  change ((a⁻¹).val.map (cmConjugation F))ᵀ * Sfm F * (a⁻¹).val = Sfm F
  have h1 : (a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have h2 : a.val * a⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  calc _ = (a⁻¹.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * a⁻¹.val := by rw [ha']
    _ = ((a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ) * Sfm F * (a.val * a⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem uni_mul {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConjugation F))ᵀ * Sfm F * b.val = Sfm F := hb
  show ((a * b).val.map (cmConjugation F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, transpose_mul]
  calc (b.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ * Sfm F * (a.val * b.val) =
      (b.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']

def cjG (g : GL BlockIndex₅ F) (Γ : Subgroup (GL BlockIndex₅ F)) : Subgroup (GL BlockIndex₅ F) :=
  Γ.map (MulAut.conj g⁻¹).toMonoidHom

def ginv (g : GL BlockIndex₅ F) : (BlockIndex₅ → F) →ₗ[𝓞 F] (BlockIndex₅ → F) := (g⁻¹.val.mulVecLin).restrictScalars (𝓞 F)

theorem inverseAction_apply (g : GL BlockIndex₅ F) (v : BlockIndex₅ → F) : ginv g v = g⁻¹.val *ᵥ v := rfl

def cjL (g : GL BlockIndex₅ F) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) : Submodule (𝓞 F) (BlockIndex₅ → F) := Λ.map (ginv g)

theorem conj_mem_conjSubgroup₂ {g γ : GL BlockIndex₅ F} {Γ : Subgroup (GL BlockIndex₅ F)} (h : γ ∈ Γ) : g⁻¹ * γ * g ∈ cjG g Γ :=
  ⟨γ, h, by simp [MulAut.conj_apply]⟩

theorem mv_cancel (g : GL BlockIndex₅ F) (v : BlockIndex₅ → F) : g.val *ᵥ (g⁻¹.val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp

theorem mv_cancel' (g : GL BlockIndex₅ F) (v : BlockIndex₅ → F) : g⁻¹.val *ᵥ (g.val *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp

theorem mv_nsmul (A : Matrix BlockIndex₅ BlockIndex₅ F) (n : ℕ) (v : BlockIndex₅ → F) : A *ᵥ (n • v) = n • (A *ᵥ v) := by
  rw [← Nat.cast_smul_eq_nsmul F, mulVec_smul, Nat.cast_smul_eq_nsmul]

theorem arithmetic_conj {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {g : GL BlockIndex₅ F} (hg : IsUni g) : Arith (cjG g Γ) (cjL g Λ) n := by
  have hgi : IsUni g⁻¹ := uni_inv hg
  refine ⟨?_, hA.fg.map _, ?_, hA.ten, hA.big, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have : (MulAut.conj g⁻¹).toMonoidHom γ = g⁻¹ * γ * g := by simp [MulAut.conj_apply]
    rw [this]
    exact uni_mul (uni_mul hgi (hA.uni γ hγ)) hg
  · have e : ((cjL g Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) : Set (BlockIndex₅ → F)) = g⁻¹.val.mulVecLin '' (Λ : Set (BlockIndex₅ → F)) := by
      ext v; simp [cjL, ginv]
    rw [e, ← Submodule.map_span, hA.span, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨g.val *ᵥ v, by simpa using mv_cancel' g v⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', e⟩ := hA.lev γ hγ y hy
    refine ⟨ginv g y', Submodule.mem_map_of_mem hy', ?_⟩
    have e1 : ((MulAut.conj g⁻¹).toMonoidHom γ).val *ᵥ ginv g y = g⁻¹.val *ᵥ (γ.val *ᵥ y) := by
      simp only [inverseAction_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Units.val_mul]
      rw [← mulVec_mulVec, ← mulVec_mulVec, mv_cancel]
    rw [e1, inverseAction_apply, inverseAction_apply, ← mulVec_sub, e, mv_nsmul]
  · obtain ⟨m, hm, hc⟩ := hA.cong
    refine ⟨m, hm, fun γ hu hl => ?_⟩
    have hmem : g * γ * g⁻¹ ∈ Γ := by
      refine hc _ (uni_mul (uni_mul hg hu) hgi) fun y hy => ?_
      obtain ⟨v', ⟨y', hy', rfl⟩, e⟩ := hl (ginv g y) (Submodule.mem_map_of_mem hy)
      refine ⟨y', hy', ?_⟩
      have e1 := congrArg (fun x => g.val *ᵥ x) e
      simp only [inverseAction_apply, mulVec_sub, mv_nsmul, mv_cancel] at e1
      rw [← e1]
      simp only [Units.val_mul, ← mulVec_mulVec]
    exact ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem nat_den {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    (x : BlockIndex₅ → F) : ∃ N : ℕ, 0 < N ∧ N • x ∈ Λ := by
  obtain ⟨d, hd, hm⟩ := MajorantFreeAction.den_span hs x
  have hi : IsAlgebraic ℤ d := (Algebra.IsIntegral.isIntegral (R := ℤ) d).isAlgebraic
  obtain ⟨r, hr, e, he⟩ := hi.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hd)
  have h1 : r • x ∈ Λ := by
    have : r • x = e • (d • x) := by
      rw [smul_smul, mul_comm, ← he, algebraMap_smul]
    rw [this]; exact Λ.smul_mem _ hm
  refine ⟨r.natAbs, Int.natAbs_pos.2 hr, ?_⟩
  rcases Int.natAbs_eq r with h | h
  · rw [← natCast_zsmul, ← h]; exact h1
  · have : (r.natAbs : ℤ) = -r := by omega
    rw [← natCast_zsmul, this, neg_smul]; exact Λ.neg_mem h1

theorem exists_nsmul_mem_of_fg_of_span_eq_top {Λ Λ' : Submodule (𝓞 F) (BlockIndex₅ → F)} (hf : Λ.FG)
    (hs : Submodule.span F (Λ' : Set (BlockIndex₅ → F)) = ⊤) : ∃ N : ℕ, 0 < N ∧ ∀ v ∈ Λ, N • v ∈ Λ' := by
  induction Λ, hf using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨N, hN, h⟩ := nat_den hs x
    refine ⟨N, hN, fun v hv => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [smul_comm]; exact Λ'.smul_mem _ h
  | sup A B _ _ h1 h2 =>
    obtain ⟨N, hN, h⟩ := h1
    obtain ⟨M, hM, h'⟩ := h2
    refine ⟨N * M, Nat.mul_pos hN hM, fun v hv => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [smul_add]
    refine Λ'.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem (h a ha) _
    · rw [mul_smul]; exact nsmul_mem (h' b hb) _

def Lev (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (n : ℕ) (A : Matrix BlockIndex₅ BlockIndex₅ F) : Prop :=
  ∀ v ∈ Λ, ∃ v' ∈ Λ, A *ᵥ v - v = n • v'

theorem Lev.pres {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} {A : Matrix BlockIndex₅ BlockIndex₅ F} (h : Lev Λ n A) {v}
    (hv : v ∈ Λ) : A *ᵥ v ∈ Λ := by
  obtain ⟨v', hv', e⟩ := h v hv
  rw [sub_eq_iff_eq_add.1 e]
  exact Λ.add_mem (nsmul_mem hv' _) hv

theorem Lev.mul {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} {A B : Matrix BlockIndex₅ BlockIndex₅ F} (h : Lev Λ n A)
    (h' : Lev Λ n B) : Lev Λ n (A * B) := by
  intro v hv
  obtain ⟨a, ha, e⟩ := h _ (h'.pres hv)
  obtain ⟨b, hb, e'⟩ := h' v hv
  refine ⟨a + b, Λ.add_mem ha hb, ?_⟩
  rw [smul_add, ← e, ← e', mulVec_mulVec]; abel

def latticeCongruenceSubgroup (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (n : ℕ) : Subgroup (GL BlockIndex₅ F) where
  carrier := {γ | IsUni γ ∧ Lev Λ n γ.val ∧ Lev Λ n γ⁻¹.val}
  one_mem' := ⟨by simp [IsUni], fun v _ => ⟨0, Λ.zero_mem, by simp⟩, fun v _ => ⟨0, Λ.zero_mem, by simp⟩⟩
  mul_mem' := fun {a b} ha hb => ⟨uni_mul ha.1 hb.1, ha.2.1.mul hb.2.1, by
    rw [_root_.mul_inv_rev]; exact hb.2.2.mul ha.2.2⟩
  inv_mem' := fun {a} ha => ⟨uni_inv ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

theorem arith_cong {Γ : Subgroup (GL BlockIndex₅ F)} {Λ Λ' : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (hf : Λ'.FG) (hs : Submodule.span F (Λ' : Set (BlockIndex₅ → F)) = ⊤) : Arith (latticeCongruenceSubgroup Λ' n) Λ' n := by
  refine ⟨fun γ h => h.1, hf, hs, hA.ten, hA.big, fun γ h => h.2.1, ?_⟩
  obtain ⟨m, hm, hc⟩ := hA.cong
  obtain ⟨a, ha, h1⟩ := exists_nsmul_mem_of_fg_of_span_eq_top hA.fg hs
  obtain ⟨b, hb, h2⟩ := exists_nsmul_mem_of_fg_of_span_eq_top hf hA.span
  have hn : 0 < n := by have := hA.ten; omega
  refine ⟨n * m * a * b, by positivity, fun γ hu hl => ⟨hu, fun v hv => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨v', hv', e⟩ := hl v hv
    refine ⟨(m * a * b) • v', nsmul_mem hv' _, ?_⟩
    rw [e, smul_smul]; congr 1; ring
  · have hγ : γ ∈ Γ := by
      refine hc γ hu fun y hy => ?_
      obtain ⟨v', hv', e⟩ := hl _ (h1 y hy)
      refine ⟨n • b • v', nsmul_mem (h2 _ hv') _, ?_⟩
      have ha' : (a : F) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
      refine smul_right_injective _ ha' ?_
      simp only [Nat.cast_smul_eq_nsmul]
      rw [smul_sub, ← mv_nsmul, e, smul_smul, smul_smul, smul_smul]; congr 1; ring
    have hi : Lev Λ n γ⁻¹.val := hA.lev _ (inv_mem hγ)
    obtain ⟨v', hv', e⟩ := hl v hv
    refine ⟨-(m • a • γ⁻¹.val *ᵥ (b • v')), Λ'.neg_mem (nsmul_mem (h1 _ (hi.pres (h2 _ hv'))) _), ?_⟩
    have e2 := congrArg (fun x => γ⁻¹.val *ᵥ x) e
    simp only [mulVec_sub, mv_cancel', mv_nsmul] at e2
    rw [← neg_sub, e2, mv_nsmul, smul_neg, smul_smul, smul_smul, smul_smul]

theorem unit_det {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hf : Λ.FG) (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    {A B : Matrix BlockIndex₅ BlockIndex₅ F} (hAB : A * B = 1) (hA : ∀ v ∈ Λ, A *ᵥ v ∈ Λ) (hB : ∀ v ∈ Λ, B *ᵥ v ∈ Λ) :
    ∏ w : InfinitePlace F, ‖w.embedding A.det‖ = 1 := by
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1
    (UniformisedCompactification.EisensteinHermitianForm.latDet_gen BlockIndex₅ Λ hf hs A hA 1 one_pos).1
  obtain ⟨y', hy'⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1
    (UniformisedCompactification.EisensteinHermitianForm.latDet_gen BlockIndex₅ Λ hf hs B hB 1 one_pos).1
  have e : A.det * B.det = 1 := by rw [← det_mul, hAB, det_one]
  have h0 : y ≠ 0 := fun h => by rw [← hy, h] at e; simp at e
  have h0' : y' ≠ 0 := fun h => by rw [← hy', h] at e; simp at e
  have h1 := MajorantFreeAction.one_le_prod h0
  have h2 := MajorantFreeAction.one_le_prod h0'
  have hy1 : (y : F) = A.det := hy
  have hy2 : (y' : F) = B.det := hy'
  rw [hy1, Finset.prod_pow] at h1
  rw [hy2, Finset.prod_pow] at h2
  have h3 : (∏ w : InfinitePlace F, w A.det) * ∏ w : InfinitePlace F, w B.det = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ => by rw [← map_mul, e, map_one]
  simp only [InfinitePlace.norm_embedding_eq]
  have p1 : 0 ≤ ∏ w : InfinitePlace F, w A.det := Finset.prod_nonneg fun w _ => apply_nonneg _ _
  have p2 : 0 ≤ ∏ w : InfinitePlace F, w B.det := Finset.prod_nonneg fun w _ => apply_nonneg _ _
  have q1 := (one_le_sq_iff₀ p1).1 h1
  have q2 := (one_le_sq_iff₀ p2).1 h2
  nlinarith

end UnitaryCusps.CuspProjectorGeometry
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

section ring
variable {R : Type} [Ring R]

theorem cut_inv {T d e : R} (hT : T * T = T) (hde : d * e = 1) (h : T * d * (1 - T) * e * T = 0) :
    (T * d * T + (1 - T)) * (T * e * T + (1 - T)) = 1 := by
  have hT' : ∀ x, T * (T * x) = T * x := fun x => by rw [← mul_assoc, hT]
  have hd' : ∀ x, d * (e * x) = x := fun x => by rw [← mul_assoc, hde, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hT, hT', hd', one_mul, mul_one] at h ⊢
  rw [sub_eq_zero] at h
  rw [← h]; abel

theorem cut_uni {U P S d e : R} (hP : P * P = P) (hS : S * P = P * S) (hUP : U * P = 0) (hPU : P * U = 0)
    (hU : U * S * U = 0) (hd : d * P = (U + P) * d * P) (he : P * e = P * e * (U + P)) (h : e * S * d = S) :
    (P * e * P + (1 - P)) * S * (P * d * P + (1 - P)) = S := by
  have hP' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  have hS' : ∀ x, S * (P * x) = P * (S * x) := fun x => by rw [← mul_assoc, hS, mul_assoc]
  have hUP' : ∀ x, U * (P * x) = 0 := fun x => by rw [← mul_assoc, hUP, zero_mul]
  have hU' : ∀ x, U * (S * (U * x)) = 0 := fun x => by rw [← mul_assoc, ← mul_assoc, hU, zero_mul]
  have hPU' : ∀ x, P * (S * (U * x)) = 0 := fun x => by
    rw [← mul_assoc, ← hS, mul_assoc, ← mul_assoc P, hPU, zero_mul, mul_zero]
  have k : P * e * S * (d * P) = P * S := by
    calc _ = P * (e * S * d) * P := by simp only [mul_assoc]
      _ = _ := by rw [h, mul_assoc, hS, hP']
  rw [hd, he] at k
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hP, hP', hS, hS', hUP', hU', hPU', one_mul, mul_one,
    mul_zero, zero_add, add_zero] at k ⊢
  rw [k]; abel
end ring

section proj
variable (K : Type) [CommRing K] (c : Fin IwahoriModel.Rank.r)
def prE : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) K := diagonal fun i => if i ≤ c then 1 else 0
def prU : Matrix BlockIndex₅ BlockIndex₅ K := fromBlocks (prE K c) 0 0 0
def prV : Matrix BlockIndex₅ BlockIndex₅ K := fromBlocks 0 0 0 (prE K c)
def prP : Matrix BlockIndex₅ BlockIndex₅ K := fromBlocks (1 - prE K c) 0 0 (1 - prE K c)

theorem prE_mul_self : prE K c * prE K c = prE K c := by
  rw [prE, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
theorem prE_mul_one_sub : prE K c * (1 - prE K c) = 0 := by rw [mul_sub, prE_mul_self, mul_one, sub_self]
theorem one_sub_prE_mul_prE : (1 - prE K c) * prE K c = 0 := by rw [sub_mul, prE_mul_self, one_mul, sub_self]
theorem one_sub_prE_mul_self : (1 - prE K c) * (1 - prE K c) = 1 - prE K c := by rw [mul_sub, one_sub_prE_mul_prE, mul_one, sub_zero]
theorem sum_projectors_eq_one : prU K c + prP K c + prV K c = 1 := by
  simp [prU, prP, prV, fromBlocks_add, fromBlocks_one]
theorem prU_mul_self : prU K c * prU K c = prU K c := by simp [prU, fromBlocks_multiply, prE_mul_self]
theorem prV_mul_self : prV K c * prV K c = prV K c := by simp [prV, fromBlocks_multiply, prE_mul_self]
theorem prP_mul_self : prP K c * prP K c = prP K c := by simp [prP, fromBlocks_multiply, one_sub_prE_mul_self]
theorem prU_mul_prP : prU K c * prP K c = 0 := by simp [prU, prP, fromBlocks_multiply, prE_mul_one_sub]
theorem prP_mul_prU : prP K c * prU K c = 0 := by simp [prU, prP, fromBlocks_multiply, one_sub_prE_mul_prE]
theorem prV_mul_prP : prV K c * prP K c = 0 := by simp [prV, prP, fromBlocks_multiply, prE_mul_one_sub]
theorem prP_mul_prV : prP K c * prV K c = 0 := by simp [prV, prP, fromBlocks_multiply, one_sub_prE_mul_prE]
theorem prU_mul_prV : prU K c * prV K c = 0 := by simp [prU, prV, fromBlocks_multiply]
theorem prV_mul_prU : prV K c * prU K c = 0 := by simp [prU, prV, fromBlocks_multiply]
theorem splitForm_mul_prP_comm : Sfm K * prP K c = prP K c * Sfm K := by simp [Sfm, prP, fromBlocks_multiply]
theorem splitForm_mul_prU : Sfm K * prU K c = prV K c * Sfm K := by simp [Sfm, prU, prV, fromBlocks_multiply]
theorem prU_mul_splitForm : prU K c * Sfm K = Sfm K * prV K c := by simp [Sfm, prU, prV, fromBlocks_multiply]
theorem splitForm_mul_self : Sfm K * Sfm K = 1 := by simp [Sfm, fromBlocks_multiply, fromBlocks_one]
theorem prU_mul_splitForm_mul_prU : prU K c * Sfm K * prU K c = 0 := by rw [prU_mul_splitForm, Matrix.mul_assoc, prV_mul_prU, Matrix.mul_zero]
theorem prE_map_ringHom {K' : Type} [CommRing K'] (f : K →+* K') : (prE K c).map f = prE K' c := by
  ext i j; simp only [prE, map_apply, diagonal_apply]; split_ifs <;> simp
theorem one_sub_prE_map_ringHom {K' : Type} [CommRing K'] (f : K →+* K') : (1 - prE K c).map f = 1 - prE K' c := by
  rw [Matrix.map_sub _ (map_sub f), prE_map_ringHom, Matrix.map_one _ (map_zero f) (map_one f)]
theorem prE_transpose : (prE K c)ᵀ = prE K c := by simp [prE]
end proj

def conjTransposeOverField {a b : Type} (A : Matrix a b F) : Matrix b a F := (A.map (cmConjugation F))ᵀ

theorem conjTransposeOverField_mul {a b d : Type} [Fintype b] (A : Matrix a b F) (B : Matrix b d F) : conjTransposeOverField (A * B) = conjTransposeOverField B * conjTransposeOverField A := by
  rw [conjTransposeOverField, Matrix.map_mul, transpose_mul]; rfl
theorem conjTransposeOverField_conjTransposeOverField {a b : Type} (A : Matrix a b F) : conjTransposeOverField (conjTransposeOverField A) = A := by
  ext i j; simp [conjTransposeOverField, cmConjugation]
theorem conjTransposeOverField_add {a b : Type} (A B : Matrix a b F) : conjTransposeOverField (A + B) = conjTransposeOverField A + conjTransposeOverField B := by
  ext i j; simp [conjTransposeOverField]
theorem conjTransposeOverField_sub {a b : Type} (A B : Matrix a b F) : conjTransposeOverField (A - B) = conjTransposeOverField A - conjTransposeOverField B := by
  ext i j; simp [conjTransposeOverField]
theorem conjTransposeOverField_one {a : Type} [DecidableEq a] : conjTransposeOverField (1 : Matrix a a F) = 1 := by simp [conjTransposeOverField]
theorem conjTransposeOverField_prE (c : Fin IwahoriModel.Rank.r) : conjTransposeOverField (prE F c) = prE F c := by rw [conjTransposeOverField, prE_map_ringHom, prE_transpose]
theorem conjTransposeOverField_fromBlocks_diag (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) :
    conjTransposeOverField (fromBlocks a 0 0 b) = fromBlocks (conjTransposeOverField a) 0 0 (conjTransposeOverField b) := by
  ext (i | i) (j | j) <;> simp [conjTransposeOverField]
theorem conjTransposeOverField_zero {a b : Type} : conjTransposeOverField (0 : Matrix a b F) = 0 := by simp [conjTransposeOverField]
theorem conjTransposeOverField_prU (c : Fin IwahoriModel.Rank.r) : conjTransposeOverField (prU F c) = prU F c := by rw [prU, conjTransposeOverField_fromBlocks_diag, conjTransposeOverField_prE, conjTransposeOverField_zero]
theorem conjTransposeOverField_prV (c : Fin IwahoriModel.Rank.r) : conjTransposeOverField (prV F c) = prV F c := by rw [prV, conjTransposeOverField_fromBlocks_diag, conjTransposeOverField_prE, conjTransposeOverField_zero]
theorem conjTransposeOverField_prP (c : Fin IwahoriModel.Rank.r) : conjTransposeOverField (prP F c) = prP F c := by rw [prP, conjTransposeOverField_fromBlocks_diag, conjTransposeOverField_sub, conjTransposeOverField_prE, conjTransposeOverField_one]
theorem conjTransposeOverField_map_embedding {a b : Type} (A : Matrix a b F) (w : InfinitePlace F) :
    (conjTransposeOverField A).map w.embedding = (A.map w.embedding)ᴴ := by
  ext i j; simp [conjTransposeOverField, cmConjugation, IsCMField.complexEmbedding_complexConj]

structure Par (c : Fin IwahoriModel.Rank.r) (δ : GL BlockIndex₅ F) : Prop where
  uni : IsUni δ
  col : prU F c * δ.val * prU F c = δ.val * prU F c
  projector_mul_inv_mul_projector : prU F c * δ⁻¹.val * prU F c = δ⁻¹.val * prU F c

variable {c : Fin IwahoriModel.Rank.r} {δ : GL BlockIndex₅ F}

theorem Par.inv (h : Par c δ) : Par c δ⁻¹ := ⟨uni_inv h.uni, h.projector_mul_inv_mul_projector, by rw [inv_inv]; exact h.col⟩

theorem Par.row' (h : Par c δ) : prV F c * conjTransposeOverField δ.val * prV F c = conjTransposeOverField δ.val * prV F c := by
  have h1 : conjTransposeOverField δ.val * Sfm F * δ.val = Sfm F := h.uni
  have h2 : conjTransposeOverField δ.val = Sfm F * δ⁻¹.val * Sfm F := by
    calc _ = conjTransposeOverField δ.val * (Sfm F * (δ.val * δ⁻¹.val) * Sfm F) := by
          rw [Units.mul_inv, mul_one, splitForm_mul_self, mul_one]
      _ = (conjTransposeOverField δ.val * Sfm F * δ.val) * δ⁻¹.val * Sfm F := by simp only [mul_assoc]
      _ = _ := by rw [h1]
  rw [h2]
  calc _ = (prV F c * Sfm F) * δ⁻¹.val * (Sfm F * prV F c) := by simp only [mul_assoc]
    _ = Sfm F * (prU F c * δ⁻¹.val * prU F c) * Sfm F := by rw [← splitForm_mul_prU, ← prU_mul_splitForm]; simp only [mul_assoc]
    _ = _ := by rw [h.projector_mul_inv_mul_projector, mul_assoc _ (Sfm F), ← prU_mul_splitForm]; simp only [mul_assoc]

theorem Par.row (h : Par c δ) : prV F c * δ.val * prV F c = prV F c * δ.val := by
  have := congrArg conjTransposeOverField h.row'
  simpa only [conjTransposeOverField_mul, conjTransposeOverField_prV, conjTransposeOverField_conjTransposeOverField, mul_assoc] using this

theorem Par.parabolic_first_block_eq_zero (h : Par c δ) : prV F c * δ.val * prP F c = 0 := by
  rw [← h.row, mul_assoc, prV_mul_prP, mul_zero]
theorem Par.parabolic_second_block_eq_zero (h : Par c δ) : prV F c * δ.val * prU F c = 0 := by
  rw [← h.row, mul_assoc, prV_mul_prU, mul_zero]
theorem Par.parabolic_third_block_eq_zero (h : Par c δ) : prP F c * δ.val * prU F c = 0 := by
  rw [mul_assoc, ← h.col, mul_assoc, ← mul_assoc, prP_mul_prU, zero_mul]

theorem one_sub_P : 1 - prP F c = prU F c + prV F c := by rw [← sum_projectors_eq_one F c]; abel
theorem add_UP : prU F c + prP F c = 1 - prV F c := by rw [← sum_projectors_eq_one F c]; abel

def compressionWithIdentity (T A : Matrix BlockIndex₅ BlockIndex₅ F) : Matrix BlockIndex₅ BlockIndex₅ F := T * A * T + (1 - T)

theorem Par.bar_inv (h : Par c δ) : compressionWithIdentity (prP F c) δ.val * compressionWithIdentity (prP F c) δ⁻¹.val = 1 := by
  refine cut_inv (prP_mul_self F c) (Units.mul_inv δ) ?_
  rw [one_sub_P, mul_add, h.parabolic_third_block_eq_zero, zero_add, mul_assoc, mul_assoc, ← mul_assoc (prV F c), h.inv.parabolic_first_block_eq_zero, mul_zero]

theorem Par.u_inv (h : Par c δ) : compressionWithIdentity (prU F c) δ.val * compressionWithIdentity (prU F c) δ⁻¹.val = 1 := by
  refine cut_inv (prU_mul_self F c) (Units.mul_inv δ) ?_
  rw [mul_assoc, mul_assoc, sub_mul, one_mul, ← mul_assoc (prU F c), h.projector_mul_inv_mul_projector, sub_self, mul_zero]

def Par.bar (h : Par c δ) : GL BlockIndex₅ F :=
  ⟨compressionWithIdentity (prP F c) δ.val, compressionWithIdentity (prP F c) δ⁻¹.val, h.bar_inv, by simpa using h.inv.bar_inv⟩

theorem Par.bar_uni (h : Par c δ) : IsUni h.bar := by
  show conjTransposeOverField (compressionWithIdentity (prP F c) δ.val) * Sfm F * compressionWithIdentity (prP F c) δ.val = Sfm F
  rw [compressionWithIdentity, conjTransposeOverField_add, conjTransposeOverField_sub, conjTransposeOverField_mul, conjTransposeOverField_mul, conjTransposeOverField_prP, conjTransposeOverField_one, ← mul_assoc]
  refine cut_uni (U := prU F c) (prP_mul_self F c) (splitForm_mul_prP_comm F c) (prU_mul_prP F c) (prP_mul_prU F c) (prU_mul_splitForm_mul_prU F c) ?_ ?_ h.uni
  · rw [add_UP, sub_mul, sub_mul, h.parabolic_first_block_eq_zero, one_mul, sub_zero]
  · rw [add_UP, mul_sub, mul_one, mul_assoc, ← h.row', mul_assoc, ← mul_assoc (prP F c) (prV F c), prP_mul_prV, zero_mul,
      sub_zero]

theorem col_inv (h : prU F c * δ⁻¹.val * prU F c = δ⁻¹.val * prU F c) :
    prU F c * δ.val * prU F c = δ.val * prU F c := by
  set U := prU F c
  have hU : U * U = U := prU_mul_self F c
  set y := δ⁻¹.val * U + (1 - U) with hy
  have y1 : y * U = δ⁻¹.val * U := by rw [hy, add_mul, mul_assoc, hU, sub_mul, hU, one_mul, sub_self, add_zero]
  have y2 : U * y = δ⁻¹.val * U := by rw [hy, mul_add, ← mul_assoc, h, mul_sub, hU, mul_one, sub_self, add_zero]
  have hu : IsUnit y := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    suffices ∀ v, y *ᵥ v = 0 → v = 0 from fun a b hab => sub_eq_zero.1 (this _ (by rw [mulVec_sub, hab, sub_self]))
    intro v hv
    have e1 : δ⁻¹.val *ᵥ (U *ᵥ v) = 0 := by rw [mulVec_mulVec, ← y2, ← mulVec_mulVec, hv, mulVec_zero]
    have e2 : U *ᵥ v = 0 := by rw [← mv_cancel δ (U *ᵥ v), e1, mulVec_zero]
    rw [hy, add_mulVec, ← mulVec_mulVec, e1, zero_add, sub_mulVec, e2, one_mulVec, sub_zero] at hv
    exact hv
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, mul_assoc δ.val, y2, mul_assoc, ← mul_assoc δ.val, Units.mul_inv, one_mul, hU]

theorem mem_W (v : BlockIndex₅ → F) : v ∈ standardIsotropicSubspace F c ↔ prU F c *ᵥ v = v := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      ext (j | j) <;> simp [prU, prE, diagonal_apply, Pi.single_apply]
      split_ifs with h1 h2 <;> first | rfl | exact absurd (h1 ▸ hi) h2
    | zero => simp
    | add x y _ _ h1 h2 => rw [mulVec_add, h1, h2]
    | smul a x _ h1 => rw [mulVec_smul, h1]
  · intro hv
    have : v = ∑ i : Fin IwahoriModel.Rank.r, (if i ≤ c then v (Sum.inl i) else 0) • (Pi.single (Sum.inl i) 1 : BlockIndex₅ → F) := by
      ext (j | j)
      · rw [← congrFun hv (Sum.inl j)]
        simp [prU, prE, mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply, Pi.single_apply, Finset.sum_apply,
          ite_apply]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb.symm]) (by simp)]; simp
      · rw [← congrFun hv (Sum.inr j)]
        simp [prU, prE, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, Finset.sum_apply,
          ite_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs with hi
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp

end UnitaryCusps.CuspProjectorGeometry
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def splitLattice₂ (c : Fin IwahoriModel.Rank.r) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) : Submodule (𝓞 F) (BlockIndex₅ → F) where
  carrier := {v | prU F c *ᵥ v ∈ Λ ∧ prV F c *ᵥ v ∈ Λ ∧ ∃ u ∈ Λ, prV F c *ᵥ u = 0 ∧ prP F c *ᵥ u = prP F c *ᵥ v}
  zero_mem' := ⟨by simp, by simp, 0, Λ.zero_mem, by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨h1, h2, u, hu, h3, h4⟩ ⟨k1, k2, u', hu', k3, k4⟩
    refine ⟨?_, ?_, u + u', Λ.add_mem hu hu', ?_, ?_⟩
    · rw [mulVec_add]; exact Λ.add_mem h1 k1
    · rw [mulVec_add]; exact Λ.add_mem h2 k2
    · rw [mulVec_add, h3, k3, add_zero]
    · rw [mulVec_add, mulVec_add, h4, k4]
  smul_mem' := by
    rintro a b ⟨h1, h2, u, hu, h3, h4⟩
    refine ⟨?_, ?_, a • u, Λ.smul_mem _ hu, ?_, ?_⟩
    · rw [mulVec_smul]; exact Λ.smul_mem _ h1
    · rw [mulVec_smul]; exact Λ.smul_mem _ h2
    · rw [mulVec_smul, h3, smul_zero]
    · rw [mulVec_smul, mulVec_smul, h4]

variable {c : Fin IwahoriModel.Rank.r} {δ : GL BlockIndex₅ F} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)}

theorem splitLattice_fg (hf : Λ.FG) : (splitLattice₂ c Λ).FG := by
  refine Submodule.FG.of_le (hf.sup (hf.map ((prP F c).mulVecLin.restrictScalars (𝓞 F)))) ?_
  rintro v ⟨h1, h2, u, hu, -, h4⟩
  have : v = (prU F c *ᵥ v + prV F c *ᵥ v) + prP F c *ᵥ u := by
    rw [h4, ← add_mulVec, ← add_mulVec, add_right_comm, sum_projectors_eq_one, one_mulVec]
  rw [this]
  exact Submodule.add_mem_sup (Λ.add_mem h1 h2) ⟨u, hu, rfl⟩

theorem span_splitLattice_eq_top (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) :
    Submodule.span F (splitLattice₂ c Λ : Set (BlockIndex₅ → F)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨a, ha, h1⟩ := nat_den hs (prU F c *ᵥ v)
  obtain ⟨b, hb, h2⟩ := nat_den hs (prV F c *ᵥ v)
  obtain ⟨d, hd, h3⟩ := nat_den hs (prP F c *ᵥ v)
  have hm : (a * b * d) • v ∈ splitLattice₂ c Λ := by
    refine ⟨?_, ?_, (a * b) • d • (prP F c *ᵥ v), nsmul_mem h3 _, ?_, ?_⟩
    · rw [mv_nsmul, mul_assoc, mul_comm, mul_smul]; exact nsmul_mem h1 _
    · rw [mv_nsmul, mul_right_comm, mul_smul]; exact nsmul_mem h2 _
    · rw [mv_nsmul, mv_nsmul, mulVec_mulVec, prV_mul_prP]; simp
    · rw [mv_nsmul, mv_nsmul, mv_nsmul, mulVec_mulVec, prP_mul_self, smul_smul]
  have h0 : ((a * b * d : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have : v = ((a * b * d : ℕ) : F)⁻¹ • ((a * b * d) • v) := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hm)

theorem Par.bar_lev (h : Par c δ) {n : ℕ} (hn : 0 < n) (hl : Lev Λ n δ.val) :
    Lev (splitLattice₂ c Λ) n (compressionWithIdentity (prP F c) δ.val) := by
  rintro v ⟨-, -, u, hu, h3, h4⟩
  obtain ⟨u', hu', e⟩ := hl u hu
  have hV : prV F c *ᵥ u' = 0 := by
    have e1 : n • (prV F c *ᵥ u') = 0 := by
      rw [← mv_nsmul, ← e, mulVec_sub, h3, mulVec_mulVec, ← h.row, ← mulVec_mulVec, h3]; simp
    rw [← Nat.cast_smul_eq_nsmul F] at e1
    exact (smul_eq_zero.1 e1).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  refine ⟨prP F c *ᵥ u', ⟨?_, ?_, u', hu', hV, ?_⟩, ?_⟩
  · rw [mulVec_mulVec, prU_mul_prP]; simp
  · rw [mulVec_mulVec, prV_mul_prP]; simp
  · rw [mulVec_mulVec, prP_mul_self]
  · have e2 : (prP F c * δ.val) *ᵥ u = (prP F c * δ.val) *ᵥ (prP F c *ᵥ u) := by
      conv_lhs => rw [← one_mulVec u, ← sum_projectors_eq_one F c, add_mulVec, add_mulVec, h3, add_zero, mulVec_add,
        mulVec_mulVec, h.parabolic_third_block_eq_zero, zero_mulVec, zero_add]
    rw [← mv_nsmul, ← e, mulVec_sub, mulVec_mulVec, e2, h4, compressionWithIdentity, add_mulVec, sub_mulVec, one_mulVec,
      mulVec_mulVec]
    abel

theorem Par.bar_mem (h : Par c δ) {n : ℕ} (hn : 0 < n) (hl : Lev Λ n δ.val) (hl' : Lev Λ n δ⁻¹.val) :
    h.bar ∈ latticeCongruenceSubgroup (splitLattice₂ c Λ) n :=
  ⟨h.bar_uni, h.bar_lev hn hl, h.inv.bar_lev hn hl'⟩

theorem Par.u_pres (h : Par c δ) {n : ℕ} (hl : Lev Λ n δ.val) :
    ∀ v ∈ splitLattice₂ c Λ, compressionWithIdentity (prU F c) δ.val *ᵥ v ∈ splitLattice₂ c Λ := by
  rintro v ⟨h1, h2, u, hu, h3, h4⟩
  refine ⟨?_, ?_, u, hu, h3, ?_⟩
  · rw [mulVec_mulVec, compressionWithIdentity, h.col, mul_add, mul_sub, prU_mul_self, mul_one, sub_self, add_zero, ← mul_assoc, h.col,
      ← mulVec_mulVec]
    exact hl.pres h1
  · rw [mulVec_mulVec, compressionWithIdentity, h.col, mul_add, mul_sub, prV_mul_prU, ← mul_assoc, h.parabolic_second_block_eq_zero]
    simpa using h2
  · rw [mulVec_mulVec, compressionWithIdentity, h.col, mul_add, mul_sub, prP_mul_prU, ← mul_assoc, h.parabolic_third_block_eq_zero]
    simpa using h4

theorem Par.u_det (h : Par c δ) {Γ : Subgroup (GL BlockIndex₅ F)} {n : ℕ} (hA : Arith Γ Λ n) (hδ : δ ∈ Γ) :
    ∏ w : InfinitePlace F, ‖w.embedding (compressionWithIdentity (prU F c) δ.val).det‖ = 1 :=
  unit_det (splitLattice_fg (c := c) hA.fg) (span_splitLattice_eq_top hA.span) h.u_inv (h.u_pres (n := n) (hA.lev _ hδ))
    (h.inv.u_pres (n := n) (hA.lev _ (inv_mem hδ)))

end UnitaryCusps.CuspProjectorGeometry
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def inJ (F : Type) [Field F] : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F := fromRows 1 0
def plL (c : Fin IwahoriModel.Rank.r) (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F :=
  fromRows X (1 - prE F c)
structure Gd (c : Fin IwahoriModel.Rank.r) (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) : Prop where
  xe : X * prE F c = prE F c
  ex : prE F c * X = prE F c
  pos : ∀ w : InfinitePlace F, (X.map w.embedding + (X.map w.embedding)ᴴ).PosDef

variable {c : Fin IwahoriModel.Rank.r} {δ : GL BlockIndex₅ F} {X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F}

theorem conjTransposeOverField_fromRows (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) :
    conjTransposeOverField (fromRows a b) = fromCols (conjTransposeOverField a) (conjTransposeOverField b) := by
  ext i (j | j) <;> simp [conjTransposeOverField]

theorem form_rows (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) :
    conjTransposeOverField (fromRows a b) * Sfm F * fromRows a b = conjTransposeOverField b * a + conjTransposeOverField a * b := by
  rw [conjTransposeOverField_fromRows, Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp

theorem form_emb {b : Type} (M : Matrix BlockIndex₅ b F) (w : InfinitePlace F) :
    (M.map w.embedding)ᴴ * Sfm ℂ * M.map w.embedding = (conjTransposeOverField M * Sfm F * M).map w.embedding := by
  have hS : (Sfm F).map w.embedding = Sfm ℂ := by
    ext (i | i) (j | j) <;> simp [Sfm, Matrix.one_apply]
  rw [Matrix.map_mul, Matrix.map_mul, conjTransposeOverField_map_embedding, hS]

theorem Gd.form (h : Gd c X) :
    conjTransposeOverField (plL c X) * Sfm F * plL c X = (1 - prE F c) * (X + conjTransposeOverField X) * (1 - prE F c) := by
  have h1 : prE F c * conjTransposeOverField X = prE F c := by
    have := congrArg conjTransposeOverField h.xe
    rwa [conjTransposeOverField_mul, conjTransposeOverField_prE] at this
  have h2 : conjTransposeOverField X * prE F c = prE F c := by
    have := congrArg conjTransposeOverField h.ex
    rwa [conjTransposeOverField_mul, conjTransposeOverField_prE] at this
  rw [plL, form_rows, conjTransposeOverField_sub, conjTransposeOverField_one, conjTransposeOverField_prE]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, h.xe, h.ex, h1, h2, prE_mul_self]
  abel

theorem one_sub_prE_conjTranspose : (1 - prE ℂ c)ᴴ = 1 - prE ℂ c := by
  rw [conjTranspose_sub, conjTranspose_one]; congr 1
  rw [prE, diagonal_conjTranspose]; congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp

theorem Gd.form_w (h : Gd c X) (w : InfinitePlace F) :
    ((plL c X).map w.embedding)ᴴ * Sfm ℂ * (plL c X).map w.embedding =
      (1 - prE ℂ c)ᴴ * (X.map w.embedding + (X.map w.embedding)ᴴ) * (1 - prE ℂ c) := by
  rw [form_emb, h.form, Matrix.map_mul, Matrix.map_mul, one_sub_prE_map_ringHom, Matrix.map_add _ (map_add _), conjTransposeOverField_map_embedding, one_sub_prE_conjTranspose]

theorem Gd.le (h : Gd c X) : plL c X * prE F c = inJ F * prE F c := by
  simp [plL, inJ, fromRows_mul, h.xe, one_sub_prE_mul_prE]
theorem Gd.ul (h : Gd c X) : prU F c * plL c X = inJ F * prE F c := by
  simp [plL, inJ, prU, fromRows_mul, fromBlocks_mul_fromRows, h.ex]
theorem prV_mul_plane_eq_zero : prV F c * plL c X = 0 := by
  simp [plL, prV, fromBlocks_mul_fromRows, prE_mul_one_sub]
theorem prU_eq_inclusion_conj_prE : prU F c = inJ F * prE F c * (inJ F)ᵀ := by
  rw [inJ, fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]; simp [prU]
theorem inclusion_transpose_mul_self : (inJ F)ᵀ * inJ F = 1 := by
  rw [inJ, transpose_fromRows, fromCols_mul_fromRows]; simp
theorem prU_mul_inclusion_mul_prE : prU F c * (inJ F * prE F c) = inJ F * prE F c := by
  simp [inJ, prU, fromRows_mul, fromBlocks_mul_fromRows, prE_mul_self]
theorem prP_mul_inclusion_mul_prE : prP F c * (inJ F * prE F c) = 0 := by
  simp [inJ, prP, fromRows_mul, fromBlocks_mul_fromRows, one_sub_prE_mul_prE]

theorem Gd.semi (h : Gd c X) : IsSemi (plL c X) := by
  refine ⟨?_, fun w => by rw [h.form_w]; exact (h.pos w).posSemidef.conjTranspose_mul_mul_same _⟩
  suffices ∀ v, plL c X *ᵥ v = 0 → v = 0 from
    fun a b hab => sub_eq_zero.1 (this _ (by rw [mulVec_sub, hab, sub_self]))
  intro v hv
  rw [plL, fromRows_mulVec] at hv
  have h1 : X *ᵥ v = 0 := funext fun i => congrFun hv (Sum.inl i)
  have h2 : (1 - prE F c) *ᵥ v = 0 := funext fun i => congrFun hv (Sum.inr i)
  have h3 : prE F c *ᵥ v = 0 := by rw [← h.ex, ← mulVec_mulVec, h1, mulVec_zero]
  rwa [sub_mulVec, h3, one_mulVec, sub_zero] at h2

theorem zero_of_pos {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] {H : Matrix a a ℂ} (hH : H.PosDef)
    {C : Matrix a b ℂ} (h : Cᴴ * H * C = 0) : C = 0 := by
  ext i j
  by_contra hne
  have h0 : C *ᵥ Pi.single j 1 ≠ 0 := fun e => hne (by simpa using congrFun e i)
  have := hH.dotProduct_mulVec_pos h0
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h] at this
  simp at this

theorem Gd.iso (h : Gd c X) {b : Type} [Fintype b] [DecidableEq b] {K : Matrix (Fin IwahoriModel.Rank.r) b F}
    (hK : conjTransposeOverField K * (conjTransposeOverField (plL c X) * Sfm F * plL c X) * K = 0) : plL c X * K = inJ F * prE F c * K := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 : (conjTransposeOverField K * (conjTransposeOverField (plL c X) * Sfm F * plL c X) * K).map w.embedding = 0 := by rw [hK]; simp
  rw [Matrix.map_mul, Matrix.map_mul, ← form_emb, h.form_w, conjTransposeOverField_map_embedding] at h1
  have h2 : (1 - prE ℂ c) * K.map w.embedding = 0 := by
    refine zero_of_pos (h.pos w) ?_
    rw [conjTranspose_mul]
    simpa [Matrix.mul_assoc] using h1
  have h3 : (1 - prE F c) * K = 0 := by
    rw [← one_sub_prE_map_ringHom F c w.embedding, ← Matrix.map_mul] at h2
    ext i j
    have := congrFun (congrFun h2 i) j
    simpa using this
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
  rw [← h.le, Matrix.mul_assoc, ← h3]

theorem Gd.par (h : Gd c X) (hu : IsUni δ) (hW : ∀ v ∈ standardIsotropicSubspace F c, δ⁻¹.val *ᵥ v ∈ spanL (plL c X)) : Par c δ := by
  have hm : ∀ j : BlockIndex₅, ∃ x, plL c X *ᵥ x = δ⁻¹.val *ᵥ (prU F c *ᵥ Pi.single j 1) := fun j =>
    hW _ ((mem_W _).2 (by rw [mulVec_mulVec, prU_mul_self]))
  choose x hx using hm
  have e : plL c X * (Matrix.of fun i j => x j i) = δ⁻¹.val * prU F c := by
    ext i j
    have := congrFun (hx j) i
    rw [Matrix.mulVec_mulVec] at this
    simp only [mulVec_single_one] at this
    simpa [mul_apply, mulVec, dotProduct, col] using this
  have hi : conjTransposeOverField δ⁻¹.val * Sfm F * δ⁻¹.val = Sfm F := uni_inv hu
  have e2 := h.iso (K := Matrix.of fun i j => x j i) (by
    calc _ = conjTransposeOverField (plL c X * Matrix.of fun i j => x j i) * Sfm F * (plL c X * Matrix.of fun i j => x j i) := by
          rw [conjTransposeOverField_mul]; simp only [Matrix.mul_assoc]
      _ = prU F c * (conjTransposeOverField δ⁻¹.val * Sfm F * δ⁻¹.val) * prU F c := by
          rw [e, conjTransposeOverField_mul, conjTransposeOverField_prU]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hi, prU_mul_splitForm_mul_prU])
  have e3 : prU F c * δ⁻¹.val * prU F c = δ⁻¹.val * prU F c := by
    rw [mul_assoc, ← e, e2, ← Matrix.mul_assoc, prU_mul_inclusion_mul_prE]
  exact ⟨hu, col_inv e3, e3⟩

theorem Gd.rad (h : Gd c X) {g : GL BlockIndex₅ F} (hg : IsUni g) : planeRadical (g.val * plL c X) = cuspSubspace g c := by
  have hf : ((g.val * plL c X).map (cmConjugation F))ᵀ * Sfm F * (g.val * plL c X) =
      conjTransposeOverField (plL c X) * Sfm F * plL c X := by
    have hg' : conjTransposeOverField g.val * Sfm F * g.val = Sfm F := hg
    show conjTransposeOverField (g.val * plL c X) * Sfm F * (g.val * plL c X) = _
    rw [conjTransposeOverField_mul]
    calc _ = conjTransposeOverField (plL c X) * (conjTransposeOverField g.val * Sfm F * g.val) * plL c X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg']
  rw [planeRadical, hf, cuspSubspace]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply, mem_W]
  constructor
  · rintro ⟨κ, h1, rfl⟩
    refine ⟨plL c X *ᵥ κ, ?_, mulVec_mulVec _ _ _⟩
    have e := h.iso (K := replicateCol Unit κ) (by
      rw [Matrix.mul_assoc, ← replicateCol_mulVec, h1]; simp)
    rw [← replicateCol_mulVec, ← replicateCol_mulVec] at e
    rw [replicateCol_injective e, mulVec_mulVec, prU_mul_inclusion_mul_prE]
  · rintro ⟨u, h1, rfl⟩
    refine ⟨(prE F c * (inJ F)ᵀ) *ᵥ u, ?_, ?_⟩
    · rw [h.form, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - prE F c) (prE F c), one_sub_prE_mul_prE]; simp
    · rw [← mulVec_mulVec, mulVec_mulVec u, ← Matrix.mul_assoc, h.le, ← prU_eq_inclusion_conj_prE, h1]

def chM (c : Fin IwahoriModel.Rank.r) (δ : GL BlockIndex₅ F) (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) :
    Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F := 1 + prE F c * ((inJ F)ᵀ * δ.val * plL c X - 1)

theorem Gd.bar_le (h : Gd c X) (A : Matrix BlockIndex₅ BlockIndex₅ F) :
    compressionWithIdentity (prP F c) A * plL c X * prE F c = inJ F * prE F c := by
  rw [Matrix.mul_assoc, h.le, compressionWithIdentity, Matrix.add_mul, Matrix.mul_assoc, prP_mul_inclusion_mul_prE, Matrix.sub_mul, prP_mul_inclusion_mul_prE]; simp

theorem Gd.fac (h : Gd c X) (hp : Par c δ) : δ.val * plL c X = hp.bar.val * plL c X * chM c δ X := by
  show _ = compressionWithIdentity (prP F c) δ.val * plL c X * chM c δ X
  have e0 : plL c X = inJ F * prE F c + prP F c * plL c X := by
    rw [← h.ul, ← Matrix.add_mul, add_UP, Matrix.sub_mul, prV_mul_plane_eq_zero]; simp
  have e1 : prP F c * δ.val * plL c X = prP F c * δ.val * prP F c * plL c X := by
    conv_lhs => rw [e0, Matrix.mul_add, ← prU_mul_inclusion_mul_prE, ← Matrix.mul_assoc, hp.parabolic_third_block_eq_zero, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc]
  have e2 : prV F c * δ.val * plL c X = 0 := by rw [← hp.row, Matrix.mul_assoc, prV_mul_plane_eq_zero, Matrix.mul_zero]
  rw [chM, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h.bar_le, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← prU_eq_inclusion_conj_prE, compressionWithIdentity, Matrix.add_mul, ← e1, one_sub_P, Matrix.add_mul,
    prV_mul_plane_eq_zero, h.ul, add_zero]
  conv_lhs => rw [← one_mul δ.val, ← sum_projectors_eq_one F c, add_mul, add_mul, Matrix.add_mul, Matrix.add_mul, e2]
  abel

theorem Gd.det_change_eq_det_compression (h : Gd c X) (δ : GL BlockIndex₅ F) : (chM c δ X).det = (compressionWithIdentity (prU F c) δ.val).det := by
  have e1 : ((inJ F)ᵀ * δ.val * plL c X - 1) * prE F c = ((inJ F)ᵀ * (δ.val - 1)) * (inJ F * prE F c) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ (plL c X), h.le, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (inJ F)ᵀ (inJ F), inclusion_transpose_mul_self]
  have e2 : compressionWithIdentity (prU F c) δ.val = 1 + (prU F c * (δ.val - 1)) * prU F c := by
    rw [compressionWithIdentity, mul_sub, sub_mul, mul_one, prU_mul_self]; abel
  rw [chM, det_one_add_mul_comm, e1, det_one_add_mul_comm, e2, det_one_add_mul_comm (prU F c * _), ← mul_assoc,
    prU_mul_self, ← Matrix.mul_assoc, ← prU_eq_inclusion_conj_prE]

end UnitaryCusps.CuspProjectorGeometry
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.CuspProjectorGeometry
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def rsM (c : Fin IwahoriModel.Rank.r) : Matrix (BIx c) (Fin IwahoriModel.Rank.r) ℂ :=
  (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ).submatrix Subtype.val id
def extensionByZero₂ {c : Fin IwahoriModel.Rank.r} (z : Matrix (BIx c) (BIx c) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (rsM c)ᴴ * z * rsM c
def bzM {c : Fin IwahoriModel.Rank.r} (z : BoundaryCoordinates F c) : PlacewiseMatrix F := fun w => extensionByZero₂ (z w) - prE ℂ c

variable {c : Fin IwahoriModel.Rank.r} {δ : GL BlockIndex₅ F} {X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F}

theorem restriction_conjTranspose_mul_self : (rsM c)ᴴ * rsM c = 1 - prE ℂ c := by
  ext i j
  simp only [rsM, prE, mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.sub_apply, Matrix.one_apply, diagonal_apply]
  by_cases hi : c < i
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : BIx c)]
    · simp [not_le.2 hi]
    · intro b _ hb
      have : b.1 ≠ i := fun e => hb (Subtype.ext e)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [not_lt.1 hi]
    · intro b _
      have : b.1 ≠ i := fun e => hi (e ▸ b.2)
      simp [this]

theorem restriction_mul_prE : rsM c * prE ℂ c = 0 := by
  ext i j
  simp only [rsM, prE, mul_diagonal, submatrix_apply, id, Matrix.one_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h1 ▸ i.2) (not_lt.2 h2)
  all_goals simp

theorem prE_conjTranspose : (prE ℂ c)ᴴ = prE ℂ c := by
  have := one_sub_prE_conjTranspose (c := c)
  rw [conjTranspose_sub, conjTranspose_one] at this
  exact sub_right_injective this

theorem prE_mul_restriction_conjTranspose : prE ℂ c * (rsM c)ᴴ = 0 := by
  rw [← prE_conjTranspose, ← conjTranspose_mul, restriction_mul_prE, conjTranspose_zero]

theorem restriction_conj_eq_submatrix (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) :
    rsM c * ζ * (rsM c)ᴴ = ζ.submatrix Subtype.val Subtype.val := by
  ext i j
  simp [rsM, mul_apply, one_apply]

theorem extensionByZero_mul_prE (z : Matrix (BIx c) (BIx c) ℂ) : extensionByZero₂ z * prE ℂ c = 0 := by
  rw [extensionByZero₂, Matrix.mul_assoc, restriction_mul_prE, Matrix.mul_zero]
theorem prE_mul_extensionByZero (z : Matrix (BIx c) (BIx c) ℂ) : prE ℂ c * extensionByZero₂ z = 0 := by
  rw [extensionByZero₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prE_mul_restriction_conjTranspose, Matrix.zero_mul, Matrix.zero_mul]
theorem extensionByZero_conjTranspose (z : Matrix (BIx c) (BIx c) ℂ) : (extensionByZero₂ z)ᴴ = extensionByZero₂ zᴴ := by
  simp [extensionByZero₂, conjTranspose_mul, Matrix.mul_assoc]

theorem boundaryLift_mem_domain {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) : InDom (bzM z) := by
  intro w
  obtain ⟨e, he, h⟩ := ComplexMatrixInequalities.exists_low (hz w)
  have h1 := h.posSemidef.conjTranspose_mul_mul_same (rsM c)
  have h2 : (prE ℂ c + prE ℂ c + (e : ℂ) • (1 - prE ℂ c)).PosDef := by
    rw [prE, ← diagonal_one, diagonal_sub, ← diagonal_smul, diagonal_add, diagonal_add, posDef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, Pi.sub_apply]
    split_ifs
    · norm_num
    · simp [he]
  convert h2.add_posSemidef h1 using 1
  rw [bzM, conjTranspose_sub, extensionByZero_conjTranspose, prE_conjTranspose, ← restriction_conjTranspose_mul_self]
  simp only [extensionByZero₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  abel

theorem pair_std (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (ζ : PlacewiseMatrix F) :
    planeFramePairing (fromRows a b) (standardFrame ζ) = ∏ w : InfinitePlace F, (a.map w.embedding - ζ w * b.map w.embedding).det := by
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← det_fromBlocks_one₂₂]
  congr 1
  ext (i | i) (j | j) <;> simp [standardFrame]

structure Blk (c : Fin IwahoriModel.Rank.r) (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) : Prop where
  ae : a * prE F c = prE F c
  ea : prE F c * a = prE F c
  be : b * prE F c = 0
  eb : prE F c * b = 0

def blockPlaneBoundaryTerm {c : Fin IwahoriModel.Rank.r} (a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (z : BoundaryCoordinates F c) : ℂ :=
  ∏ w : InfinitePlace F, (a.map w.embedding - extensionByZero₂ (z w) * b.map w.embedding).det

variable {a b : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F}

theorem Blk.emb (h : Blk c a b) (w : InfinitePlace F) :
    a.map w.embedding * prE ℂ c = prE ℂ c ∧ prE ℂ c * a.map w.embedding = prE ℂ c ∧
      b.map w.embedding * prE ℂ c = 0 ∧ prE ℂ c * b.map w.embedding = 0 := by
  rw [← prE_map_ringHom F c w.embedding]
  simp only [← Matrix.map_mul, h.ae, h.ea, h.be, h.eb]
  simp

theorem Blk.pairing_stdFrame_eq_blockPlaneBoundaryTerm (h : Blk c a b) (ζ : PlacewiseMatrix F) :
    planeFramePairing (fromRows a b) (standardFrame ζ) = blockPlaneBoundaryTerm a b (c := c) fun w => (ζ w).submatrix Subtype.val Subtype.val := by
  rw [pair_std]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨h1, -, h3, h4⟩ := h.emb w
  set A := a.map w.embedding
  set B := b.map w.embedding
  have e1 : extensionByZero₂ ((ζ w).submatrix Subtype.val Subtype.val : Matrix (BIx c) (BIx c) ℂ) * B =
      (1 - prE ℂ c) * ζ w * B := by
    rw [← restriction_conj_eq_submatrix, extensionByZero₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, restriction_conjTranspose_mul_self, Matrix.mul_assoc _ (rsM c)ᴴ, restriction_conjTranspose_mul_self,
      mul_assoc, sub_mul 1 _ B, h4, one_mul, sub_zero]
  have e2 : A - ζ w * B = (A - (1 - prE ℂ c) * ζ w * B) * (1 - prE ℂ c * (ζ w * B)) := by
    rw [mul_sub, mul_one, ← mul_assoc _ (prE ℂ c), sub_mul A _ (prE ℂ c), h1, mul_assoc _ B, h3]
    simp only [mul_zero, sub_zero, mul_one, sub_mul, one_mul, mul_assoc]
    abel
  rw [e1, e2, det_mul, det_one_sub_mul_comm, mul_assoc (ζ w), h3]
  simp

theorem Blk.pairing_add_prE_eq_det_mul_boundaryTerm (h : Blk c a b) (z : BoundaryCoordinates F c) : planeFramePairing (fromRows a (b + prE F c)) (standardFrame (bzM z)) =
    (∏ _w : InfinitePlace F, (1 + prE ℂ c).det) * blockPlaneBoundaryTerm a b z := by
  rw [pair_std, blockPlaneBoundaryTerm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨-, h2, -, h4⟩ := h.emb w
  rw [← det_mul, Matrix.map_add _ (map_add _), prE_map_ringHom, bzM]
  congr 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, h2, h4, extensionByZero_mul_prE, prE_mul_self, ← mul_assoc, prE_mul_extensionByZero, zero_mul]
  abel

theorem continuous_blockPlaneBoundaryTerm : Continuous (blockPlaneBoundaryTerm (c := c) a b) := by
  refine continuous_finset_prod _ fun w _ => Continuous.matrix_det ?_
  exact continuous_const.sub (((continuous_const.matrix_mul (continuous_apply w)).matrix_mul
    continuous_const).matrix_mul continuous_const)

theorem Blk.lim (h : Blk c a b) {ζ : ℕ → PlacewiseMatrix F} {z : BoundaryCoordinates F c} (hs : IsStandardBoundarySequence ζ ⟨c, z⟩) :
    Tendsto (fun m => planeFramePairing (fromRows a b) (standardFrame (ζ m))) atTop (𝓝 (blockPlaneBoundaryTerm a b z)) := by
  simp only [h.pairing_stdFrame_eq_blockPlaneBoundaryTerm]
  refine (continuous_blockPlaneBoundaryTerm.tendsto z).comp ?_
  exact tendsto_pi_nhds.2 fun w => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hs.lim w i j

theorem Gd.blk (h : Gd c X) (A : Matrix BlockIndex₅ BlockIndex₅ F) : ∃ a b, Blk c a b ∧ compressionWithIdentity (prP F c) A * plL c X = fromRows a b ∧
    compressionWithIdentity (prP F c) A * (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) =
      fromRows a (b + prE F c) := by
  set M := compressionWithIdentity (prP F c) A * plL c X with hM
  have h1 : M * prE F c = inJ F * prE F c := h.bar_le A
  have h2 : prU F c * M = inJ F * prE F c := by
    rw [hM, ← Matrix.mul_assoc, compressionWithIdentity, mul_add, ← mul_assoc, ← mul_assoc, prU_mul_prP, mul_sub, prU_mul_prP]
    simpa using h.ul
  have h3 : prV F c * M = 0 := by
    rw [hM, ← Matrix.mul_assoc, compressionWithIdentity, mul_add, ← mul_assoc, ← mul_assoc, prV_mul_prP, mul_sub, prV_mul_prP]
    simpa using prV_mul_plane_eq_zero
  have h4 : prP F c * (fromRows 0 (prE F c) : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) = 0 := by simp [prP, fromBlocks_mul_fromRows, one_sub_prE_mul_prE]
  have h5 : fromRows X 1 = plL c X + fromRows 0 (prE F c) := by
    ext (i | i) j <;> simp [plL]
  rw [← fromRows_toRows M] at h1 h2 h3
  simp only [inJ, prU, prV, fromRows_mul, fromBlocks_mul_fromRows, fromRows_ext_iff, ← fromRows_zero,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at h1 h2 h3
  refine ⟨M.toRows₁, M.toRows₂, ⟨h1.1, h2.1, h1.2, h3.2⟩, (fromRows_toRows M).symm, ?_⟩
  rw [h5, Matrix.mul_add, ← hM, compressionWithIdentity, Matrix.add_mul, Matrix.mul_assoc, h4, Matrix.sub_mul, h4]
  ext (i | i) j <;> simp [toRows₁, toRows₂]

theorem form_std (X : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (w : InfinitePlace F) :
    ((fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F).map w.embedding)ᴴ * Sfm ℂ *
      (fromRows X 1 : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F).map w.embedding =
      X.map w.embedding + (X.map w.embedding)ᴴ := by
  rw [form_emb, form_rows, conjTransposeOverField_one, one_mul, mul_one, Matrix.map_add _ (map_add _), conjTransposeOverField_map_embedding]

theorem Gd.semi' (h : Gd c X) : IsSemi (fromRows X 1) := by
  refine ⟨fun u v huv => ?_, fun w => by rw [form_std]; exact (h.pos w).posSemidef⟩
  funext i
  simpa [fromRows_mulVec] using congrFun huv (Sum.inr i)

theorem neg_form_stdFrame (ζ : PlacewiseMatrix F) (w : InfinitePlace F) :
    -((standardFrame ζ w)ᴴ * Sfm ℂ * standardFrame ζ w) = -(ζ w + (ζ w)ᴴ) := by
  rw [standardFrame, conjTranspose_fromRows_eq_fromCols_conjTranspose, Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

theorem weak_approximation_by_block_planes {z : BoundaryCoordinates F c} (hz : InBoundaryDomain z) {ε : ℝ} (hε : 0 < ε) : ∃ X, Gd c X ∧
    ‖planeFramePairing (fromRows X 1) (standardFrame (bzM z))‖ ^ 2 /
      ((∏ w : InfinitePlace F, (X.map w.embedding + (X.map w.embedding)ᴴ).det.re) * petF (standardFrame (bzM z))) < 1 + ε := by
  have hd := UniformisedCompactification.UnitaryWeakApproximation₂.dense_emb (F := F)
  have h1 : ∀ i j : Fin IwahoriModel.Rank.r, ∃ u : ℕ → F,
      Tendsto (fun n (w : InfinitePlace F) => w.embedding (u n)) atTop (𝓝 fun w => (-(extensionByZero₂ (z w))ᴴ) i j) := by
    intro i j
    obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 (hd fun w => (-(extensionByZero₂ (z w))ᴴ) i j)
    choose u hu using hs
    exact ⟨u, hl.congr fun n => (hu n).symm⟩
  choose u hu using h1
  let Y : ℕ → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F := fun n =>
    prE F c + (1 - prE F c) * (Matrix.of fun i j => u i j n) * (1 - prE F c)
  have hY : ∀ w : InfinitePlace F, Tendsto (fun n => (Y n).map w.embedding) atTop (𝓝 (-(bzM z w)ᴴ)) := by
    intro w
    have t1 : Tendsto (fun n => (Matrix.of fun i j => u i j n).map w.embedding) atTop (𝓝 (-(extensionByZero₂ (z w))ᴴ)) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 (hu i j) w
    have t2 := ((t1.const_mul (1 - prE ℂ c)).mul_const (1 - prE ℂ c)).const_add (prE ℂ c)
    convert t2 using 2
    · simp only [Y]
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, one_sub_prE_map_ringHom, prE_map_ringHom]
    · rw [bzM, conjTranspose_sub, prE_conjTranspose, extensionByZero_conjTranspose]
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, extensionByZero_mul_prE, prE_mul_extensionByZero, zero_mul]
      abel
  have hH : ∀ w : InfinitePlace F, Tendsto (fun n => (Y n).map w.embedding + ((Y n).map w.embedding)ᴴ) atTop
      (𝓝 (-(bzM z w + (bzM z w)ᴴ))) := by
    intro w
    have := (hY w).add ((continuous_id.matrix_conjTranspose.tendsto _).comp (hY w))
    have e : -(bzM z w + (bzM z w)ᴴ) = -(bzM z w)ᴴ + (id (-(bzM z w)ᴴ))ᴴ := by simp
    rw [e]; exact this
  have hD := boundaryLift_mem_domain hz
  have hP : ∀ w : InfinitePlace F, ∀ᶠ n in atTop, ((Y n).map w.embedding + ((Y n).map w.embedding)ᴴ).PosDef := by
    intro w
    obtain ⟨e, he, h⟩ := ComplexMatrixInequalities.eventually_low (hD w) (fun n => isHermitian_add_transpose_self _)
      fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hH w) i) j
    filter_upwards [h] with n hn
    simpa using hn.add (ComplexMatrixInequalities.smul_one_posDef he)
  have cd : Continuous fun M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ => M.det := continuous_id.matrix_det
  set p := ∏ w : InfinitePlace F, (-(bzM z w + (bzM z w)ᴴ)).det.re with hp
  have hpe : petF (standardFrame (bzM z)) = p := by simp only [petF, neg_form_stdFrame, hp]
  have hp0 : 0 < p := Finset.prod_pos fun w _ => (Complex.lt_def.1 (hD w).det_pos).1
  have t1 : Tendsto (fun n => ‖planeFramePairing (fromRows (Y n) 1) (standardFrame (bzM z))‖) atTop (𝓝 p) := by
    simp only [pair_std, norm_prod]
    refine tendsto_finset_prod _ fun w _ => ?_
    have t := ((cd.tendsto _).comp ((hY w).sub_const (bzM z w))).norm
    convert t using 2
    · simp
    · rw [Complex.re_eq_norm.2 (hD w).det_pos.le]
      congr 2; abel
  have t2 : Tendsto (fun n => ∏ w : InfinitePlace F,
      ((Y n).map w.embedding + ((Y n).map w.embedding)ᴴ).det.re) atTop (𝓝 p) :=
    tendsto_finset_prod _ fun w _ => (Complex.continuous_re.tendsto _).comp ((cd.tendsto _).comp (hH w))
  have t3 := (t1.pow 2).div (t2.mul_const p) (mul_pos hp0 hp0).ne'
  rw [pow_two p, div_self (mul_pos hp0 hp0).ne'] at t3
  obtain ⟨n, hn1, hn2⟩ := ((t3.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))).and
    (Filter.eventually_all.2 hP)).exists
  refine ⟨Y n, ⟨?_, ?_, hn2⟩, by rw [hpe]; exact hn1⟩
  · simp only [Y]; rw [add_mul, mul_assoc, one_sub_prE_mul_prE, prE_mul_self, mul_zero, add_zero]
  · simp only [Y]; rw [mul_add, ← mul_assoc, ← mul_assoc, prE_mul_one_sub, prE_mul_self, zero_mul, zero_mul, add_zero]

end UnitaryCusps.CuspProjectorGeometry
end
end
