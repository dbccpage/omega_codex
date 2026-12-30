import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem inv_small {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ b, κ * euclideanNormSq b ≤ matrixQuadForm Q b) (u : Fin IwahoriModel.Rank.r → ℂ) : κ * matrixQuadForm Q⁻¹ u ≤ euclideanNormSq u := by
  set x := Q⁻¹ *ᵥ u with hx
  set B := matrixQuadForm Q⁻¹ u with hB
  have hB0 : 0 ≤ B := quad_nonneg hQ.inv u
  have e1 : matrixQuadForm Q x = B := quad_inv hQ u
  have h1 : κ * euclideanNormSq x ≤ B := e1 ▸ h x
  have cs := quad_cs Matrix.PosDef.one x u
  rw [inv_one, quad_one, quad_one] at cs
  have e2 : B = (star x ⬝ᵥ u).re := by
    rw [hB, matrixQuadForm, ← re_star_dot u x]
  have h3 : B ≤ ‖star x ⬝ᵥ u‖ := e2 ▸ Complex.re_le_norm _
  have h4 : B ^ 2 ≤ euclideanNormSq x * euclideanNormSq u := (pow_le_pow_left₀ hB0 h3 2).trans cs
  have hu0 := euclideanNormSq_nonneg u
  rcases hB0.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · have h5 : B * (κ * B) ≤ B * euclideanNormSq u := by nlinarith
    exact le_of_mul_le_mul_left h5 h0

theorem vec_bd (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) {C : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ C)
    (a b : Fin IwahoriModel.Rank.r → ℂ) (i : Fin IwahoriModel.Rank.r) : ‖(a - M *ᵥ b) i‖ ≤ ∑ k, ‖a k‖ + C * ∑ j, ‖b j‖ := by
  have e : (a - M *ᵥ b) i = a i - ∑ j, M i j * b j := by simp [mulVec, dotProduct]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun k => ‖a k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)

theorem normSq_le_rank_mul_sq {u : Fin IwahoriModel.Rank.r → ℂ} {X : ℝ} (hu : ∀ i, ‖u i‖ ≤ X) : euclideanNormSq u ≤ (IwahoriModel.Rank.r : ℝ) * X ^ 2 := by
  unfold euclideanNormSq
  have : ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin IwahoriModel.Rank.r, X ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
  simpa using this

theorem place_bdd {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (w : InfinitePlace F) (a b : Fin IwahoriModel.Rank.r → ℂ)
    (hb : ∀ i, i ≤ δ.1 → b i = 0) :
    ∃ K : ℝ, ∀ᶠ m in atTop, majorantNormSq (fromRows (ζ m w) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim a b) ≤ K := by
  obtain ⟨κ, hκ, hlow⟩ := low_q hs w
  obtain ⟨C, hC⟩ := hs.bdd
  set X := ∑ k, ‖a k‖ + C / 2 * ∑ j, ‖b j‖ with hX
  set Sb := ∑ j, ‖b j‖ with hSb
  refine ⟨2 * ((IwahoriModel.Rank.r : ℝ) * X ^ 2 / κ) + 1 / 2 * (2 * C * Sb * Sb), ?_⟩
  filter_upwards [hlow] with m hm
  have hP := hs.dom m w
  rw [majorantNormSq_fromRows_eq _ hP]
  have hM : ∀ i j, ‖((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) i j‖ ≤ C / 2 := by
    intro i j
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, h2]
    linarith [(hC m w i j).1]
  have hnu : euclideanNormSq (a - ((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) *ᵥ b) ≤ (IwahoriModel.Rank.r : ℝ) * X ^ 2 :=
    normSq_le_rank_mul_sq (vec_bd _ hM a b)
  have h1 : matrixQuadForm (-(ζ m w + (ζ m w)ᴴ))⁻¹ (a - ((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) *ᵥ b) ≤
      (IwahoriModel.Rank.r : ℝ) * X ^ 2 / κ := by
    rw [le_div_iff₀ hκ]
    have := inv_small hP hκ hm (a - ((1 / 2 : ℂ) • (ζ m w - (ζ m w)ᴴ)) *ᵥ b)
    linarith
  have h2 : matrixQuadForm (-(ζ m w + (ζ m w)ᴴ)) b ≤ 2 * C * Sb * Sb := by
    have := cross_le (Q := -(ζ m w + (ζ m w)ᴴ)) (c := δ.1) (K := 2 * C)
      (fun i j hj => r_bound hC m w (Or.inr hj)) b b hb
    exact (Complex.re_le_norm _).trans this
  linarith

theorem std_bdd {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (t : BlockIndex₅ → F)
    (ht : ∀ i, i ≤ δ.1 → t (Sum.inr i) = 0) : ∃ K : ℝ, ∀ᶠ m in atTop, nrmF (standardFrame (ζ m)) t ≤ K := by
  have key : ∀ w : InfinitePlace F, ∃ K : ℝ, ∀ᶠ m in atTop, majorantNormSq (standardFrame (ζ m) w) (vectorAtPlace w t) ≤ K := by
    intro w
    obtain ⟨K, hK⟩ := place_bdd h w (fun i => w.embedding (t (Sum.inl i))) (fun i => w.embedding (t (Sum.inr i)))
      (fun i hi => by simp [ht i hi])
    refine ⟨K, hK.mono fun m hm => ?_⟩
    have e : vectorAtPlace w t = Sum.elim (fun i => w.embedding (t (Sum.inl i))) (fun i => w.embedding (t (Sum.inr i))) := by
      funext i; rcases i with i | i <;> rfl
    rw [e]
    exact hm
  choose K hK using key
  refine ⟨∏ w, K w, ?_⟩
  have hall := (Filter.eventually_all (ι := InfinitePlace F)).2 hK
  filter_upwards [hall] with m hm
  rw [nrm_eq]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => hm w
  exact MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame _ (std_neg (h.dom m) w) _

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling

def hC (x y : BlockIndex₅ → ℂ) : ℂ := star x ⬝ᵥ (Sfm ℂ *ᵥ y)

theorem hC_add_l (x x' y : BlockIndex₅ → ℂ) : hC (x + x') y = hC x y + hC x' y := by
  simp [hC, star_add, add_dotProduct]
theorem hC_add_r (x y y' : BlockIndex₅ → ℂ) : hC x (y + y') = hC x y + hC x y' := by
  simp [hC, mulVec_add, dotProduct_add]
theorem hC_smul_l (c : ℂ) (x y : BlockIndex₅ → ℂ) : hC (c • x) y = star c * hC x y := by
  simp [hC, star_smul, smul_dotProduct]
theorem hC_smul_r (c : ℂ) (x y : BlockIndex₅ → ℂ) : hC x (c • y) = c * hC x y := by
  simp [hC, mulVec_smul, dotProduct_smul]

theorem splitForm_conjTranspose : (Sfm ℂ)ᴴ = Sfm ℂ := by
  unfold Sfm; simp [fromBlocks_conjTranspose]
theorem splitForm_mul_self₂ : Sfm ℂ * Sfm ℂ = 1 := by
  unfold Sfm; simp [fromBlocks_multiply, fromBlocks_one]

theorem hC_star (x y : BlockIndex₅ → ℂ) : star (hC x y) = hC y x := by
  unfold hC
  rw [star_dotProduct, star_star, star_mulVec, splitForm_conjTranspose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem hC_E {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x y : BlockIndex₅ → ℂ) :
    hC (E *ᵥ x) y = -hC x (E *ᵥ y) := by
  unfold hC
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hs, neg_mulVec, dotProduct_neg, mulVec_mulVec]

theorem form_entry {n : Type} [Fintype n] (Z : Matrix BlockIndex₅ n ℂ) (i j : n) :
    (Zᴴ * Sfm ℂ * Z) i j = hC (fun a => Z a i) (fun a => Z a j) := by
  unfold hC
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply]

theorem skew_of {E : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hq : E * E = 0) :
    Eᴴ * Sfm ℂ = -(Sfm ℂ * E) := by
  rw [conjTranspose_add, conjTranspose_one] at hU
  have h1 : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = 0 := by
    have e : Eᴴ * Sfm ℂ + Sfm ℂ * E + Eᴴ * Sfm ℂ * E = (1 + Eᴴ) * Sfm ℂ * (1 + E) - Sfm ℂ := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * Sfm ℂ * E = 0 := by
    have := congrArg (· * E) h1
    simp only [add_mul, Matrix.zero_mul, Matrix.mul_assoc, hq, Matrix.mul_zero, add_zero, zero_add] at this
    simpa [Matrix.mul_assoc] using this
  rw [h2, add_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem hC_expand (x y : BlockIndex₅ → ℂ) : hC x y =
    ∑ i, (star (x (Sum.inl i)) * y (Sum.inr i) + star (x (Sum.inr i)) * y (Sum.inl i)) := by
  unfold hC Sfm
  simp [dotProduct, mulVec, fromBlocks, Fintype.sum_sum_type, Finset.sum_add_distrib, Matrix.one_apply]

section Mon
variable {E : Matrix BlockIndex₅ BlockIndex₅ ℂ}

theorem im_form (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (x : BlockIndex₅ → ℂ) : (hC x (E *ᵥ x)).re = 0 := by
  have h := hC_star x (E *ᵥ x)
  rw [hC_E hs] at h
  have := congrArg Complex.re h
  simp at this; linarith

theorem E_E (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0) (x : BlockIndex₅ → ℂ) :
    hC (E *ᵥ x) (E *ᵥ x) = 0 := by
  rw [hC_E hs, mulVec_mulVec, hq]; simp [hC]

theorem line_form (hs : Eᴴ * Sfm ℂ = -(Sfm ℂ * E)) (hq : E * E = 0) (x : BlockIndex₅ → ℂ) (y : ℝ) :
    (hC (x + ((y : ℂ) * Complex.I) • (E *ᵥ x)) (x + ((y : ℂ) * Complex.I) • (E *ᵥ x))).re =
      (hC x x).re - 2 * y * (hC x (E *ᵥ x)).im := by
  have e1 : hC (E *ᵥ x) x = -hC x (E *ᵥ x) := by
    have := hC_E hs x x; exact this
  simp only [hC_add_l, hC_add_r, hC_smul_l, hC_smul_r, E_E hs hq, e1]
  have hr := im_form hs x
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hr]
  ring

end Mon

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure IsUnitaryMonodromy (E : Matrix BlockIndex₅ BlockIndex₅ F) : Prop where
  mon : IsMon E
  uni : ∀ w : InfinitePlace F, (1 + E.map w.embedding)ᴴ * Sfm ℂ * (1 + E.map w.embedding) = Sfm ℂ

theorem map_one_add (E : Matrix BlockIndex₅ BlockIndex₅ F) (w : InfinitePlace F) :
    (1 + E).map w.embedding = 1 + E.map w.embedding := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]

theorem isUnitaryMonodromy_of_unitary {E : Matrix BlockIndex₅ BlockIndex₅ F} (hE : IsMon E) {γ : GL BlockIndex₅ F} (hγ : IsUni γ) (e : γ.val = 1 + E) : IsUnitaryMonodromy E :=
  ⟨hE, fun w => by rw [← map_one_add, ← e]; exact FrameStability.uni_place hγ w⟩

theorem neg_const {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    IsNeg (fun _ => z : InfiniteFrame F) := fun _ => hz

theorem IsUnitaryMonodromy.sq {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) :
    E.map w.embedding * E.map w.embedding = 0 := by
  rw [← Matrix.map_mul, h.mon.2.1]; simp

theorem IsUnitaryMonodromy.skew {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) :
    (E.map w.embedding)ᴴ * Sfm ℂ = -(Sfm ℂ * E.map w.embedding) := skew_of (h.uni w) (h.sq w)

theorem IsUnitaryMonodromy.neg {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) (s : ℂ) (hs : 0 ≤ s.im)
    (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (-(((1 + s • E.map w.embedding) * z)ᴴ * Sfm ℂ * ((1 + s • E.map w.embedding) * z))).PosDef :=
  h.mon.2.2 s hs (fun _ => z) (neg_const hz) w

theorem IsUnitaryMonodromy.dual {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) (b v : BlockIndex₅ → F) :
    hC (vectorAtPlace w b) (vectorAtPlace w (E *ᵥ v)) = -hC (vectorAtPlace w (E *ᵥ b)) (vectorAtPlace w v) := by
  rw [vectorAtPlace_mulVec, vectorAtPlace_mulVec, hC_E (h.skew w), neg_neg]

theorem IsUnitaryMonodromy.conj {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) {P : GL BlockIndex₅ F} (hP : IsUni P) :
    IsUnitaryMonodromy (P⁻¹.val * E * P.val) := by
  have h1 : P.val * P⁻¹.val = 1 := val_mul_inv P
  have h2 : P⁻¹.val * P.val = 1 := val_inv_mul P
  have hsq : (P⁻¹.val * E * P.val) * (P⁻¹.val * E * P.val) = 0 := by
    calc _ = P⁻¹.val * E * (P.val * P⁻¹.val) * E * P.val := by simp only [Matrix.mul_assoc]
      _ = P⁻¹.val * (E * E) * P.val := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = 0 := by rw [h.mon.2.1]; simp
  have hw : ∀ (w : InfinitePlace F) (s : ℂ), 1 + s • (P⁻¹.val * E * P.val).map w.embedding =
      P⁻¹.val.map w.embedding * (1 + s • E.map w.embedding) * P.val.map w.embedding := by
    intro w s
    have h2' : P⁻¹.val.map w.embedding * P.val.map w.embedding = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2', Matrix.map_mul, Matrix.map_mul]
    simp [Matrix.mul_assoc]
  refine ⟨⟨?_, hsq, ?_⟩, ?_⟩
  · intro h0
    apply h.mon.1
    calc E = (P.val * P⁻¹.val) * E * (P.val * P⁻¹.val) := by rw [h1]; simp
      _ = P.val * (P⁻¹.val * E * P.val) * P⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  · intro s hs Z hZ
    have e : complexFrameAction (placewiseUnipotent (P⁻¹.val * E * P.val) s) Z = actF P⁻¹.val (complexFrameAction (placewiseUnipotent E s) (actF P.val Z)) := by
      funext w
      simp only [complexFrameAction, placewiseUnipotent, actF]
      rw [hw w s]; simp only [Matrix.mul_assoc]
    rw [e]
    exact act_neg (uni_inverse hP) (h.mon.2.2 s hs _ (act_neg hP hZ))
  · intro w
    have := hw w 1
    simp only [one_smul] at this
    rw [this]
    have a1 := FrameStability.uni_place hP w
    have a2 := FrameStability.uni_place (uni_inverse hP) w
    rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = (P.val.map w.embedding)ᴴ * ((1 + E.map w.embedding)ᴴ * ((P⁻¹.val.map w.embedding)ᴴ * Sfm ℂ *
          P⁻¹.val.map w.embedding) * (1 + E.map w.embedding)) * P.val.map w.embedding := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2, h.uni w, a1]

def bas (i : BlockIndex₅) : BlockIndex₅ → F := Pi.single i 1

theorem hC_bas_inl (w : InfinitePlace F) (i : Fin IwahoriModel.Rank.r) (y : BlockIndex₅ → ℂ) : hC (vectorAtPlace w (bas (Sum.inl i))) y = y (Sum.inr i) := by
  simp [hC_expand, bas, vectorAtPlace, Pi.single_apply]
theorem hC_bas_inr (w : InfinitePlace F) (i : Fin IwahoriModel.Rank.r) (y : BlockIndex₅ → ℂ) : hC (vectorAtPlace w (bas (Sum.inr i))) y = y (Sum.inl i) := by
  simp [hC_expand, bas, vectorAtPlace, Pi.single_apply]

theorem vectorEmbedding_zero (w : InfinitePlace F) : vectorAtPlace w (0 : BlockIndex₅ → F) = 0 := by
  funext i; simp [vectorAtPlace]

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def hermitianOfSkewBlock (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := (-Complex.I) • B

theorem quad_cont (β : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Continuous fun x => matrixQuadForm β x := by
  unfold matrixQuadForm
  exact Complex.continuous_re.comp (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))

theorem quad_scale (β : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (t : ℝ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm β ((t : ℂ) • x) = t ^ 2 * matrixQuadForm β x := by
  unfold matrixQuadForm
  rw [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp [smul_eq_mul, pow_two, mul_assoc, Complex.re_ofReal_mul]

theorem continuous_vectorNormSq : Continuous fun x : Fin IwahoriModel.Rank.r → ℂ => euclideanNormSq x := by
  unfold euclideanNormSq
  fun_prop

theorem vectorNormSq_real_smul (t : ℝ) (x : Fin IwahoriModel.Rank.r → ℂ) : euclideanNormSq ((t : ℂ) • x) = t ^ 2 * euclideanNormSq x := by
  unfold euclideanNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem pos_low (β : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hp : ∀ x, x ≠ 0 → 0 < matrixQuadForm β x) :
    ∃ l : ℝ, 0 < l ∧ ∀ x, l * euclideanNormSq x ≤ matrixQuadForm β x := by
  set S : Set (Fin IwahoriModel.Rank.r → ℂ) := {x | euclideanNormSq x = 1} with hS
  have hcl : IsClosed S := isClosed_eq continuous_vectorNormSq continuous_const
  have hbd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : ‖x i‖ ^ 2 ≤ euclideanNormSq x :=
      Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [show euclideanNormSq x = 1 from hx] at h1
    nlinarith [norm_nonneg (x i)]
  have hne : S.Nonempty := ⟨Pi.single ⟨0, IwahoriModel.Rank.pos⟩ 1, by
    show euclideanNormSq _ = 1
    unfold euclideanNormSq
    rw [Finset.sum_eq_single ⟨0, IwahoriModel.Rank.pos⟩ (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp⟩
  obtain ⟨x0, hx0, hmin⟩ := (Metric.isCompact_of_isClosed_isBounded hcl hbd).exists_isMinOn hne
    (quad_cont β).continuousOn
  have hx0' : x0 ≠ 0 := fun h => by
    have : euclideanNormSq x0 = 1 := hx0
    rw [h] at this; simp [euclideanNormSq] at this
  refine ⟨matrixQuadForm β x0, hp x0 hx0', fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [euclideanNormSq, matrixQuadForm]
  have hn : 0 < euclideanNormSq x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by
      have : 0 < ‖x i‖ := norm_pos_iff.mpr (by simpa using hi)
      positivity⟩
  set t : ℝ := 1 / Real.sqrt (euclideanNormSq x) with ht
  have hs := Real.sq_sqrt hn.le
  have hsq : 0 < Real.sqrt (euclideanNormSq x) := Real.sqrt_pos.mpr hn
  have ht2 : t ^ 2 * euclideanNormSq x = 1 := by rw [ht, div_pow, hs]; field_simp
  have hmem : (t : ℂ) • x ∈ S := by show euclideanNormSq _ = 1; rw [vectorNormSq_real_smul, ht2]
  have h1 : matrixQuadForm β x0 ≤ matrixQuadForm β ((t : ℂ) • x) := hmin hmem
  rw [quad_scale] at h1
  have ht0 : 0 < t ^ 2 := by rw [ht]; positivity
  have : matrixQuadForm β x0 * (t ^ 2 * euclideanNormSq x) ≤ t ^ 2 * matrixQuadForm β x := by rw [ht2, mul_one]; exact h1
  nlinarith

theorem shift_form (ζ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hB : Bᴴ = -B) (u : ℂ) :
    -((ζ + u • B) + (ζ + u • B)ᴴ) = -(ζ + ζᴴ) + ((2 * u.im : ℝ) : ℂ) • hermitianOfSkewBlock B := by
  have hu : u - star u = 2 * u.im * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [conjTranspose_add, conjTranspose_smul, hB]
  ext i j
  simp only [hermitianOfSkewBlock, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  push_cast
  linear_combination (-(B i j)) * hu

theorem shift_skew (ζ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hB : Bᴴ = -B) (u : ℂ) :
    (ζ + u • B) - (ζ + u • B)ᴴ = (ζ - ζᴴ) + ((2 * u.re : ℝ) : ℂ) • B := by
  have hu : u + star u = 2 * u.re := by
    apply Complex.ext <;> simp
    ring
  rw [conjTranspose_add, conjTranspose_smul, hB]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  push_cast
  linear_combination (B i j) * hu

theorem quad_add (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm (A + B) x = matrixQuadForm A x + matrixQuadForm B x := by
  unfold matrixQuadForm
  rw [add_mulVec, dotProduct_add, Complex.add_re]

theorem beta_herm {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hB : Bᴴ = -B) : (hermitianOfSkewBlock B).IsHermitian := by
  unfold hermitianOfSkewBlock IsHermitian
  rw [conjTranspose_smul, hB]
  simp

structure IsSkewCuspBlock (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (c : Fin IwahoriModel.Rank.r) : Prop where
  skew : ∀ w : InfinitePlace F, (B.map w.embedding)ᴴ = -B.map w.embedding
  pos : ∀ (w : InfinitePlace F) x, 0 ≤ matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x
  supp : ∀ i j, c < i ∨ c < j → B i j = 0
  low : ∀ w : InfinitePlace F, ∃ l : ℝ, 0 < l ∧ ∀ x, l * matrixQuadForm (initialProjector c) x ≤ matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x

def placewiseTranslate (ζ : PlacewiseMatrix F) (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F) (u : ℂ) : PlacewiseMatrix F := fun w => ζ w + u • B.map w.embedding

theorem translate_mem_domain {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} {c : Fin IwahoriModel.Rank.r} (h : IsSkewCuspBlock B c) {ζ : PlacewiseMatrix F}
    (hζ : InDom ζ) {u : ℂ} (hu : 0 ≤ u.im) : InDom (placewiseTranslate ζ B u) := by
  intro w
  unfold placewiseTranslate
  rw [shift_form _ _ (h.skew w)]
  have hQ := hζ w
  refine posdef_of_quad (hQ.isHermitian.add ?_) fun x hx => ?_
  · unfold IsHermitian
    rw [conjTranspose_smul, (beta_herm (h.skew w)).eq]
    simp
  · rw [quad_add, quad_smul]
    have a := (quadForm_pos_of_posDef hQ hx)
    have b := h.pos w x
    have : 0 ≤ 2 * u.im * matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x := by positivity
    linarith

theorem diag_neg {ζ : PlacewiseMatrix F} (hζ : InDom ζ) (w : InfinitePlace F) (i : Fin IwahoriModel.Rank.r) : (ζ w i i).re < 0 := by
  have := (hζ w).diag_pos (i := i)
  have h2 := (Complex.lt_def.1 this).1
  have h3 := diag_re (ζ w) i
  simp only [Complex.zero_re] at h2
  linarith

theorem quad_proj_nonneg (c : Fin IwahoriModel.Rank.r) (x : Fin IwahoriModel.Rank.r → ℂ) : 0 ≤ matrixQuadForm (initialProjector c) x := by
  unfold matrixQuadForm initialProjector
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · rw [one_mul, Complex.star_def, Complex.conj_mul']; norm_cast; positivity
  · simp

theorem proj_herm (c : Fin IwahoriModel.Rank.r) : (initialProjector c).IsHermitian := by
  unfold initialProjector
  apply isHermitian_diagonal_of_self_adjoint
  show star _ = _
  funext i
  by_cases h : i ≤ c <;> simp [h]

theorem quad_sub_proj (Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (c : Fin IwahoriModel.Rank.r) (R : ℝ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (Q - (R : ℂ) • initialProjector c) x = matrixQuadForm Q x - R * matrixQuadForm (initialProjector c) x := by
  unfold matrixQuadForm
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]

theorem std_arc {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} {c : Fin IwahoriModel.Rank.r} (h : IsSkewCuspBlock B c) {ζ : PlacewiseMatrix F}
    (hζ : InDom ζ) (u : ℕ → ℂ) (R : ℝ) (hp : ∀ m, 0 ≤ (u m).im) (hR : ∀ m, |(u m).re| ≤ R)
    (ht : Tendsto (fun m => (u m).im) atTop atTop) :
    IsStandardBoundarySequence (fun m => placewiseTranslate ζ B (u m)) ⟨c, fun w i j => ζ w i.1 j.1⟩ := by
  have hz : ∀ (w : InfinitePlace F) (i j : Fin IwahoriModel.Rank.r), c < i ∨ c < j → B.map w.embedding i j = 0 := fun w i j hij => by
    simp [h.supp i j hij]
  have hent : ∀ m (w : InfinitePlace F) (i j : Fin IwahoriModel.Rank.r), c < i ∨ c < j → placewiseTranslate ζ B (u m) w i j = ζ w i j := fun m w i j hij => by
    simp [placewiseTranslate, h.supp i j hij]
  refine ⟨fun m => translate_mem_domain h hζ (hp m), ?_, ?_, ?_, ?_⟩
  · intro w
    have := (hζ w).submatrix (e := fun i : BIx c => i.1) Subtype.val_injective
    convert this using 1
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply, Matrix.submatrix_apply]
    rfl
  · intro w i j
    simp only [hent _ w i.1 j.1 (Or.inl i.2)]
    exact tendsto_const_nhds
  · obtain ⟨C, hC⟩ := finite_bound (F := F) fun w =>
      ∑ i, ∑ j, (‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ + ‖ζ w i j‖)
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
    have nn : ∀ (w : InfinitePlace F) (a b : Fin IwahoriModel.Rank.r), 0 ≤ ‖(ζ w - (ζ w)ᴴ) a b‖ + 2 * R * ‖B.map w.embedding a b‖ + ‖ζ w a b‖ :=
      fun w a b => by positivity
    have hsum : ∀ (w : InfinitePlace F) (i j : Fin IwahoriModel.Rank.r), ‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ + ‖ζ w i j‖ ≤ C :=
      fun w i j => le_trans (le_trans (Finset.single_le_sum (f := fun j => ‖(ζ w - (ζ w)ᴴ) i j‖ +
        2 * R * ‖B.map w.embedding i j‖ + ‖ζ w i j‖) (fun b _ => nn w i b) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i => ∑ j, (‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ +
          ‖ζ w i j‖)) (fun a _ => Finset.sum_nonneg fun b _ => nn w a b) (Finset.mem_univ i))) (hC w)
    refine ⟨C, fun m w i j => ⟨?_, fun hij => ?_⟩⟩
    · unfold placewiseTranslate
      rw [shift_skew _ _ (h.skew w)]
      have h1 : ‖((ζ w - (ζ w)ᴴ) + ((2 * (u m).re : ℝ) : ℂ) • B.map w.embedding) i j‖ ≤
          ‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ := by
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have : |(2 : ℝ)| * |(u m).re| ≤ 2 * R := by
          simpa using mul_le_mul_of_nonneg_left (hR m) (by norm_num : (0 : ℝ) ≤ 2)
        gcongr
      have := hsum w i j
      have : 0 ≤ ‖ζ w i j‖ := norm_nonneg _
      linarith
    · show ‖placewiseTranslate ζ B (u m) w i j‖ ≤ C
      rw [hent m w i j hij]
      have := hsum w i j
      have : 0 ≤ ‖(ζ w - (ζ w)ᴴ) i j‖ + 2 * R * ‖B.map w.embedding i j‖ := by positivity
      linarith
  · intro w R'
    obtain ⟨l, hl, hlq⟩ := h.low w
    have : ∀ᶠ m in atTop, R' ≤ 2 * (u m).im * l := by
      have := (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hl
      exact this.eventually_ge_atTop R'
    filter_upwards [this] with m hm
    show (-(placewiseTranslate ζ B (u m) w + (placewiseTranslate ζ B (u m) w)ᴴ) - (R' : ℂ) • initialProjector c).PosDef
    unfold placewiseTranslate
    rw [shift_form _ _ (h.skew w)]
    have hQ := hζ w
    have hH : (-(ζ w + (ζ w)ᴴ) + ((2 * (u m).im : ℝ) : ℂ) • hermitianOfSkewBlock (B.map w.embedding)).IsHermitian := by
      refine hQ.isHermitian.add ?_
      unfold IsHermitian
      rw [conjTranspose_smul, (beta_herm (h.skew w)).eq]
      simp
    have hH2 : (-(ζ w + (ζ w)ᴴ) + ((2 * (u m).im : ℝ) : ℂ) • hermitianOfSkewBlock (B.map w.embedding) - (R' : ℂ) • initialProjector c).IsHermitian := by
      refine hH.sub ?_
      unfold IsHermitian
      rw [conjTranspose_smul, (proj_herm c).eq]
      simp
    refine posdef_of_quad hH2 fun x hx => ?_
    rw [quad_sub_proj, quad_add, quad_smul]
    have a := quadForm_pos_of_posDef hQ hx
    have b := hlq x
    have hn := quad_proj_nonneg c x
    have hy := hp m
    have c1 : 2 * (u m).im * (l * matrixQuadForm (initialProjector c) x) ≤ 2 * (u m).im * matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x :=
      mul_le_mul_of_nonneg_left b (by positivity)
    have c2 : R' * matrixQuadForm (initialProjector c) x ≤ 2 * (u m).im * l * matrixQuadForm (initialProjector c) x := mul_le_mul_of_nonneg_right hm hn
    nlinarith

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]


theorem quad_beta (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (hermitianOfSkewBlock B) x = (star x ⬝ᵥ B *ᵥ x).im := by
  unfold matrixQuadForm hermitianOfSkewBlock
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp

theorem mulVec_bas (M : Matrix BlockIndex₅ BlockIndex₅ F) (i j : BlockIndex₅) : (M *ᵥ bas j) i = M i j := by
  simp [bas]

theorem blk_mul {R : Type} [CommRing R] (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) R) (v : BlockIndex₅ → R) :
    (fromBlocks 0 B 0 0 : Matrix BlockIndex₅ BlockIndex₅ R) *ᵥ v = Sum.elim (B *ᵥ (fun i => v (Sum.inr i))) 0 := by
  funext i
  rcases i with i | i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

theorem blk_row (ζ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (u : ℂ) :
    (1 + u • (fromBlocks 0 B 0 0 : Matrix BlockIndex₅ BlockIndex₅ ℂ)) * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) =
      fromRows (ζ + u • B) 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]

theorem proj_idem (c : Fin IwahoriModel.Rank.r) : initialProjector c * initialProjector c = initialProjector c := by
  unfold initialProjector
  rw [diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

theorem matrixQuadForm_projector_conj (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (c : Fin IwahoriModel.Rank.r) (x : Fin IwahoriModel.Rank.r → ℂ) :
    matrixQuadForm (initialProjector c * M * initialProjector c) x = matrixQuadForm M (initialProjector c *ᵥ x) := by
  unfold matrixQuadForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (proj_herm c).eq]

theorem quad_proj (c : Fin IwahoriModel.Rank.r) (x : Fin IwahoriModel.Rank.r → ℂ) : matrixQuadForm (initialProjector c) x = euclideanNormSq (initialProjector c *ᵥ x) := by
  rw [← quad_one, ← matrixQuadForm_projector_conj, Matrix.mul_one, proj_idem]

theorem normSq_initialProjector_mulVec_le (c : Fin IwahoriModel.Rank.r) (x : Fin IwahoriModel.Rank.r → ℂ) : euclideanNormSq (initialProjector c *ᵥ x) ≤ euclideanNormSq x := by
  unfold euclideanNormSq initialProjector
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem proj_eq_of (c : Fin IwahoriModel.Rank.r) (x : Fin IwahoriModel.Rank.r → ℂ) (h : euclideanNormSq (initialProjector c *ᵥ x) = euclideanNormSq x) (i : Fin IwahoriModel.Rank.r)
    (hi : c < i) : x i = 0 := by
  unfold euclideanNormSq at h
  have hle : ∀ j ∈ Finset.univ, ‖(initialProjector c *ᵥ x) j‖ ^ 2 ≤ ‖x j‖ ^ 2 := fun j _ => by
    unfold initialProjector; rw [mulVec_diagonal]; split_ifs <;> simp
  have := (Finset.sum_eq_sum_iff_of_le hle).1 h i (Finset.mem_univ _)
  unfold initialProjector at this
  rw [mulVec_diagonal, if_neg (not_le.mpr hi)] at this
  simpa using this.symm

theorem posSemidef_of_matrixQuadForm_nonneg {β : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hH : β.IsHermitian) (hp : ∀ x, 0 ≤ matrixQuadForm β x) :
    β.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have him := hH.im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  exact ⟨hp x, him.symm⟩

theorem blk_of {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (c : Fin IwahoriModel.Rank.r) (hW : ∀ v, E *ᵥ v ∈ standardIsotropicSubspace F c)
    (hS : ∀ v ∈ standardIsotropicSubspace F c, ∃ x, E *ᵥ x = v) (wt : InfinitePlace F) :
    ∃ B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F, E = fromBlocks 0 B 0 0 ∧ IsSkewCuspBlock B c := by
  have hm := fun v => (mem_std c (E *ᵥ v)).1 (hW v)
  have rowR : ∀ i j, E (Sum.inr i) j = 0 := fun i j => by rw [← mulVec_bas E]; exact (hm _).2 i
  have rowH : ∀ i j, c < i → E (Sum.inl i) j = 0 := fun i j hi => by
    rw [← mulVec_bas E]; exact (hm _).1 i (not_le.mpr hi)
  have hsk := h.skew wt
  have colL : ∀ i j, E i (Sum.inl j) = 0 := by
    intro i j
    rcases i with i | i
    · have e := congrFun (congrFun hsk (Sum.inr i)) (Sum.inl j)
      simp [Sfm, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, one_apply, conjTranspose_apply, rowR] at e
      exact wt.embedding.injective (by simpa using e)
    · exact rowR i _
  set B := E.toBlocks₁₂ with hB
  have hEB : E = fromBlocks 0 B 0 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hB, toBlocks₁₂, rowR, colL]
  have hmap : ∀ w : InfinitePlace F, E.map w.embedding = fromBlocks 0 (B.map w.embedding) 0 0 := by
    intro w
    rw [hEB, fromBlocks_map]
    simp
  have skew : ∀ w : InfinitePlace F, (B.map w.embedding)ᴴ = -B.map w.embedding := by
    intro w
    have := h.skew w
    rw [hmap w] at this
    unfold Sfm at this
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at this
    ext i j
    have e := congrFun (congrFun this (Sum.inr i)) (Sum.inr j)
    simpa using e
  have supp : ∀ i j, c < i ∨ c < j → B i j = 0 := by
    rintro i j (hi | hj)
    · exact rowH i _ hi
    · have e := congrFun (congrFun (skew wt) j) i
      simp only [conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply] at e
      have h0 : B j i = 0 := rowH j _ hj
      rw [h0, map_zero, neg_zero, star_eq_zero] at e
      exact wt.embedding.injective (e.trans (map_zero _).symm)
  have hζ0 : InDom (fun _ => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : PlacewiseMatrix F) := by
    intro w
    have : -((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ) = 1 + 1 := by
      rw [conjTranspose_neg, conjTranspose_one]; abel
    rw [this]; exact PosDef.one.add PosDef.one
  have key : ∀ (w : InfinitePlace F) (y : ℝ), 0 ≤ y → ∀ x, x ≠ 0 →
      0 < matrixQuadForm (-((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ)) x +
        2 * y * matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x := by
    intro w y hy x hx
    have hn := h.mon.2.2 ((y : ℂ) * Complex.I) (by simpa using hy) _ (std_neg hζ0) w
    simp only [complexFrameAction, placewiseUnipotent, standardFrame] at hn
    rw [hmap w, blk_row, std_form, shift_form _ _ (skew w)] at hn
    have := quadForm_pos_of_posDef hn hx
    rw [quad_add, quad_smul] at this
    simpa using this
  have pos : ∀ (w : InfinitePlace F) x, 0 ≤ matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x := by
    intro w x
    by_cases hx : x = 0
    · simp [hx, matrixQuadForm]
    by_contra hq
    push Not at hq
    have a0 := key w 0 le_rfl x hx
    simp only [mul_zero, zero_mul, add_zero] at a0
    set a := matrixQuadForm (-((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ)) x
    set q := matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) x
    have := key w (a / (-2 * q)) (div_nonneg a0.le (by linarith)) x hx
    have hq0 : q ≠ 0 := hq.ne
    have e : 2 * (a / (-2 * q)) * q = -a := by field_simp
    linarith
  refine ⟨B, hEB, skew, pos, supp, fun w => ?_⟩
  set β := hermitianOfSkewBlock (B.map w.embedding) with hβd
  have hβH : β.IsHermitian := beta_herm (skew w)
  have hβP : initialProjector c * β * initialProjector c = β := by
    ext i j
    simp only [initialProjector, mul_diagonal, diagonal_mul]
    by_cases hi : i ≤ c
    · by_cases hj : j ≤ c
      · simp [hi, hj]
      · simp [hi, hj, hβd, hermitianOfSkewBlock, supp i j (Or.inr (not_le.mp hj))]
    · simp [hi, hβd, hermitianOfSkewBlock, supp i j (Or.inl (not_le.mp hi))]
  have hpre : ∀ j, j ≤ c → ∃ a : Fin IwahoriModel.Rank.r → F, B *ᵥ a = Pi.single j 1 := by
    intro j hj
    have hmem : (Pi.single (Sum.inl j) 1 : BlockIndex₅ → F) ∈ standardIsotropicSubspace F c := (mem_std c _).2
      ⟨fun i hi => by simp only [Pi.single_apply, Sum.inl.injEq]; rw [if_neg]; rintro rfl; exact hi hj,
        fun k => by simp [Pi.single_apply]⟩
    obtain ⟨x, hx⟩ := hS _ hmem
    refine ⟨fun i => x (Sum.inr i), ?_⟩
    funext i
    have := congrFun hx (Sum.inl i)
    rw [hEB, blk_mul] at this
    simpa [Pi.single_apply] using this
  have zero : ∀ x, matrixQuadForm β x = 0 → initialProjector c *ᵥ x = 0 := by
    intro x hq
    have hpsd := posSemidef_of_matrixQuadForm_nonneg hβH (pos w)
    have h0 : β *ᵥ x = 0 := ((CompatibilityTheory.Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd) x).1
      (Complex.ext (by simpa [matrixQuadForm] using hq) (by simpa using hβH.im_star_dotProduct_mulVec_self x))
    have hBx : B.map w.embedding *ᵥ x = 0 := by
      rw [hβd, hermitianOfSkewBlock, smul_mulVec, smul_eq_zero] at h0
      exact h0.resolve_left (by simp)
    funext j
    unfold initialProjector
    rw [mulVec_diagonal]
    split_ifs with hj
    · obtain ⟨a, ha⟩ := hpre j hj
      have e1 : B.map w.embedding *ᵥ (w.embedding ∘ a) = Pi.single j 1 := by
        funext i
        rw [← RingHom.map_mulVec, ha]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_apply, hij]
      have e2 : x j = star (Pi.single j (1 : ℂ)) ⬝ᵥ x := by simp [dotProduct, Pi.single_apply]
      rw [e2, ← e1, star_mulVec, skew w, vecMul_neg, neg_dotProduct, ← dotProduct_mulVec, hBx]
      simp
    · simp
  have hH' : (β + (1 - initialProjector c)).IsHermitian := hβH.add (isHermitian_one.sub (proj_herm c))
  have hPD : (β + (1 - initialProjector c)).PosDef := posdef_of_quad hH' fun x hx => by
    rw [quad_add, quad_sub, quad_one, quad_proj]
    have a := pos w x
    have b := normSq_initialProjector_mulVec_le c x
    by_contra hle
    push Not at hle
    have hq : matrixQuadForm β x = 0 := by linarith
    have hn : euclideanNormSq (initialProjector c *ᵥ x) = euclideanNormSq x := by linarith
    apply hx
    funext i
    by_cases hi : i ≤ c
    · have := congrFun (zero x hq) i
      unfold initialProjector at this
      rw [mulVec_diagonal, if_pos hi, one_mul] at this
      exact this
    · exact proj_eq_of c x hn i (not_le.mp hi)
  obtain ⟨l, hl, hlq⟩ := pos_low _ fun x hx => quadForm_pos_of_posDef hPD hx
  refine ⟨l, hl, fun x => ?_⟩
  have h1 := hlq (initialProjector c *ᵥ x)
  have e1 : matrixQuadForm β (initialProjector c *ᵥ x) = matrixQuadForm β x := by rw [← matrixQuadForm_projector_conj, hβP]
  have e2 : matrixQuadForm (initialProjector c) (initialProjector c *ᵥ x) = euclideanNormSq (initialProjector c *ᵥ x) := by
    rw [quad_proj, mulVec_mulVec, proj_idem]
  rw [quad_add, quad_sub, quad_one, e1, e2, sub_self, add_zero] at h1
  rw [quad_proj]
  exact h1

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem emb_form (w : InfinitePlace F) (v v' : BlockIndex₅ → F) :
    w.embedding ((fun i => cmConjugation F (v i)) ⬝ᵥ (Sfm F *ᵥ v')) = hC (vectorAtPlace w v) (vectorAtPlace w v') := by
  rw [RingHom.map_dotProduct]
  unfold hC
  congr 1
  · funext i; exact conj_place w (v i)
  · have := vectorAtPlace_mulVec w (Sfm F) v'
    rw [FrameStability.splitForm_map_place_embedding] at this
    exact this

theorem exists_place : Nonempty (InfinitePlace F) := inferInstance

theorem normal_form {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (wit : WittIsotropicSubspaceIsCusp F) :
    ∃ (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F), IsUni g ∧
      g⁻¹.val * E * g.val = fromBlocks 0 B 0 0 ∧ IsSkewCuspBlock B one := by
  obtain ⟨wt⟩ := exists_place (F := F)
  set W := LinearMap.range E.mulVecLin with hWd
  have hiso : ∀ v ∈ W, ∀ v' ∈ W, (fun i => cmConjugation F (v i)) ⬝ᵥ (Sfm F *ᵥ v') = 0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    apply wt.embedding.injective
    rw [emb_form, map_zero]
    simp only [mulVecLin_apply]
    rw [vectorAtPlace_mulVec, vectorAtPlace_mulVec, hC_E (h.skew wt), mulVec_mulVec, h.sq wt]
    simp [hC]
  have hker : W ≤ LinearMap.ker E.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [mulVec_mulVec, h.mon.2.1]
  have hdim : Module.finrank F W + Module.finrank F (LinearMap.ker E.mulVecLin) = IwahoriModel.Rank.r + IwahoriModel.Rank.r := by
    rw [hWd, LinearMap.finrank_range_add_finrank_ker]; simp
  have hle := Submodule.finrank_mono hker
  have hne : Module.finrank F W ≠ 0 := by
    intro h0
    apply h.mon.1
    have hb : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    have : ∀ v, E *ᵥ v = 0 := fun v => by
      have : E *ᵥ v ∈ W := ⟨v, rfl⟩
      rw [hb] at this
      simpa using this
    ext i j
    have := congrFun (this (Pi.single j 1)) i
    simpa using this
  have hk : Module.finrank F W - 1 < IwahoriModel.Rank.r := by omega
  set one : Fin IwahoriModel.Rank.r := ⟨Module.finrank F W - 1, hk⟩ with hone_d
  have hone : Module.finrank F W = one.val + 1 := by simp only [hone_d]; omega
  obtain ⟨g, hg, hgW⟩ := wit one W hone hiso
  have hgi : ∀ v : BlockIndex₅ → F, g.val *ᵥ (g⁻¹.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, val_mul_inv, one_mulVec]
  have hig : ∀ v : BlockIndex₅ → F, g⁻¹.val *ᵥ (g.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, val_inv_mul, one_mulVec]
  have hW : ∀ v, (g⁻¹.val * E * g.val) *ᵥ v ∈ standardIsotropicSubspace F one := by
    intro v
    have : E *ᵥ (g.val *ᵥ v) ∈ cuspSubspace g one := by rw [hgW]; exact ⟨_, rfl⟩
    rw [← hgi (E *ᵥ (g.val *ᵥ v)), mem_cusp] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this
  have hS : ∀ v ∈ standardIsotropicSubspace F one, ∃ x, (g⁻¹.val * E * g.val) *ᵥ x = v := by
    intro v hv
    have : g.val *ᵥ v ∈ W := by rw [← hgW, mem_cusp]; exact hv
    obtain ⟨x, hx⟩ := this
    refine ⟨g⁻¹.val *ᵥ x, ?_⟩
    simp only [mulVecLin_apply] at hx
    rw [← mulVec_mulVec, ← mulVec_mulVec, hgi, hx, hig]
  obtain ⟨B, hB, hD⟩ := blk_of (h.conj hg) one hW hS wt
  exact ⟨g, one, B, hg, hB, hD⟩

theorem frame_std {g : GL BlockIndex₅ F} (hg : IsUni g) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    ∃ (ζ : PlacewiseMatrix F) (h : PlacewiseMatrix F), InDom ζ ∧ placeDetProduct h ≠ 0 ∧ Z = changeFrame₂ (actF g.val (standardFrame ζ)) h := by
  have hZ' : IsNeg (actF g⁻¹.val Z) := act_neg (uni_inverse hg) hZ
  refine ⟨fun w => (actF g⁻¹.val Z w).toRows₁ * (actF g⁻¹.val Z w).toRows₂⁻¹, fun w => (actF g⁻¹.val Z w).toRows₂,
    fun w => (frame_split _ (hZ' w)).2, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => neg_low_det _ (hZ' w)
  · funext w
    have e := (frame_split _ (hZ' w)).1
    have h2 : g.val.map w.embedding * g⁻¹.val.map w.embedding = 1 := by
      rw [← Matrix.map_mul, val_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have e' : Z w = g.val.map w.embedding * actF g⁻¹.val Z w := by
      simp only [actF]; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    calc Z w = g.val.map w.embedding * actF g⁻¹.val Z w := e'
      _ = g.val.map w.embedding * (((actF g⁻¹.val Z w).toRows₁ * (actF g⁻¹.val Z w).toRows₂⁻¹).fromRows 1 *
          (actF g⁻¹.val Z w).toRows₂) := congrArg _ e
      _ = _ := by simp only [changeFrame₂, actF, standardFrame, Matrix.mul_assoc]

theorem arc_std {E : Matrix BlockIndex₅ BlockIndex₅ F} {g : GL BlockIndex₅ F} {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F}
    (hB : g⁻¹.val * E * g.val = fromBlocks 0 B 0 0) (ζ h : PlacewiseMatrix F) (u : ℂ) :
    complexFrameAction (placewiseUnipotent E u) (changeFrame₂ (actF g.val (standardFrame ζ)) h) = changeFrame₂ (actF g.val (standardFrame (placewiseTranslate ζ B u))) h := by
  funext w
  have h1 : g.val * g⁻¹.val = 1 := val_mul_inv g
  have hE : E = g.val * fromBlocks 0 B 0 0 * g⁻¹.val := by
    rw [← hB]
    calc E = (g.val * g⁻¹.val) * E * (g.val * g⁻¹.val) := by rw [h1]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : g⁻¹.val.map w.embedding * g.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, val_inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hm : (fromBlocks 0 B 0 0 : Matrix BlockIndex₅ BlockIndex₅ F).map w.embedding = fromBlocks 0 (B.map w.embedding) 0 0 := by
    rw [fromBlocks_map]; simp
  have hc : (1 + u • E.map w.embedding) * g.val.map w.embedding =
      g.val.map w.embedding * (1 + u • (fromBlocks 0 (B.map w.embedding) 0 0 : Matrix BlockIndex₅ BlockIndex₅ ℂ)) := by
    rw [hE, Matrix.map_mul, Matrix.map_mul, hm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h2, Matrix.mul_one]
  simp only [complexFrameAction, placewiseUnipotent, changeFrame₂, actF, standardFrame, placewiseTranslate]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (g.val.map w.embedding), blk_row]



theorem blk_zero {B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F} {c : Fin IwahoriModel.Rank.r} (hD : IsSkewCuspBlock B c)
    (w : InfinitePlace F) (b : Fin IwahoriModel.Rank.r → ℂ) (hb : star b ⬝ᵥ B.map w.embedding *ᵥ b = 0) :
    B.map w.embedding *ᵥ b = 0 := by
  have hH := beta_herm (hD.skew w)
  have hpsd := posSemidef_of_matrixQuadForm_nonneg hH (hD.pos w)
  have hq : matrixQuadForm (hermitianOfSkewBlock (B.map w.embedding)) b = 0 := by rw [quad_beta, hb]; simp
  have h0 : hermitianOfSkewBlock (B.map w.embedding) *ᵥ b = 0 := ((CompatibilityTheory.Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd) b).1
    (Complex.ext (by simpa [matrixQuadForm] using hq) (by simpa using hH.im_star_dotProduct_mulVec_self b))
  rw [hermitianOfSkewBlock, smul_mulVec, smul_eq_zero] at h0
  exact h0.resolve_left (by simp)

theorem hC_uni {g : GL BlockIndex₅ F} (hg : IsUni g) (w : InfinitePlace F) (x y : BlockIndex₅ → ℂ) :
    hC (g.val.map w.embedding *ᵥ x) (g.val.map w.embedding *ᵥ y) = hC x y := by
  unfold hC
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, FrameStability.uni_place hg w]

theorem hC_blk (B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (x : BlockIndex₅ → ℂ) :
    hC x ((fromBlocks 0 B 0 0 : Matrix BlockIndex₅ BlockIndex₅ ℂ) *ᵥ x) =
      star (fun i => x (Sum.inr i)) ⬝ᵥ B *ᵥ (fun i => x (Sum.inr i)) := by
  rw [blk_mul, hC_expand]
  simp [dotProduct]

theorem IsUnitaryMonodromy.ker {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) (t : BlockIndex₅ → F)
    (ht : hC (vectorAtPlace w t) (vectorAtPlace w (E *ᵥ t)) = 0) : E *ᵥ t = 0 := by
  obtain ⟨g, c, B, hg, hB, hD⟩ := normal_form h wittIsotropicSubspaceIsCusp_holds
  have htt : t = g.val *ᵥ (g⁻¹.val *ᵥ t) := by rw [mulVec_mulVec, val_mul_inv, one_mulVec]
  have hEg : E * g.val = g.val * fromBlocks 0 B 0 0 := by
    rw [← hB]; simp only [← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hEt : E *ᵥ t = g.val *ᵥ (fromBlocks 0 B 0 0 *ᵥ (g⁻¹.val *ᵥ t)) := by
    conv_lhs => rw [htt]
    rw [mulVec_mulVec, hEg, ← mulVec_mulVec]
  have ht2 : hC (vectorAtPlace w (g⁻¹.val *ᵥ t)) (vectorAtPlace w (fromBlocks 0 B 0 0 *ᵥ (g⁻¹.val *ᵥ t))) = 0 := by
    rw [← hC_uni hg w, ← vectorAtPlace_mulVec, ← vectorAtPlace_mulVec, ← hEt, ← htt]; exact ht
  rw [show vectorAtPlace w (fromBlocks 0 B 0 0 *ᵥ (g⁻¹.val *ᵥ t)) = (fromBlocks 0 B 0 0 : Matrix BlockIndex₅ BlockIndex₅ F).map w.embedding *ᵥ
      vectorAtPlace w (g⁻¹.val *ᵥ t) by rw [vectorAtPlace_mulVec], fromBlocks_map] at ht2
  have hm0 : (0 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F).map w.embedding = 0 := by ext; simp
  rw [hm0, hC_blk] at ht2
  have hz := blk_zero hD w _ ht2
  have hBt : B *ᵥ (fun i => (g⁻¹.val *ᵥ t) (Sum.inr i)) = 0 := by
    funext i
    apply w.embedding.injective
    have := congrFun hz i
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
    simpa [vectorAtPlace, Function.comp_def] using this
  rw [hEt, blk_mul, hBt]
  funext i
  simp [mulVec, dotProduct]

theorem IsUnitaryMonodromy.wide {E : Matrix BlockIndex₅ BlockIndex₅ F} (h : IsUnitaryMonodromy E) (w : InfinitePlace F) (c : Fin IwahoriModel.Rank.r)
    (hW : ∀ t : BlockIndex₅ → F, (∀ i, i ≤ c → t (Sum.inr i) = 0) → E *ᵥ t ∈ standardIsotropicSubspace F c) (v : BlockIndex₅ → F) :
    E *ᵥ v ∈ standardIsotropicSubspace F c := by
  have hz : ∀ t : BlockIndex₅ → F, (∀ i, i ≤ c → t (Sum.inr i) = 0) → E *ᵥ t = 0 := by
    intro t ht
    refine h.ker w t ?_
    have hm := (mem_std c _).1 (hW t ht)
    rw [hC_expand]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [vectorAtPlace, hm.2 i, map_zero, mul_zero, zero_add]
    by_cases hi : i ≤ c
    · simp [ht i hi]
    · simp [hm.1 i hi]
  have hb : ∀ b : BlockIndex₅ → F, (∀ i, i ≤ c → b (Sum.inr i) = 0) → ∀ v : BlockIndex₅ → F,
      hC (vectorAtPlace w b) (vectorAtPlace w (E *ᵥ v)) = 0 := by
    intro b hb' v
    rw [h.dual w, hz b hb', vectorEmbedding_zero]; simp [hC]
  rw [mem_std]
  refine ⟨fun i hi => ?_, fun j => ?_⟩
  · have := hb (bas (Sum.inr i)) (fun k hk => by
      simp only [bas, Pi.single_apply, Sum.inr.injEq]; rw [if_neg]; rintro rfl; exact hi hk) v
    rw [hC_bas_inr] at this
    exact w.embedding.injective (by simpa [vectorAtPlace] using this)
  · have := hb (bas (Sum.inl j)) (fun k _ => by simp [bas]) v
    rw [hC_bas_inl] at this
    exact w.embedding.injective (by simpa [vectorAtPlace] using this)

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem act_split (E : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) (u : ℂ) :
    complexFrameAction (placewiseUnipotent E u) Z = Z + u • (fun w => E.map w.embedding * Z w : InfiniteFrame F) := by
  funext w
  simp [complexFrameAction, placewiseUnipotent, Matrix.add_mul, Matrix.smul_mul]

theorem unip_succ {E : Matrix BlockIndex₅ BlockIndex₅ F} (hE : E * E = 0) (Z : InfiniteFrame F) (s : ℂ) :
    complexFrameAction (placewiseUnipotent E (s + 1)) Z = actF (1 + E) (complexFrameAction (placewiseUnipotent E s) Z) := by
  funext w
  have h2 : E.map w.embedding * E.map w.embedding = 0 := by
    rw [← Matrix.map_mul, hE]; simp
  simp only [complexFrameAction, placewiseUnipotent, actF]
  rw [map_one_add, ← Matrix.mul_assoc]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, h2, smul_zero, add_smul,
    one_smul, add_zero]
  abel

theorem decay_arc (hD : TDecay) {Γ : Subgroup (GL BlockIndex₅ F)} {K : ℕ} {f : InfiniteFrame F → ℂ} (hf : IsUnitaryModularForm Γ K f)
    {E : Matrix BlockIndex₅ BlockIndex₅ F} (hE : IsMon E) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) (e : γ.val = 1 + E) {Z : InfiniteFrame F} (hZ : IsNeg Z)
    (hlim : ∀ u : ℕ → ℂ, (∀ m, 1 ≤ (u m).im) → (∀ m, |(u m).re| ≤ 3) → Tendsto (fun m => (u m).im) atTop atTop →
      Tendsto (fun m => f (complexFrameAction (placewiseUnipotent E (u m)) Z)) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ y : ℝ, 1 ≤ y → ‖f (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z)‖ ≤
      M * Real.exp (-2 * Real.pi * (y - 1)) := by
  set Φ : ℂ → InfiniteFrame F := fun w => complexFrameAction (placewiseUnipotent E (w + 2 * Complex.I)) Z with hΦ
  set Q : InfiniteFrame F := fun w => E.map w.embedding * Z w with hQ
  set P : InfiniteFrame F := Z + (2 * Complex.I) • Q with hP
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => by
    simp only [hΦ, hP]
    rw [act_split, add_smul]; abel
  have hneg : ∀ w : ℂ, -1 ≤ w.im → IsNeg (Φ w) := fun w hw =>
    hE.2.2 _ (by simp; linarith) Z hZ
  have hneg' : ∀ w : ℂ, -2 ≤ w.im → IsNeg (Φ w) := fun w hw =>
    hE.2.2 _ (by simp; linarith) Z hZ
  let ψ : ℂ → ℂ := fun w => if -1 ≤ w.im then f (Φ w) else 0
  have hψ : ∀ w, -1 ≤ w.im → ψ w = f (Φ w) := fun w h => if_pos h
  have hcomp : ContinuousOn (fun w => f (Φ w)) {w : ℂ | -1 ≤ w.im} :=
    (ArcDecayEstimates.cont_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w hw).congr fun w _ => by rw [hΦe]
  have hcont : ContinuousOn ψ {w : ℂ | -1 ≤ w.im} := hcomp.congr fun w hw => hψ w hw
  have hper : Function.Periodic ψ 1 := fun w => by
    by_cases h : -1 ≤ w.im
    · have h' : -1 ≤ (w + 1).im := by simpa using h
      rw [hψ w h, hψ _ h']
      have e1 : Φ (w + 1) = actF γ.val (Φ w) := by
        simp only [hΦ]
        rw [e, ← unip_succ hE.2.1]
        congr 2; ring
      rw [e1]
      exact hf.inv _ hγ _ (hneg w h)
    · have h' : ¬ -1 ≤ (w + 1).im := by simpa using h
      simp only [ψ, if_neg h, if_neg h']
  have hint : ∀ (w : ℂ) (n : ℤ), ψ (w - (n : ℂ)) = ψ w := fun w n => by
    have := hper.sub_zsmul_eq (x := w) n
    simpa using this
  set Kc : Set ℂ := (fun t : ℝ => (t : ℂ) - Complex.I) '' Set.Icc 0 1 with hKc
  have hKcomp : IsCompact Kc := isCompact_Icc.image (by fun_prop)
  have hKsub : Kc ⊆ {w : ℂ | -1 ≤ w.im} := by
    rintro _ ⟨t, -, rfl⟩
    simp
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn (hcont.mono hKsub)
  have hline : ∀ w : ℂ, w.im = -1 → ‖ψ w‖ ≤ M := by
    intro w hw
    rw [← hint w ⌊w.re⌋]
    refine hM _ ⟨Int.fract w.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.intCast_re]
      rfl
    · simp [hw]
  have htend : Tendsto ψ (comap Complex.im atTop) (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun s hs => ?_
    have him : Tendsto (fun m => (s m).im) atTop atTop := tendsto_comap_iff.mp hs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (him.eventually_ge_atTop 0)
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    set u : ℕ → ℂ := fun m => s (m + N) - (⌊(s (m + N)).re⌋ : ℂ) + 2 * Complex.I with hu
    have hre : ∀ m, (u m).re = Int.fract (s (m + N)).re := fun m => by
      have h2 : (2 * Complex.I).re = 0 := by simp
      simp only [hu, Complex.add_re, Complex.sub_re, Complex.intCast_re, h2, add_zero]
      rfl
    have hum : ∀ m, (u m).im = (s (m + N)).im + 2 := fun m => by simp [hu]
    have h0 := hlim u (fun m => by rw [hum]; linarith [hN (m + N) (by omega)])
      (fun m => by
        rw [hre, abs_of_nonneg (Int.fract_nonneg _)]
        linarith [Int.fract_lt_one (s (m + N)).re])
      (by
        simp only [hum]
        exact tendsto_atTop_add_const_right _ _ (him.comp (tendsto_add_atTop_nat N)))
    refine h0.congr fun m => ?_
    have hp : 0 ≤ (s (m + N)).im := hN (m + N) (by omega)
    have : ψ (s (m + N)) = ψ (s (m + N) - (⌊(s (m + N)).re⌋ : ℂ)) := (hint _ _).symm
    show _ = ψ (s (m + N))
    rw [this, hψ _ (by simp; linarith)]
  have hdec := hD ψ 1 M one_pos hper
    (by
      refine DifferentiableOn.congr (f := fun w => f (Φ w)) ?_ fun w hw => hψ w (le_of_lt hw)
      exact (ArcDecayEstimates.comp_aff f hf.hol P Q _ fun w hw => by rw [← hΦe]; exact hneg w (le_of_lt hw)).congr
        fun w _ => by rw [hΦe])
    hcont hline htend
  refine ⟨M, fun y hy => ?_⟩
  have hw : -1 ≤ ((y : ℂ) * Complex.I - 2 * Complex.I).im := by simp; linarith
  have := hdec _ hw
  rw [hψ _ hw] at this
  have e2 : Φ ((y : ℂ) * Complex.I - 2 * Complex.I) = complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z := by
    simp only [hΦ, sub_add_cancel]
  rw [e2] at this
  have e3 : ((y : ℂ) * Complex.I - 2 * Complex.I).im + 1 = y - 1 := by simp; ring
  rwa [e3] at this

theorem det_bound {a : ℝ} (M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (h : ∀ i j, ‖M i j‖ ≤ a) :
    M.det.re ≤ (IwahoriModel.Rank.r).factorial * a ^ IwahoriModel.Rank.r := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (h ⟨0, IwahoriModel.Rank.pos⟩ ⟨0, IwahoriModel.Rank.pos⟩)
  refine (Complex.re_le_norm _).trans ?_
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin IwahoriModel.Rank.r))),
      ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ a ^ IwahoriModel.Rank.r := fun σ _ => by
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simp [s]
    rw [h1, norm_prod]
    calc _ ≤ ∏ _i : Fin IwahoriModel.Rank.r, a := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
      _ = _ := by simp
  refine (Finset.sum_le_card_nsmul _ _ _ e).trans (le_of_eq ?_)
  simp [Fintype.card_perm]

theorem hC_bound {c : ℝ} (x y : BlockIndex₅ → ℂ) (hx : ∀ i, ‖x i‖ ≤ c) (hy : ∀ i, ‖y i‖ ≤ c) :
    ‖hC x y‖ ≤ 2 * IwahoriModel.Rank.r * c ^ 2 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hx (Sum.inl ⟨0, IwahoriModel.Rank.pos⟩))
  have e : ∀ i j, ‖star (x i) * y j‖ ≤ c ^ 2 := fun i j => by
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hx i) (hy j) (norm_nonneg _) hc
  rw [hC_expand]
  refine (norm_sum_le _ _).trans ?_
  have t : ∀ i ∈ (Finset.univ : Finset (Fin IwahoriModel.Rank.r)),
      ‖star (x (Sum.inl i)) * y (Sum.inr i) + star (x (Sum.inr i)) * y (Sum.inl i)‖ ≤ 2 * c ^ 2 := fun i _ => by
    have h1 := norm_add_le (star (x (Sum.inl i)) * y (Sum.inr i)) (star (x (Sum.inr i)) * y (Sum.inl i))
    linarith [e (Sum.inl i) (Sum.inr i), e (Sum.inr i) (Sum.inl i)]
  refine (Finset.sum_le_card_nsmul _ _ _ t).trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem det_re_le_pow_at_place (z q : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : ℝ) (s : ℂ), 1 ≤ y → ‖s‖ ≤ y →
    (-((z + s • q)ᴴ * Sfm ℂ * (z + s • q))).det.re ≤ A * y ^ (2 * IwahoriModel.Rank.r) := by
  set c : ℝ := ∑ a, ∑ j, (‖z a j‖ + ‖q a j‖) with hc
  have nn : ∀ a j, 0 ≤ ‖z a j‖ + ‖q a j‖ := fun a j => by positivity
  have hcz : ∀ a j, ‖z a j‖ + ‖q a j‖ ≤ c := fun a j =>
    calc _ ≤ ∑ j, (‖z a j‖ + ‖q a j‖) := Finset.single_le_sum (f := fun j => ‖z a j‖ + ‖q a j‖)
          (fun b _ => nn a b) (Finset.mem_univ j)
      _ ≤ c := Finset.single_le_sum (f := fun a => ∑ j, (‖z a j‖ + ‖q a j‖))
          (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ a)
  have hc0 : 0 ≤ c := (nn (Sum.inl ⟨0, IwahoriModel.Rank.pos⟩) ⟨0, IwahoriModel.Rank.pos⟩).trans (hcz _ _)
  refine ⟨(IwahoriModel.Rank.r).factorial * (2 * IwahoriModel.Rank.r * c ^ 2) ^ IwahoriModel.Rank.r, by positivity, fun y s hy hs => ?_⟩
  have hent : ∀ a j, ‖(z + s • q) a j‖ ≤ y * c := fun a j => by
    have h1 : ‖(z + s • q) a j‖ ≤ ‖z a j‖ + ‖s‖ * ‖q a j‖ := by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← norm_mul]; exact norm_add_le _ _
    have h2 : ‖s‖ * ‖q a j‖ ≤ y * ‖q a j‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have h3 := hcz a j
    have h4 := norm_nonneg (z a j)
    nlinarith
  have := det_bound (a := 2 * IwahoriModel.Rank.r * (y * c) ^ 2) (-((z + s • q)ᴴ * Sfm ℂ * (z + s • q))) (fun i j => by
    rw [Matrix.neg_apply, norm_neg, form_entry]
    exact hC_bound _ _ (fun a => hent a i) (fun a => hent a j))
  calc _ ≤ (IwahoriModel.Rank.r).factorial * (2 * IwahoriModel.Rank.r * (y * c) ^ 2) ^ IwahoriModel.Rank.r := this
    _ = _ := by rw [pow_mul]; ring

theorem peterssonFactor_unipotent_le_pow (E : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) (hn : ∀ y : ℝ, 1 ≤ y → IsNeg (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 1 ≤ y → petF (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z) ≤
      A * y ^ (2 * IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)) := by
  have := fun w : InfinitePlace F => det_re_le_pow_at_place (Z w) (E.map w.embedding * Z w)
  choose A hA hb using this
  refine ⟨∏ w, A w, Finset.prod_nonneg fun w _ => hA w, fun y hy => ?_⟩
  unfold petF
  calc _ ≤ ∏ w : InfinitePlace F, (A w * y ^ (2 * IwahoriModel.Rank.r)) := by
        refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
        · have := (hn y hy w).det_pos
          exact ((Complex.lt_def.1 this).1).le
        · have := hb w y ((y : ℂ) * Complex.I) hy (by simp [abs_of_pos (by linarith : 0 < y)])
          rwa [act_split]
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]; rfl

theorem vanishesAlongUnipotents_of_cusp (hD : TDecay) (wit : WittIsotropicSubspaceIsCusp F) {Γ : Subgroup (GL BlockIndex₅ F)} (hu : ∀ γ ∈ Γ, IsUni γ) {K : ℕ} {f : InfiniteFrame F → ℂ}
    (hf : IsUnitaryModularForm Γ K f) (hc : IsCuspR f) : VanishesAlongUnipotents Γ K f := by
  rintro E hE ⟨γ, hγ, e⟩ Z hZ
  have hM := isUnitaryMonodromy_of_unitary hE (hu γ hγ) e
  obtain ⟨g, one, B, hg, hB, hD'⟩ := normal_form hM wit
  obtain ⟨ζ, h, hζ, hh, eZ⟩ := frame_std hg hZ
  have hlim : ∀ u : ℕ → ℂ, (∀ m, 1 ≤ (u m).im) → (∀ m, |(u m).re| ≤ 3) → Tendsto (fun m => (u m).im) atTop atTop →
      Tendsto (fun m => f (complexFrameAction (placewiseUnipotent E (u m)) Z)) atTop (𝓝 0) := by
    intro u h1 h2 h3
    have hp : ∀ m, 0 ≤ (u m).im := fun m => by linarith [h1 m]
    have h4 := (hc g hg _ _ (std_arc hD' hζ u 3 hp h2 h3)).const_mul (placeDetProduct h ^ K)⁻¹
    rw [mul_zero] at h4
    refine h4.congr fun m => ?_
    have hX : IsNeg (actF g.val (standardFrame (placewiseTranslate ζ B (u m)))) := act_neg hg (std_neg (translate_mem_domain hD' hζ (hp m)))
    have h5 := hf.hom _ h hX hh
    rw [eZ, arc_std hB, ← h5, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hh), one_mul]
  obtain ⟨M, hMb⟩ := decay_arc hD hf hE hγ e hZ hlim
  have hn : ∀ y : ℝ, 1 ≤ y → IsNeg (complexFrameAction (placewiseUnipotent E ((y : ℂ) * Complex.I)) Z) := fun y hy =>
    hE.2.2 _ (by simp; linarith) Z hZ
  obtain ⟨A, hA, hAb⟩ := peterssonFactor_unipotent_le_pow E Z hn
  set d := Fintype.card (InfinitePlace F) with hd
  set Cn : ℝ := M ^ 2 * A ^ K * Real.exp (4 * Real.pi) with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  have hT := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * IwahoriModel.Rank.r * d * K)).const_mul Cn
  rw [mul_zero] at hT
  refine squeeze_zero' ?_ ?_ hT
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have := ArcDecayEstimates.peterssonFactor_pos (hn y hy)
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hp0 := (ArcDecayEstimates.peterssonFactor_pos (hn y hy)).le
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hMb y hy) 2
    have h2 := pow_le_pow_left₀ hp0 (hAb y hy) K
    have h3 : Real.exp (-(4 * Real.pi * y)) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc _ ≤ (M * Real.exp (-2 * Real.pi * (y - 1))) ^ 2 * (A * y ^ (2 * IwahoriModel.Rank.r * d)) ^ K :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Cn * (y ^ (2 * IwahoriModel.Rank.r * d * K) * Real.exp (-(4 * Real.pi * y))) := by
          have e2 : Real.exp (-2 * Real.pi * (y - 1)) ^ 2 = Real.exp (4 * Real.pi) * Real.exp (-(4 * Real.pi * y)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
          rw [mul_pow, e2, mul_pow, ← pow_mul, hCn]; ring
      _ ≤ _ := by
          have : 0 ≤ y ^ (2 * IwahoriModel.Rank.r * d * K) := by positivity
          gcongr

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem nrm_chain {g₀ p : GL BlockIndex₅ F} (hg : IsUni g₀) (hp : IsUni p) {Zs : InfiniteFrame F} {ζ h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0)
    (heq : actF p.val Zs = changeFrame₂ (actF g₀.val (standardFrame ζ)) h) {x y : BlockIndex₅ → F} (hxy : p.val *ᵥ x = g₀.val *ᵥ y) :
    nrmF Zs x = nrmF (standardFrame ζ) y := by
  rw [← nrm_act hp Zs x, heq, hxy, nrm_inv hg _ hh]

theorem mulVec_inv (a : GL BlockIndex₅ F) (v : BlockIndex₅ → F) : a.val *ᵥ (a⁻¹.val *ᵥ v) = v := by
  rw [mulVec_mulVec, val_mul_inv, one_mulVec]
theorem inv_mulVec (a : GL BlockIndex₅ F) (v : BlockIndex₅ → F) : a⁻¹.val *ᵥ (a.val *ᵥ v) = v := by
  rw [mulVec_mulVec, val_inv_mul, one_mulVec]

def standardCuspConjugate (g₀ p : GL BlockIndex₅ F) (E : Matrix BlockIndex₅ BlockIndex₅ F) : Matrix BlockIndex₅ BlockIndex₅ F :=
  (p⁻¹ * g₀)⁻¹.val * E * (p⁻¹ * g₀).val

theorem mulVec_standardCuspConjugate (g₀ p : GL BlockIndex₅ F) (E : Matrix BlockIndex₅ BlockIndex₅ F) (t : BlockIndex₅ → F) :
    g₀.val *ᵥ (standardCuspConjugate g₀ p E *ᵥ t) = p.val *ᵥ (E *ᵥ (p⁻¹.val *ᵥ (g₀.val *ᵥ t))) := by
  unfold standardCuspConjugate
  rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_inv]

theorem move_cusp (hSS : TStdShort F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) (hM : IsUnitaryMonodromy (γ.val - 1)) {g₀ : GL BlockIndex₅ F} (hg₀ : IsUni g₀)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (Zs : ℕ → InfiniteFrame F) (p : ℕ → GL BlockIndex₅ F) (hp : ∀ m, p m ∈ Γ)
    (h : ℕ → PlacewiseMatrix F) (hh : ∀ m, placeDetProduct (h m) ≠ 0)
    (heq : ∀ m, actF (p m).val (Zs m) = changeFrame₂ (actF g₀.val (standardFrame (ζ m))) (h m))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ0 : ∀ m, 0 ≤ ρ m)
    (hop : ∀ᶠ m in atTop, ∀ v, nrmF (Zs m) ((γ.val - 1) *ᵥ v) ≤ ρ m * nrmF (Zs m) v) :
    ∃ m, ∀ v, ((p m).val * (γ.val - 1) * (p m)⁻¹.val) *ᵥ v ∈ cuspSubspace g₀ δ.1 := by
  classical
  obtain ⟨wt⟩ := exists_place (F := F)
  set E := γ.val - 1 with hE
  set Λ₀ : Submodule (𝓞 F) (BlockIndex₅ → F) := Λ.map (g₀⁻¹.val.mulVecLin.restrictScalars (𝓞 F)) with hΛ₀
  have hfg : Λ₀.FG := hA.fg.map _
  have hmem : ∀ t, g₀.val *ᵥ t ∈ Λ → t ∈ Λ₀ := fun t ht => ⟨_, ht, inv_mulVec g₀ t⟩
  obtain ⟨c, hc, hlow⟩ := (hSS Λ₀ ζ δ hfg hs).2
  have hun : ∀ m, IsUni (p m) := fun m => hA.uni _ (hp m)
  have key : ∀ t, g₀.val *ᵥ t ∈ Λ → (∃ K : ℝ, ∀ᶠ m in atTop, nrmF (standardFrame (ζ m)) t ≤ K) →
      ∀ᶠ m in atTop, standardCuspConjugate g₀ (p m) E *ᵥ t ∈ standardIsotropicSubspace F δ.1 := by
    rintro t ht ⟨K, hK⟩
    have hsmall : ∀ᶠ m in atTop, ρ m * K < c := by
      have := hρ.mul_const K
      rw [zero_mul] at this
      exact this.eventually_lt_const hc
    filter_upwards [hlow, hK, hop, hsmall] with m h1 h2 h3 h4
    by_contra hnot
    set v := (p m)⁻¹.val *ᵥ (g₀.val *ᵥ t) with hv
    have hvΛ : v ∈ Λ := lat_pres hA (Γ.inv_mem (hp m)) ht
    have hEv : E *ᵥ v ∈ Λ := by
      rw [hE, sub_mulVec, one_mulVec]
      exact Λ.sub_mem (lat_pres hA hγ hvΛ) hvΛ
    have hin : standardCuspConjugate g₀ (p m) E *ᵥ t ∈ Λ₀ := hmem _ (by
      rw [mulVec_standardCuspConjugate]; exact lat_pres hA (hp m) hEv)
    have n1 : nrmF (Zs m) v = nrmF (standardFrame (ζ m)) t := nrm_chain hg₀ (hun m) (hh m) (heq m) (mulVec_inv _ _)
    have n2 : nrmF (Zs m) (E *ᵥ v) = nrmF (standardFrame (ζ m)) (standardCuspConjugate g₀ (p m) E *ᵥ t) :=
      nrm_chain hg₀ (hun m) (hh m) (heq m) (mulVec_standardCuspConjugate g₀ (p m) E t).symm
    have h5 := h1 _ hin hnot
    have h6 := h3 v
    rw [n1, n2] at h6
    have h7 : ρ m * nrmF (standardFrame (ζ m)) t ≤ ρ m * K := mul_le_mul_of_nonneg_left h2 (hρ0 m)
    linarith
  have basis : ∀ j : BlockIndex₅, (∀ i, i ≤ δ.1 → j ≠ Sum.inr i) →
      ∀ᶠ m in atTop, standardCuspConjugate g₀ (p m) E *ᵥ bas j ∈ standardIsotropicSubspace F δ.1 := by
    intro j hj
    obtain ⟨d, hd, hdΛ⟩ := den_span hA.span (g₀.val *ᵥ bas j)
    have hdF : (d : F) ≠ 0 := by simpa using hd
    have hdv : ∀ x : BlockIndex₅ → F, d • x = (d : F) • x := fun x => rfl
    rw [hdv, ← mulVec_smul] at hdΛ
    have hb := std_bdd hs ((d : F) • bas j) (fun i hi => by
      simp [bas, Pi.single_apply, (hj i hi).symm])
    filter_upwards [key _ hdΛ hb] with m hm
    rw [mulVec_smul] at hm
    have := (standardIsotropicSubspace F δ.1).smul_mem (d : F)⁻¹ hm
    rwa [inv_smul_smul₀ hdF] at this
  have hall : ∀ᶠ m in atTop, ∀ j : BlockIndex₅, (∀ i, i ≤ δ.1 → j ≠ Sum.inr i) →
      standardCuspConjugate g₀ (p m) E *ᵥ bas j ∈ standardIsotropicSubspace F δ.1 := by
    refine (Filter.eventually_all (ι := BlockIndex₅)).2 fun j => ?_
    by_cases hj : ∀ i, i ≤ δ.1 → j ≠ Sum.inr i
    · exact (basis j hj).mono fun m hm _ => hm
    · exact Eventually.of_forall fun m e => absurd e hj
  obtain ⟨m, hm⟩ := hall.exists
  refine ⟨m, fun v => ?_⟩
  have hk : IsUni ((p m)⁻¹ * g₀) := uni_prod (uni_inverse (hun m)) hg₀
  have hW : ∀ t : BlockIndex₅ → F, (∀ i, i ≤ δ.1 → t (Sum.inr i) = 0) → standardCuspConjugate g₀ (p m) E *ᵥ t ∈ standardIsotropicSubspace F δ.1 := by
    intro t ht
    rw [← Finset.univ_sum_single t, ← Matrix.mulVecLin_apply, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mulVecLin_apply]
    by_cases hj : ∀ i, i ≤ δ.1 → j ≠ Sum.inr i
    · have e : (Pi.single j (t j) : BlockIndex₅ → F) = t j • bas j := by
        simp [bas, ← Pi.single_smul]
      rw [e, mulVec_smul]
      exact (standardIsotropicSubspace F δ.1).smul_mem _ (hm j hj)
    · push Not at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [ht i hi, Pi.single_zero, mulVec_zero]
      exact (standardIsotropicSubspace F δ.1).zero_mem
  have hw := (hM.conj hk).wide wt δ.1 hW (g₀⁻¹.val *ᵥ v)
  have e : g₀.val *ᵥ (standardCuspConjugate g₀ (p m) E *ᵥ (g₀⁻¹.val *ᵥ v)) = ((p m).val * E * (p m)⁻¹.val) *ᵥ v := by
    rw [mulVec_standardCuspConjugate, mulVec_inv, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [← e, mem_cusp]
  exact hw

end MajorantArcScaling
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantArcScaling
open FrameStability MajorantFreeAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem std_cont (g : GL BlockIndex₅ F) : Continuous fun ζ : PlacewiseMatrix F => actF g.val (standardFrame ζ) := by
  refine continuous_pi fun w => continuous_const.matrix_mul ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · exact (continuous_apply_apply i j).comp (continuous_apply w)
  · exact continuous_const

theorem norm_le_formFamilySup {M : ℕ} (s : Fin M → InfiniteFrame F → ℂ) (Z : InfiniteFrame F) (j : Fin M) : ‖s j Z‖ ≤ formFamilySup s Z :=
  le_ciSup (f := fun i => ‖s i Z‖) (Set.finite_range _).bddAbove j

theorem tendsto_of_pow {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {m : ℕ}
    (h : Tendsto (fun i => a i ^ m) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro e he
  filter_upwards [h (e ^ m) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (ha i) m)] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha i)]
  exact lt_of_pow_lt_pow_left₀ m he.le hi

theorem series_ratio {Γ Γ' : Subgroup (GL BlockIndex₅ F)} (hle : Γ' ≤ Γ) {k m M : ℕ} {s : Fin M → InfiniteFrame F → ℂ}
    (hs : ∀ j, IsUnitaryModularForm Γ k (s j)) {e : InfiniteFrame F → ℂ} (he : IsUnitaryModularForm Γ' (k * m) e) {ε : ℝ} (hε : 0 < ε) {Z G : InfiniteFrame F} (hZ : IsNeg Z)
    (hG : IsNeg G) {q : GL BlockIndex₅ F} (hq : q ∈ Γ') {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0) (heq : actF q.val Z = changeFrame₂ G h)
    (hlow : ε * formFamilySup s Z ^ m ≤ ‖e Z‖) (j : Fin M) : ε * ‖s j G‖ ^ m ≤ ‖e G‖ := by
  have a1 : e Z = e (changeFrame₂ G h) := by rw [← heq]; exact (he.inv q hq Z hZ).symm
  have a2 := he.hom G h hG hh
  have b1 : s j Z = s j (changeFrame₂ G h) := by rw [← heq]; exact ((hs j).inv q (hle hq) Z hZ).symm
  have b2 := (hs j).hom G h hG hh
  rw [← a2, ← a1, norm_mul, norm_pow]
  rw [← b2, ← b1, norm_mul, norm_pow]
  have hD := norm_nonneg (placeDetProduct h)
  have h1 : ‖s j Z‖ ^ m ≤ formFamilySup s Z ^ m := pow_le_pow_left₀ (norm_nonneg _) (norm_le_formFamilySup s Z j) m
  calc ε * (‖placeDetProduct h‖ ^ k * ‖s j Z‖) ^ m = ‖placeDetProduct h‖ ^ (k * m) * (ε * ‖s j Z‖ ^ m) := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ ‖placeDetProduct h‖ ^ (k * m) * ‖e Z‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 hε.le).trans hlow

theorem cusp_found (hSS : TStdShort F) (hSieg : TSiegA F) (hEis : EisensteinModerateGrowth F) (hBV : SeriesBoundaryValues F)
    {Γ Γ' : Subgroup (GL BlockIndex₅ F)} {Λ Λ' : Submodule (𝓞 F) (BlockIndex₅ → F)} {n n' : ℕ} (hA : Arith Γ Λ n) (hA' : Arith Γ' Λ' n')
    (hle : Γ' ≤ Γ) {k m M : ℕ} {s : Fin M → InfiniteFrame F → ℂ} (hs : NonvanishingFormFamily Γ k s) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L)
    (hw : IsWt (k * m)) (Zx : ℕ → InfiniteFrame F) (hneg : ∀ i, IsNeg (Zx i)) (hnl : NoLimR Γ Zx) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ i, ε * formFamilySup s (Zx i) ^ m ≤ ‖poincareEisensteinSeries Γ' L (k * m) (Zx i)‖) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) (hM : IsUnitaryMonodromy (γ.val - 1))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hρ0 : ∀ i, 0 ≤ ρ i)
    (hop : ∀ᶠ i in atTop, ∀ v, nrmF (Zx i) ((γ.val - 1) *ᵥ v) ≤ ρ i * nrmF (Zx i) v) :
    ∃ δ₁ ∈ Γ', ∀ v, (δ₁.val * (γ.val - 1) * δ₁⁻¹.val) *ᵥ v ∈ planeRadical L := by
  classical
  obtain ⟨G₀, S, hS⟩ := hSieg Γ' Λ' n' hA'
  have hcov := fun i => hS.cov (Zx i) (hneg i)
  choose q hq gi hgi ζ hζ h hh heq using hcov
  obtain ⟨g₀, hg₀, hfreq⟩ : ∃ g₀ ∈ G₀, ∃ᶠ i in atTop, gi i = g₀ := by
    by_contra hcon
    push Not at hcon
    have : ∀ᶠ i in atTop, ∀ g ∈ G₀, gi i ≠ g := (Finset.eventually_all G₀).2 fun g hg => by
      have := hcon g hg
      simpa [Filter.Frequently] using this
    obtain ⟨i, hi⟩ := this.exists
    exact hi _ (hgi i) rfl
  obtain ⟨φ, hφ, hφg⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ₂, hφ₂, hcase⟩ := hS.sub (ζ ∘ φ) (fun m => hζ _)
  set Φ := φ ∘ φ₂ with hΦd
  have hΦ : StrictMono Φ := hφ.comp hφ₂
  have hgΦ : ∀ i, gi (Φ i) = g₀ := fun i => hφg _
  have hug := hS.uni g₀ hg₀
  have heqΦ : ∀ i, actF (q (Φ i)).val (Zx (Φ i)) = changeFrame₂ (actF g₀.val (standardFrame (ζ (Φ i)))) (h (Φ i)) := fun i => by
    rw [heq, hgΦ]
  rcases hcase with ⟨ζ₀, hd, hlim⟩ | ⟨δ, hstd⟩
  · exfalso
    have hplace : ∀ i w, IsUnit (h (Φ i) w).det := fun i w => isUnit_iff_ne_zero.mpr (det_place (hh _) w)
    refine hnl (actF g₀.val (standardFrame ζ₀)) Φ (fun i => q (Φ i)) (fun i w => (h (Φ i) w)⁻¹)
      (act_neg hug (std_neg hd)) hΦ (fun i => hle (hq _)) (fun i => ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun w _ => (Matrix.isUnit_nonsing_inv_det _ (hplace i w)).ne_zero
    · have e : ∀ i, changeFrame₂ (actF (q (Φ i)).val (Zx (Φ i))) (fun w => (h (Φ i) w)⁻¹) = actF g₀.val (standardFrame (ζ (Φ i))) := by
        intro i
        rw [heqΦ]
        funext w
        exact Matrix.mul_nonsing_inv_cancel_right _ _ (hplace i w)
      simp only [e]
      exact ((std_cont g₀).tendsto ζ₀).comp hlim
  · have hstd' : IsStandardBoundarySequence (ζ ∘ Φ) δ := hstd
    have hE := (hEis hSieg Γ' Λ' n' hA' L hL (k * m) hw).1
    have hnon : ¬ Tendsto (fun i => poincareEisensteinSeries Γ' L (k * m) (actF g₀.val (standardFrame ((ζ ∘ Φ) i)))) atTop (𝓝 0) := by
      intro hz
      obtain ⟨j, hj⟩ := hs.boundary₂ g₀ hug (ζ ∘ Φ) δ hstd'
      apply hj
      have hb : ∀ i, ε * ‖s j (actF g₀.val (standardFrame ((ζ ∘ Φ) i)))‖ ^ m ≤ ‖poincareEisensteinSeries Γ' L (k * m) (actF g₀.val (standardFrame ((ζ ∘ Φ) i)))‖ :=
        fun i => series_ratio hle hs.mf hE hε (hneg (Φ i)) (act_neg hug (std_neg (std_dom hstd' i))) (hq (Φ i)) (hh (Φ i))
          (heqΦ i) (hlow (Φ i)) j
      have h1 : Tendsto (fun i => ‖s j (actF g₀.val (standardFrame ((ζ ∘ Φ) i)))‖ ^ m) atTop (𝓝 0) := by
        have h2 := (hz.norm.const_mul ε⁻¹)
        simp only [norm_zero, mul_zero] at h2
        refine squeeze_zero (fun i => by positivity) (fun i => ?_) h2
        rw [le_inv_mul_iff₀ hε]
        exact hb i
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_pow (fun i => norm_nonneg _) h1)
    obtain ⟨γ'', hγ'', hc⟩ := (hBV Γ' Λ' n' hA' L hL (k * m) hw).2 g₀ hug (ζ ∘ Φ) δ hstd' hnon
    obtain ⟨mm, hmm⟩ := move_cusp hSS hA hγ hM hug hstd' (Zx ∘ Φ) (q ∘ Φ) (fun i => hle (hq _)) (h ∘ Φ) (fun i => hh _)
      heqΦ (ρ ∘ Φ) (hρ.comp hΦ.tendsto_atTop) (fun i => hρ0 _) (hΦ.tendsto_atTop.eventually hop)
    refine ⟨γ'' * q (Φ mm), Γ'.mul_mem hγ'' (hq _), fun v => ?_⟩
    apply hc
    refine Submodule.mem_map.2 ⟨_, hmm (γ''⁻¹.val *ᵥ v), ?_⟩
    simp only [mulVecLin_apply, Function.comp]
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

end MajorantArcScaling
end UnitaryCusps
end
end
