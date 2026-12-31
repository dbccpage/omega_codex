import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem norm_ge_one (y : 𝓞 F) (hy : y ≠ 0) :
    1 ≤ ∏ w : InfinitePlace F, ‖w.embedding (algebraMap (𝓞 F) F y)‖ ^ 2 := by
  have h := InfinitePlace.prod_eq_abs_norm (algebraMap (𝓞 F) F y)
  have e : ∏ w : InfinitePlace F, ‖w.embedding (algebraMap (𝓞 F) F y)‖ ^ 2 =
      ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F y) ^ w.mult := by
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.norm_embedding_eq, IsTotallyComplex.mult_eq]
  rw [e, h]
  have : (1 : ℝ) ≤ |((Algebra.norm ℤ y : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)
  have e2 : ((Algebra.norm ℚ (algebraMap (𝓞 F) F y) : ℚ) : ℝ) = ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    have := Algebra.coe_norm_int (K := F) y
    rw [show (y : F) = algebraMap (𝓞 F) F y from rfl] at this
    rw [← this]; simp
  rw [Rat.cast_abs, e2]
  exact this

theorem lat_low (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hΛ : Λ.FG) : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Λ, ∀ i, v i ≠ 0 →
    c ≤ ∏ w : InfinitePlace F, ‖w.embedding (v i)‖ ^ 2 := by
  obtain ⟨s, hs⟩ := hΛ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (R := 𝓞 F) (S := F) (nonZeroDivisors (𝓞 F))
    (s ×ˢ (Finset.univ : Finset BlockIndex₅)) (fun p => p.1 p.2)
  have hb0 : (b : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b.2
  set β : F := algebraMap (𝓞 F) F (b : 𝓞 F) with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ]; simp [hb0]
  have hI : ∀ v ∈ Λ, ∀ i, ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = β * v i := by
    intro v hv i
    rw [← hs] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hb (x, i) (by simp [Finset.mem_coe.mp hx])
      exact ⟨y, by rw [hy, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨p, hp⟩ := ihx
      obtain ⟨q, hq⟩ := ihy
      exact ⟨p + q, by rw [map_add, hp, hq, Pi.add_apply, mul_add]⟩
    | smul a x _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨a * p, ?_⟩
      rw [map_mul, hp, Pi.smul_apply, Algebra.smul_def]
      ring
  have hP : 0 < ∏ w : InfinitePlace F, ‖w.embedding β‖ ^ 2 :=
    Finset.prod_pos fun w _ => by
      have : w.embedding β ≠ 0 := (map_ne_zero _).mpr hβ0
      positivity
  refine ⟨(∏ w : InfinitePlace F, ‖w.embedding β‖ ^ 2)⁻¹, inv_pos.mpr hP, fun v hv i hvi => ?_⟩
  obtain ⟨y, hy⟩ := hI v hv i
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    exact hy.elim hβ0 hvi
  have h1 := norm_ge_one y hy0
  rw [hy] at h1
  simp only [map_mul, norm_mul, mul_pow, Finset.prod_mul_distrib] at h1
  rw [inv_eq_one_div, div_le_iff₀ hP, mul_comm]
  exact h1

theorem mem_std (c : Fin IwahoriModel.Rank.r) (v : BlockIndex₅ → F) :
    v ∈ standardIsotropicSubspace F c ↔ (∀ i, ¬ i ≤ c → v (Sum.inl i) = 0) ∧ ∀ j, v (Sum.inr j) = 0 := by
  constructor
  · intro hv
    unfold standardIsotropicSubspace at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨fun j hj => ?_, fun j => by simp⟩
      have : j ≠ i := fun e => hj (e ▸ hi)
      simp [Pi.single_apply, this]
    | zero => simp
    | add x y _ _ ihx ihy =>
      exact ⟨fun i hi => by simp [ihx.1 i hi, ihy.1 i hi], fun j => by simp [ihx.2 j, ihy.2 j]⟩
    | smul a x _ ih =>
      exact ⟨fun i hi => by simp [ih.1 i hi], fun j => by simp [ih.2 j]⟩
  · rintro ⟨h1, h2⟩
    have e : v = ∑ k : BlockIndex₅, v k • (Pi.single k 1 : BlockIndex₅ → F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun k _ => ?_
    rcases k with i | j
    · by_cases hi : i ≤ c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · simp [h1 i hi]
    · simp [h2 j]

theorem mem_one (c : Fin IwahoriModel.Rank.r) (v : BlockIndex₅ → F) :
    v ∈ standardIsotropicSubspace F c ↔ (∀ i, ¬ i ≤ c → v (Sum.inl i) = 0) ∧ ∀ j, v (Sum.inr j) = 0 := mem_std c v

theorem mem_two (c : Fin IwahoriModel.Rank.r) (hc : ∀ i, i ≤ c) (v : BlockIndex₅ → F) :
    v ∈ standardIsotropicSubspace F c ↔ ∀ j, v (Sum.inr j) = 0 := by
  rw [mem_std]
  exact ⟨fun h => h.2, fun h => ⟨fun i hi => (hi (hc i)).elim, h⟩⟩

theorem place_split (x : BlockIndex₅ → ℂ) : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
  ext i; rcases i with i | i <;> rfl

theorem short_top {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (v : BlockIndex₅ → F) (hv : v ∈ standardIsotropicSubspace F δ.1) :
    Tendsto (fun m => nrmF (standardFrame (ζ m)) v) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := (mem_std δ.1 v).mp hv
  have each : ∀ w : InfinitePlace F,
      Tendsto (fun m => majorantNormSq (standardFrame (ζ m) w) (fun i => w.embedding (v i))) atTop (𝓝 0) := by
    intro w
    have e : (fun i => w.embedding (v i)) = Sum.elim (fun i => w.embedding (v (Sum.inl i))) 0 := by
      ext i; rcases i with i | i
      · rfl
      · simp [h2 i]
    rw [e]
    exact top_zero h w _ fun i hi => by simp [h1 i hi]
  have := tendsto_finsetProd Finset.univ (fun w _ => each w)
  have e0 : ∏ _w : InfinitePlace F, (0 : ℝ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)) rfl
  rw [e0] at this
  exact this

theorem short_comb (ζ : ℕ → PlacewiseMatrix F) (W : Submodule F (BlockIndex₅ → F)) (G : (BlockIndex₅ → F) → BlockIndex₅ → Prop)
    (hG : ∀ v, v ∉ W → ∃ i, v i ≠ 0 ∧ G v i)
    (H : ∀ w : InfinitePlace F, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m in atTop, ∀ v i, G v i →
      κ * ‖w.embedding (v i)‖ ^ 2 ≤ majorantNormSq (standardFrame (ζ m) w) (fun j => w.embedding (v j)))
    (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hΛ : Λ.FG) :
    ∃ c > 0, ∀ᶠ m in atTop, ∀ v ∈ Λ, v ∉ W → c ≤ nrmF (standardFrame (ζ m)) v := by
  choose κ hκ ev using H
  obtain ⟨c₀, hc₀, hl⟩ := lat_low Λ hΛ
  have hprod : 0 < ∏ w, κ w := Finset.prod_pos fun w _ => hκ w
  refine ⟨(∏ w, κ w) * c₀, mul_pos hprod hc₀, ?_⟩
  filter_upwards [eventually_all.2 ev] with m hm v hv hvW
  obtain ⟨i, hi, hg⟩ := hG v hvW
  calc (∏ w, κ w) * c₀ ≤ (∏ w, κ w) * ∏ w : InfinitePlace F, ‖w.embedding (v i)‖ ^ 2 := by
        gcongr
        exact hl v hv i hi
    _ = ∏ w : InfinitePlace F, (κ w * ‖w.embedding (v i)‖ ^ 2) := Finset.prod_mul_distrib.symm
    _ ≤ nrmF (standardFrame (ζ m)) v := by
        refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => hm w v i hg)
        have := hκ w
        positivity

end FrameStability

theorem stdShortA (F : Type) [Field F] [NumberField F] [IsCMField F] : TStdShort F := by
  intro Λ ζ δ hΛ h
  refine ⟨fun v hv => FrameStability.short_top h v hv, ?_⟩
  refine FrameStability.short_comb ζ _ (fun v i => (∃ j, i = Sum.inr j) ∨
    ∃ j, δ.1 < j ∧ i = Sum.inl j ∧ ∀ k, v (Sum.inr k) = 0) ?_ ?_ Λ hΛ
  · intro v hv
    rw [FrameStability.mem_std] at hv
    by_cases h0 : ∀ k, v (Sum.inr k) = 0
    · have : ∃ i, ¬ i ≤ δ.1 ∧ v (Sum.inl i) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hv ⟨fun i hi => hc i (not_le.mp hi), h0⟩
      obtain ⟨i, hi, hi0⟩ := this
      exact ⟨Sum.inl i, hi0, Or.inr ⟨i, not_le.mp hi, rfl, h0⟩⟩
    · push Not at h0
      obtain ⟨k, hk⟩ := h0
      exact ⟨Sum.inr k, hk, Or.inl ⟨k, rfl⟩⟩
  · intro w
    obtain ⟨κ, hκ, ev⟩ := FrameStability.low_b h w
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [ev] with m hm v i hg
    have e := FrameStability.place_split (fun j => w.embedding (v j))
    have h2 := hm (fun i => w.embedding (v (Sum.inl i))) (fun i => w.embedding (v (Sum.inr i)))
    rw [← e] at h2
    rcases hg with ⟨j, rfl⟩ | ⟨j, hj, rfl, g⟩
    · exact le_trans (mul_le_mul_of_nonneg_left (FrameStability.norm_sq_le_euclideanNormSq (fun i => w.embedding (v (Sum.inr i))) j) hκ.le) h2.1
    · refine h2.2 ?_ j hj
      ext k; simp [g k]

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
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conj_place (w : InfinitePlace F) (x : F) : w.embedding (cmConjugation F x) = star (w.embedding x) := by
  have := IsCMField.complexEmbedding_complexConj F w.embedding x
  simpa [cmConjugation] using this

theorem splitForm_map_place_embedding (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  unfold Sfm
  rw [fromBlocks_map]
  simp

theorem uni_place {g : GL BlockIndex₅ F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have h := congrArg (fun M => M.map w.embedding) hg
  have e : ((g.val.map (cmConjugation F))ᵀ).map w.embedding = (g.val.map w.embedding)ᴴ := by
    ext i j
    simp [conj_place]
  simp only [Matrix.map_mul, e, splitForm_map_place_embedding] at h
  exact h

theorem form_act (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    (P * Z)ᴴ * Sfm ℂ * (P * Z) = Zᴴ * Sfm ℂ * Z := by
  rw [conjTranspose_mul]
  calc Zᴴ * Pᴴ * Sfm ℂ * (P * Z) = Zᴴ * (Pᴴ * Sfm ℂ * P) * Z := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU]

theorem act_neg {g : GL BlockIndex₅ F} (hg : IsUni g) {Z : InfiniteFrame F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have := form_act _ (uni_place hg w) (Z w)
  simp only [actF]
  rw [this]
  exact hZ w

theorem std_neg {ζ : PlacewiseMatrix F} (h : InDom ζ) : IsNeg (standardFrame ζ) := by
  intro w
  simp only [standardFrame]
  rw [std_form]
  exact h w

theorem det_place {h : PlacewiseMatrix F} (hd : placeDetProduct h ≠ 0) (w : InfinitePlace F) : (h w).det ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hd) w (Finset.mem_univ w)

theorem isNeg_frameChange_of_detProd_ne_zero {Z : InfiniteFrame F} {h : PlacewiseMatrix F} (hd : placeDetProduct h ≠ 0) (hZ : IsNeg Z) : IsNeg (changeFrame₂ Z h) :=
  fun w => chg_neg _ _ (det_place hd w) (hZ w)

def upM (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (P * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)).toRows₁
def actionLowerBlock (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  (P * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)).toRows₂
def actionImageCoord (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ :=
  upM P ζ * (actionLowerBlock P ζ)⁻¹

theorem stab_place (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)
    (hQ : (-(ζ + ζᴴ)).PosDef) : (actionLowerBlock P ζ).det ≠ 0 ∧
      P * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) =
        fromRows (actionImageCoord P ζ) (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) * actionLowerBlock P ζ ∧
      (-(actionImageCoord P ζ + (actionImageCoord P ζ)ᴴ)).PosDef := by
  have hn : (-((P * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))ᴴ * Sfm ℂ *
      (P * fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)))).PosDef := by
    rw [form_act P hU, std_form]; exact hQ
  have := frame_split _ hn
  exact ⟨neg_low_det _ hn, this.1, this.2⟩

theorem stab_seq {p : GL BlockIndex₅ F} (hp : IsUni p) {ζ : ℕ → PlacewiseMatrix F} (hd : ∀ m, InDom (ζ m)) :
    (∀ m, InDom (fun w => actionImageCoord (p.val.map w.embedding) (ζ m w))) ∧
    (∀ m, placeDetProduct (fun w => actionLowerBlock (p.val.map w.embedding) (ζ m w)) ≠ 0) ∧
    ∀ m, actF p.val (standardFrame (ζ m)) = changeFrame₂ (standardFrame (fun w => actionImageCoord (p.val.map w.embedding) (ζ m w)))
      (fun w => actionLowerBlock (p.val.map w.embedding) (ζ m w)) := by
  refine ⟨fun m w => (stab_place _ (uni_place hp w) _ (hd m w)).2.2, fun m => ?_, fun m => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => (stab_place _ (uni_place hp w) _ (hd m w)).1
  · funext w
    exact (stab_place _ (uni_place hp w) _ (hd m w)).2.1

theorem posdef_of_quad {M : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hM : M.IsHermitian)
    (h : ∀ x : Fin IwahoriModel.Rank.r → ℂ, x ≠ 0 → 0 < matrixQuadForm M x) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hM fun x hx => ?_
  have him := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.pos_iff]
  exact ⟨h x hx, him.symm⟩

theorem herm_sub_smul {Q : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hQ : Q.IsHermitian) (R : ℝ) :
    (Q - (R : ℂ) • 1).IsHermitian := by
  refine hQ.sub ?_
  rw [IsHermitian, conjTranspose_smul]
  simp

theorem finite_bound (c : InfinitePlace F → ℝ) : ∃ C : ℝ, ∀ w, c w ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun w => hC ⟨w, rfl⟩⟩

end FrameStability
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantFreeAction
open FrameStability

def matrixRealQuadForm₂ (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem majorantNormSq_eq_matrixRealQuadForm (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (x : BlockIndex₅ → ℂ) : majorantNormSq z x = matrixRealQuadForm₂ (majorantMatrix z) x := rfl

theorem majorantMatrix_mul_right₂ (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hd : h.det ≠ 0) :
    majorantMatrix (z * h) = majorantMatrix z := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hu' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hd)
  have e : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold majorantMatrix
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']

theorem majorantMatrix_unitary_conj (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) :
    gᴴ * majorantMatrix (g * z) * g = majorantMatrix z := by
  have e : (g * z)ᴴ * Sfm ℂ * (g * z) = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul]
    calc zᴴ * gᴴ * Sfm ℂ * (g * z) = zᴴ * (gᴴ * Sfm ℂ * g) * z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]
  unfold majorantMatrix
  rw [e, Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [conjTranspose_mul]
  calc gᴴ * (Sfm ℂ * (g * z) * (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * gᴴ) * Sfm ℂ) * g
      = (gᴴ * Sfm ℂ * g) * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * (gᴴ * Sfm ℂ * g) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg]

theorem matrixRealQuadForm_mulVec₂ (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : BlockIndex₅ → ℂ) :
    matrixRealQuadForm₂ M (g *ᵥ x) = matrixRealQuadForm₂ (gᴴ * M * g) x := by
  unfold matrixRealQuadForm₂
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) gᴴ, star_mulVec]

theorem matrixRealQuadForm_parallelogram₂ (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (a b : BlockIndex₅ → ℂ) :
    matrixRealQuadForm₂ M (a + b) + matrixRealQuadForm₂ M (a - b) = 2 * matrixRealQuadForm₂ M a + 2 * matrixRealQuadForm₂ M b := by
  unfold matrixRealQuadForm₂
  simp only [star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Complex.add_re, Complex.sub_re]
  ring

theorem matrixRealQuadForm_smul₂ (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (t : ℝ) (x : BlockIndex₅ → ℂ) :
    matrixRealQuadForm₂ M ((t : ℂ) • x) = t ^ 2 * matrixRealQuadForm₂ M x := by
  unfold matrixRealQuadForm₂
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

theorem majorant_stdFrame_eq_sum_of_squares (ζ : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (b u : Fin IwahoriModel.Rank.r → ℂ) :
    majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) (Sum.elim ((-(ζ + ζᴴ)) *ᵥ u - ζᴴ *ᵥ b) b) =
      matrixQuadForm (-(ζ + ζᴴ)) (b + u) + matrixQuadForm (-(ζ + ζᴴ)) u := by
  rw [majorantNormSq_fromRows_expand ζ hQ]
  set Y := -(ζ + ζᴴ) with hY
  have hh : Yᴴ = Y := hQ.isHermitian
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e1 : Y *ᵥ u - ζᴴ *ᵥ b + ζᴴ *ᵥ b = Y *ᵥ u := by abel
  have e2 : matrixQuadForm Y⁻¹ (Y *ᵥ u) = matrixQuadForm Y u := by
    unfold matrixQuadForm
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec, star_mulVec, hh, ← dotProduct_mulVec]
  have e3 : star b ⬝ᵥ (ζᴴ *ᵥ b) + star (ζᴴ *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (Y *ᵥ b)) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hY, neg_mulVec, dotProduct_neg,
      neg_neg, add_mulVec, dotProduct_add, add_comm]
  have e4 : star (Y *ᵥ u) ⬝ᵥ b = star u ⬝ᵥ (Y *ᵥ b) := by
    rw [star_mulVec, hh, ← dotProduct_mulVec]
  rw [e1, e2]
  unfold matrixQuadForm
  simp only [star_sub, sub_dotProduct, dotProduct_sub, star_add, add_dotProduct, dotProduct_add,
    mulVec_add, e4, Complex.add_re, Complex.sub_re]
  have e5 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.neg_re] at e5
  linarith

theorem quadForm_nonneg_of_posDef {Y : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hY : Y.PosDef) (x : Fin IwahoriModel.Rank.r → ℂ) : 0 ≤ matrixQuadForm Y x := by
  by_cases hx : x = 0
  · simp [hx, matrixQuadForm]
  · exact (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1.le

theorem quadForm_pos_of_posDef {Y : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hY : Y.PosDef) {x : Fin IwahoriModel.Rank.r → ℂ} (hx : x ≠ 0) :
    0 < matrixQuadForm Y x := (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1

theorem majorantNormSq_pos (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) {x : BlockIndex₅ → ℂ} (hx : x ≠ 0) :
    0 < majorantNormSq z x := by
  obtain ⟨e1, hY⟩ := frame_split z hz
  have hd := neg_low_det z hz
  set ζ := z.toRows₁ * z.toRows₂⁻¹ with hζ
  have hm : majorantNormSq z x = majorantNormSq (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) x := by
    unfold majorantNormSq
    rw [show majorantMatrix z = majorantMatrix (fromRows ζ (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) by
      conv_lhs => rw [e1]
      exact majorantMatrix_mul_right₂ _ _ hd]
  set Y := -(ζ + ζᴴ) with hYd
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  set a : Fin IwahoriModel.Rank.r → ℂ := fun i => x (Sum.inl i) with ha
  set b : Fin IwahoriModel.Rank.r → ℂ := fun i => x (Sum.inr i) with hb
  have hxe : x = Sum.elim a b := by
    funext i; cases i <;> rfl
  set u := Y⁻¹ *ᵥ (a + ζᴴ *ᵥ b) with hu'
  have hau : a = Y *ᵥ u - ζᴴ *ᵥ b := by
    rw [hu', mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]; abel
  rw [hm, hxe, hau, hYd, majorant_stdFrame_eq_sum_of_squares ζ hY b u, ← hYd]
  by_cases h0 : u = 0
  · have hb0 : b ≠ 0 := by
      intro hb0
      apply hx
      have : a = 0 := by rw [hau, h0, hb0]; simp
      rw [hxe, this, hb0]
      funext i; cases i <;> rfl
    have := quadForm_pos_of_posDef hY (x := b + u) (by simpa [h0] using hb0)
    have := quadForm_nonneg_of_posDef hY u
    linarith
  · have := quadForm_pos_of_posDef hY h0
    have := quadForm_nonneg_of_posDef hY (b + u)
    linarith

theorem majorantNormSq_nonneg_of_negative_frame (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : BlockIndex₅ → ℂ) :
    0 ≤ majorantNormSq z x := by
  by_cases hx : x = 0
  · simp [hx, majorantNormSq]
  · exact (majorantNormSq_pos z hz hx).le

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_place {g : GL BlockIndex₅ F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have hS : (Sfm F).map w.embedding = Sfm ℂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, hS] at h1
  have h2 : ((g.val.map (cmConjugation F))ᵀ).map w.embedding = (g.val.map w.embedding)ᴴ := by
    ext i j
    simp [cmConjugation, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]
  rwa [h2] at h1

theorem majorantMatrix_conj_of_relation (g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) (z' z'' : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ)
    (h : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hz' : (-(z'ᴴ * Sfm ℂ * z')).PosDef) (e : g * z' = z'' * h) :
    gᴴ * majorantMatrix z'' * g = majorantMatrix z' := by
  have hd : h.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hz'.dotProduct_mulVec_pos hx
    have e2 : z'ᴴ * Sfm ℂ * z' = (g * z')ᴴ * Sfm ℂ * (g * z') := by
      rw [conjTranspose_mul]
      calc z'ᴴ * Sfm ℂ * z' = z'ᴴ * (gᴴ * Sfm ℂ * g) * z' := by rw [hg]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e3 : ((z'' * h)ᴴ * Sfm ℂ * (z'' * h)) *ᵥ x = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec x z'' h, hz]
      simp
    rw [e2, e, neg_mulVec, e3] at h1
    simp at h1
  rw [← majorantMatrix_mul_right₂ z'' h hd, ← e, majorantMatrix_unitary_conj g z' hg]

end MajorantFreeAction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantFreeAction
open FrameStability

theorem continuous_matrixRealQuadForm : Continuous fun p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (BlockIndex₅ → ℂ) => matrixRealQuadForm₂ p.1 p.2 := by
  unfold matrixRealQuadForm₂
  exact Complex.continuous_re.comp
    ((continuous_star.comp continuous_snd).dotProduct (continuous_fst.matrix_mulVec continuous_snd))

theorem matrixRealQuadForm_zero (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) : matrixRealQuadForm₂ M 0 = 0 := by simp [matrixRealQuadForm₂]

theorem quad_bound (M₀ : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hp : ∀ x, x ≠ 0 → 0 < matrixRealQuadForm₂ M₀ x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ M in 𝓝 M₀, ∀ x, c * ‖x‖ ^ 2 ≤ matrixRealQuadForm₂ M x ∧ matrixRealQuadForm₂ M x ≤ C * ‖x‖ ^ 2 := by
  have hK : IsCompact (Metric.sphere (0 : BlockIndex₅ → ℂ) 1) := isCompact_sphere _ _
  have : Nonempty BlockIndex₅ := ⟨Sum.inl ⟨0, IwahoriModel.Rank.pos⟩⟩
  have hne : (Metric.sphere (0 : BlockIndex₅ → ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hc : Continuous fun x => matrixRealQuadForm₂ M₀ x := continuous_matrixRealQuadForm.comp (Continuous.prodMk_right M₀)
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have nz : ∀ x ∈ Metric.sphere (0 : BlockIndex₅ → ℂ) 1, x ≠ 0 := by
    intro x hx h0
    simp [h0] at hx
  have hc0 : 0 < matrixRealQuadForm₂ M₀ x₀ := hp _ (nz _ hx₀)
  have hc1 : 0 < matrixRealQuadForm₂ M₀ x₁ := hp _ (nz _ hx₁)
  set c := matrixRealQuadForm₂ M₀ x₀
  set C := matrixRealQuadForm₂ M₀ x₁
  refine ⟨c / 2, 2 * C, by positivity, by positivity, ?_⟩
  have key : ∀ᶠ M in 𝓝 M₀, ∀ x ∈ Metric.sphere (0 : BlockIndex₅ → ℂ) 1, c / 2 < matrixRealQuadForm₂ M x ∧ matrixRealQuadForm₂ M x < 2 * C := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : c ≤ matrixRealQuadForm₂ M₀ x := hmin hx
    have h2 : matrixRealQuadForm₂ M₀ x ≤ C := hmax hx
    have : ∀ᶠ p : Matrix BlockIndex₅ BlockIndex₅ ℂ × (BlockIndex₅ → ℂ) in 𝓝 (M₀, x), matrixRealQuadForm₂ p.1 p.2 ∈ Set.Ioo (c / 2) (2 * C) :=
      continuous_matrixRealQuadForm.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    exact this
  filter_upwards [key] with M hM x
  by_cases hx : x = 0
  · simp [hx, matrixRealQuadForm_zero]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : BlockIndex₅ → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp [hn]
  have hs := matrixRealQuadForm_smul₂ M ‖x‖⁻¹ x
  obtain ⟨h1, h2⟩ := hM _ hu
  rw [hs] at h1 h2
  have hq : 0 < ‖x‖ ^ 2 := by positivity
  have hi : (‖x‖⁻¹) ^ 2 * ‖x‖ ^ 2 = 1 := by field_simp
  constructor
  · have := mul_lt_mul_of_pos_right h1 hq
    nlinarith
  · have := mul_lt_mul_of_pos_right h2 hq
    nlinarith

theorem form_cont : Continuous fun y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => yᴴ * Sfm ℂ * y :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem continuous_majorant_expression : Continuous fun p : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ × Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ =>
    Sfm ℂ - (2 : ℂ) • (Sfm ℂ * p.1 * p.2 * p.1ᴴ * Sfm ℂ) := by
  exact continuous_const.sub (((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_snd).matrix_mul
    continuous_fst.matrix_conjTranspose).matrix_mul continuous_const).const_smul (2 : ℂ))

theorem form_inv_cont {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ContinuousAt (fun y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => (yᴴ * Sfm ℂ * y)⁻¹) z := by
  have hd : (zᴴ * Sfm ℂ * z).det ≠ 0 := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit
    intro h0
    rw [det_neg, h0] at h1
    simp at h1
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ → _) (zᴴ * Sfm ℂ * z) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact ContinuousAt.comp (f := fun y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => yᴴ * Sfm ℂ * y) hinv form_cont.continuousAt

theorem continuousAt_majorantMatrix {z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : ContinuousAt majorantMatrix z := by
  have hP : ContinuousAt (fun y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => (y, (yᴴ * Sfm ℂ * y)⁻¹)) z :=
    continuousAt_id.prodMk (form_inv_cont hz)
  have e : majorantMatrix = (fun p : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ × Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ =>
      Sfm ℂ - (2 : ℂ) • (Sfm ℂ * p.1 * p.2 * p.1ᴴ * Sfm ℂ)) ∘
      (fun y : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ => (y, (yᴴ * Sfm ℂ * y)⁻¹)) := by
    funext y
    simp only [Function.comp, majorantMatrix]
  rw [e]
  exact continuous_majorant_expression.continuousAt.comp hP

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem continuousAt_majorantMatrix_frame {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) (w : InfinitePlace F) :
    ContinuousAt (fun Z : InfiniteFrame F => majorantMatrix (Z w)) Z₀ :=
  ContinuousAt.comp (f := fun Z : InfiniteFrame F => Z w) (continuousAt_majorantMatrix (hZ w)) (continuous_apply w).continuousAt

theorem frame_bound {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) :
    ∃ c C : InfinitePlace F → ℝ, (∀ w, 0 < c w) ∧ (∀ w, 0 < C w) ∧ ∀ᶠ Z in 𝓝 Z₀, ∀ w x,
      c w * ‖x‖ ^ 2 ≤ majorantNormSq (Z w) x ∧ majorantNormSq (Z w) x ≤ C w * ‖x‖ ^ 2 := by
  have h := fun w => quad_bound (majorantMatrix (Z₀ w)) (fun x hx => majorantNormSq_pos (Z₀ w) (hZ w) hx)
  choose c C hc hC hev using h
  refine ⟨c, C, hc, hC, ?_⟩
  rw [eventually_all]
  exact fun w => (continuousAt_majorantMatrix_frame hZ w).eventually (hev w)

theorem one_le_prod {y : 𝓞 F} (hy : y ≠ 0) : 1 ≤ ∏ w : InfinitePlace F, w (y : F) ^ 2 := by
  have h := InfinitePlace.prod_eq_abs_norm (y : F)
  have e : ∀ w : InfinitePlace F, w (y : F) ^ w.mult = w (y : F) ^ 2 := fun w => by
    rw [InfinitePlace.mult, if_neg]
    simpa using IsTotallyComplex.isComplex (K := F) w
  simp only [e] at h
  rw [h, ← Algebra.coe_norm_int]
  have hn : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  have := Int.one_le_abs hn
  exact_mod_cast this

theorem den_lat {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) :
    ∃ D : 𝓞 F, D ≠ 0 ∧ ∀ v ∈ Λ, ∀ i, ∃ y : 𝓞 F, (D : F) * v i = y := by
  classical
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F))
    (S ×ˢ (Finset.univ : Finset BlockIndex₅)) (fun p : (BlockIndex₅ → F) × BlockIndex₅ => p.1 p.2)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, fun v hv => ?_⟩
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    intro i
    obtain ⟨y, hy⟩ := hb (x, i) (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
    refine ⟨y, ?_⟩
    simpa [Algebra.smul_def, eq_comm] using hy.symm
  | zero => exact fun i => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨p, hp⟩ := hx i
    obtain ⟨q, hq⟩ := hy i
    exact ⟨p + q, by simp [mul_add, hp, hq]⟩
  | smul a x _ hx =>
    intro i
    obtain ⟨p, hp⟩ := hx i
    refine ⟨a * p, ?_⟩
    simp only [RingOfIntegers.coe_eq_algebraMap] at hp
    simp only [Pi.smul_apply, map_mul, Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]
    rw [← hp]
    ring

theorem den_span {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    (x : BlockIndex₅ → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • x ∈ Λ := by
  have hx : x ∈ Submodule.span F (Λ : Set (BlockIndex₅ → F)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    have : (p * q) • (x + y) = q • p • x + p • q • y := by
      rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    rw [this]
    exact Λ.add_mem (Λ.smul_mem _ hpx) (Λ.smul_mem _ hqy)
  | smul a x _ hx =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq1 : algebraMap (𝓞 F) F q ≠ 0 := by simpa using hq0
    refine ⟨d * q, mul_ne_zero hd hq0, ?_⟩
    have : (d * q) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) • x) = p • d • x := by
      funext i
      show (d * q) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * x i) = p • d • x i
      simp only [Algebra.smul_def, map_mul]
      field_simp
    rw [this]
    exact Λ.smul_mem _ hdx

end MajorantFreeAction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantFreeAction
open FrameStability

theorem step_bound (M g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hM : ∀ x, 0 ≤ matrixRealQuadForm₂ M x) (hiso : gᴴ * M * g = M)
    (X Y : BlockIndex₅ → ℂ) (t : ℝ) (e : g *ᵥ X = X + (t : ℂ) • Y) : t ^ 2 * matrixRealQuadForm₂ M Y ≤ 4 * matrixRealQuadForm₂ M X := by
  have h1 := matrixRealQuadForm_parallelogram₂ M (g *ᵥ X) X
  have h2 : matrixRealQuadForm₂ M (g *ᵥ X) = matrixRealQuadForm₂ M X := by rw [matrixRealQuadForm_mulVec₂, hiso]
  have h3 : g *ᵥ X - X = (t : ℂ) • Y := by rw [e]; abel
  rw [h2, h3, matrixRealQuadForm_smul₂] at h1
  linarith [hM (g *ᵥ X + X)]

theorem drift (M g : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hM : ∀ x, 0 ≤ matrixRealQuadForm₂ M x) (hiso : gᴴ * M * g = M)
    (X Y : BlockIndex₅ → ℂ) (t : ℝ) (ht : t ≠ 0) (e1 : g *ᵥ X = X + (t : ℂ) • Y) (e2 : g *ᵥ Y = Y) :
    matrixRealQuadForm₂ M Y ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hj : ∀ j : ℕ, matrixRealQuadForm₂ M (X + ((j * t : ℝ) : ℂ) • Y) = matrixRealQuadForm₂ M X := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e3 : X + (((j + 1 : ℕ) * t : ℝ) : ℂ) • Y = g *ᵥ (X + ((j * t : ℝ) : ℂ) • Y) := by
        rw [mulVec_add, mulVec_smul, e1, e2]
        push_cast
        module
      rw [e3, matrixRealQuadForm_mulVec₂, hiso, ih]
  have hb : ∀ j : ℕ, ((j : ℝ) * t) ^ 2 * matrixRealQuadForm₂ M Y ≤ 4 * matrixRealQuadForm₂ M X := by
    intro j
    have h1 := matrixRealQuadForm_parallelogram₂ M (X + ((j * t : ℝ) : ℂ) • Y) X
    have h3 : X + ((j * t : ℝ) : ℂ) • Y - X = ((j * t : ℝ) : ℂ) • Y := by abel
    rw [hj, h3, matrixRealQuadForm_smul₂] at h1
    linarith [hM (X + ((j * t : ℝ) : ℂ) • Y + X)]
  have ha : 0 < t ^ 2 * matrixRealQuadForm₂ M Y := by positivity
  obtain ⟨j, hj'⟩ := exists_nat_gt (4 * matrixRealQuadForm₂ M X / (t ^ 2 * matrixRealQuadForm₂ M Y))
  rw [div_lt_iff₀ ha] at hj'
  have h5 := hb (j + 1)
  push_cast at h5
  have h6 : ((j : ℝ) + 1) ^ 2 * (t ^ 2 * matrixRealQuadForm₂ M Y) ≥ (j : ℝ) * (t ^ 2 * matrixRealQuadForm₂ M Y) := by
    have : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul_of_nonneg_right this ha.le
  nlinarith

theorem descent {A : Type} [Zero A] (f : A → A) (hf0 : f 0 = 0) (hd : ∀ x, f (f x) = 0 → f x = 0)
    (v : A) (k : ℕ) (h : f^[k] v = 0) : f v = 0 := by
  have key : ∀ k : ℕ, f^[k + 1] v = 0 → f v = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h2
      apply ih
      rw [Function.iterate_succ_apply'] at h2 ⊢
      rw [Function.iterate_succ_apply'] at h2
      exact hd _ h2
  apply key k
  rw [Function.iterate_succ_apply', h, hf0]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def vectorAtPlace (w : InfinitePlace F) (v : BlockIndex₅ → F) : BlockIndex₅ → ℂ := fun i => w.embedding (v i)

theorem vectorAtPlace_mulVec (w : InfinitePlace F) (A : Matrix BlockIndex₅ BlockIndex₅ F) (v : BlockIndex₅ → F) :
    vectorAtPlace w (A *ᵥ v) = A.map w.embedding *ᵥ vectorAtPlace w v := by
  funext i
  exact RingHom.map_mulVec w.embedding A v i

theorem eq_zero_of_vectorAtPlace_eq_zero (w : InfinitePlace F) {v : BlockIndex₅ → F} (h : vectorAtPlace w v = 0) : v = 0 := by
  funext i
  have := congrFun h i
  simpa [vectorAtPlace] using this

theorem nrm_eq (Z : InfiniteFrame F) (v : BlockIndex₅ → F) : nrmF Z v = ∏ w, majorantNormSq (Z w) (vectorAtPlace w v) := rfl

theorem nrm_low {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z in 𝓝 Z₀, ∀ v ∈ Λ, v ≠ 0 → c ≤ nrmF Z v := by
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ
  obtain ⟨D, hD, hden⟩ := den_lat hfg
  have hDF : (D : F) ≠ 0 := by simpa using hD
  have hP : 0 < ∏ w : InfinitePlace F, w (D : F) ^ 2 :=
    Finset.prod_pos fun w _ => by have := (w.pos_iff).mpr hDF; positivity
  have hcp : 0 < ∏ w, c w := Finset.prod_pos fun w _ => hc w
  refine ⟨(∏ w, c w) / ∏ w : InfinitePlace F, w (D : F) ^ 2, div_pos hcp hP, ?_⟩
  filter_upwards [hev] with Z hZ' v hv hv0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  obtain ⟨y, hy⟩ := hden v hv i
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    simp [hDF, hi] at hy
  have h1 := one_le_prod hy0
  rw [← hy] at h1
  simp only [map_mul, mul_pow, Finset.prod_mul_distrib] at h1
  have h2 : ∏ w : InfinitePlace F, (c w * w (v i) ^ 2) ≤ nrmF Z v := by
    rw [nrm_eq]
    refine Finset.prod_le_prod₀ (fun w _ => by have := hc w; positivity) fun w _ => ?_
    refine le_trans ?_ (hZ' w (vectorAtPlace w v)).1
    refine mul_le_mul_of_nonneg_left ?_ (hc w).le
    have h3 : w (v i) ≤ ‖vectorAtPlace w v‖ := by
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_le_pi_norm (vectorAtPlace w v) i
    exact pow_le_pow_left₀ (by positivity) h3 2
  rw [Finset.prod_mul_distrib] at h2
  refine le_trans ?_ h2
  rw [div_le_iff₀ hP, mul_assoc]
  exact le_mul_of_one_le_right hcp.le (by rwa [mul_comm])

theorem lat_nil {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀)
    (f : (BlockIndex₅ → F) → BlockIndex₅ → F) (hΛ : ∀ v ∈ Λ, f v ∈ Λ)
    (hc : ∀ w v, majorantNormSq (Z₀ w) (vectorAtPlace w (f v)) ≤ (1 / 25) * majorantNormSq (Z₀ w) (vectorAtPlace w v)) :
    ∀ v ∈ Λ, ∃ k : ℕ, f^[k] v = 0 := by
  obtain ⟨c, hc0, hlow⟩ := nrm_low hfg hZ
  have hlow' := hlow.self_of_nhds
  set q : ℝ := (1 / 25) ^ Fintype.card (InfinitePlace F) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) Fintype.card_ne_zero
  have hnn : ∀ v, 0 ≤ nrmF Z₀ v := fun v => Finset.prod_nonneg fun w _ => majorantNormSq_nonneg_of_negative_frame _ (hZ w) _
  have hstep : ∀ v, nrmF Z₀ (f v) ≤ q * nrmF Z₀ v := by
    intro v
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => majorantNormSq_nonneg_of_negative_frame (Z₀ w) (hZ w) (vectorAtPlace w (f v)))
      (fun w _ => hc w v)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at this
    exact this
  have hit : ∀ (k : ℕ) v, nrmF Z₀ (f^[k] v) ≤ q ^ k * nrmF Z₀ v := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc _ ≤ q * nrmF Z₀ (f^[k] v) := hstep _
        _ ≤ q * (q ^ k * nrmF Z₀ v) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = _ := by ring
  have hmem : ∀ (k : ℕ) v, v ∈ Λ → f^[k] v ∈ Λ := by
    intro k v hv
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hΛ _ ih
  intro v hv
  by_contra hne
  push Not at hne
  have hN := hnn v
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc0 (by linarith : 0 < nrmF Z₀ v + 1)) hq1
  have h1 := hlow' _ (hmem k v hv) (hne k)
  have h2 := hit k v
  rw [lt_div_iff₀ (by linarith)] at hk
  have : 0 < q ^ k := by positivity
  nlinarith

theorem rigid {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ)
    (hiso : ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix (Z₀ w) * γ.val.map w.embedding = majorantMatrix (Z₀ w)) :
    γ = 1 := by
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hA.ten
  have hn : (n : F) ≠ 0 := by
    have : n ≠ 0 := by have := hA.ten; omega
    exact_mod_cast this
  set f : (BlockIndex₅ → F) → BlockIndex₅ → F := fun v => (n : F)⁻¹ • (γ.val *ᵥ v - v) with hf
  have hT : ∀ v, γ.val *ᵥ v = v + (n : F) • f v := by
    intro v
    simp only [hf, smul_smul, mul_inv_cancel₀ hn, one_smul]
    abel
  have hTw : ∀ w v, γ.val.map w.embedding *ᵥ vectorAtPlace w v = vectorAtPlace w v + (((n : ℝ)) : ℂ) • vectorAtPlace w (f v) := by
    intro w v
    rw [← vectorAtPlace_mulVec, hT]
    funext i
    simp [vectorAtPlace]
  have hM : ∀ w x, 0 ≤ matrixRealQuadForm₂ (majorantMatrix (Z₀ w)) x := fun w x => majorantNormSq_nonneg_of_negative_frame _ (hZ w) x
  have hΛ : ∀ v ∈ Λ, f v ∈ Λ := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
    have : f v = v' := by
      simp only [hf, e]
      rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rwa [this]
  have hc : ∀ w v, majorantNormSq (Z₀ w) (vectorAtPlace w (f v)) ≤ (1 / 25) * majorantNormSq (Z₀ w) (vectorAtPlace w v) := by
    intro w v
    have h1 := step_bound _ _ (hM w) (hiso w) _ _ _ (hTw w v)
    have h2 : 0 ≤ matrixRealQuadForm₂ (majorantMatrix (Z₀ w)) (vectorAtPlace w (f v)) := hM w _
    have h3 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    simp only [majorantNormSq_eq_matrixRealQuadForm]
    nlinarith
  have hd : ∀ x, f (f x) = 0 → f x = 0 := by
    intro x hx
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    apply eq_zero_of_vectorAtPlace_eq_zero w
    by_contra h0
    have e2 : γ.val.map w.embedding *ᵥ vectorAtPlace w (f x) = vectorAtPlace w (f x) := by
      rw [hTw, hx]
      funext i
      simp [vectorAtPlace]
    have h1 := drift _ _ (hM w) (hiso w) _ _ (n : ℝ) (by positivity) (hTw w x) e2
    have h2 := majorantNormSq_pos _ (hZ w) h0
    rw [majorantNormSq_eq_matrixRealQuadForm] at h2
    linarith
  have hf0 : f 0 = 0 := by simp [hf]
  have hfix : ∀ v ∈ Λ, f v = 0 := fun v hv => by
    obtain ⟨k, hk⟩ := lat_nil hA.fg hZ f hΛ hc v hv
    exact descent f hf0 hd v k hk
  have hlin : γ.val.mulVecLin = LinearMap.id := by
    refine LinearMap.ext_on hA.span fun v hv => ?_
    simp [hT v, hfix v hv]
  apply Units.ext
  apply Matrix.toLin'.injective
  rw [Units.val_one, Matrix.toLin'_one, Matrix.toLin'_apply']
  exact hlin

end MajorantFreeAction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace MajorantFreeAction
open FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem lat_pres {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) {v : BlockIndex₅ → F} (hv : v ∈ Λ) : γ.val *ᵥ v ∈ Λ := by
  obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
  rw [sub_eq_iff_eq_add'.mp e]
  exact Λ.add_mem hv (nsmul_mem hv' n)

theorem den_group {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n) :
    ∃ E : 𝓞 F, E ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i j, IsIntegral ℤ ((E : F) * γ.val i j) := by
  obtain ⟨D, hD, hden⟩ := den_lat hA.fg
  choose d hd hdm using fun j : BlockIndex₅ => den_span hA.span (Pi.single j 1)
  refine ⟨D * ∏ j, d j, mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun j _ => hd j), fun γ hγ i j => ?_⟩
  obtain ⟨r, hr⟩ : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨y, hy⟩ := hden _ (lat_pres hA hγ (hdm j)) i
  have e1 : d j • (Pi.single j 1 : BlockIndex₅ → F) = (d j : F) • (Pi.single j 1 : BlockIndex₅ → F) := by
    funext k
    simp [Algebra.smul_def]
  rw [e1, mulVec_smul, mulVec_single_one] at hy
  have e2 : ((D * ∏ j, d j : 𝓞 F) : F) * γ.val i j = ((r * y : 𝓞 F) : F) := by
    have hy' : (D : F) * ((d j : F) * γ.val i j) = y := hy
    rw [hr]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at hy' ⊢
    linear_combination (algebraMap (𝓞 F) F r) * hy'
  rw [e2]
  exact RingOfIntegers.isIntegral_coe _

theorem bdd_fin {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (B : ℝ) (hB : 0 ≤ B) :
    {γ : GL BlockIndex₅ F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}.Finite := by
  obtain ⟨E, hE, hint⟩ := den_group hA
  have hEF : (E : F) ≠ 0 := by simpa using hE
  set B' : ℝ := (∑ w : InfinitePlace F, w (E : F)) * B
  have hX := Embeddings.finite_of_norm_le F ℂ B'
  set X := {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B'}
  have hM : {M : BlockIndex₅ → BlockIndex₅ → F | ∀ i, M i ∈ {g : BlockIndex₅ → F | ∀ j, g j ∈ X}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hX
  have hinj : Function.Injective fun γ : GL BlockIndex₅ F => (fun i j => (E : F) * γ.val i j : BlockIndex₅ → BlockIndex₅ → F) := by
    intro a b hab
    apply Units.ext
    ext i j
    exact mul_left_cancel₀ hEF (congrFun (congrFun hab i) j)
  refine (hM.preimage hinj.injOn).subset fun γ hγ i j => ⟨hint γ hγ.1 i j, fun φ => ?_⟩
  have h1 := hγ.2 (InfinitePlace.mk φ) i j
  simp only [Matrix.map_apply, InfinitePlace.norm_embedding_eq] at h1
  rw [map_mul, norm_mul, ← InfinitePlace.apply, ← InfinitePlace.apply]
  refine mul_le_mul ?_ h1 (by positivity) (Finset.sum_nonneg fun w _ => by positivity)
  exact Finset.single_le_sum (f := fun w : InfinitePlace F => w (E : F)) (fun w _ => by positivity) (Finset.mem_univ _)

theorem act_rel {γ : GL BlockIndex₅ F} (hu : IsUni γ) {Z' Z'' : InfiniteFrame F} {h : PlacewiseMatrix F} (hZ : IsNeg Z')
    (e : actF γ.val Z' = changeFrame₂ Z'' h) (w : InfinitePlace F) :
    (γ.val.map w.embedding)ᴴ * majorantMatrix (Z'' w) * γ.val.map w.embedding = majorantMatrix (Z' w) :=
  majorantMatrix_conj_of_relation _ (uni_place hu w) _ _ (h w) (hZ w) (congrFun e w)

theorem entry_bound {c C : ℝ} (hc : 0 < c) (z' z'' : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (g : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hrel : gᴴ * majorantMatrix z'' * g = majorantMatrix z') (h1 : ∀ x, c * ‖x‖ ^ 2 ≤ majorantNormSq z'' x) (h2 : ∀ x, majorantNormSq z' x ≤ C * ‖x‖ ^ 2)
    (i j : BlockIndex₅) : ‖g i j‖ ^ 2 ≤ C / c := by
  set e : BlockIndex₅ → ℂ := Pi.single j 1
  have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
  have h3 : majorantNormSq z'' (g *ᵥ e) = majorantNormSq z' e := by
    rw [majorantNormSq_eq_matrixRealQuadForm, majorantNormSq_eq_matrixRealQuadForm, matrixRealQuadForm_mulVec₂, hrel]
  have h4 : ‖g i j‖ ≤ ‖g *ᵥ e‖ := by
    have := norm_le_pi_norm (g *ᵥ e) i
    simpa [e, mulVec_single_one] using this
  have h5 := h1 (g *ᵥ e)
  have h6 := h2 e
  rw [he, h3] at *
  rw [le_div_iff₀ hc]
  have h7 : ‖g i j‖ ^ 2 ≤ ‖g *ᵥ e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith

theorem free_main {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) :
    ∃ U ∈ 𝓝 Z₀, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₂ Z'' h → γ = 1 := by
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ
  set B : ℝ := 1 + ∑ w, C w / c w with hBd
  have hsum : ∀ w, C w / c w ≤ ∑ w, C w / c w := fun w =>
    Finset.single_le_sum (f := fun w => C w / c w) (fun w _ => (div_pos (hC w) (hc w)).le) (Finset.mem_univ w)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑ w, C w / c w := Finset.sum_nonneg fun w _ => (div_pos (hC w) (hc w)).le
    linarith
  have hS := bdd_fin hA B hB
  set S := {γ : GL BlockIndex₅ F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}
  have hsep : ∀ᶠ q : InfiniteFrame F × InfiniteFrame F in 𝓝 (Z₀, Z₀), ∀ γ ∈ S \ {1}, ¬ ∀ w : InfinitePlace F,
      (γ.val.map w.embedding)ᴴ * majorantMatrix (q.2 w) * γ.val.map w.embedding = majorantMatrix (q.1 w) := by
    refine (Filter.eventually_all_finite (hS.subset Set.sdiff_subset)).mpr fun γ hγ => ?_
    have h0 : ¬ ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix (Z₀ w) * γ.val.map w.embedding = majorantMatrix (Z₀ w) :=
      fun hall => hγ.2 (rigid hA hZ hγ.1.1 hall)
    push Not at h0
    obtain ⟨w, hw⟩ := h0
    have c1 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => majorantMatrix (q.1 w)) (Z₀, Z₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun Z : InfiniteFrame F => majorantMatrix (Z w)) (continuousAt_majorantMatrix_frame hZ w) continuousAt_fst
    have c2 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => majorantMatrix (q.2 w)) (Z₀, Z₀) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun Z : InfiniteFrame F => majorantMatrix (Z w)) (continuousAt_majorantMatrix_frame hZ w) continuousAt_snd
    have c3 : ContinuousAt (fun q : InfiniteFrame F × InfiniteFrame F => (γ.val.map w.embedding)ᴴ * majorantMatrix (q.2 w) *
        γ.val.map w.embedding - majorantMatrix (q.1 w)) (Z₀, Z₀) :=
      ((continuous_mul_const _).continuousAt.comp ((continuous_const_mul _).continuousAt.comp c2)).sub c1
    filter_upwards [c3.eventually_ne (sub_ne_zero.mpr hw)] with q hq hall
    exact hq (sub_eq_zero.mpr (hall w))
  rw [nhds_prod_eq] at hsep
  obtain ⟨U₁, hU₁, hsub⟩ := Filter.mem_prod_self_iff.mp hsep
  refine ⟨U₁ ∩ {Z | ∀ w x, c w * ‖x‖ ^ 2 ≤ majorantNormSq (Z w) x ∧ majorantNormSq (Z w) x ≤ C w * ‖x‖ ^ 2},
    Filter.inter_mem hU₁ hev, ?_⟩
  intro γ hγ Z' hZ' hneg Z'' hZ'' h e
  by_contra hne
  have hrel := act_rel (hA.uni γ hγ) hneg e
  have hmem : γ ∈ S \ {1} := by
    refine ⟨⟨hγ, fun w i j => ?_⟩, hne⟩
    have h1 := entry_bound (hc w) (Z' w) (Z'' w) _ (hrel w) (fun x => (hZ''.2 w x).1)
      (fun x => (hZ'.2 w x).2) i j
    have h2 := hsum w
    have h3 := norm_nonneg (γ.val.map w.embedding i j)
    rw [hBd]
    nlinarith [sq_nonneg (‖γ.val.map w.embedding i j‖ - 1)]
  exact hsub (Set.mk_mem_prod hZ'.1 hZ''.1) γ hmem hrel

theorem nrm_inv {g : GL BlockIndex₅ F} (hu : IsUni g) (Z : InfiniteFrame F) {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0) (v : BlockIndex₅ → F) :
    nrmF (changeFrame₂ (actF g.val Z) h) (g.val *ᵥ v) = nrmF Z v := by
  rw [nrm_eq, nrm_eq]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hd : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.mp hh w (Finset.mem_univ w)
  rw [vectorAtPlace_mulVec, majorantNormSq_eq_matrixRealQuadForm, majorantNormSq_eq_matrixRealQuadForm]
  show matrixRealQuadForm₂ (majorantMatrix (g.val.map w.embedding * Z w * h w)) _ = _
  rw [majorantMatrix_mul_right₂ _ _ hd, matrixRealQuadForm_mulVec₂, majorantMatrix_unitary_conj _ _ (uni_place hu w)]

end MajorantFreeAction

open MajorantFreeAction

theorem free_and_properly_discontinuous (F : Type) [Field F] [NumberField F] [IsCMField F] : FreeProperlyDiscontinuousAction F := by
  intro Γ Λ n hA
  refine ⟨fun γ hγ Z hZ h e => ?_, fun Z hZ => free_main hA hZ⟩
  obtain ⟨U, hU, hm⟩ := free_main hA hZ
  exact hm γ hγ Z (mem_of_mem_nhds hU) hZ Z (mem_of_mem_nhds hU) h e

theorem htInfA (F : Type) [Field F] [NumberField F] [IsCMField F] : THtInf F := by
  rintro Γ Λ n hA Z v - hv hlim ⟨γ, h, Z₀, hZ₀, hh, ht⟩
  obtain ⟨c, hc, hlow⟩ := nrm_low hA.fg hZ₀
  obtain ⟨m, h1, h2⟩ := ((ht.eventually hlow).and (hlim.eventually (Iio_mem_nhds hc))).exists
  have hm := lat_pres hA (γ m).2 (hv m).1
  have hne : (γ m).1.val *ᵥ v m ≠ 0 := fun h0 =>
    (hv m).2 (Matrix.mulVec_injective_of_isUnit (γ m).1.isUnit (by rw [h0, mulVec_zero]))
  have h3 := h1 _ hm hne
  rw [nrm_inv (hA.uni _ (γ m).2) _ (hh m)] at h3
  exact absurd h2 (not_lt.mpr h3)

end UnitaryCusps
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

abbrev RankComplexMatrix : Type := Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ

def tailCoordInclusion (c : Fin IwahoriModel.Rank.r) : Matrix (Fin IwahoriModel.Rank.r) (BIx c) ℂ := fun i k => if i = k.1 then 1 else 0

variable {c : Fin IwahoriModel.Rank.r}

theorem projC_mul_apply (X : RankComplexMatrix) (i j) : (initialProjector c * X) i j = if i ≤ c then X i j else 0 := by
  simp [initialProjector, diagonal_mul]

theorem mul_projC_apply (X : RankComplexMatrix) (i j) : (X * initialProjector c) i j = if j ≤ c then X i j else 0 := by
  simp [initialProjector, mul_diagonal]

theorem hermitian_projC_conjTranspose : (initialProjector c)ᴴ = initialProjector c := by
  unfold initialProjector
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i ≤ c <;> simp [h]

theorem projC_mul_self : initialProjector c * initialProjector c = initialProjector c := by
  ext i j
  rw [projC_mul_apply]
  by_cases h : i ≤ c
  · simp [h]
  · simp [h, initialProjector, diagonal_apply]

theorem projC_posSemidef : (initialProjector c).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (initialProjector c)
  rwa [hermitian_projC_conjTranspose, projC_mul_self] at this

theorem tailCoordInclusion_conj_apply (X : RankComplexMatrix) (i j : BIx c) : ((tailCoordInclusion c)ᴴ * X * tailCoordInclusion c) i j = X i.1 j.1 := by
  simp [Matrix.mul_apply, tailCoordInclusion, conjTranspose_apply, apply_ite star]

theorem tailCoordInclusion_conjTranspose_mul_self : (tailCoordInclusion c)ᴴ * tailCoordInclusion c = 1 := by
  ext i j
  have := tailCoordInclusion_conj_apply (c := c) 1 i j
  rw [Matrix.mul_one] at this
  rw [this]
  simp [Matrix.one_apply, Subtype.ext_iff]

theorem tailCoordInclusion_mul_conjTranspose : tailCoordInclusion c * (tailCoordInclusion c)ᴴ = 1 - initialProjector c := by
  ext i j
  by_cases h : i ≤ c
  · have : ∀ k : BIx c, i ≠ k.1 := fun k e => absurd k.2 (by rw [← e]; exact not_lt.mpr h)
    simp [Matrix.mul_apply, tailCoordInclusion, this, initialProjector, diagonal_apply, Matrix.one_apply, h]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, not_le.mp h⟩ : BIx c)]
    · simp [tailCoordInclusion, initialProjector, diagonal_apply, Matrix.one_apply, h, apply_ite star, eq_comm]
    · intro k _ hk
      have : i ≠ k.1 := fun e => hk (Subtype.ext e.symm)
      simp [tailCoordInclusion, this]
    · simp

theorem projC_mul_tailCoordInclusion : initialProjector c * tailCoordInclusion c = 0 := by
  have h : initialProjector c * (tailCoordInclusion c * (tailCoordInclusion c)ᴴ) = 0 := by
    rw [tailCoordInclusion_mul_conjTranspose, Matrix.mul_sub, projC_mul_self]; simp
  have h2 := congrArg (· * tailCoordInclusion c) h
  simpa only [Matrix.mul_assoc, tailCoordInclusion_conjTranspose_mul_self, Matrix.mul_one, Matrix.zero_mul] using h2

theorem tailCoordInclusion_conjTranspose_mul_projC : (tailCoordInclusion c)ᴴ * initialProjector c = 0 := by
  have := congrArg conjTranspose (projC_mul_tailCoordInclusion (c := c))
  simpa only [conjTranspose_mul, hermitian_projC_conjTranspose, conjTranspose_zero] using this

theorem tailCoordInclusion_mulVec_injective : Function.Injective (tailCoordInclusion c).mulVec := by
  intro x y h
  have := congrArg (fun v => (tailCoordInclusion c)ᴴ *ᵥ v) h
  simpa only [mulVec_mulVec, tailCoordInclusion_conjTranspose_mul_self, one_mulVec] using this

def tailBlock (c : Fin IwahoriModel.Rank.r) (X : RankComplexMatrix) : Matrix (BIx c) (BIx c) ℂ := (tailCoordInclusion c)ᴴ * X * tailCoordInclusion c
def domainPointOverBoundary (c : Fin IwahoriModel.Rank.r) (z : Matrix (BIx c) (BIx c) ℂ) : RankComplexMatrix := tailCoordInclusion c * z * (tailCoordInclusion c)ᴴ - initialProjector c

theorem cut_dom {ζ : RankComplexMatrix} (h : (-(ζ + ζᴴ)).PosDef) : (-(tailBlock c ζ + (tailBlock c ζ)ᴴ)).PosDef := by
  have := h.conjTranspose_mul_mul_same (tailCoordInclusion_mulVec_injective (c := c))
  convert this using 1
  simp only [tailBlock, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem ext_dom {z : Matrix (BIx c) (BIx c) ℂ} (h : (-(z + zᴴ)).PosDef) : (-(domainPointOverBoundary c z + (domainPointOverBoundary c z)ᴴ)).PosDef := by
  have e : -(domainPointOverBoundary c z + (domainPointOverBoundary c z)ᴴ) = tailCoordInclusion c * (-(z + zᴴ)) * (tailCoordInclusion c)ᴴ + (initialProjector c + initialProjector c) := by
    simp only [domainPointOverBoundary, conjTranspose_sub, hermitian_projC_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [e]
  have h1 := h.posSemidef.mul_mul_conjTranspose_same (tailCoordInclusion c)
  have h2 := (projC_posSemidef (c := c)).add (projC_posSemidef (c := c))
  refine PosDef.of_dotProduct_mulVec_pos (h1.add h2).isHermitian fun x hx => ?_
  rw [add_mulVec, dotProduct_add]
  by_cases hy : (tailCoordInclusion c)ᴴ *ᵥ x = 0
  · have hP : initialProjector c *ᵥ x = x := by
      have := congrArg (fun v => tailCoordInclusion c *ᵥ v) hy
      simp only [mulVec_mulVec, tailCoordInclusion_mul_conjTranspose, mulVec_zero, sub_mulVec, one_mulVec] at this
      exact (sub_eq_zero.mp this).symm
    have hp : 0 < star x ⬝ᵥ x := by
      have := (PosDef.one (n := Fin IwahoriModel.Rank.r) (R := ℂ)).dotProduct_mulVec_pos hx
      rwa [one_mulVec] at this
    refine add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x) ?_
    rw [add_mulVec, hP, dotProduct_add]
    exact add_pos hp hp
  · refine add_pos_of_pos_of_nonneg ?_ (h2.dotProduct_mulVec_nonneg x)
    have := h.dotProduct_mulVec_pos hy
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    exact this

structure IsParabolicBlock (c : Fin IwahoriModel.Rank.r) (A B C D : RankComplexMatrix) : Prop where
  hU : (fromBlocks A B C D)ᴴ * Sfm ℂ * fromBlocks A B C D = Sfm ℂ
  hA : initialProjector c * A * initialProjector c = A * initialProjector c
  hC : C * initialProjector c = 0
  hC' : initialProjector c * C = 0
  hD : initialProjector c * D * initialProjector c = initialProjector c * D

theorem low_blocks (A B C D ζ : RankComplexMatrix) : actionLowerBlock (fromBlocks A B C D) ζ = C * ζ + D := by
  unfold actionLowerBlock; rw [fromBlocks_mul_fromRows]; simp

theorem new_blocks (A B C D ζ : RankComplexMatrix) : actionImageCoord (fromBlocks A B C D) ζ = (A * ζ + B) * (C * ζ + D)⁻¹ := by
  unfold actionImageCoord; rw [low_blocks]; unfold upM; rw [fromBlocks_mul_fromRows]; simp

variable {A B C D : RankComplexMatrix}

theorem IsParabolicBlock.rel (h : IsParabolicBlock c A B C D) : Aᴴ * C + Cᴴ * A = 0 ∧ Aᴴ * D + Cᴴ * B = 1 := by
  have hU := h.hU
  unfold Sfm at hU
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hU
  have h1 := congrArg toBlocks₁₁ hU
  have h2 := congrArg toBlocks₁₂ hU
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at h1 h2
  exact ⟨by rw [add_comm]; exact h1, by rw [add_comm]; exact h2⟩

theorem IsParabolicBlock.left_low (h : IsParabolicBlock c A B C D) (ζ : RankComplexMatrix) : initialProjector c * Aᴴ * (C * ζ + D) = initialProjector c := by
  have hc : initialProjector c * Cᴴ = 0 := by
    have := congrArg conjTranspose h.hC
    simpa only [conjTranspose_mul, hermitian_projC_conjTranspose, conjTranspose_zero] using this
  have h1 := congrArg (initialProjector c * ·) h.rel.1
  have h2 := congrArg (initialProjector c * ·) h.rel.2
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hc, Matrix.zero_mul, add_zero, Matrix.mul_zero, Matrix.mul_one] at h1 h2
  rw [Matrix.mul_add, ← Matrix.mul_assoc, h1, h2]; simp

theorem IsParabolicBlock.unit_low (h : IsParabolicBlock c A B C D) {ζ : RankComplexMatrix} (hQ : (-(ζ + ζᴴ)).PosDef) : IsUnit (C * ζ + D).det := by
  have := (stab_place _ h.hU ζ hQ).1
  rw [low_blocks] at this
  exact isUnit_iff_ne_zero.mpr this

theorem IsParabolicBlock.proj_inv (h : IsParabolicBlock c A B C D) {ζ : RankComplexMatrix} (hQ : (-(ζ + ζᴴ)).PosDef) :
    initialProjector c * (C * ζ + D)⁻¹ = initialProjector c * Aᴴ := by
  have := congrArg (· * (C * ζ + D)⁻¹) (h.left_low ζ)
  simp only [Matrix.mul_assoc (initialProjector c * Aᴴ), Matrix.mul_nonsing_inv _ (h.unit_low hQ), Matrix.mul_one] at this
  exact this.symm

theorem IsParabolicBlock.adj (h : IsParabolicBlock c A B C D) : initialProjector c * Aᴴ * initialProjector c = initialProjector c * Aᴴ := by
  have := congrArg conjTranspose h.hA
  simpa only [conjTranspose_mul, hermitian_projC_conjTranspose, Matrix.mul_assoc] using this

theorem ext_cut (ζ : RankComplexMatrix) : domainPointOverBoundary c (tailBlock c ζ) = (1 - initialProjector c) * ζ * (1 - initialProjector c) - initialProjector c := by
  rw [← tailCoordInclusion_mul_conjTranspose]; simp only [domainPointOverBoundary, tailBlock, Matrix.mul_assoc]

theorem IsParabolicBlock.inv_low (h : IsParabolicBlock c A B C D) {ζ : RankComplexMatrix} (hQ : (-(ζ + ζᴴ)).PosDef) :
    (C * ζ + D)⁻¹ = (C * domainPointOverBoundary c (tailBlock c ζ) + D)⁻¹ * (1 - C * ζ * (initialProjector c * Aᴴ)) := by
  have hT := h.unit_low (ext_dom (cut_dom (c := c) hQ))
  have hN := h.unit_low hQ
  have e : C * domainPointOverBoundary c (tailBlock c ζ) + D = (C * ζ + D) - C * ζ * initialProjector c := by
    rw [ext_cut]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h.hC, Matrix.mul_one, sub_zero]
    abel
  have e2 : (C * domainPointOverBoundary c (tailBlock c ζ) + D) * (C * ζ + D)⁻¹ = 1 - C * ζ * (initialProjector c * Aᴴ) := by
    rw [e, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hN, Matrix.mul_assoc (C * ζ), h.proj_inv hQ]
  rw [← e2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]

theorem IsParabolicBlock.cut_new (h : IsParabolicBlock c A B C D) {ζ : RankComplexMatrix} (hQ : (-(ζ + ζᴴ)).PosDef) :
    tailBlock c (actionImageCoord (fromBlocks A B C D) ζ) = tailBlock c (actionImageCoord (fromBlocks A B C D) (domainPointOverBoundary c (tailBlock c ζ))) := by
  have hQ' := ext_dom (cut_dom (c := c) hQ)
  have h0 : initialProjector c * Aᴴ * tailCoordInclusion c = 0 := by
    rw [← h.adj, Matrix.mul_assoc, projC_mul_tailCoordInclusion, Matrix.mul_zero]
  have e1 : (C * ζ + D)⁻¹ * tailCoordInclusion c = (C * domainPointOverBoundary c (tailBlock c ζ) + D)⁻¹ * tailCoordInclusion c := by
    rw [h.inv_low hQ, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc (C * ζ), h0]; simp
  set W := (C * domainPointOverBoundary c (tailBlock c ζ) + D)⁻¹ * tailCoordInclusion c with hW
  have e2 : initialProjector c * W = 0 := by rw [hW, ← Matrix.mul_assoc, h.proj_inv hQ', h0]
  have e3 : (tailCoordInclusion c)ᴴ * A * initialProjector c = 0 := by
    rw [Matrix.mul_assoc, ← h.hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tailCoordInclusion_conjTranspose_mul_projC]; simp
  have e4 : (tailCoordInclusion c)ᴴ * A * domainPointOverBoundary c (tailBlock c ζ) * W = (tailCoordInclusion c)ᴴ * A * ζ * W := by
    rw [ext_cut]
    have a1 : (tailCoordInclusion c)ᴴ * A * (1 - initialProjector c) = (tailCoordInclusion c)ᴴ * A := by rw [Matrix.mul_sub, e3]; simp
    have a2 : (1 - initialProjector c) * W = W := by rw [Matrix.sub_mul, e2]; simp
    rw [Matrix.mul_sub, e3, sub_zero, ← Matrix.mul_assoc ((tailCoordInclusion c)ᴴ * A), ← Matrix.mul_assoc ((tailCoordInclusion c)ᴴ * A), a1,
      Matrix.mul_assoc _ _ W, a2]
  rw [new_blocks, new_blocks]
  calc tailBlock c ((A * ζ + B) * (C * ζ + D)⁻¹) = (tailCoordInclusion c)ᴴ * (A * ζ + B) * ((C * ζ + D)⁻¹ * tailCoordInclusion c) := by
        simp only [tailBlock, Matrix.mul_assoc]
    _ = (tailCoordInclusion c)ᴴ * (A * domainPointOverBoundary c (tailBlock c ζ) + B) * W := by
        rw [e1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ← Matrix.mul_assoc _ A ζ,
          ← Matrix.mul_assoc _ A (domainPointOverBoundary _ _), e4]
    _ = _ := by rw [hW]; simp only [tailBlock, Matrix.mul_assoc]

theorem IsParabolicBlock.new_split (h : IsParabolicBlock c A B C D) {H K : RankComplexMatrix} (hQ : (-((H + K) + (H + K)ᴴ)).PosDef)
    (hH : H * initialProjector c = H) : actionImageCoord (fromBlocks A B C D) (H + K) = A * H * Aᴴ + (A * K + B) * (C * (H + K) + D)⁻¹ := by
  have e : A * H * (C * (H + K) + D)⁻¹ = A * H * Aᴴ := by
    conv_lhs => rw [Matrix.mul_assoc, ← congrArg (· * (C * (H + K) + D)⁻¹) hH, Matrix.mul_assoc H, h.proj_inv hQ,
      ← Matrix.mul_assoc H, hH, ← Matrix.mul_assoc]
  rw [new_blocks, ← e, ← Matrix.add_mul, Matrix.mul_add, add_assoc]

theorem IsParabolicBlock.top_new (h : IsParabolicBlock c A B C D) (R : ℝ) : ∃ R' : ℝ, ∀ ζ : RankComplexMatrix, (-(ζ + ζᴴ)).PosDef →
    (-(ζ + ζᴴ) - (R' : ℂ) • initialProjector c).PosDef →
    (-(actionImageCoord (fromBlocks A B C D) ζ + (actionImageCoord (fromBlocks A B C D) ζ)ᴴ) - (R : ℂ) • initialProjector c).PosDef := by
  set G : RankComplexMatrix := (R : ℂ) • ((initialProjector c * D)ᴴ * (initialProjector c * D)) with hG
  have hGh : G.IsHermitian := by
    rw [IsHermitian, hG, conjTranspose_smul, (isHermitian_conjTranspose_mul_self _).eq]; simp
  obtain ⟨κ, hκ⟩ := (Set.finite_range fun q : Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r => ‖G q.1 q.2‖).bddAbove
  have h1 := (ComplexMatrixInequalities.le_of_entry_le hGh (C := κ) fun i j => hκ ⟨(i, j), rfl⟩).conjTranspose_mul_mul_same (initialProjector c)
  refine ⟨Fintype.card (Fin IwahoriModel.Rank.r) * κ, fun ζ hQ hR => ?_⟩
  set R' : ℝ := Fintype.card (Fin IwahoriModel.Rank.r) * κ
  have e1 : (initialProjector c)ᴴ * ((R' : ℂ) • (1 : RankComplexMatrix) - G) * initialProjector c = (R' : ℂ) • initialProjector c - G := by
    have : (initialProjector c)ᴴ * G * initialProjector c = G := by
      rw [hG, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, h.hD]
    rw [Matrix.mul_sub, Matrix.sub_mul, this, hermitian_projC_conjTranspose]
    simp [projC_mul_self]
  rw [e1] at h1
  have h2 := hR.add_posSemidef h1
  have hN := h.unit_low hQ
  have hs := (stab_place _ h.hU ζ hQ).2.1
  have hf := form_act _ h.hU (fromRows ζ (1 : RankComplexMatrix))
  rw [hs, std_form, low_blocks, conjTranspose_mul] at hf
  set N := C * ζ + D with hNd
  set Z := actionImageCoord (fromBlocks A B C D) ζ
  have hf2 : Nᴴ * (Z + Zᴴ) * N = ζ + ζᴴ := by
    rw [← hf, ← std_form]; simp only [Matrix.mul_assoc]
  have hPN : initialProjector c * N = initialProjector c * D := by rw [hNd, Matrix.mul_add, ← Matrix.mul_assoc, h.hC']; simp
  have hf3 : Nᴴ * ((R : ℂ) • initialProjector c) * N = G := by
    rw [hG, ← hPN, conjTranspose_mul, hermitian_projC_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc Nᴴ (initialProjector c) (_ * N),
      ← Matrix.mul_assoc (initialProjector c), projC_mul_self, Matrix.mul_assoc]
  have e2 : -(ζ + ζᴴ) - (R' : ℂ) • initialProjector c + ((R' : ℂ) • initialProjector c - G) = Nᴴ * (-(Z + Zᴴ) - (R : ℂ) • initialProjector c) * N := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hf3, Matrix.mul_neg, Matrix.neg_mul, hf2]; abel
  rw [e2] at h2
  have hi : (N⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det N hN).ne_zero
  have h3 := h2.conjTranspose_mul_mul_same (inj_of_det _ hi)
  have e3 : ∀ X : RankComplexMatrix, (N⁻¹)ᴴ * (Nᴴ * X * N) * N⁻¹ = X := fun X => by
    calc _ = (N * N⁻¹)ᴴ * X * (N * N⁻¹) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = X := by rw [Matrix.mul_nonsing_inv _ hN]; simp
  rwa [e3] at h3

end FrameStability
end UnitaryCusps
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

variable {c : Fin IwahoriModel.Rank.r}

theorem stab_col {p : GL BlockIndex₅ F} (hW : ∀ v ∈ standardIsotropicSubspace F c, p.val *ᵥ v ∈ standardIsotropicSubspace F c) {i : Fin IwahoriModel.Rank.r} (hi : i ≤ c) :
    (∀ j, p.val (Sum.inr j) (Sum.inl i) = 0) ∧ ∀ j, ¬ j ≤ c → p.val (Sum.inl j) (Sum.inl i) = 0 := by
  have key : ∀ v ∈ standardIsotropicSubspace F c, (∀ j, v (Sum.inr j) = 0) ∧ ∀ j, ¬ j ≤ c → v (Sum.inl j) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      refine ⟨fun j => by simp, fun j hj => ?_⟩
      have : j ≠ k := fun e => hj (e ▸ hk)
      simp [this]
    | zero => simp
    | add x y _ _ hx hy => exact ⟨fun j => by simp [hx.1, hy.1], fun j hj => by simp [hx.2 j hj, hy.2 j hj]⟩
    | smul a x _ hx => exact ⟨fun j => by simp [hx.1], fun j hj => by simp [hx.2 j hj]⟩
  have := key _ (hW (Pi.single (Sum.inl i) 1) (Submodule.subset_span ⟨i, hi, rfl⟩))
  simpa using this

theorem par_place {p : GL BlockIndex₅ F} (hp : IsUni p) (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace F c ↔ v ∈ standardIsotropicSubspace F c)
    (w : InfinitePlace F) : ∃ A B C D, p.val.map w.embedding = fromBlocks A B C D ∧ IsParabolicBlock c A B C D := by
  set P := p.val.map w.embedding with hP
  have hU : Pᴴ * Sfm ℂ * P = Sfm ℂ := uni_place hp w
  have h1 := fun i hi => stab_col (c := c) (p := p) (fun v hv => (hW v).2 hv) (i := i) hi
  have h2 := fun i hi => stab_col (c := c) (p := p⁻¹) (fun v hv => (hW _).1 (by
    rw [mulVec_mulVec, ← Units.val_mul]; simpa using hv)) (i := i) hi
  have e : Pᴴ * Sfm ℂ = Sfm ℂ * p⁻¹.val.map w.embedding := by
    have : P * p⁻¹.val.map w.embedding = 1 := by
      rw [hP, ← Matrix.map_mul, ← Units.val_mul]; simp
    rw [← hU, Matrix.mul_assoc _ P, this, Matrix.mul_one]
    rw [hU]
  have e1 : ∀ i j, star (P (Sum.inr i) (Sum.inl j)) = w.embedding (p⁻¹.val (Sum.inr j) (Sum.inl i)) := fun i j => by
    have := congrFun (congrFun e (Sum.inl j)) (Sum.inl i)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Sfm, Matrix.one_apply, -Matrix.coe_units_inv] using this
  have e2 : ∀ i j, star (P (Sum.inr i) (Sum.inr j)) = w.embedding (p⁻¹.val (Sum.inl j) (Sum.inl i)) := fun i j => by
    have := congrFun (congrFun e (Sum.inr j)) (Sum.inl i)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Sfm, Matrix.one_apply, -Matrix.coe_units_inv] using this
  refine ⟨P.toBlocks₁₁, P.toBlocks₁₂, P.toBlocks₂₁, P.toBlocks₂₂, (fromBlocks_toBlocks P).symm,
    by rw [fromBlocks_toBlocks]; exact hU, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [mul_projC_apply, mul_projC_apply, projC_mul_apply]
    by_cases hj : j ≤ c
    · by_cases hi : i ≤ c
      · simp [hi]
      · simp [hi, hj, toBlocks₁₁, hP, (h1 j hj).2 i hi]
    · simp [hj]
  · ext i j
    rw [mul_projC_apply]
    by_cases hj : j ≤ c
    · simp [hj, toBlocks₂₁, hP, (h1 j hj).1 i]
    · simp [hj]
  · ext i j
    rw [projC_mul_apply]
    by_cases hi : i ≤ c
    · have := e1 i j
      rw [(h2 i hi).1 j, map_zero, star_eq_zero] at this
      simp [hi, toBlocks₂₁, this]
    · simp [hi]
  · ext i j
    rw [mul_projC_apply, projC_mul_apply]
    by_cases hj : j ≤ c
    · simp [hj]
    · by_cases hi : i ≤ c
      · have := e2 i j
        rw [(h2 i hi).2 j hj, map_zero, star_eq_zero] at this
        simp [hi, hj, toBlocks₂₂, this]
      · simp [hi]

def stepDiagonalMatrix (c : Fin IwahoriModel.Rank.r) (s : ℝ) : RankComplexMatrix := diagonal fun i => if i ≤ c then (s : ℂ) else 1

theorem stepDiagonalMatrix_herm (s : ℝ) : (stepDiagonalMatrix c s)ᴴ = stepDiagonalMatrix c s := by
  unfold stepDiagonalMatrix
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i ≤ c <;> simp [h]

theorem stepDiagonalMatrix_inv {s : ℝ} (hs : s ≠ 0) : stepDiagonalMatrix c s * stepDiagonalMatrix c s⁻¹ = 1 := by
  unfold stepDiagonalMatrix
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases h : i ≤ c <;> simp [h, hs]

theorem stepDiagonalMatrix_det {s : ℝ} (hs : s ≠ 0) : (stepDiagonalMatrix c s).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (stepDiagonalMatrix_inv hs)).ne_zero

theorem stepDiagonalMatrix_entry (s : ℝ) (X : RankComplexMatrix) (i j) : (stepDiagonalMatrix c s * X * stepDiagonalMatrix c s) i j =
    (if i ≤ c then (s : ℂ) else 1) * X i j * (if j ≤ c then (s : ℂ) else 1) := by
  unfold stepDiagonalMatrix
  rw [mul_diagonal, diagonal_mul]

theorem stepDiagonalMatrix_norm {s b : ℝ} (hs : 0 < s) (hb : s ≤ b) (X : RankComplexMatrix) (i j) :
    ‖(stepDiagonalMatrix c s * X * stepDiagonalMatrix c s) i j‖ ≤ max b 1 * ‖X i j‖ * max b 1 := by
  have h : ∀ k, ‖(if k ≤ c then (s : ℂ) else 1)‖ ≤ max b 1 := fun k => by
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hb.trans (le_max_left _ _)
    · simp
  have h0 : 0 ≤ max b 1 := le_trans zero_le_one (le_max_right _ _)
  rw [stepDiagonalMatrix_entry, norm_mul, norm_mul]
  gcongr
  · exact h i
  · exact h j

theorem stepDiagonalMatrix_form (s : ℝ) (X : RankComplexMatrix) : -(stepDiagonalMatrix c s * X * stepDiagonalMatrix c s + (stepDiagonalMatrix c s * X * stepDiagonalMatrix c s)ᴴ) =
    (stepDiagonalMatrix c s)ᴴ * -(X + Xᴴ) * stepDiagonalMatrix c s := by
  simp only [conjTranspose_mul, stepDiagonalMatrix_herm, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

theorem scale_std {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hs : IsStandardBoundarySequence ζ δ) (t : ℕ → ℝ) (a b : ℝ) (ha : 0 < a)
    (ht : ∀ m, a ≤ t m ∧ t m ≤ b) :
    ∃ (ζ' : ℕ → PlacewiseMatrix F) (h : ℕ → PlacewiseMatrix F), IsStandardBoundarySequence ζ' δ ∧ (∀ m, placeDetProduct (h m) ≠ 0) ∧
      ∀ m, complexFrameAction (fun _ => diagonal fun i => ((t m : ℂ) ^ wtW δ.1 i)) (standardFrame (ζ m)) = changeFrame₂ (standardFrame (ζ' m)) (h m) := by
  have t0 : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hinj := fun m => inj_of_det _ (stepDiagonalMatrix_det (c := δ.1) (t0 m).ne')
  refine ⟨fun m w => stepDiagonalMatrix δ.1 (t m) * ζ m w * stepDiagonalMatrix δ.1 (t m), fun m _ => stepDiagonalMatrix δ.1 (t m)⁻¹,
    ⟨fun m w => ?_, hs.neg, fun w i j => ?_, ?_, fun w R => ?_⟩, fun m => ?_, fun m => ?_⟩
  · rw [stepDiagonalMatrix_form]; exact (hs.dom m w).conjTranspose_mul_mul_same (hinj m)
  · simpa only [stepDiagonalMatrix_entry, if_neg (not_le.mpr i.2), if_neg (not_le.mpr j.2), one_mul, mul_one] using hs.lim w i j
  · obtain ⟨C, hC⟩ := hs.bdd
    have h0 : 0 ≤ max b 1 := le_trans zero_le_one (le_max_right _ _)
    refine ⟨max b 1 * C * max b 1, fun m w i j => ⟨?_, fun hij => ?_⟩⟩
    · have e : stepDiagonalMatrix δ.1 (t m) * ζ m w * stepDiagonalMatrix δ.1 (t m) - (stepDiagonalMatrix δ.1 (t m) * ζ m w * stepDiagonalMatrix δ.1 (t m))ᴴ =
          stepDiagonalMatrix δ.1 (t m) * (ζ m w - (ζ m w)ᴴ) * stepDiagonalMatrix δ.1 (t m) := by
        simp only [conjTranspose_mul, stepDiagonalMatrix_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [e]
      refine (stepDiagonalMatrix_norm (t0 m) (ht m).2 _ i j).trans ?_
      gcongr
      exact (hC m w i j).1
    · refine (stepDiagonalMatrix_norm (t0 m) (ht m).2 _ i j).trans ?_
      gcongr
      exact (hC m w i j).2 hij
  · filter_upwards [hs.top w (|R| / a ^ 2)] with m hm
    have h1 := hm.conjTranspose_mul_mul_same (hinj m)
    have hr : 0 ≤ t m ^ 2 * (|R| / a ^ 2) - R := by
      have : a ^ 2 * (|R| / a ^ 2) ≤ t m ^ 2 * (|R| / a ^ 2) := by
        gcongr
        exact (ht m).1
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith [le_abs_self R]
    have h2 : (((t m ^ 2 * (|R| / a ^ 2) - R : ℝ) : ℂ) • initialProjector δ.1).PosSemidef :=
      projC_posSemidef.smul (by exact_mod_cast hr)
    have e : (stepDiagonalMatrix δ.1 (t m))ᴴ * initialProjector δ.1 * stepDiagonalMatrix δ.1 (t m) = ((t m : ℂ) ^ 2) • initialProjector δ.1 := by
      rw [stepDiagonalMatrix_herm]
      ext i j
      rw [stepDiagonalMatrix_entry]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ≤ δ.1 <;> simp [hi, initialProjector, sq]
      · simp [initialProjector, hij]
    have h3 := h1.add_posSemidef h2
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e, ← stepDiagonalMatrix_form] at h3
    convert h3 using 1
    rw [smul_smul, sub_add, ← sub_smul]
    congr 2
    push_cast; ring
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => stepDiagonalMatrix_det (inv_ne_zero (t0 m).ne')
  · funext w
    have e : (diagonal fun i => ((t m : ℂ) ^ wtW δ.1 i)) = fromBlocks (stepDiagonalMatrix δ.1 (t m)) 0 0 (stepDiagonalMatrix δ.1 (t m)⁻¹) := by
      unfold stepDiagonalMatrix
      rw [fromBlocks_diagonal]
      congr 1
      funext i
      rcases i with i | i <;> by_cases h : i ≤ δ.1 <;> simp [wtW, h]
    simp only [complexFrameAction, changeFrame₂, standardFrame]
    rw [e, fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_assoc (_ * ζ m w), stepDiagonalMatrix_inv (t0 m).ne']
    simp

end FrameStability
end UnitaryCusps
end
end
