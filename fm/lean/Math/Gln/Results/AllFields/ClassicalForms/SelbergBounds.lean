import Gln.Results.AllFields.ClassicalForms.Steps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix Complex
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk q finitePlaceEmbedding Sat KO Unif InfAt)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial HasLevel FiniteLevel monic)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace Join

theorem slice_one (φ : G F n → ℂ) : slice φ 1 = φ ∘ jArch := funext fun g => congrArg φ (by rw [map_one, mul_one])

theorem trans {φ ψ χ : G F n → ℂ} (a : Shares φ ψ) (b : Shares ψ χ) : Shares φ χ :=
  ⟨fun κ m c h => b.compact κ m c (a.compact κ m c h), fun z c h => b.centre z c (a.centre z c h), fun w =>
    ⟨fun e => ⟨fun c h => ((b.place w).1 e).1 c (((a.place w).1 e).1 c h), fun l h => ((b.place w).1 e).2 l (((a.place w).1 e).2 l h)⟩,
      fun e t => ⟨fun c h => ((b.place w).2 e t).1 c (((a.place w).2 e t).1 c h), fun l h => ((b.place w).2 e t).2 l (((a.place w).2 e t).2 l h)⟩⟩,
    fun c h => b.all c (a.all c h)⟩

theorem compact (B : Basic F n) {φ ψ : G F n → ℂ} (s : Shares φ ψ) : (∀ w, ∀ κ ∈ UnitaryMatrices n ℝ, ∀ c : ℂ, rt (realPlaceEmbedding₂ w κ) φ = c • φ → rt (realPlaceEmbedding₂ w κ) ψ = c • ψ) ∧
    ∀ w, ∀ κ ∈ UnitaryMatrices n ℂ, ∀ c : ℂ, rt (complexPlaceAdelicEmbedding w κ) φ = c • φ → rt (complexPlaceAdelicEmbedding w κ) ψ = c • ψ := by
  obtain ⟨r, c⟩ := B.named _ B.place
  refine ⟨fun w κ m x => ?_, fun w κ m x => ?_⟩
  · rw [(r w).1 κ]
    exact s.compact _ ((r w).2.1 κ m) x
  · rw [(c w).1 κ]
    exact s.compact _ ((c w).2.1 κ m) x

theorem orthogonal {o : GL (Fin n) ℝ} (h : o.val * o.valᵀ = 1) : o ∈ UnitaryMatrices n ℝ :=
  mem_unitaryGroup_iff.2 (by rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial])

theorem fixedRe (B : Basic F n) {φ ψ : G F n → ℂ} (s : Shares φ ψ) {w} (h : FixedRe φ w) : FixedRe ψ w := fun o a d =>
  congrFun (((compact B s).1 w o (orthogonal a) 1 ((funext (h o a d)).trans (one_smul ..).symm)).trans (one_smul ..))

theorem fixedCo (B : Basic F n) {φ ψ : G F n → ℂ} (s : Shares φ ψ) {w} (h : FixedCo φ w) : FixedCo ψ w := fun o a =>
  congrFun (((compact B s).2 w o a 1 ((funext (h o a)).trans (one_smul ..).symm)).trans (one_smul ..))

theorem eigen (B : Basic F n) {φ ψ : G F n → ℂ} (s : Shares φ ψ) {μ} (h : Eigen μ φ) : Eigen μ ψ :=
  ⟨fun w => ((B.named _ s.place).1 w).1 _ (h.1 w), fun w => ((B.named _ s.place).2 w).1 _ (h.2 w)⟩

theorem rot_mem (θ : ℝ) : rot θ ∈ UnitaryMatrices 2 ℝ := orthogonal (by
  show !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] * !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]ᵀ = 1
  have := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> nlinarith)

theorem weighted (B : Basic F 2) {φ ψ : G F 2 → ℂ} (s : Shares φ ψ) {k} (h : Weighted k φ) : Weighted k ψ :=
  ⟨fun w θ => (compact B s).1 w _ (rot_mem θ) _ (h.1 w θ), fun w => fixedCo B s (h.2.1 w),
    fun z p => (s.centre z 1 ((h.2.2 z p).trans (one_smul ..).symm)).trans (one_smul ..)⟩

theorem pieces (e : St_extend) (S : Spectral F n) (pos : 0 < n) {χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ} (h : IsCuspForm χ) :
    ∃ (ι : Type) (_ : Fintype ι) (π : ι → Rep F n) (ψ : ι → G F n → ℂ), χ = ∑ i, slice (ψ i) 1 ∧ ∀ i, AuxiliaryRepCondition (π i) ∧ ψ i ∈ (π i).V ∧ ψ i ≠ 0 ∧ Shares (up χ) (ψ i) := by
  obtain ⟨r, φ, η, sum, p⟩ := e F n pos χ h
  choose m π ψ sum' p' using fun i => S.pieces (φ i) (η i) (p i).1 (p i).2.1 (p i).2.2.1
  refine ⟨Σ i, Fin (m i), inferInstance, fun x => π x.1 x.2, fun x => ψ x.1 x.2, sum.trans ?_,
    fun x => ⟨(p' _ _).1, (p' _ _).2.1, (p' _ _).2.2.1, trans (p x.1).2.2.2 (p' x.1 x.2).2.2.2.2.1⟩⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => funext fun g => ?_
  rw [Finset.sum_apply]
  exact (congrFun (sum' i) _).trans (Finset.sum_apply ..)

theorem piece (e : St_extend) (S : Spectral F n) (pos : 0 < n) {χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ} (h : IsCuspForm χ) (ne : χ ≠ 0) :
    ∃ (π : Rep F n) (ψ : G F n → ℂ), AuxiliaryRepCondition π ∧ ψ ∈ π.V ∧ ψ ≠ 0 ∧ Shares (up χ) ψ := by
  obtain ⟨ι, _, π, ψ, sum, p⟩ := pieces e S pos h
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact (ne (sum.trans (Fintype.sum_empty _))).elim
  · exact ⟨_, _, p i⟩

theorem exists_ne (π : Rep F n) : ∃ ψ ∈ π.V, ψ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_gt π.irr.2.2.1)

theorem lift_zero {k} (g : Geometry F k) {f : Pt F → ℂ} (z : ∀ p ∉ upper, f p = 0) {P : ℂ → Prop} (o : P 0) (h : ∀ x, Positive x → P (lift k f x)) (p) : P (f p) := by
  by_cases m : p ∈ upper
  · obtain ⟨⟨s, a⟩, b⟩ := g.sections p m
    have one : Positive (1 : GL (Fin 2) (InfiniteAdeleSpace F)) := fun w => by simp
    have := h s (b s a).1
    rwa [← one_mul s, (b s a).2 f 1 one, (g.action f).1] at this
  · exact (z p m).symm ▸ o
end Join

open Join in
theorem s_selberg (b : St_basic) (s : St_slices) (e : St_extend) (p : St_spectral) (o : St_bounds) : St_selberg := fun F _ _ n pos => by
  have B := b F n pos
  have L := s F n pos
  have S := p F n pos
  have O := o F n pos
  refine ⟨fun φ => ⟨fun h => ⟨h.central, ?_⟩, fun ⟨c, m⟩ => ?_⟩, fun π c u => ⟨fun ψ m => ?_, ?_⟩, fun φ h => ?_, fun φ τ l h ne i => ?_, fun φ w h ne f => ?_,
    fun φ w h ne f => ?_, fun φ c h ne f f' t => ?_⟩
  · obtain ⟨ι, _, π, ψ, sum, p⟩ := pieces e S pos h
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨π i, (p i).1.1, (p i).1.2, ψ i, (p i).2.1, slice_one _⟩
  · obtain ⟨A, hA⟩ := L.aut
    obtain ⟨Φ, a, rfl⟩ : φ ∈ A.map (LinearMap.funLeft ℂ ℂ jArch) := Submodule.span_le.2 (by
      rintro _ ⟨π, c, u, ψ, m, rfl⟩
      obtain ⟨η, -, h⟩ := S.member π ⟨c, u⟩
      exact ⟨ψ, (hA ψ).2 (h ψ m).1, rfl⟩) m
    have := L.restrict Φ 1 ((hA Φ).1 a)
    rw [slice_one] at this
    exact this c
  · obtain ⟨η, un, h⟩ := S.member π ⟨c, u⟩
    exact slice_one ψ ▸ L.restrict ψ 1 (h ψ m).1 (L.central ψ η 1 (h ψ m).1.finite.level un (h ψ m).2.1)
  · obtain ⟨ψ, m, ne⟩ := exists_ne π
    obtain ⟨g, z⟩ := Function.ne_iff.1 ne
    obtain ⟨y, d⟩ := B.parts.1 g
    exact ⟨rt (finiteAdelicInclusion y) ψ, (π.irr.2.1 ψ m).2.2 y, Function.ne_iff.2 ⟨infPart g, fun x => z ((congrArg ψ d).trans x)⟩⟩
  · obtain ⟨ι, _, π, ψ, sum, p⟩ := pieces e S pos h
    choose η _ a using fun i => S.member (π i) (p i).1
    choose C bd using fun i => ((a i _ (p i).2.1).2.2 (p i).2.2.1).1.bdd
    refine ⟨∑ i, C i, fun g => ?_⟩
    rw [sum, Finset.sum_apply]
    exact norm_sum_le_of_le _ fun i _ => bd i _
  · obtain ⟨π, ψ, u, m, z, sh⟩ := piece e S pos h ne
    exact ((O π u).2.2 ψ m z).1 τ l ⟨fun e => ((sh.place _).1 e).2 l (i.1 e), fun e c x => ((sh.place _).2 e c).2 l (i.2 e c x)⟩
  · obtain ⟨π, ψ, u, m, z, sh⟩ := piece e S pos h ne
    have a := ((O π u).2.2 ψ m z).2.2.1 w (fixedRe B sh f)
    have t := (B.named _ sh.place).1 w
    exact ⟨fun l i => a.1 l (t.2 l i), fun c i => a.2 c (t.1 c i)⟩
  · obtain ⟨π, ψ, u, m, z, sh⟩ := piece e S pos h ne
    have a := ((O π u).2.2 ψ m z).2.2.2 w (fixedCo B sh f)
    have t := (B.named _ sh.place).2 w
    exact ⟨fun l i => a.1 l (t.2 l i), fun c i => a.2 c (t.1 c i)⟩
  · obtain ⟨π, ψ, u, m, z, sh⟩ := piece e S pos h ne
    obtain ⟨μ, E⟩ := (O π u).1
    obtain ⟨r, x⟩ := E ψ m
    have a w := (((O π u).2.2 ψ m z).2.2.1 w (fixedRe B sh (f w))).2 _ (r w)
    have a' w := (((O π u).2.2 ψ m z).2.2.2 w (fixedCo B sh (f' w))).2 _ (x w)
    have t := sh.all c t
    rw [total, Finset.sum_congr rfl fun w _ => r w, Finset.sum_congr rfl fun w _ => x w, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul] at t
    obtain rfl := smul_left_injective ℂ z t
    refine ⟨?_, ?_⟩
    · rw [add_im, im_sum, im_sum, Finset.sum_eq_zero fun w _ => (a w).1, Finset.sum_eq_zero fun w _ => (a' w).1, add_zero]
    · have l := Finset.card_nsmul_le_sum Finset.univ _ _ fun w _ => (a w).2
      have l' := Finset.card_nsmul_le_sum Finset.univ _ _ fun w _ => (a' w).2
      rw [Finset.card_univ, nsmul_eq_mul] at l l'
      rw [show Fintype.card (RealPlace F) = InfinitePlace.nrRealPlaces F from Fintype.card_congr (.refl _)] at l
      rw [show Fintype.card (ComplexPlace F) = InfinitePlace.nrComplexPlaces F from Fintype.card_congr (.refl _)] at l'
      rw [add_re, re_sum, re_sum]
      linarith

open Join in
theorem s_hyperbolic (b : St_basic) (e : St_extend) (p : St_spectral) (o : St_weights) (g : St_geometry) (c : St_casimir) (r : St_group) (s : St_selberg) :
    St_hyperbolic := fun F _ _ => by
  have B := b F 2 two_pos
  have S := p F 2 two_pos
  have ne {k μ} {f : Pt F → ℂ} (h : IsMaass k μ f) (z : f ≠ 0) : lift k f ≠ 0 := fun x =>
    z (funext (lift_zero (g F k) h.zero (P := (· = 0)) rfl fun y _ => congrFun x y))
  refine ⟨fun k f => (g F k).action f, r F, fun k μ f h => ?_, fun k μ f w h => ?_, fun k μ f w h z => ?_⟩ <;> obtain ⟨-, a, E⟩ := (r F k μ f).1 h
  · obtain ⟨C, bd⟩ := (s F 2 two_pos).bounded _ a
    exact ⟨C, lift_zero (g F k) h.zero (P := (‖·‖ ≤ C)) (norm_zero.trans_le ((norm_nonneg _).trans (bd 1))) fun y _ => bd y⟩
  · have W := ((g F k).weighted f).1
    refine ⟨fun z => ?_, fun x => ((c F k f).2 h.smooth).2.2 w h.zero ?_⟩
    · obtain ⟨π, ψ, u, m, z, sh⟩ := piece e S two_pos a (ne h z)
      exact ((o F π u ψ m z k μ (weighted B sh W) (eigen B sh E)).2 w).1
    · obtain ⟨ι, _, π, ψ, sum, p⟩ := pieces e S two_pos a
      obtain ⟨P, hP, -, -, lin⟩ := B.linear
      have sm (i) : up (slice (ψ i) 1) ∈ P := by
        obtain ⟨η, -, h⟩ := S.member (π i) (p i).1
        exact (hP _).2 ((B.smooth _).2.2.2.1 ((B.smooth _).1.1 (h _ (p i).2.1).1.finite).1 1)
      have add (X) : lie (realPlaceEmbedding₂ w) X (up (lift k f)) = ∑ i, up (slice (lie (realPlaceEmbedding₂ w) X (ψ i)) 1) := by
        obtain ⟨T, hT⟩ := ((B.named _ lin).1 w).1 X
        have := hT (∑ i, ⟨_, sm i⟩)
        rw [map_sum, Submodule.coe_sum, Submodule.coe_sum] at this
        have u : up (lift k f) = ∑ i, up (slice (ψ i) 1) := funext fun y => (congrFun sum _).trans ((Finset.sum_apply ..).trans (Finset.sum_apply y _ fun i => up (slice (ψ i) 1)).symm)
        rw [u, ← this]
        exact Finset.sum_congr rfl fun i _ => (hT _).trans (((B.named _ B.place).1 w).2.2.1 _ _ _)
      rw [lower, add, add, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => funext fun y => ?_
      obtain ⟨u, m, z, sh⟩ := p i
      exact congrFun (((o F _ u _ m z k μ (weighted B sh W) (eigen B sh E)).2 w).2 x) _
  · have := ((s F 2 two_pos).complex _ w a (ne h z) (((g F k).weighted f).1.2.1 w)).2 _ (E.2 w)
    norm_num at this
    exact this

end MainClauses.ArithmeticGeometry.Congruence
