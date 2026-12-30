import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.LinearFactorResultants
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.ConjugateDualHomsSpan
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.ConjugateSpanningFamily FramedDeformation.GramDeterminantCongruence FramedDeformation.TraceSpanningLift FramedDeformation.PrimePowerQuotientVanishing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) {E' : Cf l} (hE : E ≤ E') (N : ℕ)

def φT : OE E →+* Trc E' N := (mkT E' N).comp (incl hE)
def aT (g : G) : Trc E' N := φT hE N (D.a g)
def rA (ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)) (h : G) : Matrix (Fin m) (Fin m) (Trc E' N) :=
  ρ (cc D * h * (cc D)⁻¹)
def rS (ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)) (h : G) : Matrix (Fin m) (Fin m) (Trc E' N) :=
  (X0 D).map (φT hE N) * dl ρ (aT D hE N) h * (Y0 D).map (φT hE N)

section
variable {D} (hD : D.Ok) (hp : D.pol) {ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)} (hρ : IsHom (Gal D.L) ρ)
  
include hD hp

theorem map_X0_mul_map_Y0_eq_one : (X0 D).map (φT hE N) * (Y0 D).map (φT hE N) = 1 ∧ (Y0 D).map (φT hE N) * (X0 D).map (φT hE N) = 1 := by
  obtain ⟨e1, e2⟩ := offDiagonal_blocks_mul_eq_one hD
  rw [← Matrix.map_mul, ← Matrix.map_mul, e1, e2]; simp

include hρ in
theorem isHom_firstRep : IsHom (Gal D.L) (rA D N ρ) := by
  intro g hg h hh
  simp only [rA]
  rw [← hρ _ (conjugation_conj_mem_gal hD hp hg) _ (conjugation_conj_mem_gal hD hp hh)]
  congr 1; group

include hρ in
theorem isHom_rS : IsHom (Gal D.L) (rS D hE N ρ) := by
  intro g hg h hh
  obtain ⟨-, yx⟩ := map_X0_mul_map_Y0_eq_one hE N hD hp
  have hd : dl ρ (aT D hE N) (g * h) = dl ρ (aT D hE N) g * dl ρ (aT D hE N) h := by
    simp only [dl, _root_.mul_inv_rev]
    rw [hρ _ (inv_mem hh) _ (inv_mem hg), transpose_mul, aT, aT, aT,
      a_mul hD hp (LF hD hg) (LF hD hh), map_mul, smul_mul_smul_comm]
  simp only [rS, hd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Y0 D).map (φT hE N)) ((X0 D).map (φT hE N)), yx, Matrix.one_mul]

theorem trace_rS_eq_aT_mul_trace_inv (h : G) : (rS D hE N ρ h).trace = aT D hE N h * (ρ h⁻¹).trace := by
  obtain ⟨-, yx⟩ := map_X0_mul_map_Y0_eq_one hE N hD hp
  rw [rS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, yx, Matrix.one_mul, dl, Matrix.trace_smul,
    Matrix.trace_transpose, smul_eq_mul]
end

section span
variable {D} (hD : D.Ok) (hp : D.pol) {ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)}
include hD hp

def gA (γ : Fin m × Fin m → G) (i : Fin m × Fin m) : G := (cc D)⁻¹ * γ i * cc D

omit hD hp in
theorem rA_apply_gA (γ : Fin m × Fin m → G) (i : Fin m × Fin m) : rA D N ρ (gA (D := D) γ i) = ρ (γ i) := by
  simp only [rA, gA]; congr 1; group

omit hD hp in
theorem map_incl_mk (M : ℕ) (Z : Matrix (Fin m) (Fin m) (OE E)) :
    (Z.map (incl hE)).map (mkT E' M) = Z.map (φT hE M) := by
  ext i j; rfl

theorem both_homs_span {a M : ℕ} (haM : a < M) (γ : Fin m × Fin m → G) (hγ : ∀ i, γ i ∈ Gal D.L)
    (hgr : ‖(l : Ql l)‖ ^ a ≤ ‖(Matrix.of fun i i' => (((R1 D (γ i * γ i')).trace : OE E) : Ql l)).det‖)
    (hnear : ∀ g ∈ Gal D.L, ∀ i j, ∃ o : OE E', mkT E' N o = ρ g i j ∧
      ‖(o : Ql l) - (R1 D g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) :
    ∃ dA dS : OE E', ‖(l : Ql l)‖ ^ a ≤ ‖(dA : Ql l)‖ ∧ ‖(l : Ql l)‖ ^ a ≤ ‖(dS : Ql l)‖ ∧
      Spans (rA D N ρ) (gA (D := D) γ) (mkT E' N dA) ∧ Spans (rS D hE N ρ) (gA (D := D) γ) (mkT E' N dS) ∧
      ∀ i, ∃ Z : Matrix (Fin m) (Fin m) (OE E'), Z.map (mkT E' M) = 0 ∧
        rA D N ρ (gA (D := D) γ i) - rS D hE N ρ (gA (D := D) γ i) = Z.map (mkT E' N) := by
  choose P hP1 hP2 using hnear
  have hgA : ∀ i, gA (D := D) γ i ∈ Gal D.L := fun i => by
    have := conjugation_conj_mem_gal hD hp (hγ i)
    have h2 : (cc D)⁻¹ * γ i * cc D = cc D * γ i * (cc D)⁻¹ := by
      rw [inv_eq_of_mul_eq_one_right (cc_sq hD)]
    simp only [gA]; rw [h2]; exact this
  set Q : Fin m × Fin m → Matrix (Fin m) (Fin m) (OE E') := fun i => (R1 D (γ i)).map (incl hE) with hQ
  have hQg : ‖(l : Ql l)‖ ^ a ≤ ‖((gdet Q : OE E') : Ql l)‖ := by
    rw [coe_gramDet]
    convert hgr using 3
    ext i i'
    simp only [Matrix.of_apply, hQ]
    rw [← Matrix.map_mul (f := incl hE), R1_mul D hD (hγ i) (hγ i')]
    simp [Matrix.trace, Matrix.diag]
  set PA : Fin m × Fin m → Matrix (Fin m) (Fin m) (OE E') := fun i => Matrix.of (P (γ i) (hγ i)) with hPA
  have hA : ∀ i, (PA i).map (mkT E' N) = rA D N ρ (gA (D := D) γ i) := fun i => by
    rw [rA_apply_gA]; ext a b; exact hP1 _ _ a b
  have hAQ : ∀ i, (PA i).map (mkT E' M) = (Q i).map (mkT E' M) := fun i =>
    map_eq_of_near _ _ fun a b => by
      show ‖((P (γ i) (hγ i) a b : OE E') : Ql l) - ((incl hE (R1 D (γ i) a b) : OE E') : Ql l)‖ ≤ _
      simpa using hP2 _ (hγ i) a b
  set PS : Fin m × Fin m → Matrix (Fin m) (Fin m) (OE E') := fun i =>
    (X0 D).map (incl hE) * (incl hE (D.a (gA (D := D) γ i)) • (Matrix.of (P _ (inv_mem (hgA i))))ᵀ) *
      (Y0 D).map (incl hE) with hPS
  have hS : ∀ i, (PS i).map (mkT E' N) = rS D hE N ρ (gA (D := D) γ i) := fun i => by
    have e : (Matrix.of (P _ (inv_mem (hgA i)))).map (mkT E' N) = ρ (gA (D := D) γ i)⁻¹ := by
      ext a b; exact hP1 _ _ a b
    simp only [hPS, Matrix.map_mul, map_incl_mk, rS, dl, aT]
    congr 2
    rw [← e]; ext a b; simp [φT]
  have hSQ : ∀ i, (PS i).map (mkT E' M) = (Q i).map (mkT E' M) := fun i => by
    have e : (Matrix.of (P _ (inv_mem (hgA i)))).map (mkT E' M) = (R1 D (gA (D := D) γ i)⁻¹).map (φT hE M) :=
      map_eq_of_near _ _ fun a b => by
        show ‖((P _ (inv_mem (hgA i)) a b : OE E') : Ql l) - ((incl hE (R1 D _ a b) : OE E') : Ql l)‖ ≤ _
        simpa using hP2 _ (inv_mem (hgA i)) a b
    have e2 : (R1 D (γ i)).map (φT hE M) = ((X0 D) * dl (R1 D) D.a (gA (D := D) γ i) * (Y0 D)).map (φT hE M) := by
      rw [mul_dual_mul_eq_conj (seed_hyp hD hp) (hgA i)]
      congr 2; simp only [gA]; rw [inv_eq_of_mul_eq_one_right (cc_sq hD)]
      calc γ i = (cc D * cc D) * γ i * (cc D * cc D) := by rw [cc_sq hD]; group
        _ = _ := by group
    simp only [hPS, hQ, Matrix.map_mul, map_incl_mk, e2, dl]
    congr 2
    ext x y
    have := congrFun (congrFun e y) x
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul,
      Matrix.of_apply] at this ⊢
    rw [this]; rfl
  have gA' := gram_lb haM PA Q hAQ hQg
  have gS' := gram_lb haM PS Q hSQ hQg
  have hc : Fintype.card (Fin m × Fin m) = m * m := by simp
  refine ⟨gdet PA, gdet PS, gA', gS', spans_lift hc _ _ PA hA (gramDet_ne_zero_of_le_norm PA gA'),
    spans_lift hc _ _ PS hS (gramDet_ne_zero_of_le_norm PS gS'), fun i => ⟨PA i - PS i, ?_, ?_⟩⟩
  · rw [Matrix.map_sub _ (map_sub _), hAQ, hSQ, sub_self]
  · rw [Matrix.map_sub _ (map_sub _), hA, hS]
end span
end FramedDeformation.ConjugateDualHomsSpan
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.IntertwinerTranspose
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.ConjugateSpanningFamily FramedDeformation.GramDeterminantCongruence FramedDeformation.TraceSpanningLift FramedDeformation.PrimePowerQuotientVanishing FramedDeformation.ConjugateDualHomsSpan
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {E' : Cf l} (hE : E ≤ E') (N : ℕ)
  (hD : D.Ok) (hp : D.pol) {ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)} (hρ : IsHom (Gal D.L) ρ) (h1 : ρ 1 = 1)
  (polarization_condition : ∀ h ∈ Gal D.L, (ρ (cc D * h * (cc D)⁻¹)).trace = aT D hE N h * (ρ h⁻¹).trace)
include hD hp

theorem aT_inv {h : G} (hh : h ∈ Gal D.L) : aT D hE N h * aT D hE N (cc D * h⁻¹ * (cc D)⁻¹) = 1 := by
  have hF := LF hD
  have hc := cc_F hD
  have e : D.a h * D.a (cc D * h⁻¹ * (cc D)⁻¹) = 1 := by
    rw [a_mul hD hp (mul_mem hc (hF (inv_mem hh))) (inv_mem hc), a_mul hD hp hc (hF (inv_mem hh)), a_cc hD hp,
      inv_eq_of_mul_eq_one_right (cc_sq hD), a_cc hD hp, one_mul, mul_one, ← a_mul hD hp (hF hh) (hF (inv_mem hh)),
      mul_inv_cancel, a_one hD hp]
  rw [aT, aT, ← map_mul, e, map_one]

include hρ polarization_condition in
theorem intertwiner_smul_conj_mul {ι : Type} [Fintype ι] (g : ι → G) (hg : ∀ i, g i ∈ Gal D.L) (d : Trc E' N)
    (hspS : Spans (rS D hE N ρ) g d) (hspA : Spans (rA D N ρ) g d) (o : Fin m) {h : G} (hh : h ∈ Gal D.L) :
    d • (rA D N ρ h * (SpanningIntertwiner (rS D hE N ρ) (rA D N ρ) g d hspS o * (X0 D).map (φT hE N))) =
      d • (SpanningIntertwiner (rS D hE N ρ) (rA D N ρ) g d hspS o * (X0 D).map (φT hE N) * dl ρ (aT D hE N) h) := by
  have htr : ∀ h ∈ Gal D.L, (rS D hE N ρ h).trace = (rA D N ρ h).trace := fun h hh => by
    rw [trace_rS_eq_aT_mul_trace_inv hE N hD hp, rA, polarization_condition h hh]
  have c := conj (rS D hE N ρ) (rA D N ρ) g d (Gal D.L) (isHom_rS hE N hD hp hρ) (isHom_firstRep N hD hp hρ) htr hg hspS
    hspA o hh
  obtain ⟨-, yx⟩ := map_X0_mul_map_Y0_eq_one hE N hD hp
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul, c, Matrix.smul_mul, rS]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [yx, Matrix.mul_one]

theorem transpose_intertwines (X : Matrix (Fin m) (Fin m) (Trc E' N)) (d : Trc E' N)
    (hX : ∀ h ∈ Gal D.L, d • (rA D N ρ h * X) = d • (X * dl ρ (aT D hE N) h)) {h : G} (hh : h ∈ Gal D.L) :
    d • (rA D N ρ h * Xᵀ) = d • (Xᵀ * dl ρ (aT D hE N) h) := by
  have e := hX _ (conjugation_conj_mem_gal hD hp (inv_mem hh))
  have ci : (cc D)⁻¹ = cc D := inv_eq_of_mul_eq_one_right (cc_sq hD)
  have e1 : cc D * (cc D * h⁻¹ * (cc D)⁻¹) * (cc D)⁻¹ = h⁻¹ := by
    rw [ci]; calc cc D * (cc D * h⁻¹ * cc D) * cc D = (cc D * cc D) * h⁻¹ * (cc D * cc D) := by group
      _ = h⁻¹ := by rw [cc_sq hD]; group
  have e2 : (cc D * h⁻¹ * (cc D)⁻¹)⁻¹ = cc D * h * (cc D)⁻¹ := by group
  rw [rA, e1, dl, e2] at e
  have eT := congrArg transpose e
  simp only [transpose_smul, transpose_mul, transpose_transpose] at eT
  have ai := aT_inv hE N hD hp hh
  calc d • (rA D N ρ h * Xᵀ) = (aT D hE N h * aT D hE N (cc D * h⁻¹ * (cc D)⁻¹)) • d • (rA D N ρ h * Xᵀ) := by
        rw [ai, one_smul]
    _ = aT D hE N h • d • (Xᵀ * (ρ h⁻¹)ᵀ) := by
        rw [← smul_smul, eT, rA, smul_comm (aT D hE N (cc D * h⁻¹ * (cc D)⁻¹)) d, Matrix.smul_mul]
    _ = d • (Xᵀ * dl ρ (aT D hE N) h) := by
        rw [dl, Matrix.mul_smul, smul_comm]

end FramedDeformation.IntertwinerTranspose
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.IntertwinerDivision
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.PrimePowerQuotientVanishing
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {m : ℕ}

theorem divide {N M b : ℕ} (hb : b ≤ M) {δ w : OE E'} (hw : δ * w = (l : OE E') ^ b)
    (X0 : Matrix (Fin m) (Fin m) (OE E')) (Xs : Matrix (Fin m) (Fin m) (Trc E' N))
    (hXs : ∀ i j, (Xs - mkT E' N δ • X0.map (mkT E' N)) i j ∈ Ideal.span {mkT E' N ((l : OE E') ^ M)}) :
    ∃ X : Matrix (Fin m) (Fin m) (OE E'), mkT E' N δ • X.map (mkT E' N) = Xs ∧
      ∀ i j, ∃ z : OE E', X i j - X0 i j = (l : OE E') ^ (M - b) * z := by
  choose t ht using fun i j => Ideal.mem_span_singleton'.1 (hXs i j)
  choose tl htl using fun i j => Ideal.Quotient.mk_surjective (t i j)
  refine ⟨X0 + (w * (l : OE E') ^ (M - b)) • Matrix.of tl, ?_, fun i j => ⟨w * tl i j, ?_⟩⟩
  · ext i j
    have e := ht i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at e
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, map_add,
      map_mul, mkT] at e ⊢
    rw [eq_sub_iff_add_eq] at e
    rw [← e, ← htl i j]
    have : (l : OE E') ^ M = δ * w * (l : OE E') ^ (M - b) := by rw [hw, ← pow_add, Nat.add_sub_cancel' hb]
    rw [this]; simp only [map_mul]; ring
  · simp [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]; ring

theorem map_reduction_eq_zero_of_smul_eq_zero {K a : ℕ} (ha : a ≤ K) {δ : OE E'} (hδ : δ ∣ (l : OE E') ^ a) (Δ : Matrix (Fin m) (Fin m) (Trc E' K))
    (h : mkT E' K δ • Δ = 0) : Δ.map (rdc E' (Nat.sub_le K a)) = 0 := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  exact kill ha hδ _ this

theorem inv_near {c : ℕ} (hc : 1 ≤ c) {X X0 Y0 : Matrix (Fin m) (Fin m) (OE E')} (hxy : X0 * Y0 = 1)
    (Z : Matrix (Fin m) (Fin m) (OE E')) (hZ : X - X0 = ((l : OE E') ^ c) • Z) :
    ∃ Y : Matrix (Fin m) (Fin m) (OE E'), X * Y = 1 ∧ Y * X = 1 ∧
      ∃ Z' : Matrix (Fin m) (Fin m) (OE E'), Y - Y0 = ((l : OE E') ^ c) • Z' := by
  have hdet : mkT E' c X.det = mkT E' c X0.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    rw [show X = X0 + ((l : OE E') ^ c) • Z by rw [← hZ]; abel]
    have hl : mkT E' c ((l : OE E') ^ c) = 0 := mk_eq_zero.2 (dvd_refl _)
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, hl, zero_mul, add_zero]
  have hn := FramedDeformation.GramDeterminantCongruence.norm_of_mk_eq hdet
  have h1 : ‖((X0.det : OE E') : Ql l)‖ = 1 := by
    have e : X0.det * Y0.det = 1 := by rw [← Matrix.det_mul, hxy, Matrix.det_one]
    have e' : ‖((X0.det : OE E') : Ql l)‖ * ‖((Y0.det : OE E') : Ql l)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, e]; simp
    have a1 := nle X0.det; have a2 := nle Y0.det
    nlinarith [norm_nonneg ((X0.det : OE E') : Ql l), norm_nonneg ((Y0.det : OE E') : Ql l)]
  have hlt : ‖(l : Ql l)‖ ^ c < 1 := pow_lt_one₀ (norm_nonneg _) norm_l (by omega)
  have h2 : ‖((X.det : OE E') : Ql l)‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := ((X0.det : OE E') : Ql l)) (y := ((X.det : OE E') : Ql l) - X0.det) (by rw [h1]; linarith)
    rw [add_sub_cancel, h1] at this
    rw [this, max_eq_left (by linarith)]
  have hu : IsUnit X.det := by
    have hne : ((X.det : OE E') : Ql l) ≠ 0 := fun e => by rw [e, norm_zero] at h2; exact zero_ne_one h2
    exact isUnit_of_dvd_one (dvd_of_norm hne (by rw [h2]; simp))
  refine ⟨X⁻¹, Matrix.mul_nonsing_inv X hu, Matrix.nonsing_inv_mul X hu, -(X⁻¹ * Z * Y0), ?_⟩
  have e : X⁻¹ - Y0 = X⁻¹ * (X0 - X) * Y0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul X hu, Matrix.one_mul, Matrix.mul_assoc, hxy,
      Matrix.mul_one]
  rw [e, ← neg_sub X X0, hZ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
end FramedDeformation.IntertwinerDivision
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.GradedReductionConstruction
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.ConjugateSpanningFamily FramedDeformation.GramDeterminantCongruence FramedDeformation.TraceSpanningLift FramedDeformation.PrimePowerQuotientVanishing FramedDeformation.ConjugateDualHomsSpan FramedDeformation.IntertwinerTranspose FramedDeformation.IntertwinerDivision
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem two_ge : ‖(l : Ql l)‖ ≤ ‖(2 : Ql l)‖ := by
  have e : ∀ n : ℕ, ((n : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (n : ℚ_[l]) := fun n => by simp
  have e2 : (2 : Ql l) = ((2 : ℕ) : Ql l) := by norm_num
  rw [e2, e, e, norm_algebraMap', norm_algebraMap']
  by_cases h : l = 2
  · subst h; exact le_rfl
  · have hc : l.Coprime 2 := (Nat.coprime_primes (Fact.out) Nat.prime_two).2 h
    rw [Padic.norm_natCast_eq_one_iff.2 hc]
    exact Padic.norm_p_lt_one.le

theorem truncReduce_mk {E' : Cf l} {K K' : ℕ} (h : K' ≤ K) (x : OE E') : rdc E' h (mkT E' K x) = mkT E' K' x := rfl

theorem map_mk_map_reduction {E' : Cf l} {K K' : ℕ} (h : K' ≤ K) (X : Matrix (Fin m) (Fin m) (OE E')) :
    (X.map (mkT E' K)).map (rdc E' h) = X.map (mkT E' K') := by ext i j; rfl

theorem twistedDual_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : G → Matrix (Fin m) (Fin m) A)
    (a : G → A) (h : G) : (dl ρ a h).map f = dl (fun g => (ρ g).map f) (fun g => f (a g)) h := by
  ext i j; simp [dl, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply]

section
variable (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol)
include hD hp

theorem auxiliaryElement_mem {γ : Fin m × Fin m → G} (hγ : ∀ i, γ i ∈ Gal D.L) (i : Fin m × Fin m) : gA (D := D) γ i ∈ Gal D.L := by
  have := conjugation_conj_mem_gal hD hp (hγ i)
  have h2 : (cc D)⁻¹ * γ i * cc D = cc D * γ i * (cc D)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (cc_sq hD)]
  simp only [gA]; rw [h2]; exact this

theorem transpose_map_formMatrix_eq {E' : Cf l} (hE : E ≤ E') (N : ℕ) : ((X0 D).map (φT hE N))ᵀ = (X0 D).map (φT hE N) := by
  rw [← Matrix.transpose_map, (XYs hD hp).1]

theorem symmetrised_intertwiner_congr : ∃ a : ℕ, ∀ (E' : Cf l) (hE : E ≤ E') (N M : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)),
    2 * a + 2 ≤ M → IsHom (Gal D.L) ρ →
    (∀ h ∈ Gal D.L, (ρ (cc D * h * (cc D)⁻¹)).trace = aT D hE N h * (ρ h⁻¹).trace) →
    (∀ g ∈ Gal D.L, ∀ i j, ∃ o : OE E', mkT E' N o = ρ g i j ∧ ‖(o : Ql l) - (R1 D g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
    ∃ (δ : OE E') (Xl : Matrix (Fin m) (Fin m) (OE E')), δ ∣ (l : OE E') ^ (4 * a + 1) ∧
      (∀ h ∈ Gal D.L, mkT E' N δ • (rA D N ρ h * Xl.map (mkT E' N) - Xl.map (mkT E' N) * dl ρ (aT D hE N) h) = 0) ∧
      mkT E' N δ • (Xl.map (mkT E' N) - (Xl.map (mkT E' N))ᵀ) = 0 ∧
      ∃ Z : Matrix (Fin m) (Fin m) (OE E'), Xl - (X0 D).map (incl hE) = ((l : OE E') ^ (M - (2 * a + 1))) • Z := by
  obtain ⟨a, ⟨γ, hγ, hgr⟩, -⟩ := gram_and_regular_element_bounds D hD
  refine ⟨a, fun E' hE N M ρ hM hρ polarization_condition hnear => ?_⟩
  obtain ⟨dA, dS, nA, nS, spA, spS, hZ⟩ := both_homs_span hE N hD hp (by omega : a < M) γ hγ hgr hnear
  have spA' : Spans (rA D N ρ) (gA (D := D) γ) (mkT E' N (dA * dS)) := by
    rw [map_mul]; exact spans_mul spA _
  have spS' : Spans (rS D hE N ρ) (gA (D := D) γ) (mkT E' N (dA * dS)) := by
    rw [map_mul, mul_comm]; exact spans_mul spS _
  have hg := auxiliaryElement_mem D hD hp hγ
  set d := mkT E' N (dA * dS) with hd
  set o : Fin m := ⟨0, hD.pos⟩
  set B := SpanningIntertwiner (rS D hE N ρ) (rA D N ρ) (gA (D := D) γ) d spS' o with hB
  set X0T := (X0 D).map (φT hE N) with hX0T
  set X := B * X0T with hX
  have hXi : ∀ h ∈ Gal D.L, d • (rA D N ρ h * X) = d • (X * dl ρ (aT D hE N) h) := fun h hh =>
    intertwiner_smul_conj_mul hE N hD hp hρ polarization_condition (gA (D := D) γ) hg d spS' spA' o hh
  have hXT := fun h (hh : h ∈ Gal D.L) => transpose_intertwines hE N hD hp X d hXi hh
  set Xs := X + Xᵀ with hXs
  have hXsi : ∀ h ∈ Gal D.L, d • (rA D N ρ h * Xs - Xs * dl ρ (aT D hE N) h) = 0 := fun h hh => by
    rw [hXs, smul_sub, Matrix.mul_add, Matrix.add_mul, smul_add, smul_add, hXi h hh, hXT h hh, sub_self]
  set 𝔞 : Ideal (Trc E' N) := Ideal.span {mkT E' N ((l : OE E') ^ M)} with h𝔞
  have hn : ∀ i a b, (rA D N ρ (gA (D := D) γ i) - rS D hE N ρ (gA (D := D) γ i)) a b ∈ 𝔞 := fun i x y => by
    obtain ⟨Z, hZ0, hZe⟩ := hZ i
    rw [hZe]
    have := congrFun (congrFun hZ0 x) y
    obtain ⟨z, hz⟩ := mk_eq_zero.1 this
    rw [Matrix.map_apply, hz, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hBn := B_near (rS D hE N ρ) (rA D N ρ) (gA (D := D) γ) d spS' o 𝔞 hn
  set δ₂ : OE E' := 2 * (dA * dS) with hδ₂
  have hXsn : ∀ i j, (Xs - mkT E' N δ₂ • ((X0 D).map (incl hE)).map (mkT E' N)) i j ∈ 𝔞 := by
    have e : Xs - mkT E' N δ₂ • ((X0 D).map (incl hE)).map (mkT E' N) = (B - d • 1) * X0T + ((B - d • 1) * X0T)ᵀ := by
      rw [map_incl_mk, ← hX0T, Matrix.sub_mul, transpose_sub, transpose_mul, transpose_map_formMatrix_eq D hD hp, Matrix.smul_mul,
        Matrix.one_mul, transpose_smul, transpose_map_formMatrix_eq D hD hp, hXs, hX, transpose_mul, transpose_map_formMatrix_eq D hD hp, hδ₂, map_mul,
        ← hd, map_ofNat, two_mul, add_smul, ← hX0T]
      abel
    intro i j
    rw [e, Matrix.add_apply, transpose_apply]
    refine Ideal.add_mem _ ?_ ?_
    · simp only [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hBn i k)
    · simp only [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hBn j k)
  have hl0 : 0 ≤ ‖(l : Ql l)‖ := norm_nonneg _
  have nδ₂ : ‖(l : Ql l)‖ ^ (2 * a + 1) ≤ ‖((δ₂ : OE E') : Ql l)‖ := by
    rw [hδ₂]; push_cast; rw [norm_mul, norm_mul, pow_succ, two_mul, pow_add, mul_comm]
    exact mul_le_mul two_ge (mul_le_mul nA nS (pow_nonneg hl0 _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  obtain ⟨w, hw⟩ := dvd_l nδ₂
  obtain ⟨Xl, hXl, hXl0⟩ := divide (by omega : 2 * a + 1 ≤ M) hw.symm ((X0 D).map (incl hE)) Xs hXsn
  refine ⟨dA * dS * δ₂, Xl, dvd_l ?_, fun h hh => ?_, ?_, ?_⟩
  · have : 4 * a + 1 = a + a + (2 * a + 1) := by ring
    rw [this, pow_add, pow_add, Subring.coe_mul, Subring.coe_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul nA nS (pow_nonneg hl0 _) (norm_nonneg _)) nδ₂ (pow_nonneg hl0 _) (by positivity)
  · rw [map_mul, mul_smul, ← hd, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, hXl]
    exact hXsi h hh
  · rw [map_mul, mul_smul, ← hd, smul_sub, ← transpose_smul, hXl, hXs, transpose_add, transpose_transpose, add_comm,
      sub_self, smul_zero]
  · choose z hz using hXl0
    exact ⟨Matrix.of z, by ext i j; have := congrArg Subtype.val (hz i j); simpa using this⟩
end

section
variable (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol)
include hD hp

theorem near_of_smul {E' : Cf l} {c : ℕ} {A B Z : Matrix (Fin m) (Fin m) (OE E')} (h : A - B = ((l : OE E') ^ c) • Z)
    (i j : Fin m) : ‖(A i j : Ql l) - (B i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ c := by
  have e := congrArg (fun W : Matrix (Fin m) (Fin m) (OE E') => ((W i j : OE E') : Ql l)) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
  push_cast at e
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (nle _)

theorem mk_graded : ∃ a : ℕ, ∀ (E' : Cf l) (hE : E ≤ E') (N M : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' N)),
    2 * a + 2 ≤ M → 4 * a + 1 ≤ N → IsHom (Gal D.L) ρ → ρ 1 = 1 →
    (∀ h ∈ Gal D.L, (ρ (cc D * h * (cc D)⁻¹)).trace = aT D hE N h * (ρ h⁻¹).trace) →
    (∀ g ∈ Gal D.L, ∀ i j, ∃ o : OE E', mkT E' N o = ρ g i j ∧ ‖(o : Ql l) - (R1 D g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
    ∃ X Y : Matrix (Fin m) (Fin m) (Trc E' (N - (4 * a + 1))),
      Hyp D.F D.L (cc D) (fun g => (ρ g).map (rdc E' (Nat.sub_le N (4 * a + 1))))
        (fun g => mkT E' (N - (4 * a + 1)) (incl hE (D.a g))) X Y ∧
      (∃ Xl : Matrix (Fin m) (Fin m) (OE E'), Xl.map (mkT E' _) = X ∧
        ∀ i j, ‖(Xl i j : Ql l) - (X0 D i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (M - (2 * a + 1))) ∧
      (∃ Yl : Matrix (Fin m) (Fin m) (OE E'), Yl.map (mkT E' _) = Y ∧
        ∀ i j, ‖(Yl i j : Ql l) - (Y0 D i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (M - (2 * a + 1))) := by
  obtain ⟨a, ha⟩ := symmetrised_intertwiner_congr D hD hp
  refine ⟨a, fun E' hE N M ρ hM hN hρ h1 polarization_condition hnear => ?_⟩
  obtain ⟨δ, Xl, hδ, hitw, hsym, Z, hZ⟩ := ha E' hE N M ρ hM hρ polarization_condition hnear
  have hxy0 : (X0 D).map (incl hE) * (Y0 D).map (incl hE) = 1 := by
    rw [← Matrix.map_mul, (offDiagonal_blocks_mul_eq_one hD).1]; simp
  obtain ⟨Yl, hxy, hyx, Z', hZ'⟩ := inv_near (by omega : 1 ≤ M - (2 * a + 1)) hxy0 Z hZ
  have hS := seed_hyp hD hp
  have hI : ∀ h ∈ Gal D.L, (ρ (cc D * h * (cc D)⁻¹)).map (rdc E' (Nat.sub_le N (4 * a + 1))) *
      Xl.map (mkT E' (N - (4 * a + 1))) = Xl.map (mkT E' (N - (4 * a + 1))) *
      dl (fun g => (ρ g).map (rdc E' (Nat.sub_le N (4 * a + 1))))
        (fun g => mkT E' (N - (4 * a + 1)) (incl hE (D.a g))) h := by
    intro h hh
    have k := map_reduction_eq_zero_of_smul_eq_zero hN hδ _ (hitw h hh)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, map_mk_map_reduction, twistedDual_map, sub_eq_zero] at k
    exact k
  have hX : (Xl.map (mkT E' (N - (4 * a + 1))))ᵀ = Xl.map (mkT E' (N - (4 * a + 1))) := by
    have k := map_reduction_eq_zero_of_smul_eq_zero hN hδ _ hsym
    rw [Matrix.map_sub _ (map_sub _), ← Matrix.transpose_map, map_mk_map_reduction, sub_eq_zero] at k
    exact k.symm
  have hxy1 : Xl.map (mkT E' (N - (4 * a + 1))) * Yl.map (mkT E' (N - (4 * a + 1))) = 1 := by
    rw [← Matrix.map_mul, hxy]; simp
  have hyx1 : Yl.map (mkT E' (N - (4 * a + 1))) * Xl.map (mkT E' (N - (4 * a + 1))) = 1 := by
    rw [← Matrix.map_mul, hyx]; simp
  have hY : (Yl.map (mkT E' (N - (4 * a + 1))))ᵀ = Yl.map (mkT E' (N - (4 * a + 1))) := by
    calc (Yl.map (mkT E' (N - (4 * a + 1))))ᵀ
        = (Yl.map (mkT E' (N - (4 * a + 1))))ᵀ * ((Xl.map (mkT E' (N - (4 * a + 1)))) *
            Yl.map (mkT E' (N - (4 * a + 1)))) := by rw [hxy1, Matrix.mul_one]
      _ = ((Xl.map (mkT E' (N - (4 * a + 1)))) * Yl.map (mkT E' (N - (4 * a + 1))))ᵀ *
            Yl.map (mkT E' (N - (4 * a + 1))) := by rw [← Matrix.mul_assoc, transpose_mul, hX]
      _ = _ := by rw [hxy1, transpose_one, Matrix.one_mul]
  have hyp : Hyp D.F D.L (cc D) (fun g => (ρ g).map (rdc E' (Nat.sub_le N (4 * a + 1))))
      (fun g => mkT E' (N - (4 * a + 1)) (incl hE (D.a g))) (Xl.map (mkT E' (N - (4 * a + 1))))
      (Yl.map (mkT E' (N - (4 * a + 1)))) :=
    { le := hS.le, cF := hS.cF, cL := hS.cL, cc := hS.cc, two := hS.two
      hom := fun g hg h hh => by
        show (ρ (g * h)).map _ = (ρ g).map _ * (ρ h).map _
        rw [hρ g hg h hh, Matrix.map_mul]
      one := by show (ρ 1).map _ = 1; rw [h1]; simp
      characterMapMul := fun g hg h hh => by
        show mkT E' _ (incl hE (D.a (g * h))) = mkT E' _ (incl hE (D.a g)) * mkT E' _ (incl hE (D.a h))
        rw [a_mul hD hp hg hh, map_mul, map_mul]
      a1 := by show mkT E' _ (incl hE (D.a 1)) = 1; rw [a_one hD hp]; simp
      ac := by show mkT E' _ (incl hE (D.a (cc D))) = 1; rw [a_cc hD hp]; simp
      xy := hxy1, yx := hyx1, xs := hX, ys := hY, intertwinesConjDual := hI }
  refine ⟨Xl.map (mkT E' (N - (4 * a + 1))), Yl.map (mkT E' (N - (4 * a + 1))), hyp, ⟨Xl, rfl, ?_⟩, ⟨Yl, rfl, ?_⟩⟩
  · exact fun i j => near_of_smul D hD hp hZ i j
  · exact fun i j => near_of_smul D hD hp hZ' i j
end
end FramedDeformation.GradedReductionConstruction
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.NormalClosureDensity
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem conj_mem_gal_normalClosure₃ (N : Fld) (g h : G) (hh : h ∈ Gal (IntermediateField.normalClosure ℚ N Qb)) :
    g * h * g⁻¹ ∈ Gal (IntermediateField.normalClosure ℚ N Qb) := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ N Qb) := normalClosure.normal ℚ N Qb
  have hm : ∀ (σ : G) (y : Qb), y ∈ IntermediateField.normalClosure ℚ N Qb →
      σ y ∈ IntermediateField.normalClosure ℚ N Qb := fun σ y hy => by
    rw [show σ y = algebraMap (IntermediateField.normalClosure ℚ N Qb) Qb
      (σ.restrictNormal (IntermediateField.normalClosure ℚ N Qb) (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)) from
        (AlgEquiv.restrictNormal_commutes σ _ (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)).symm]
    exact SetLike.coe_mem _
  refine mem_Gal.2 fun x hx => ?_
  show g (h (g⁻¹ x)) = x
  rw [mem_Gal.1 hh _ (hm _ _ hx)]
  show (g * g⁻¹) x = x
  rw [mul_inv_cancel]; rfl

theorem dens {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (b : ℕ) {g : G} (hg : g ∈ Gal D.L) :
    ∃ i, ∀ v : H.M, ∃ v', H.t g v - H.act (X (Sum.inl i)) v = (l : OE E) ^ b • v' := by
  obtain ⟨N, hN, hc⟩ := H.tcont b
  obtain ⟨i, hi⟩ := H.dense g hg (IntermediateField.normalClosure ℚ N Qb) inferInstance
  obtain ⟨hφ, hX⟩ := H.frob i
  have h1 : φ i * g ∈ Gal (IntermediateField.normalClosure ℚ N Qb) := by
    have := conj_mem_gal_normalClosure₃ N (φ i) _ (inv_mem hi)
    convert this using 1; group
  have h2 : φ i * g ∈ Gal N := Gal_anti (IntermediateField.le_normalClosure N) h1
  refine ⟨i, fun v => ?_⟩
  obtain ⟨v', hv⟩ := hc (φ i)⁻¹ (inv_mem hφ) (φ i * g) ⟨mul_mem hφ hg, h2⟩ v
  refine ⟨v', ?_⟩
  rw [hX, ← hv, inv_mul_cancel_left]


theorem end_eq_zero_of_baseChange_eq_zero₂ {R A M : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module.Free R M] (hA : Function.Injective (algebraMap R A)) (f : Module.End R M)
    (h : f.baseChange A = 0) : f = 0 := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := R) (M := M)
  ext v
  have e : (1 : A) ⊗ₜ[R] f v = 0 := by
    rw [← LinearMap.baseChange_tmul, h, LinearMap.zero_apply]
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  have := congrArg (fun z => (b.baseChange A).repr z i) e
  simp only [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply] at this
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  apply hA
  rw [map_zero, Algebra.algebraMap_eq_smul_one]; exact this

section
variable {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)

theorem algebraMap_integerRing_injective : Function.Injective (algebraMap (OE E) (Ql l)) := Subtype.val_injective

theorem end_eq_zero_of_vanishes_on_constituents (f : Module.End (OE E) H.M) (h : ∀ x, ∀ w ∈ H.W x, f.baseChange (Ql l) w = 0) : f = 0 := by
  refine end_eq_zero_of_baseChange_eq_zero₂ algebraMap_integerRing_injective f (LinearMap.ext fun w => ?_)
  have hw : w ∈ ⨆ x, H.W x := H.top ▸ Submodule.mem_top
  refine Submodule.iSup_induction (p := H.W) (motive := fun w => f.baseChange (Ql l) w = 0) hw
    (fun x w hw => h x w hw) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])

theorem t_comm {g g' : G} (hg : g ∈ Gal D.L) (hg' : g' ∈ Gal D.L) : H.t g * H.t g' = H.t g' * H.t g := by
  rw [← sub_eq_zero]
  refine end_eq_zero_of_vanishes_on_constituents H _ fun x w hw => ?_
  rw [LinearMap.baseChange_sub, LinearMap.sub_apply, LinearMap.baseChange_mul, LinearMap.baseChange_mul,
    Module.End.mul_apply, Module.End.mul_apply, H.tr g' hg' x w hw, H.tr g hg x w hw, map_smul, map_smul,
    H.tr g hg x w hw, H.tr g' hg' x w hw, smul_smul, smul_smul, mul_comm, sub_self]
end

section
variable {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)

def gS : Set (Module.End (OE E) H.M) := Set.range (fun g : Gal D.L => H.t g) ∪ Set.range H.act

theorem mul_comm_of_mem_gS : ∀ a ∈ gS H, ∀ b ∈ gS H, a * b = b * a := by
  rintro _ (⟨g, rfl⟩ | ⟨p, rfl⟩) _ (⟨g', rfl⟩ | ⟨p', rfl⟩)
  · exact t_comm H g.2 g'.2
  · exact H.comm g p'
  · exact (H.comm g' p).symm
  · rw [← map_mul, mul_comm, map_mul]

abbrev GeneratedHeckeSubalgebra : Subalgebra (OE E) (Module.End (OE E) H.M) := Algebra.adjoin (OE E) (gS H)

instance cmComm : CommRing (GeneratedHeckeSubalgebra H) := Algebra.adjoinCommRingOfComm (OE E) (fun a_ ha_ b_ hb_ _ => ((mul_comm_of_mem_gS H)) a_ ha_ b_ hb_)

def PowDivisibleIdeal (b : ℕ) : Ideal (GeneratedHeckeSubalgebra H) where
  carrier := {c | ∀ v, ∃ v', c.val v = (l : OE E) ^ b • v'}
  zero_mem' := fun v => ⟨0, by simp⟩
  add_mem' := fun {c d} hc hd v => by
    obtain ⟨a, ha⟩ := hc v
    obtain ⟨a', ha'⟩ := hd v
    exact ⟨a + a', by rw [smul_add, ← ha, ← ha']; rfl⟩
  smul_mem' := fun c d hd v => by
    obtain ⟨a, ha⟩ := hd v
    exact ⟨c.val a, by rw [← map_smul, ← ha]; rfl⟩

def psT : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] GeneratedHeckeSubalgebra H :=
  aeval fun g => ⟨H.t g, Algebra.subset_adjoin (Or.inl ⟨g, rfl⟩)⟩
def psA : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] trA E (Gal D.L) (rl H) := aeval (trE E _ (rl H))

theorem polynomialOperator_baseChange_eq_smul (P : MvPolynomial (Gal D.L) (OE E)) (x : H.Xc) (w) (hw : w ∈ H.W x) :
    (psT H P).val.baseChange (Ql l) w = (psA H P).val x • w := by
  induction P using MvPolynomial.induction_on generalizing w with
  | C a =>
    simp only [psT, psA, MvPolynomial.aeval_C]
    rw [show ((algebraMap (OE E) (GeneratedHeckeSubalgebra H) a).val) = a • (1 : Module.End (OE E) H.M) from
      (Algebra.algebraMap_eq_smul_one a), LinearMap.baseChange_smul, LinearMap.baseChange_one]
    show a • w = _
    rw [show (((algebraMap (OE E) (trA E (Gal D.L) (rl H))) a).val x) = (a : Ql l) from rfl]
    rw [← algebraMap_smul (Ql l) a w]; rfl
  | add P P' h h' => simp only [map_add, Subalgebra.coe_add, LinearMap.baseChange_add, LinearMap.add_apply,
      Pi.add_apply, add_smul, h w hw, h' w hw]
  | mul_X P g h =>
    simp only [map_mul, Subalgebra.coe_mul, LinearMap.baseChange_mul, Module.End.mul_apply, Pi.mul_apply]
    have e1 : (psT H (X g)).val = H.t g := by simp [psT]
    have e2 : (psA H (X g)).val x = (rl H x g).trace := by simp [psA, trE]
    rw [e1, e2, H.tr g g.2 x w hw, map_smul, h w hw, smul_smul, mul_comm]; rfl
end

section
variable {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ)

def ix (g : Gal D.L) : I := (dens H b g.2).choose
def pX : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] THk E I q m := aeval fun g => X (Sum.inl (ix H b g))
def actionPolynomialEval : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] GeneratedHeckeSubalgebra H :=
  aeval fun g => ⟨H.act (X (Sum.inl (ix H b g))), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩

theorem actionPolynomialEval_val (P : MvPolynomial (Gal D.L) (OE E)) : (actionPolynomialEval H b P).val = H.act (pX H b P) := by
  have : (GeneratedHeckeSubalgebra H).val.comp (actionPolynomialEval H b) = H.act.comp (pX H b) :=
    MvPolynomial.algHom_ext fun g => by simp [actionPolynomialEval, pX]
  exact DFunLike.congr_fun this P

theorem sub_actionPolynomialEval_mem_powDivisibleIdeal (P : MvPolynomial (Gal D.L) (OE E)) : psT H P - actionPolynomialEval H b P ∈ PowDivisibleIdeal H b := by
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ (OE E) (PowDivisibleIdeal H b)).comp (psT H) = (Ideal.Quotient.mkₐ (OE E) (PowDivisibleIdeal H b)).comp (actionPolynomialEval H b) :=
    MvPolynomial.algHom_ext fun g => by
      simp only [AlgHom.comp_apply, psT, actionPolynomialEval, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      intro v
      obtain ⟨v', hv⟩ := (dens H b g.2).choose_spec v
      exact ⟨v', hv⟩
  exact DFunLike.congr_fun this P

theorem apply_eq_zero_of_eigenvalueMap_eq_zero {E' : Cf l} {k : ℕ} (x : THk E I q m →+* Trc E' k)
    (hkill : ∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0)
    (P : MvPolynomial (Gal D.L) (OE E)) (hP : psA H P = 0) : x (pX H b P) = 0 := by
  apply hkill
  intro v
  have h0 : (psT H P).val = 0 := end_eq_zero_of_vanishes_on_constituents H _ fun j w hw => by rw [polynomialOperator_baseChange_eq_smul H P j w hw, hP]; simp
  obtain ⟨v', hv⟩ := sub_actionPolynomialEval_mem_powDivisibleIdeal H b P v
  refine ⟨-v', ?_⟩
  rw [← actionPolynomialEval_val]
  have e : (psT H P - actionPolynomialEval H b P).val v = - (actionPolynomialEval H b P).val v := by
    rw [Subalgebra.coe_sub, LinearMap.sub_apply, h0, LinearMap.zero_apply, zero_sub]
  rw [smul_neg, ← hv, e, neg_neg]
end

theorem exists_congr_mod_pow_mul_mem_gal {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (b : ℕ) {g : G} (hg : g ∈ Gal D.L) (N₀ : Fld) (hN₀ : FiniteDimensional ℚ N₀) :
    ∃ i, (∀ v : H.M, ∃ v', H.t g v - H.act (X (Sum.inl i)) v = (l : OE E) ^ b • v') ∧ φ i * g ∈ Gal N₀ := by
  obtain ⟨N, hN, hc⟩ := H.tcont b
  obtain ⟨i, hi⟩ := H.dense g hg (IntermediateField.normalClosure ℚ (N ⊔ N₀ : Fld) Qb) inferInstance
  obtain ⟨hφ, hX⟩ := H.frob i
  have h1 : φ i * g ∈ Gal (IntermediateField.normalClosure ℚ (N ⊔ N₀ : Fld) Qb) := by
    have := conj_mem_gal_normalClosure₃ (N ⊔ N₀ : Fld) (φ i) _ (inv_mem hi)
    convert this using 1; group
  have h2 : φ i * g ∈ Gal (N ⊔ N₀ : Fld) := Gal_anti (IntermediateField.le_normalClosure _) h1
  refine ⟨i, fun v => ?_, Gal_anti le_sup_right h2⟩
  obtain ⟨v', hv⟩ := hc (φ i)⁻¹ (inv_mem hφ) (φ i * g) ⟨mul_mem hφ hg, Gal_anti le_sup_left h2⟩ v
  refine ⟨v', ?_⟩
  rw [hX, ← hv, inv_mul_cancel_left]

section
variable {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ)

theorem eigenvalueMap_surjective : Function.Surjective (psA H) := by
  intro y
  have hy : (y : H.Xc → Ql l) ∈ Algebra.adjoin (OE E) (Set.range fun g : Gal D.L => fun j => (rl H j g).trace) := y.2
  rw [Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨P, hP⟩ := hy
  refine ⟨P, Subtype.ext ?_⟩
  rw [← hP]
  have : (trA E (Gal D.L) (rl H)).val.comp (psA H) = aeval fun g : Gal D.L => fun j => (rl H j g).trace :=
    MvPolynomial.algHom_ext fun g => by simp [psA, trE]
  exact DFunLike.congr_fun this P

variable {E' : Cf l} {k : ℕ} (x : THk E I q m →+* Trc E' k)
    (hkill : ∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0)

def th : trA E (Gal D.L) (rl H) →+* Trc E' k :=
  (Ideal.Quotient.lift (RingHom.ker (psA H).toRingHom) (x.comp (pX H b).toRingHom)
    (fun P hP => apply_eq_zero_of_eigenvalueMap_eq_zero H b x hkill P hP)).comp (RingHom.quotientKerEquivOfSurjective (eigenvalueMap_surjective H)).symm.toRingHom

theorem inducedHom_eigenvalueMap (P : MvPolynomial (Gal D.L) (OE E)) : th H b x hkill (psA H P) = x (pX H b P) := by
  have e : (RingHom.quotientKerEquivOfSurjective (eigenvalueMap_surjective H)).symm (psA H P) =
      Ideal.Quotient.mk (RingHom.ker (psA H).toRingHom) P := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [th, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
    Ideal.Quotient.lift_mk]
  rfl

theorem th_tr (g : Gal D.L) : th H b x hkill (trE E _ (rl H) g) = x (X (Sum.inl (ix H b g))) := by
  have : trE E _ (rl H) g = psA H (X g) := by simp [psA]
  rw [this, inducedHom_eigenvalueMap]; simp [pX]

theorem th_smul (hE : E ≤ E') (hC : ∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' k ⟨o, hE o.2.1, o.2.2⟩)
    (o : OE E) (y : trA E (Gal D.L) (rl H)) : th H b x hkill (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * th H b x hkill y := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  have : algebraMap (OE E) (trA E (Gal D.L) (rl H)) o = psA H (MvPolynomial.C o) := by simp [psA]
  rw [this, inducedHom_eigenvalueMap]; simp [pX, hC]

theorem th_t {g : Gal D.L} {p : THk E I q m} (hp : ∀ v : H.M, ∃ v', H.t g v - H.act p v = (l : OE E) ^ b • v') :
    th H b x hkill (trE E _ (rl H) g) = x p := by
  rw [th_tr, ← sub_eq_zero, ← map_sub]
  apply hkill
  intro v
  obtain ⟨v₁, h₁⟩ := hp v
  obtain ⟨v₂, h₂⟩ := (dens H b g.2).choose_spec v
  refine ⟨v₁ - v₂, ?_⟩
  rw [smul_sub, ← h₁, ← h₂, map_sub, LinearMap.sub_apply]
  simp only [ix]; abel

theorem th_den (g : Gal D.L) (N₀ : Fld) (hN₀ : FiniteDimensional ℚ N₀) :
    ∃ i, th H b x hkill (trE E _ (rl H) g) = x (X (Sum.inl i)) ∧ φ i * g ∈ Gal N₀ := by
  obtain ⟨i, hi, hN⟩ := exists_congr_mod_pow_mul_mem_gal H b g.2 N₀ hN₀
  exact ⟨i, th_t H b x hkill hi, hN⟩
end

end FramedDeformation.NormalClosureDensity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix MvPolynomial

noncomputable section
namespace FramedDeformation.GradedNearnessStatements
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramDeterminantCongruence

namespace T
def ThNear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → ∀ M : ℕ,
  ∃ ε₁ > (0 : ℝ), ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (E' : Cf l)
    (hE : E ≤ E') (k b : ℕ) (x : THk E I q m →+* Trc E' k)
    (hkill : ∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0),
    (∀ i, HasRepresentativeNear ε₁ (x (X (Sum.inl i))) ((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l)) →
    ∀ g : Gal D.L, ∃ o : OE E', mkT E' k o = th H b x hkill (trE E _ (rl H) g) ∧
      ‖(o : Ql l) - (((R1 D g).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M

def ThPol : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol),
  (∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1) →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (C : LocalRepCondition l m) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (E' : Cf l)
    (hE : E ≤ E') (k b : ℕ) (x : THk E I q m →+* Trc E' k)
    (hkill : ∀ p, (∀ v : H.M, ∃ v', H.act p v = (l : OE E) ^ b • v') → x p = 0),
    (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' k ⟨o, hE o.2.1, o.2.2⟩) →
    ∀ (h : G) (hh : h ∈ Gal D.L),
      th H b x hkill (trE E _ (rl H) ⟨cc D * h * (cc D)⁻¹, conjugation_conj_mem_gal hD hp hh⟩) =
        mkT E' k (incl hE (D.a h)) * th H b x hkill (trE E _ (rl H) ⟨h⁻¹, inv_mem hh⟩)

def GrdNear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → D.pol →
  ∀ (E' : Cf l) (hE : E ≤ E') (K M : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K))
    (X Y : Matrix (Fin m) (Fin m) (Trc E' K)),
    (∀ g ∈ Gal D.L, ∀ i j, ∃ o : OE E', mkT E' K o = ρ g i j ∧
      ‖(o : Ql l) - (R1 D g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
    (∃ Xl : Matrix (Fin m) (Fin m) (OE E'), Xl.map (mkT E' K) = X ∧
      ∀ i j, ‖(Xl i j : Ql l) - (X0 D i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
    (∃ Yl : Matrix (Fin m) (Fin m) (OE E'), Yl.map (mkT E' K) = Y ∧
      ∀ i j, ‖(Yl i j : Ql l) - (Y0 D i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M) →
    ∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear (‖(l : Ql l)‖ ^ M)
      (grd D.L (cc D) ρ (fun g => mkT E' K (incl hE (D.a g))) X Y g i j) (D.R' g i j : Ql l)
end T
end FramedDeformation.GradedNearnessStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix MvPolynomial

noncomputable section
namespace FramedDeformation.BlockAndTraceUnderRingHom
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramDeterminantCongruence FramedDeformation.ConjugateDualHomsSpan FramedDeformation.GradedReductionConstruction FramedDeformation.PrimePowerQuotientVanishing
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem truncReduce_truncReduce {E' : Cf l} {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) (h3 : c ≤ a) (y : Trc E' a) :
    rdc E' h2 (rdc E' h1 y) = rdc E' h3 y := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl

theorem isBlockInducedHom_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {pol : Prop} {L : Fld} {H : Subgroup G}
    {a : G → A} {r : G → FramedDeformation.BlockMatrix₃ m A} (h : FramedDeformation.IsBlockInducedHom pol L H a r) :
    FramedDeformation.IsBlockInducedHom pol L H (fun g => f (a g)) (fun g => (r g).map f) where
  hom := fun g hg k hk => by show (r (g * k)).map f = (r g).map f * (r k).map f; rw [h.hom g hg k hk, Matrix.map_mul]
  one := by show (r 1).map f = 1; rw [h.one]; simp
  ev := fun g hg hgL => by
    obtain ⟨e1, e2⟩ := h.ev g hg hgL
    refine ⟨?_, ?_⟩
    · ext i j; have := congrFun (congrFun e1 i) j; simp [toBlocks₁₂] at this ⊢; rw [this, map_zero]
    · ext i j; have := congrFun (congrFun e2 i) j; simp [toBlocks₂₁] at this ⊢; rw [this, map_zero]
  od := fun g hg hgL => by
    obtain ⟨e1, e2⟩ := h.od g hg hgL
    refine ⟨?_, ?_⟩
    · ext i j; have := congrFun (congrFun e1 i) j; simp [toBlocks₁₁] at this ⊢; rw [this, map_zero]
    · ext i j; have := congrFun (congrFun e2 i) j; simp [toBlocks₂₂] at this ⊢; rw [this, map_zero]
  orth := fun hp g hg => by
    have e := congrArg (fun Z => Z.map f) (h.orth hp g hg)
    have hJ : (FramedDeformation.SplitSymmetricForm m A).map f = FramedDeformation.SplitSymmetricForm m B := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [FramedDeformation.SplitSymmetricForm, Matrix.one_apply] <;> split_ifs <;> simp
    simp only [Matrix.map_mul, Matrix.transpose_map, hJ] at e
    rw [e, ← hJ]
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]

theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : FramedDeformation.BlockMatrix₃ m A) :
    (X.map f).toBlocks₁₁ = X.toBlocks₁₁.map f := by ext i j; rfl

theorem tr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : Matrix (Fin m) (Fin m) A) :
    (X.map f).trace = f X.trace := by simp [Matrix.trace, map_sum]
end FramedDeformation.BlockAndTraceUnderRingHom
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix MvPolynomial

noncomputable section
namespace FramedDeformation.ReducedHomConstruction
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramDeterminantCongruence FramedDeformation.ConjugateDualHomsSpan FramedDeformation.GradedReductionConstruction FramedDeformation.PrimePowerQuotientVanishing FramedDeformation.BlockAndTraceUnderRingHom

theorem isHom_rl_and_rl_one {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type}
    {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ) (j : H.Xc) : IsHom (Gal D.L) (rl H j) ∧ rl H j 1 = 1 := by
  have hh := (H.cont j).1
  have h1 : H.r j 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _); rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  refine ⟨fun g hg h hk => ?_, ?_⟩
  · simp only [rl, gen, hh g hg h hk, map_mul, Units.val_mul]
  · simp [rl, gen, h1]

theorem cons_of (hR : DefiniteSystemTruncation.T.RepresentationFromTraces) (h1 : GradedNearnessStatements.T.ThNear) (h2 : GradedNearnessStatements.T.ThPol) (h3 : GradedNearnessStatements.T.GrdNear) :
    UnramifiedSmoothConstituents.T.Cons := by
  intro l _ E m D C hD hp ha ε hε
  obtain ⟨aG, hmk⟩ := mk_graded D hD hp
  obtain ⟨aR, hgr, hreg⟩ := gram_and_regular_element_bounds D hD
  obtain ⟨eR, s, u, v, c, Φ, hRp⟩ := hR l m E aR (Gal D.L) (R1 D) hD.fd hD.pos
    (fun g hg h hh => R1_mul D hD hg hh) (R1_one hD hp) hgr hreg
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε (norm_l_lt (l := l))
  set M₁ := M₀ + 1 with hM₁
  set Mρ := M₁ + (2 * aG + 1) with hMρ
  set MR := Mρ + eR with hMR
  obtain ⟨ε₁, hε₁, hTN⟩ := h1 l E m D hD MR
  refine ⟨ε₁, hε₁, eR + (4 * aG + 1), fun a q d Q n I φ H E' hE k b K x t η ε' e' hε' he' hy => ?_⟩
  obtain ⟨hfd, hQ, hkn, hkb, hKk, hkill, hC, hdI, huI, hApx, htd⟩ := hy
  have hee : K + e' ≤ k := le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) K) hKk
  haveI : Fintype H.Xc := Fintype.ofFinite _
  have hlin := th_smul H b x hkill hE hC
  have hcl := hTN q Q C I φ H E' hE k b x hkill (fun i => by
    obtain ⟨o, ho1, ho2⟩ := hApx i; exact ⟨o, ho1, ho2.trans hε'⟩)
  obtain ⟨ρ₀, hρ₀, h1ρ, htrρ, hnρ, -⟩ := hRp E' hE hfd k MR (by omega) (by omega) H.Xc (rl H)
    (th H b x hkill) (isHom_rl_and_rl_one H) hlin hcl
  have polarization_condition : ∀ h ∈ Gal D.L, (ρ₀ (cc D * h * (cc D)⁻¹)).trace = aT D hE (k - eR) h * (ρ₀ h⁻¹).trace := by
    intro h hh
    rw [htrρ ⟨_, conjugation_conj_mem_gal hD hp hh⟩, htrρ ⟨_, inv_mem hh⟩, h2 l E m D hD hp ha q Q C I φ H E' hE k b x hkill hC h hh,
      map_mul]
    rfl
  have hnρ' : ∀ g ∈ Gal D.L, ∀ i j, ∃ o : OE E', mkT E' (k - eR) o = ρ₀ g i j ∧
      ‖(o : Ql l) - (R1 D g i j : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ Mρ := by
    intro g hg i j
    obtain ⟨o, ho1, ho2⟩ := hnρ g hg i j
    exact ⟨o, ho1, by rw [show Mρ = MR - eR by omega]; exact ho2⟩
  obtain ⟨X, Y, hyp, ⟨Xl, hXl, hXn⟩, ⟨Yl, hYl, hYn⟩⟩ := hmk E' hE (k - eR) Mρ ρ₀ (by omega) (by omega) hρ₀ h1ρ polarization_condition hnρ'
  have hG := gHom_grd hyp D.pol
  have hKN : K ≤ k - eR - (4 * aG + 1) := by omega
  have hNk : k - eR - (4 * aG + 1) ≤ k := by omega
  have htr1 : ∀ g : Gal D.L, (grd D.L (cc D) (fun g => (ρ₀ g).map (rdc E' (Nat.sub_le (k - eR) (4 * aG + 1))))
      (fun g => mkT E' (k - eR - (4 * aG + 1)) (incl hE (D.a g))) X Y g).toBlocks₁₁.trace =
      rdc E' hNk (th H b x hkill (trE E _ (rl H) g)) := by
    intro g
    rw [grd_L hyp g.2, toBlocks_fromBlocks₁₁, tr_map, htrρ g, truncReduce_truncReduce]
  refine ⟨fun g => (grd D.L (cc D) (fun g => (ρ₀ g).map (rdc E' (Nat.sub_le (k - eR) (4 * aG + 1))))
      (fun g => mkT E' (k - eR - (4 * aG + 1)) (incl hE (D.a g))) X Y g).map (rdc E' hKN),
    ⟨th H b x hkill, k - eR - (4 * aG + 1), hKN, hNk, _, by omega, hlin, fun g p hp => th_t H b x hkill hp,
      fun g N₀ hN₀ => th_den H b x hkill g N₀ hN₀, hG, htr1, fun g => rfl⟩, isBlockInducedHom_map (rdc E' hKN) hG, ?_, ?_⟩
  · intro g hg i j
    have hn := h3 l E m D hD hp E' hE (k - eR - (4 * aG + 1)) M₁
      (fun g => (ρ₀ g).map (rdc E' (Nat.sub_le (k - eR) (4 * aG + 1)))) X Y (fun g hg i j => by
        obtain ⟨o, ho1, ho2⟩ := hnρ' g hg i j
        refine ⟨o, by show _ = ((ρ₀ g).map _) i j; rw [Matrix.map_apply, ← ho1]; rfl, ho2.trans ?_⟩
        exact pow_le_pow_of_le_one (norm_nonneg _) (norm_l_lt (l := l)).le (by omega))
      ⟨Xl, hXl, fun i j => by have := hXn i j; rwa [show Mρ - (2 * aG + 1) = M₁ by omega] at this⟩
      ⟨Yl, hYl, fun i j => by have := hYn i j; rwa [show Mρ - (2 * aG + 1) = M₁ by omega] at this⟩ g hg i j
    obtain ⟨o, ho1, ho2⟩ := hn
    refine ⟨o, by show _ = rdc E' hKN _; rw [← ho1]; rfl, ho2.trans (le_trans ?_ hM₀.le)⟩
    exact pow_le_pow_of_le_one (norm_nonneg _) (norm_l_lt (l := l)).le (by omega)
  · intro hK i
    have hφ : (φ i)⁻¹ ∈ Gal D.L := inv_mem (H.frob i).1
    rw [blk_map, tr_map, htr1 ⟨_, hφ⟩, truncReduce_truncReduce, th_t H b x hkill (g := ⟨_, hφ⟩) (p := MvPolynomial.X (Sum.inl i))]
    intro w; exact ⟨0, by rw [(H.frob i).2, sub_self, smul_zero]⟩
end FramedDeformation.ReducedHomConstruction
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.LocalGlobalAssembly
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents

theorem lg0_of (hc : UnramifiedSmoothConstituents.T.Cons) (hu : UnramifiedSmoothConstituents.T.UnramifiedSmooth) (ht : UnramifiedSmoothConstituents.T.TwId) (hb : UnramifiedSmoothConstituents.T.TorsionBoxCondition) :
    DefiniteSystemTruncation.T.LG0 := by
  intro l _ E m D C hD hp ha
  obtain ⟨a₀, ε₄, hε₄, e₄, hb⟩ := hb l E m D C hD hp ha
  obtain ⟨ε₂, hε₂, e₂, hu⟩ := hu l E m D C hD hp ha
  obtain ⟨ε₃, hε₃, ht⟩ := ht l E m D C hD hp ha
  refine ⟨a₀, fun ε hε => ?_⟩
  obtain ⟨ε₁, hε₁, e₁, hc⟩ := hc l E m D C hD hp ha ε hε
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)), fun a q => ?_⟩
  obtain ⟨e₃, ht⟩ := ht a q
  refine ⟨e₁ + (e₂ + e₃ + e₄), fun Q n I φ H E' hE k b K x t η hfd hQ hkn hkb hKk h1 h2 h3 h4 h5 h7 => ?_⟩
  have hy : ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η (min ε₁ (min ε₂ (min ε₃ ε₄))) a (e₁ + (e₂ + e₃ + e₄)) :=
    ⟨hfd, hQ, hkn, hkb, hKk, h1, h2, h3, h4, h5, h7⟩
  obtain ⟨r, hB, hG, hN, hT⟩ := hc a q (e₂ + e₃ + e₄) Q n I φ H E' hE k b K x t η _ _ (min_le_left _ _) le_rfl hy
  have m2 : min ε₁ (min ε₂ (min ε₃ ε₄)) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ε₁ (min ε₂ (min ε₃ ε₄)) ≤ ε₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : min ε₁ (min ε₂ (min ε₃ ε₄)) ≤ ε₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hU, hS⟩ := hu a q _ Q n I φ H E' hE k b K x t η _ _ r m2 (by omega) hy hB
  obtain ⟨hF, hW⟩ := ht _ Q n I φ H E' hE k b K x t η _ _ r m3 (by omega) hy hB
  exact ⟨r, ⟨hG, hS, hU, hN, hF, hW, fun h => absurd hp h,
    hb a q _ Q n I φ H E' hE k b K x t η _ _ r m4 (by omega) hy hB⟩, fun i => hT _ i⟩

end FramedDeformation.LocalGlobalAssembly
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.IntegralTraceNearness
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_padicAlgClosureInteger_le_one (o : Ol l) : ‖(o : Ql l)‖ ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).1 o.2

theorem norm_coeffInteger_le_one {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 :=
  norm_padicAlgClosureInteger_le_one ⟨(o : Ql l), o.2.2⟩

theorem tr_near {E : Cf l} (A B : Matrix (Fin m) (Fin m) (OE E)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a c, ‖(((B - 1) a c : OE E) : Ql l)‖ ≤ δ) :
    ‖(((A * B).trace : OE E) : Ql l) - ((A.trace : OE E) : Ql l)‖ ≤ δ := by
  have e1 : (A * B).trace - A.trace = ∑ a, ∑ c, A a c * (B - 1) c a := by
    rw [← Matrix.trace_sub, show A * B - A = A * (B - 1) by rw [Matrix.mul_sub, Matrix.mul_one]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e2 : (((A * B).trace : OE E) : Ql l) - ((A.trace : OE E) : Ql l) =
      ∑ a, ∑ c, ((A a c : OE E) : Ql l) * (((B - 1) c a : OE E) : Ql l) := by
    have h2 := congrArg (fun z : OE E => (z : Ql l)) e1
    push_cast at h2
    exact h2
  rw [e2]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun c _ => ?_
  rw [norm_mul]
  calc ‖((A a c : OE E) : Ql l)‖ * ‖(((B - 1) c a : OE E) : Ql l)‖ ≤ 1 * δ :=
        mul_le_mul (norm_coeffInteger_le_one _) (h c a) (norm_nonneg _) zero_le_one
    _ = δ := one_mul δ

end FramedDeformation.IntegralTraceNearness

open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation in
theorem FramedDeformation.GradedNearnessStatements.thNear_holds : FramedDeformation.GradedNearnessStatements.T.ThNear := by
  intro l _ E m D hD M
  have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hl : 0 < ‖(l : Ql l)‖ ^ M := pow_pos (norm_pos_iff.2 hl0) M
  obtain ⟨N₀, hN₀, hc⟩ := hD.lift.cont _ hl
  refine ⟨_, hl, ?_⟩
  intro q Q C I φ H E' hE k b x hkill hA g
  obtain ⟨i, hth, hN⟩ := th_den H b x hkill g N₀ hN₀
  obtain ⟨o, ho, hno⟩ := hA i
  refine ⟨o, ?_, ?_⟩
  · rw [hth, ← ho]
  · have hφ := (H.frob i).1
    have hh : φ i * (g : G) ∈ Gal D.L := mul_mem hφ g.2
    have e : R1 D (g : G) = R1 D (φ i)⁻¹ * R1 D (φ i * (g : G)) := by
      rw [← R1_mul D hD (inv_mem hφ) hh, inv_mul_cancel_left]
    have hB : ∀ a c, ‖(((R1 D (φ i * (g : G)) - 1) a c : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M := fun a c => by
      have h1 := hc _ (LF hD hh) hN (Sum.inl a) (Sum.inl c)
      have h2 : (R1 D (φ i * (g : G)) - 1) a c = (D.R' (φ i * (g : G)) - 1) (Sum.inl a) (Sum.inl c) := by
        simp [R1, Matrix.toBlocks₁₁, Matrix.one_apply]
      rw [h2]; exact h1
    have key := FramedDeformation.IntegralTraceNearness.tr_near (R1 D (φ i)⁻¹) _ hl.le hB
    rw [e]
    have hno' : ‖(o : Ql l) - (((R1 D (φ i)⁻¹).trace : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ M := hno
    calc ‖(o : Ql l) - (((R1 D (φ i)⁻¹ * R1 D (φ i * (g : G))).trace : OE E) : Ql l)‖
        = ‖((o : Ql l) - (((R1 D (φ i)⁻¹).trace : OE E) : Ql l)) +
            -((((R1 D (φ i)⁻¹ * R1 D (φ i * (g : G))).trace : OE E) : Ql l) -
              (((R1 D (φ i)⁻¹).trace : OE E) : Ql l))‖ := by ring_nf
      _ ≤ max ‖(o : Ql l) - (((R1 D (φ i)⁻¹).trace : OE E) : Ql l)‖
            ‖-((((R1 D (φ i)⁻¹ * R1 D (φ i * (g : G))).trace : OE E) : Ql l) -
              (((R1 D (φ i)⁻¹).trace : OE E) : Ql l))‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖(l : Ql l)‖ ^ M := max_le hno' (by rw [norm_neg]; exact key)

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix MvPolynomial

noncomputable section
namespace FramedDeformation.TracePairFormula
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.NormalClosureDensity FramedDeformation.GradedBaseRepresentation FramedDeformation.GramDeterminantCongruence

theorem tr_pair {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} (hD : D.Ok)
    (ha : ∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1)
    {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    {h : G} (hh : h ∈ Gal D.L) (hn : cc D * h * (cc D)⁻¹ ∈ Gal D.L) :
    trE E _ (rl H) ⟨cc D * h * (cc D)⁻¹, hn⟩ = D.a h • trE E _ (rl H) ⟨h⁻¹, inv_mem hh⟩ := by
  apply Subtype.ext
  funext j
  have hp := H.pol j (cc D) (cc_F hD) (cc_L hD) h hh
  show (rl H j (cc D * h * (cc D)⁻¹)).trace = (D.a h : Ql l) * (rl H j h⁻¹).trace
  simp only [rl]
  rw [← hp, ← mul_assoc, ha h hh, one_mul]

end FramedDeformation.TracePairFormula

theorem FramedDeformation.GradedNearnessStatements.thPol_holds : FramedDeformation.GradedNearnessStatements.T.ThPol := by
  intro l _ E m D hD hp ha q Q C I φ H E' hE k b x hkill hC h hh
  rw [FramedDeformation.TracePairFormula.tr_pair hD ha H hh (FramedDeformation.GradedBaseRepresentation.conjugation_conj_mem_gal hD hp hh), FramedDeformation.NormalClosureDensity.th_smul H b x hkill hE hC]
  rfl

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace FramedDeformation.GradedMapCongruence
open FramedDeformation.GradedDualHomomorphism
variable {m : ℕ}

theorem grd_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : Fld) (c : G)
    (ρ : G → Matrix (Fin m) (Fin m) A) (a : G → A) (X Y : Matrix (Fin m) (Fin m) A) (g : G) :
    (grd L c ρ a X Y g).map f = grd L c (fun h => (ρ h).map f) (fun h => f (a h)) (X.map f) (Y.map f) g := by
  unfold grd dl
  split_ifs
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks, Matrix.mul_apply, map_sum]

theorem grd_congr {A : Type} [CommRing A] {L : Fld} {c : G}
    {ρ ρ' : G → Matrix (Fin m) (Fin m) A} (a : G → A) (X Y : Matrix (Fin m) (Fin m) A) {g : G}
    (hρ : ∀ h ∈ Gal L, ρ h = ρ' h) (hoff : g ∉ Gal L → g * c⁻¹ ∈ Gal L) :
    grd L c ρ a X Y g = grd L c ρ' a X Y g := by
  unfold grd dl
  split_ifs with h
  · rw [hρ g h, hρ g⁻¹ (inv_mem h)]
  · rw [hρ _ (hoff h), hρ _ (inv_mem (hoff h))]

end FramedDeformation.GradedMapCongruence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Matrix

noncomputable section
namespace FramedDeformation.GradedNearnessStatements
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.GramTraceBound FramedDeformation.GradedBaseRepresentation FramedDeformation.GradedDualHomomorphism FramedDeformation.GramDeterminantCongruence FramedDeformation.GradedMapCongruence

theorem grdNear_holds : FramedDeformation.GradedNearnessStatements.T.GrdNear := by
  intro l _ E m D hD hp E' hE K M ρ X Y hρ hX hY g hg i j
  obtain ⟨Xl, hXl, hXn⟩ := hX
  obtain ⟨Yl, hYl, hYn⟩ := hY
  choose! o ho using hρ
  let s : Trc E' K → OE E' := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {(l : OE E') ^ K}))
  have hs : ∀ x, mkT E' K (s x) = x := fun x => Function.surjInv_eq _ x
  let ρl : G → Matrix (Fin m) (Fin m) (OE E') := fun h =>
    if h ∈ Gal D.L then Matrix.of (o h) else (ρ h).map s
  have hρl : ∀ h, (ρl h).map (mkT E' K) = ρ h := by
    intro h
    ext i' j'
    by_cases hh : h ∈ Gal D.L
    · simp only [ρl, if_pos hh, Matrix.map_apply, Matrix.of_apply]
      exact (ho h hh i' j').1
    · simp only [ρl, if_neg hh, Matrix.map_apply]
      exact hs _
  let π := mkT E' M
  have hρπ : ∀ h ∈ Gal D.L, (ρl h).map π = ((R1 D h).map (incl hE)).map π := by
    intro h hh
    ext i' j'
    simp only [ρl, if_pos hh, Matrix.map_apply, Matrix.of_apply]
    exact mk_eq_of_norm (by simpa using (ho h hh i' j').2)
  have hXπ : Xl.map π = ((X0 D).map (incl hE)).map π := by
    ext i' j'
    exact mk_eq_of_norm (by simpa using hXn i' j')
  have hYπ : Yl.map π = ((Y0 D).map (incl hE)).map π := by
    ext i' j'
    exact mk_eq_of_norm (by simpa using hYn i' j')
  have hoff : g ∉ Gal D.L → g * (cc D)⁻¹ ∈ Gal D.L := mul_conjugation_inv_mem (seed_hyp hD hp) hg
  have key : (grd D.L (cc D) ρl (fun h => incl hE (D.a h)) Xl Yl g).map π =
      ((D.R' g).map (incl hE)).map π := by
    rw [grd_map, seed_grd hD hp hg, grd_map (incl hE), grd_map π, hXπ, hYπ]
    exact grd_congr _ _ _ hρπ hoff
  refine ⟨grd D.L (cc D) ρl (fun h => incl hE (D.a h)) Xl Yl g i j, ?_, ?_⟩
  · have e := congrArg (fun N => N i j) (grd_map (mkT E' K) D.L (cc D) ρl (fun h => incl hE (D.a h)) Xl Yl g)
    simp only [Matrix.map_apply] at e
    rw [e, show (fun h => (ρl h).map (mkT E' K)) = ρ from funext hρl, hXl, hYl]
  · have e := congrArg (fun N => N i j) key
    simp only [Matrix.map_apply] at e
    have := norm_of_mk_eq e
    simpa using this

end FramedDeformation.GradedNearnessStatements
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.GramAnnihilationUnramified
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents

def GramDetSmulTraceOrthogonal : Prop := ∀ (R : Type) [CommRing R] (m : ℕ) (A : Fin m × Fin m → Matrix (Fin m) (Fin m) R)
  (Y : Matrix (Fin m) (Fin m) R), (∀ i, (A i * Y).trace = 0) → (Matrix.of fun i j => (A i * A j).trace).det • Y = 0

def DetNr : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Ql l)) (μ : ℝ), 0 ≤ μ →
  (∀ i j, ‖A i j‖ ≤ 1) → (∀ i j, ‖B i j‖ ≤ 1) → (∀ i j, ‖A i j - B i j‖ ≤ μ) → ‖A.det - B.det‖ ≤ μ

def SeedGram : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok →
  ∃ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal D.L) ∧
    (Matrix.of fun i j => ((D.R' (g i * g j)).toBlocks₁₁.trace : Ql l)).det ≠ 0

def TrNear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok →
  ∀ (a q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ)
    (E' : Cf l) (hE : E ≤ E') (k b K : ℕ) (x : THk E I q m →+* Trc E' k) (t : Fin q × Fin m → (OE E')ˣ)
    (η : Fin q → OE E') (ε' : ℝ) (e' : ℕ) (θ : trA E (Gal D.L) (rl H) →+* Trc E' k),
    ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e' →
    (∀ (g : Gal D.L) (N₀ : Fld), FiniteDimensional ℚ N₀ →
      ∃ i, θ (trE E _ (rl H) g) = x (X (Sum.inl i)) ∧ φ i * g ∈ Gal N₀) →
    ∀ μ > (0 : ℝ), ∀ g : Gal D.L, ∃ o : OE E', NormFunctor.mkT E' k o = θ (trE E _ (rl H) g) ∧
      ‖(o : Ql l) - ((D.R' g).toBlocks₁₁.trace : Ql l)‖ ≤ max ε' μ

def TrInvI : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (E' : Cf l)
    (P : Ideal Zb), P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F (Q.P i) P) → ∀ h ∈ Ine P ⊓ Gal D.F,
    ∃ hL : h ∈ Gal D.L, D.a h = 1 ∧ ∀ g : Gal D.L, trE E _ (rl H) (g * ⟨h, hL⟩) = trE E _ (rl H) g

def TrInvN : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (C : LocalRepCondition l m), D.Ok → D.pol →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (I : Type) (φ : I → G) (H : DefiniteHeckeModuleLevel E D Q C I φ) (b M : ℕ),
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ Gal D.F, h ∈ Gal N → ∃ hL : h ∈ Gal D.L,
      ‖((D.a h : OE E) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ M ∧ ∀ (g : Gal D.L) i, φ i * g ∈ Gal N →
        (∀ v : H.M, ∃ v', H.t g v - H.act (X (Sum.inl i)) v = (l : OE E) ^ b • v') ∧
        (∀ v : H.M, ∃ v', H.t (g * h) v - H.act (X (Sum.inl i)) v = (l : OE E) ^ b • v')

def Kill : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (m K K₁ e : ℕ) (pol : Prop) (F L : Fld) (a : G → Trc E' K₁)
  (ρ : G → BlockMatrix₃ m (Trc E' K₁)) (hK : K ≤ K₁), K + e ≤ K₁ → Gal L ≤ Gal F → IsBlockInducedHom pol L (Gal F) a ρ → pol →
  ∀ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal L) → ∀ o : OE E',
    NormFunctor.mkT E' K₁ o = (Matrix.of fun i j => (ρ (g i * g j)).toBlocks₁₁.trace).det → ‖(l : Ql l)‖ ^ e ≤ ‖(o : Ql l)‖ →
    ∀ h ∈ Gal L, (∀ g ∈ Gal L, (ρ (g * h)).toBlocks₁₁.trace = (ρ g).toBlocks₁₁.trace) → DefiniteSystemTruncation.rdc E' hK (a h) = 1 →
      (ρ h).map (DefiniteSystemTruncation.rdc E' hK) = 1

theorem truncReduce_mk {l : ℕ} [Fact l.Prime] (E' : Cf l) {k K : ℕ} (h : K ≤ k) (o : OE E') :
    DefiniteSystemTruncation.rdc E' h (NormFunctor.mkT E' k o) = NormFunctor.mkT E' K o := Ideal.Quotient.factor_mk _ _

theorem mk_zero {l : ℕ} [Fact l.Prime] (E' : Cf l) (K : ℕ) (o : OE E') (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    NormFunctor.mkT E' K o = 0 := by
  have h0 : (((l : OE E') ^ K : OE E') : Ql l) ≠ 0 := by simpa using pow_ne_zero K LocalLiftingRing.l_ne
  have hd : (l : OE E') ^ K ∣ o := LocalLiftingRing.dvd_of_norm h0 (by simpa using h)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hd)

theorem unramifiedSmooth_of (hD : DetNr) (hS : SeedGram) (hN : TrNear) (hI : TrInvI) (hV : TrInvN) (hKl : Kill) :
    FramedDeformation.UnramifiedSmoothConstituents.T.UnramifiedSmooth := by
  intro l _ E m D C hOk polarization_condition _
  obtain ⟨g, hgL, hδ⟩ := hS l E m D hOk
  set δ := (Matrix.of fun i j => ((D.R' (g i * g j)).toBlocks₁₁.trace : Ql l)).det with hδdef
  have hδp : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  obtain ⟨e₂, he₂⟩ : ∃ e : ℕ, ‖(l : Ql l)‖ ^ e ≤ ‖δ‖ := by
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hδp (LocalLiftingRing.norm_l (l := l)); exact ⟨e, he.le⟩
  refine ⟨‖δ‖ / 2, by positivity, e₂, ?_⟩
  intro a q d Q n I φ H E' hE k b K x t η ε' e' r hε hd hHy hB
  obtain ⟨θ, K₁, hKK, hk, ρ, hKd, -, hθ2, hθ3, hG, htr, hr⟩ := hB
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hOk.cm.le
  have hnear := hN l E m D C hOk a q Q n I φ H E' hE k b K x t η ε' e' θ hHy hθ3 (‖δ‖ / 2) (by positivity)
  choose o ho1 ho2 using fun ij : (Fin m × Fin m) × (Fin m × Fin m) =>
    hnear ⟨g ij.1 * g ij.2, mul_mem (hgL _) (hgL _)⟩
  let oM : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') := Matrix.of fun i j => o (i, j)
  have hcoe : ((oM.det : OE E') : Ql l) = (oM.map ((↑) : OE E' → Ql l)).det := RingHom.map_det (OE E').subtype oM
  have hclose : ‖(oM.map ((↑) : OE E' → Ql l)).det - δ‖ ≤ ‖δ‖ / 2 := by
    refine hD l _ (oM.map ((↑) : OE E' → Ql l))
      (Matrix.of fun i j => ((D.R' (g i * g j)).toBlocks₁₁.trace : Ql l)) _ (by positivity)
      (fun i j => LocalLiftingRing.nle _) (fun i j => LocalLiftingRing.nle _) (fun i j => ?_)
    exact (ho2 (i, j)).trans (max_le hε le_rfl)
  have hnorm : ‖(l : Ql l)‖ ^ e₂ ≤ ‖((oM.det : OE E') : Ql l)‖ := by
    refine he₂.trans ?_
    rw [hcoe]
    by_contra hlt
    push_neg at hlt
    have h2 : ‖δ - (oM.map ((↑) : OE E' → Ql l)).det‖ < ‖δ‖ := by
      rw [norm_sub_rev]; exact hclose.trans_lt (by linarith)
    have := LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ hlt h2
    simp at this
  have hmk : NormFunctor.mkT E' K₁ oM.det = (Matrix.of fun i j => (ρ (g i * g j)).toBlocks₁₁.trace).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, oM]
    rw [htr ⟨g i * g j, mul_mem (hgL _) (hgL _)⟩, ← ho1 (i, j), truncReduce_mk]
  have key : ∀ h ∈ Gal D.L, (∀ g ∈ Gal D.L, (ρ (g * h)).toBlocks₁₁.trace = (ρ g).toBlocks₁₁.trace) →
      DefiniteSystemTruncation.rdc E' hKK (Ideal.Quotient.mk _ ⟨D.a h, hE (D.a h).2.1, (D.a h).2.2⟩) = 1 → r h = 1 := by
    intro h hh hinv ha
    rw [hr]
    exact hKl l E' m K K₁ e₂ D.pol D.F D.L _ ρ hKK (by omega) hLF hG polarization_condition g hgL _ hmk hnorm h hh hinv ha
  refine ⟨fun P hP hout hQ h hh => ?_, ?_⟩
  · obtain ⟨hL, ha1, hinv⟩ := hI l E m D C hOk polarization_condition q Q I φ H E' P hP hout hQ h hh
    refine key h hL (fun g' hg' => ?_) ?_
    · rw [htr ⟨g' * h, mul_mem hg' hL⟩, htr ⟨g', hg'⟩]
      exact congrArg _ (congrArg θ (hinv ⟨g', hg'⟩))
    · have : (⟨D.a h, hE (D.a h).2.1, (D.a h).2.2⟩ : OE E') = 1 := Subtype.ext (by simp [ha1])
      rw [this, map_one, map_one]
  · obtain ⟨N, hNf, hN'⟩ := hV l E m D C hOk polarization_condition q Q I φ H b K
    refine ⟨N, hNf, fun h hF hNh => ?_⟩
    obtain ⟨hL, hna, hp⟩ := hN' h hF hNh
    refine key h hL (fun g' hg' => ?_) ?_
    · obtain ⟨i, -, hi⟩ := hθ3 ⟨g', hg'⟩ N hNf
      obtain ⟨hp1, hp2⟩ := hp ⟨g', hg'⟩ i hi
      rw [htr ⟨g' * h, mul_mem hg' hL⟩, htr ⟨g', hg'⟩, hθ2 ⟨g' * h, mul_mem hg' hL⟩ _ hp2, hθ2 ⟨g', hg'⟩ _ hp1]
    · have hz := mk_zero E' K (⟨D.a h, hE (D.a h).2.1, (D.a h).2.2⟩ - 1) (by simpa using hna)
      rw [map_sub, sub_eq_zero] at hz
      rw [truncReduce_mk, hz, map_one]

end FramedDeformation.GramAnnihilationUnramified
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceInertiaInvariance
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.GramAnnihilationUnramified

theorem a_one {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (hOk : D.Ok) (polarization_condition : D.pol) {h : G}
    (hF : h ∈ Gal D.F) (h1 : D.R' h = 1) : D.a h = 1 := by
  have ho := hOk.lift.gh.orth polarization_condition h hF
  rw [h1] at ho
  simp only [one_mul, Matrix.transpose_one, mul_one] at ho
  have i0 : Fin m := ⟨0, hOk.pos⟩
  have := congrFun (congrFun ho (Sum.inl i0)) (Sum.inr i0)
  simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks] at this
  exact this.symm

theorem trInvI : TrInvI := by
  intro l _ E m D C hOk polarization_condition q Q I φ H E' P hP hout hQ h hh
  have hL : h ∈ Gal D.L := hOk.cm.unr P hP hh
  have h1 : D.R' h = 1 := hOk.unr P hP hout (fun i => Fin.elim0 i) h hh
  refine ⟨hL, a_one D hOk polarization_condition hh.2 h1, fun g => ?_⟩
  apply Subtype.ext
  funext j
  show (rl H j (g.1 * h)).trace = (rl H j g.1).trace
  have hm := (H.cont j).1 g.1 g.2 h hL
  have hu : H.r j h = 1 := H.unr j P hP hout hQ h ⟨hh.1, hL⟩
  simp only [rl, gen, hm, hu, mul_one]

end FramedDeformation.TraceInertiaInvariance
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DeterminantNearness
open FramedDeformation.GramAnnihilationUnramified

variable {l : ℕ} [Fact l.Prime]

theorem ultra (x y : Ql l) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem prod_nr {ι : Type} (s : Finset ι) (a b : ι → Ql l) (μ : ℝ) (hμ : 0 ≤ μ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ μ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ μ ∧ ‖∏ i ∈ s, b i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simpa using hμ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine ⟨?_, ?_⟩
    · have : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
          a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
      rw [this]
      refine (ultra _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖a i‖ * _ ≤ 1 * μ := mul_le_mul (ha i) ih.1 (norm_nonneg _) zero_le_one
          _ = μ := one_mul μ
      · rw [norm_mul]
        calc ‖a i - b i‖ * _ ≤ μ * 1 := mul_le_mul (hab i) ih.2 (norm_nonneg _) hμ
          _ = μ := mul_one μ
    · rw [norm_mul]
      calc ‖b i‖ * _ ≤ 1 * 1 := mul_le_mul (hb i) ih.2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem detNr : DetNr := by
  intro l _ ι _ _ A B μ hμ hA hB hAB
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun σ _ => ?_
  rw [← smul_sub]
  calc ‖(Equiv.Perm.sign σ) • (∏ i, A (σ i) i - ∏ i, B (σ i) i)‖
      = ‖∏ i, A (σ i) i - ∏ i, B (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [Units.smul_def, norm_sub_rev]
    _ ≤ μ := (prod_nr _ (fun i => A (σ i) i) (fun i => B (σ i) i) μ hμ (fun i => hA _ _) (fun i => hB _ _)
        (fun i => hAB _ _)).1

end FramedDeformation.DeterminantNearness
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceNearnessAlgebra
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.GramAnnihilationUnramified

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sum_nr {ι : Type} (s : Finset ι) (f : ι → Ql l) (μ : ℝ) (hμ : 0 ≤ μ) (h : ∀ i, ‖f i‖ ≤ μ) :
    ‖∑ i ∈ s, f i‖ ≤ μ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun i _ => h i

theorem mul_nr {n : Type} [Fintype n] (M N : Matrix n n (OE E)) (μ : ℝ) (hμ : 0 ≤ μ)
    (hN : ∀ i j, ‖((N i j : OE E) : Ql l)‖ ≤ μ) (a b : n) : ‖(((M * N) a b : OE E) : Ql l)‖ ≤ μ := by
  rw [Matrix.mul_apply]
  have : (((∑ c, M a c * N c b : OE E)) : Ql l) = ∑ c, ((M a c : OE E) : Ql l) * ((N c b : OE E) : Ql l) := by
    push_cast; rfl
  rw [this]
  refine sum_nr _ _ μ hμ fun c => ?_
  rw [norm_mul]
  calc _ ≤ 1 * μ := mul_le_mul (LocalLiftingRing.nle _) (hN c b) (norm_nonneg _) zero_le_one
    _ = μ := one_mul μ

theorem tr_nr {m : ℕ} (X Y : FramedDeformation.BlockMatrix₃ m (OE E)) (μ : ℝ) (hμ : 0 ≤ μ)
    (h : ∀ i j, ‖(((X - Y) i j : OE E) : Ql l)‖ ≤ μ) :
    ‖((X.toBlocks₁₁.trace : OE E) : Ql l) - ((Y.toBlocks₁₁.trace : OE E) : Ql l)‖ ≤ μ := by
  have : ((X.toBlocks₁₁.trace : OE E) : Ql l) - ((Y.toBlocks₁₁.trace : OE E) : Ql l) =
      ∑ i, (((X - Y) (Sum.inl i) (Sum.inl i) : OE E) : Ql l) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.sub_apply]
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [this]
  exact sum_nr _ _ μ hμ fun i => h _ _

theorem trNear : TrNear := by
  intro l _ E m D C hOk a q Q n I φ H E' hE k b K x t η ε' e' θ hHy hθ3 μ hμ g
  obtain ⟨N, hNf, hN⟩ := hOk.lift.cont μ hμ
  obtain ⟨i, hi1, hi2⟩ := hθ3 g N hNf
  obtain ⟨o, ho1, ho2⟩ := hHy.2.2.2.2.2.2.2.2.2.1 i
  refine ⟨o, ho1.trans hi1.symm, ?_⟩
  have hφL := (H.frob i).1
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hOk.cm.le
  have hhN : (φ i * g)⁻¹ ∈ Gal N := inv_mem hi2
  have hhL : (φ i * g)⁻¹ ∈ Gal D.L := inv_mem (mul_mem hφL g.2)
  have heq : (φ i)⁻¹ = (g : G) * (φ i * g)⁻¹ := by group
  have hnear : ‖((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l) - ((D.R' g).toBlocks₁₁.trace : Ql l)‖ ≤ μ := by
    rw [heq, hOk.lift.gh.hom g (hLF g.2) _ (hLF hhL)]
    refine tr_nr _ _ μ hμ.le fun a' b' => ?_
    have : D.R' g * D.R' (φ i * g)⁻¹ - D.R' g = D.R' g * (D.R' (φ i * g)⁻¹ - 1) := by rw [mul_sub, mul_one]
    rw [this]
    exact mul_nr _ _ μ hμ.le (fun c d => hN _ (hLF hhL) hhN c d) a' b'
  have hs : (o : Ql l) - ((D.R' g).toBlocks₁₁.trace : Ql l) =
      ((o : Ql l) - ((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l)) +
        (((D.R' (φ i)⁻¹).toBlocks₁₁.trace : Ql l) - ((D.R' g).toBlocks₁₁.trace : Ql l)) := by ring
  rw [hs]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ho2 hnear)

end FramedDeformation.TraceNearnessAlgebra
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.BaseGramBlockProduct

theorem blk_mul {m : ℕ} {A : Type} [CommRing A] (M N : FramedDeformation.BlockMatrix₃ m A) :
    (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ + M.toBlocks₁₂ * N.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

end FramedDeformation.BaseGramBlockProduct

namespace FramedDeformation.GramAnnihilationUnramified

theorem seedGram_holds : FramedDeformation.GramAnnihilationUnramified.SeedGram := by
  intro l _ E m D hOk
  obtain ⟨b, hb⟩ := FramedDeformation.TraceGramDeterminant.basis_in_span _ hOk.irr
  choose g hg hgb using hb
  refine ⟨g, hg, ?_⟩
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hOk.cm.le
  have key : ∀ i j, (((D.R' (g i * g j)).toBlocks₁₁.trace : OE E) : Ql l) = (b i * b j).trace := by
    intro i j
    have hF1 := hLF (hg i)
    have hF2 := hLF (hg j)
    rw [hOk.lift.gh.hom _ hF1 _ hF2, FramedDeformation.BaseGramBlockProduct.blk_mul, (hOk.lift.gh.ev _ hF1 (hg i)).1,
      Matrix.zero_mul, add_zero, hgb i, hgb j]
    have h1 := AddMonoidHom.map_trace (OE E).subtype
      ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁)
    rw [Matrix.map_mul] at h1
    exact h1
  have e : (Matrix.of fun i j => ((D.R' (g i * g j)).toBlocks₁₁.trace : Ql l)) =
      Matrix.of fun i j => (b i * b j).trace := Matrix.ext fun i j => key i j
  rw [e]
  exact FramedDeformation.TraceGramDeterminant.gram_det_ne b

end FramedDeformation.GramAnnihilationUnramified

end
end
