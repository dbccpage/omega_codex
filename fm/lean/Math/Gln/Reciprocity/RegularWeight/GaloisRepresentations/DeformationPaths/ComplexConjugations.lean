import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Matrix

noncomputable section
namespace FramedDeformation.ComplexConjBlockMatrix

theorem conj_sq {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : c * c = 1 := by
  obtain ⟨φ, -, hφ⟩ := h
  ext z
  apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, Complex.conj_conj]

theorem conj_gc {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : GreenbergWilesCohomology.Conj c :=
  ⟨h.choose, h.choose_spec.2⟩

theorem eq_one_or_eq_of_mem_zpowers {c g : G} (hc : c * c = 1) (hg : g ∈ Subgroup.zpowers c) : g = 1 ∨ g = c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, hc]
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · left; rw [_root_.zpow_mul, h2, _root_.one_zpow]
  · right; rw [_root_.zpow_add_one, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

variable {m : ℕ} {R : Type} [CommRing R]

theorem anti_eq (M : BlockMatrix₃ m R) (h11 : M.toBlocks₁₁ = 0) (h22 : M.toBlocks₂₂ = 0) :
    M = fromBlocks 0 M.toBlocks₁₂ M.toBlocks₂₁ 0 := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [h11, h22]

theorem mul_eq_one_of_antidiagonal_sq (P Q : Matrix (Fin m) (Fin m) R)
    (h : fromBlocks 0 P Q 0 * fromBlocks 0 P Q 0 = (1 : BlockMatrix₃ m R)) : P * Q = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  simpa using h.1

theorem mul_transpose_eq_one_of_antidiagonal_orthogonal (P Q : Matrix (Fin m) (Fin m) R)
    (h : fromBlocks 0 P Q 0 * SplitSymmetricForm m R * (fromBlocks 0 P Q 0)ᵀ = SplitSymmetricForm m R) : P * Qᵀ = 1 := by
  unfold SplitSymmetricForm at h
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simpa using h.2.1

theorem antidiagonal_inv_orthogonal_of_symm (P : Matrix (Fin m) (Fin m) R) (hP : Pᵀ = P) (hu : IsUnit P.det) :
    fromBlocks 0 P P⁻¹ 0 * SplitSymmetricForm m R * (fromBlocks 0 P P⁻¹ 0)ᵀ = SplitSymmetricForm m R := by
  unfold SplitSymmetricForm
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, transpose_nonsing_inv, hP]
  simp [mul_nonsing_inv P hu, nonsing_inv_mul P hu]

theorem antidiagonal_inv_mul_self (P : Matrix (Fin m) (Fin m) R) (hu : IsUnit P.det) :
    fromBlocks 0 P P⁻¹ 0 * fromBlocks 0 P P⁻¹ 0 = (1 : BlockMatrix₃ m R) := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  simp [mul_nonsing_inv P hu, nonsing_inv_mul P hu]

theorem sym_of (P Q : Matrix (Fin m) (Fin m) R) (h1 : P * Q = 1) (h2 : P * Qᵀ = 1) : Pᵀ = P := by
  have hQ : Qᵀ = Q := (inv_eq_right_inv h2).symm.trans (inv_eq_right_inv h1)
  have h3 : Q * P = 1 := mul_eq_one_comm.mp h1
  have h4 : Pᵀ * Q = 1 := by rw [← hQ, ← transpose_mul, h3, transpose_one]
  calc Pᵀ = Pᵀ * (Q * P) := by rw [h3, mul_one]
    _ = P := by rw [← mul_assoc, h4, one_mul]

theorem inv_map {S : Type} [CommRing S] (f : R →+* S) (P : Matrix (Fin m) (Fin m) R)
    (h : IsUnit P.det) : P⁻¹.map f = (P.map f)⁻¹ := by
  have h1 : P.map f * P⁻¹.map f = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv P h, Matrix.map_one _ f.map_zero f.map_one]
  exact (inv_eq_right_inv h1).symm

end FramedDeformation.ComplexConjBlockMatrix
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Matrix

noncomputable section
namespace FramedDeformation.PowIdealQuotientDivision
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {A Λ : CompleteNoetherianLocalAlgebra E} {ϖ : OE E} {c N : ℕ}

theorem mem_spanAlgebraMapPow_iff_dvd (z : OE E) : z ∈ spanAlgebraMapPow ϖ N (OE E) ↔ ϖ ^ N ∣ z := by
  unfold spanAlgebraMapPow
  rw [Algebra.algebraMap_self, RingHom.id_apply, Ideal.mem_span_singleton]

theorem algebraMap_mem_spanAlgebraMapPow₂ (z : OE E) (h : ϖ ^ c ∣ z) : algebraMap (OE E) A.R z ∈ spanAlgebraMapPow ϖ c A.R := by
  obtain ⟨k, rfl⟩ := h
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem spanAlgebraMapPow_le_of_dvd₂ (h : ϖ ^ c ∣ ϖ ^ N) : spanAlgebraMapPow ϖ N A.R ≤ spanAlgebraMapPow ϖ c A.R := by
  have h2 := algebraMap_mem_spanAlgebraMapPow₂ (A := A) _ h
  rw [map_pow] at h2
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)

theorem unit_of_pt (y : OPt A) (d : A.R) (h : IsUnit (y d)) : IsUnit d := by
  by_contra hd
  have hm : d ∈ maximalIdeal A.R := hd
  have hk : d - algebraMap (OE E) A.R (y d) ∈ maximalIdeal A.R := by
    apply le_maximalIdeal (RingHom.ker_ne_top (y : A.R →+* OE E))
    rw [RingHom.mem_ker]
    simp
  have h2 : algebraMap (OE E) A.R (y d) ∈ maximalIdeal A.R := by
    have := Ideal.sub_mem _ hm hk
    simpa using this
  exact h2 (h.map _)

def lif (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (z : Λ.R) : A.R :=
  Function.surjInv (Ideal.Quotient.mk_surjective (I := spanAlgebraMapPow ϖ N A.R)) (j z)

theorem quotient_mk_lif (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (z : Λ.R) :
    Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R) (lif j z) = j z := Function.surjInv_eq _ _

def sL (pol : Prop) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (PΛ : Matrix (Fin m) (Fin m) Λ.R) :
    Matrix (Fin m) (Fin m) A.R :=
  Matrix.of fun i k =>
    if pol then (if i ≤ k then lif j (PΛ i k) else lif j (PΛ k i)) else lif j (PΛ i k)

theorem sL_mk {pol : Prop} (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) {PΛ : Matrix (Fin m) (Fin m) Λ.R}
    (hs : pol → PΛᵀ = PΛ) (i k : Fin m) :
    Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R) (sL pol j PΛ i k) = j (PΛ i k) := by
  simp only [sL, Matrix.of_apply]
  split_ifs with hp hik
  · exact quotient_mk_lif j _
  · have := congrFun (congrFun (hs hp) i) k
    rw [transpose_apply] at this
    rw [quotient_mk_lif, this]
  · exact quotient_mk_lif j _

theorem sL_sym {pol : Prop} (hp : pol) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R)
    (PΛ : Matrix (Fin m) (Fin m) Λ.R) : (sL pol j PΛ)ᵀ = sL pol j PΛ := by
  ext i k
  simp only [transpose_apply, sL, of_apply, if_pos hp]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · rfl
  · simp [h.le, not_le.mpr h]

def dq (x y : OE E) : OE E := if h : ∃ d, y = x * d then h.choose else 0

theorem eq_mul_quotient_of_dvd {x y : OE E} (h : x ∣ y) : y = x * dq x y := by
  have h' : ∃ d, y = x * d := h
  unfold dq
  rw [dif_pos h']
  exact h'.choose_spec

theorem pow_dvd_dq {x y : OE E} (hx : x ≠ 0) (hN : ϖ ^ c * x ∣ ϖ ^ N) (hy : ϖ ^ N ∣ y) :
    ϖ ^ c ∣ dq x y := by
  obtain ⟨k, hk⟩ := hN
  obtain ⟨z, rfl⟩ := hy
  have h1 : x ∣ ϖ ^ N * z := ⟨ϖ ^ c * k * z, by rw [hk]; ring⟩
  have h2 := eq_mul_quotient_of_dvd h1
  have h3 : x * dq x (ϖ ^ N * z) = x * (ϖ ^ c * k * z) := by rw [← h2, hk]; ring
  rw [mul_left_cancel₀ hx h3]
  exact ⟨k * z, by ring⟩

end FramedDeformation.PowIdealQuotientDivision
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Matrix FramedDeformation.PowIdealQuotientDivision

noncomputable section
namespace FramedDeformation.CiCC
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {A Λ : CompleteNoetherianLocalAlgebra E} {ϖ : OE E} {c N : ℕ}

def cz (pol : Prop) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₁ : OPt A) (PΛ : Matrix (Fin m) (Fin m) Λ.R)
    (Pr : Matrix (Fin m) (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E) :=
  Pr - (sL pol j PΛ).map a₁
def slopeMatrix₂ (pol : Prop) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (x : OE E)
    (PΛ : Matrix (Fin m) (Fin m) Λ.R) (Pr PR : Matrix (Fin m) (Fin m) (OE E)) : Matrix (Fin m) (Fin m) (OE E) :=
  (PR - (sL pol j PΛ).map a₀ - cz pol j a₁ PΛ Pr).map (dq x)
def mP (pol : Prop) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (t : A.R) (x : OE E)
    (PΛ : Matrix (Fin m) (Fin m) Λ.R) (Pr PR : Matrix (Fin m) (Fin m) (OE E)) : Matrix (Fin m) (Fin m) A.R :=
  sL pol j PΛ + (cz pol j a₁ PΛ Pr).map (algebraMap (OE E) A.R) +
    t • (slopeMatrix₂ pol j a₀ a₁ x PΛ Pr PR).map (algebraMap (OE E) A.R)

variable (pol : Prop) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (t : A.R) (x : OE E)
  (PΛ : Matrix (Fin m) (Fin m) Λ.R) (Pr PR : Matrix (Fin m) (Fin m) (OE E))

theorem mP_a₁ (h1 : a₁ t = 0) : (mP pol j a₀ a₁ t x PΛ Pr PR).map a₁ = Pr := by
  ext i k
  simp [mP, cz, h1]

theorem mP_a₀ (h0 : a₀ t = x) (hd : ∀ i k, x ∣ (PR - (sL pol j PΛ).map a₀ - cz pol j a₁ PΛ Pr) i k) :
    (mP pol j a₀ a₁ t x PΛ Pr PR).map a₀ = PR := by
  refine Matrix.ext fun i k => ?_
  have := eq_mul_quotient_of_dvd (hd i k)
  simp only [mP, slopeMatrix₂, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    AlgHom.commutes, h0, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← this]
  simp only [cz, Matrix.sub_apply, map_apply]
  ring

def kap (h : ϖ ^ c ∣ ϖ ^ N) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) : Λ.R →+* A.R ⧸ spanAlgebraMapPow ϖ c A.R :=
  (Ideal.Quotient.factor (spanAlgebraMapPow_le_of_dvd₂ h)).comp (j : Λ.R →+* A.R ⧸ spanAlgebraMapPow ϖ N A.R)

theorem kap_mk (h : ϖ ^ c ∣ ϖ ^ N) (s : A.R) (z : Λ.R)
    (hs : Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R) s = j z) : Ideal.Quotient.mk (spanAlgebraMapPow ϖ c A.R) s = kap h j z := by
  rw [kap, RingHom.comp_apply, RingHom.coe_coe, ← hs, Ideal.Quotient.factor_mk]

theorem mP_mod (hs : pol → PΛᵀ = PΛ) (hx : x ≠ 0) (hN : ϖ ^ c * x ∣ ϖ ^ N)
    (hC0 : ∀ i k, ϖ ^ N ∣ cz pol j a₁ PΛ Pr i k) (hC1 : ∀ i k, ϖ ^ N ∣ (PR - (sL pol j PΛ).map a₀) i k) :
    (mP pol j a₀ a₁ t x PΛ Pr PR).map (Ideal.Quotient.mk (spanAlgebraMapPow ϖ c A.R)) =
      PΛ.map (kap (dvd_trans (dvd_mul_right _ _) hN) j) := by
  have hcN : ϖ ^ c ∣ ϖ ^ N := dvd_trans (dvd_mul_right _ _) hN
  refine Matrix.ext fun i k => ?_
  have hy : ϖ ^ N ∣ (PR - (sL pol j PΛ).map a₀ - cz pol j a₁ PΛ Pr) i k := by
    rw [Matrix.sub_apply]; exact dvd_sub (hC1 i k) (hC0 i k)
  simp only [mP, slopeMatrix₂, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (algebraMap_mem_spanAlgebraMapPow₂ _ (dvd_trans hcN (hC0 i k))),
    (Ideal.Quotient.eq_zero_iff_mem).mpr (algebraMap_mem_spanAlgebraMapPow₂ _ (pow_dvd_dq hx hN hy)), mul_zero, add_zero, add_zero]
  exact kap_mk j hcN _ _ (sL_mk j hs i k)

theorem mP_sym (hp : pol) (hr : Prᵀ = Pr) (hR : PRᵀ = PR) :
    (mP pol j a₀ a₁ t x PΛ Pr PR)ᵀ = mP pol j a₀ a₁ t x PΛ Pr PR := by
  have hS := sL_sym hp j PΛ
  have hc : (cz pol j a₁ PΛ Pr)ᵀ = cz pol j a₁ PΛ Pr := by
    rw [cz, transpose_sub, ← transpose_map, hS, hr]
  have hd : (slopeMatrix₂ pol j a₀ a₁ x PΛ Pr PR)ᵀ = slopeMatrix₂ pol j a₀ a₁ x PΛ Pr PR := by
    rw [slopeMatrix₂, ← transpose_map, transpose_sub, transpose_sub, ← transpose_map, hS, hR, hc]
  rw [mP, transpose_add, transpose_add, transpose_smul, ← transpose_map, ← transpose_map, hS, hc, hd]

theorem mP_unit (h1 : a₁ t = 0) (hu : IsUnit Pr.det) : IsUnit (mP pol j a₀ a₁ t x PΛ Pr PR).det := by
  apply unit_of_pt a₁
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, mP_a₁ pol j a₀ a₁ t x PΛ Pr PR h1]
  exact hu

end FramedDeformation.CiCC
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Matrix FramedDeformation.ComplexConjBlockMatrix

noncomputable section
namespace FramedDeformation.RealFamilyBlocks
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem sub_pt {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) (z : A.R) : z - algebraMap (OE E) A.R (y z) ∈ maximalIdeal A.R := by
  apply le_maximalIdeal (RingHom.ker_ne_top (y : A.R →+* OE E))
  rw [RingHom.mem_ker]
  simp

theorem antidiagonal_inv_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : Matrix (Fin m) (Fin m) R)
    (hu : IsUnit P.det) (P' Q' : Matrix (Fin m) (Fin m) S) (h1 : P.map f = P') (h2 : P' * Q' = 1) :
    (fromBlocks 0 P P⁻¹ 0 : BlockMatrix₃ m R).map f = fromBlocks 0 P' Q' 0 := by
  rw [fromBlocks_map, inv_map f P hu, h1, inv_eq_right_inv h2]
  simp

theorem blk {S : Type} [CommRing S] (pol : Prop) (L : Fld) (H : Subgroup G) (a : G → S) (r : G → BlockMatrix₃ m S)
    (hr : IsBlockInducedHom pol L H a r) (c : G) (hcH : c ∈ H) (hcL : c ∉ Gal L) (hcc : c * c = 1) :
    r c = fromBlocks 0 (r c).toBlocks₁₂ (r c).toBlocks₂₁ 0 ∧ (r c).toBlocks₁₂ * (r c).toBlocks₂₁ = 1 ∧
      (pol → a c = 1 → ((r c).toBlocks₁₂)ᵀ = (r c).toBlocks₁₂) := by
  obtain ⟨h11, h22⟩ := hr.od c hcH hcL
  have he := anti_eq _ h11 h22
  have hsq : r c * r c = 1 := by rw [← hr.hom c hcH c hcH, hcc, hr.one]
  have h1 : (r c).toBlocks₁₂ * (r c).toBlocks₂₁ = 1 := by
    rw [he] at hsq
    exact mul_eq_one_of_antidiagonal_sq _ _ hsq
  refine ⟨he, h1, fun hp ha => ?_⟩
  have ho := hr.orth hp c hcH
  rw [ha, one_smul, he] at ho
  exact sym_of _ _ h1 (mul_transpose_eq_one_of_antidiagonal_orthogonal _ _ ho)

theorem a_one {S : Type} [CommRing S] (pol : Prop) (L : Fld) (H : Subgroup G) (a : G → S)
    (r : G → BlockMatrix₃ m S) (hr : IsBlockInducedHom pol L H a r) (hp : pol) (hm : 0 < m) : a 1 = 1 := by
  have h := hr.orth hp 1 H.one_mem
  rw [hr.one, one_mul, transpose_one, mul_one] at h
  have := congrFun (congrFun h (Sum.inl ⟨0, hm⟩)) (Sum.inr ⟨0, hm⟩)
  simp [SplitSymmetricForm] at this
  exact this.symm

end FramedDeformation.RealFamilyBlocks
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Matrix

noncomputable section

theorem FramedDeformation.ChainStatements.realFam_holds : FramedDeformation.ChainStatements.RealFam := by
  intro l _ E m D ϖ x c N r A Λ t j a₀ a₁ rt v hOk hU hx hN hdisc h0 h1 hP
  have hcc : (D.c v : G) * (D.c v : G) = 1 := ComplexConjBlockMatrix.conj_sq (hOk.conj v)
  have hcL : (D.c v : G) ∉ Gal D.L := hOk.cm.cx _ (ComplexConjBlockMatrix.conj_gc (hOk.conj v))
  have hcF : (D.c v : G) ∈ Gal D.F := (D.c v).2
  have haC : D.pol → D.a (D.c v : G) = 1 := fun hp => hOk.sym hp v
  generalize (D.c v : G) = cv at hcF hcc hcL haC ⊢
  obtain ⟨eR, hR1, hRs⟩ := RealFamilyBlocks.blk D.pol D.L _ D.a D.R' hOk.lift.gh _ hcF hcL hcc
  obtain ⟨er, hr1, hrs⟩ := RealFamilyBlocks.blk D.pol D.L _ D.a r hP.liftR.gh _ hcF hcL hcc
  obtain ⟨eΛ, hΛ1, hΛs⟩ := RealFamilyBlocks.blk D.pol D.L _ _ rt hP.lift.gh _ hcF hcL hcc
  have hsΛ : D.pol → ((rt cv).toBlocks₁₂)ᵀ = (rt cv).toBlocks₁₂ :=
    fun hp => hΛs hp (by simp [haC hp])
  have hCr : ∀ i k, ϖ ^ N ∣ CiCC.cz D.pol j a₁ (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂ i k := by
    intro i k
    have := (hP.ends cv hcF (Sum.inl i) (Sum.inr k) _ (PowIdealQuotientDivision.sL_mk j hsΛ i k)).2
    rw [PowIdealQuotientDivision.mem_spanAlgebraMapPow_iff_dvd] at this
    exact this
  have hCR : ∀ i k, ϖ ^ N ∣ ((D.R' cv).toBlocks₁₂ - (PowIdealQuotientDivision.sL D.pol j (rt cv).toBlocks₁₂).map a₀) i k := by
    intro i k
    have := (hP.ends cv hcF (Sum.inl i) (Sum.inr k) _ (PowIdealQuotientDivision.sL_mk j hsΛ i k)).1
    rw [PowIdealQuotientDivision.mem_spanAlgebraMapPow_iff_dvd] at this
    exact this
  have hcN : ϖ ^ c ∣ ϖ ^ N := dvd_trans (dvd_mul_right _ _) hN
  have hxN : x ∣ ϖ ^ N := dvd_trans (dvd_mul_left _ _) hN
  have hd : ∀ i k, x ∣ ((D.R' cv).toBlocks₁₂ - (PowIdealQuotientDivision.sL D.pol j (rt cv).toBlocks₁₂).map a₀ -
      CiCC.cz D.pol j a₁ (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂) i k := by
    intro i k
    rw [Matrix.sub_apply]
    exact dvd_trans hxN (dvd_sub (hCR i k) (hCr i k))
  have hPa₀ := CiCC.mP_a₀ D.pol j a₀ a₁ t x _ _ _ h0 hd
  have hPa₁ := CiCC.mP_a₁ D.pol j a₀ a₁ t x (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂ (D.R' cv).toBlocks₁₂ h1
  have hPu := CiCC.mP_unit D.pol j a₀ a₁ t x (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂ (D.R' cv).toBlocks₁₂ h1
    (isUnit_det_of_right_inverse hr1)
  have hPm := CiCC.mP_mod D.pol j a₀ a₁ t x _ _ (D.R' cv).toBlocks₁₂ hsΛ hx hN hCr hCR
  have hPs : D.pol → (CiCC.mP D.pol j a₀ a₁ t x (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂
      (D.R' cv).toBlocks₁₂)ᵀ = CiCC.mP D.pol j a₀ a₁ t x (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂
      (D.R' cv).toBlocks₁₂ := fun hp =>
    CiCC.mP_sym D.pol j a₀ a₁ t x _ _ _ hp (hrs hp (haC hp)) (hRs hp (haC hp))
  generalize CiCC.mP D.pol j a₀ a₁ t x (rt cv).toBlocks₁₂ (r cv).toBlocks₁₂ (D.R' cv).toBlocks₁₂ = P
    at hPa₀ hPa₁ hPu hPm hPs
  have key : ∀ g ∈ Subgroup.zpowers cv, g = 1 ∨ g = cv := fun g hg => ComplexConjBlockMatrix.eq_one_or_eq_of_mem_zpowers hcc hg
  obtain ⟨σ, hσ⟩ : ∃ σ : G → BlockMatrix₃ m A.R, σ = fun g => if g ∈ Gal D.L then 1 else fromBlocks 0 P P⁻¹ 0 :=
    ⟨_, rfl⟩
  have hσL : ∀ g ∈ Gal D.L, σ g = 1 := fun g hg => by rw [hσ]; exact if_pos hg
  have hσN : ∀ g ∉ Gal D.L, σ g = fromBlocks 0 P P⁻¹ 0 := fun g hg => by rw [hσ]; exact if_neg hg
  have hσ1 : σ 1 = 1 := hσL 1 (Subgroup.one_mem _)
  have hσc : σ cv = fromBlocks 0 P P⁻¹ 0 := hσN cv hcL
  have hend : ∀ g ∈ Subgroup.zpowers cv, (σ g).map a₀ = D.R' g ∧ (σ g).map a₁ = r g := by
    intro g hg
    rcases key g hg with rfl | eg
    · rw [hσ1, hOk.lift.gh.one, hP.liftR.gh.one]
      simp
    · rw [eg, hσc]
      constructor
      · rw [eR]
        exact RealFamilyBlocks.antidiagonal_inv_map (a₀ : A.R →+* OE E) P hPu _ _ hPa₀ hR1
      · rw [er]
        exact RealFamilyBlocks.antidiagonal_inv_map (a₁ : A.R →+* OE E) P hPu _ _ hPa₁ hr1
  have hmod : ∀ g ∈ Subgroup.zpowers cv, (σ g).map (Ideal.Quotient.mk (spanAlgebraMapPow ϖ c A.R)) =
      (rt g).map (CiCC.kap hcN j) := by
    intro g hg
    rcases key g hg with rfl | eg
    · rw [hσ1, hP.lift.gh.one]
      simp
    · rw [eg]
      have hmul : (rt cv).toBlocks₁₂.map (CiCC.kap hcN j) * (rt cv).toBlocks₂₁.map (CiCC.kap hcN j) = 1 := by
        rw [← Matrix.map_mul, hΛ1, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hσc, eΛ, RealFamilyBlocks.antidiagonal_inv_map _ P hPu _ _ hPm hmul, fromBlocks_map]
      simp
  refine ⟨σ, ⟨⟨?_, hσ1, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hend⟩
  · intro a ha b hb
    rcases key a ha with rfl | ea <;> rcases key b hb with rfl | eb
    · rw [mul_one, hσ1, mul_one]
    · rw [one_mul, hσ1, one_mul]
    · rw [mul_one, hσ1, mul_one]
    · rw [ea, eb, hcc, hσ1, hσc, ComplexConjBlockMatrix.antidiagonal_inv_mul_self P hPu]
  · intro g _ hgL
    rw [hσL g hgL]
    refine ⟨?_, ?_⟩ <;> ext i k <;> simp [toBlocks₁₂, toBlocks₂₁, Matrix.one_apply]
  · intro g _ hgL
    rw [hσN g hgL]
    simp
  · intro hp g hg
    rcases key g hg with rfl | eg
    · rw [hσ1, RealFamilyBlocks.a_one D.pol D.L _ D.a D.R' hOk.lift.gh hp hOk.pos]
      simp
    · rw [eg, hσc, haC hp, map_one, one_smul]
      exact ComplexConjBlockMatrix.antidiagonal_inv_orthogonal_of_symm P (hPs hp) hPu
  · intro K
    refine ⟨D.L, hOk.cm.fd, fun g _ hgL i k => ?_⟩
    rw [hσL g hgL, sub_self]
    exact Submodule.zero_mem _
  · intro g hg i k
    rw [← (hend g hg).1, Matrix.map_apply]
    exact RealFamilyBlocks.sub_pt a₀ _
  · intro g hg i i' s hs
    rw [← Ideal.Quotient.eq, CiCC.kap_mk j hcN s _ hs]
    exact congrFun (congrFun (hmod g hg) i) i'

end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing

noncomputable section
namespace FramedDeformation.IwahoriPowerSubgroupOpenFinite


section loc
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem principalCongruence_le_iwahoriPowerSubgroup (M : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1 ≤ NormFunctor.IwahoriPowerSubgroup v a M := by
  intro g hg
  have hI : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v a :=
    (TameTaylorWilesSystems.S1.principalCongruence_le_parahoric_and_char_eq_one (K := K) (v := v) TameTaylorWilesSystems.finIdx (fun i : Fin a => i.val) (A := ℤ) (s := 0) Fin.elim0
      (fun j => j.elim0)).1 (TameTaylorWilesSystems.S1.principalCongruenceGL_one_le hg)
  refine ⟨hI, Subgroup.subset_closure ⟨hI, fun i => ⟨1, by simp, ?_⟩⟩⟩
  obtain ⟨-, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  have := h2 i i
  rw [pow_one, ← SymplecticTransfer.norm_lt_one_iff] at this
  have h3 := Valued.toNormedField.norm_lt_one_iff.1 this
  simpa [Matrix.sub_apply] using h3

theorem isOpen_iwahoriPowerSubgroup₂ (M : ℕ) : IsOpen (NormFunctor.IwahoriPowerSubgroup v a M : Set (TameTaylorWilesSystems.Gv v a)) :=
  Subgroup.isOpen_mono (principalCongruence_le_iwahoriPowerSubgroup M) TameTaylorWilesSystems.S1.isOpen_principalCongruenceGL_one

theorem finite_quotient_iwahoriPowerSubgroup (M : ℕ) : Finite (TameTaylorWilesSystems.Kx v a ⧸ (NormFunctor.IwahoriPowerSubgroup v a M).subgroupOf (TameTaylorWilesSystems.Kx v a)) :=
  TameTaylorWilesSystems.S1.fin_open le_rfl (isOpen_iwahoriPowerSubgroup₂ M)
end loc

end FramedDeformation.IwahoriPowerSubgroupOpenFinite
end
end
