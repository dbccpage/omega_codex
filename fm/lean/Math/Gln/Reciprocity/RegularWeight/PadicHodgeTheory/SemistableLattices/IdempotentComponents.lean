import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.SmoothElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
section

open scoped Matrix
open SemistableCompatibility.IdempotentSumCyclicRecursion

namespace SemistableCompatibility
namespace IdempotentComponentRank
section alg
variable {K B : Type} [Field K] [CommRing B] {F : ℕ} [NeZero F] {e : ZMod F → B} (ι : K →+* B) {m : ℕ}
  (he : CompleteOrthogonalIdempotents e) (hι : ∀ χ x, e χ * ι x = 0 → x = 0)
include he hι

theorem cs_inj (x y : ZMod F → Matrix (Fin m) (Fin m) K)
    (h : cs e (fun ψ => (x ψ).map ι) = cs e (fun ψ => (y ψ).map ι)) : x = y := by
  funext χ
  ext i j
  have h1 := congrArg (fun M => (e χ • M) i j) h
  simp only [mul_cs he] at h1
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
  rw [← sub_eq_zero]
  exact hι χ _ (by rw [map_sub, mul_sub, h1, sub_self])

theorem e_ne (χ : ZMod F) : e χ ≠ 0 := fun h =>
  one_ne_zero (hι χ 1 (by rw [h, zero_mul]))

theorem cs_unit (x : ZMod F → Matrix (Fin m) (Fin m) K) (u : Matrix (Fin m) (Fin m) B)
    (hu : cs e (fun ψ => (x ψ).map ι) * u = 1) (χ : ZMod F) : IsUnit (x χ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hxv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hu' : u * cs e (fun ψ => (x ψ).map ι) = 1 := mul_eq_one_comm.1 hu
  have h1 : cs e (fun ψ => (x ψ).map ι) *ᵥ (e χ • (ι ∘ v)) = 0 := by
    rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, mul_cs he, Matrix.smul_mulVec]
    ext i
    rw [Pi.smul_apply, ← RingHom.map_mulVec, hxv]
    simp
  have h2 : e χ • (ι ∘ v) = 0 := by
    rw [← Matrix.one_mulVec (e χ • (ι ∘ v)), ← hu', ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  apply hv
  funext i
  exact hι χ _ (by simpa using congrFun h2 i)

theorem cs_rel (f : B →+* B) (hf : ∀ ψ, f (e ψ) = e (ψ + 1)) (hfι : ∀ x, f (ι x) = ι x) (c : K)
    (x y : ZMod F → Matrix (Fin m) (Fin m) K)
    (h : cs e (fun ψ => (x ψ).map ι) * cs e (fun ψ => (y ψ).map ι) =
      ι c • (cs e (fun ψ => (y ψ).map ι) * (cs e (fun ψ => (x ψ).map ι)).map f)) (ψ : ZMod F) :
    x ψ * y ψ = c • (y ψ * x (ψ - 1)) := by
  have hx : ∀ ψ, ((x ψ).map ι).map f = (x ψ).map ι := fun ψ => by ext i j; simp [hfι]
  rw [cs_shift f hf _ hx, cs_mul he, cs_mul he, cs_smul] at h
  have := cs_inj ι he hι (fun ψ => x ψ * y ψ) (fun ψ => c • (y ψ * x (ψ - 1))) (by
    convert h using 3 <;> ext <;> simp [Matrix.map_mul, Matrix.mul_apply, map_sum])
  exact congrFun this ψ

variable [CharZero K]

theorem cs_rank (x : ZMod F → Matrix (Fin m) (Fin m) K) (J : Matrix (Fin m) (Fin m) ℤ)
    (u : Matrix (Fin m) (Fin m) B) (hu : IsUnit u)
    (h : cs e (fun ψ => (x ψ).map ι) * u = u * J.map (Int.castRingHom B)) (χ : ZMod F) (i : ℕ) :
    (x χ ^ i).rank = rkJ J i := by
  classical
  have ht : Ideal.span {1 - e χ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu1
    apply e_ne ι he hι χ
    have : (1 - e χ) * e χ = 0 := by rw [sub_mul, one_mul, (he.idem χ).eq, sub_self]
    exact (hu1.mul_right_eq_zero).1 this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ht
  letI := Ideal.Quotient.field M
  let μ : B →+* B ⧸ M := Ideal.Quotient.mk M
  have hχ : μ (e χ) = 1 := by
    have : 1 - e χ ∈ M := hle (Ideal.mem_span_singleton_self _)
    rw [← sub_eq_zero, ← map_one μ, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    simpa using M.neg_mem this
  have hψ : ∀ ψ, ψ ≠ χ → μ (e ψ) = 0 := fun ψ hne => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : e ψ = e ψ * (1 - e χ) := by rw [mul_sub, mul_one, he.ortho hne, sub_zero]
    rw [this]
    exact M.mul_mem_left _ (hle (Ideal.mem_span_singleton_self _))
  have hmap : (cs e (fun ψ => (x ψ).map ι)).map μ = (x χ).map (μ.comp ι) := by
    rw [cs_map]
    unfold cs
    rw [Finset.sum_eq_single χ (fun ψ _ h => by simp only [hψ ψ h, zero_smul]) (by simp)]
    simp only [hχ, one_smul]
    ext; simp
  have hr := congrArg (fun M => M.map μ) h
  simp only [Matrix.map_mul, hmap] at hr
  have hJ : (J.map (Int.castRingHom B)).map μ = J.map (Int.castRingHom (B ⧸ M)) := by ext; simp
  rw [hJ] at hr
  have hu2 : IsUnit (u.map μ) := hu.map μ.mapMatrix
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu2
  have h1 : (x χ).map (μ.comp ι) ^ i * u.map μ = u.map μ * J.map (Int.castRingHom (B ⧸ M)) ^ i :=
    (SemiconjBy.pow_right hr.symm i).symm
  have inj : Function.Injective (μ.comp ι) := (μ.comp ι).injective
  haveI : CharZero (B ⧸ M) := charZero_of_injective_ringHom inj
  have r1 : ((x χ).map (μ.comp ι) ^ i).rank = (J.map (Int.castRingHom (B ⧸ M)) ^ i).rank := by
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det (u.map μ) _ hd, h1,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd]
  rw [← Matrix.map_pow, AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums.rank_map_eq] at r1
  rw [r1, rkJ, ← AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums.rank_map_eq (Rat.castHom (B ⧸ M)), Matrix.map_pow]
  congr 2
  ext; simp
end alg
end IdempotentComponentRank
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.IdempotentComponentRank SemistableCompatibility.CyclicConjugationIterate

namespace SemistableCompatibility
namespace FrobeniusComponents
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] (h : E ≤ E₁) {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E₁)} {m : ℕ}

theorem frobenius_map_comm {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (f : A →ₐ[ℤ_[p]] A') (y : BmaxPlusWithCoefficients p A) : fB A' ((mx f).B y) = (mx f).B (fB A y) :=
  (Mor.sq (mx f) (mφ p A') (mφ p A) (mx f) (fun _ => rfl) (fun _ => rfl)).2.2.1 y

theorem comp (X : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (hX : ∀ i j, ∃ (k : ℕ) (a : ZMod F → OE E₁), (p : BmaxPlusWithCoefficients p (OE E₁)) ^ k *
      (mx (inc (h.trans (le_refl E₁)))).B (X i j) = ∑ ψ, rB p _ (ε ψ) * aB _ (inc (le_refl E₁) (a ψ))) :
    ∃ x : ZMod F → Matrix (Fin m) (Fin m) E₁, X.map (mx (inc h)).B =
      cs (eB ε (AlgHom.id ℤ_[p] (OE E₁))) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁)))) := by
  choose k a ha using hX
  refine ⟨fun ψ i j => ((p : E₁) ^ k i j)⁻¹ * integersToField₃ E₁ (a i j ψ), ?_⟩
  ext i j
  rw [Matrix.map_apply, dec (k i j) (a i j) _ (ha i j)]
  simp only [cs, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rfl

variable (hε : Eps E₁ F ε)
include hε

theorem e_inj : ∀ χ (x : E₁), eB ε (AlgHom.id ℤ_[p] (OE E₁)) χ * ιo (AlgHom.id ℤ_[p] (OE E₁)) x = 0 → x = 0 :=
  fun χ x hx => eq_zero_of_eB_mul_eq_zero hε χ x hx

set_option maxHeartbeats 1000000 in
theorem comps (J : Matrix (Fin m) (Fin m) ℤ) (A₀ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (hA : ∀ i j, ∃ (k : ℕ) (a : ZMod F → OE E₁), (p : BmaxPlusWithCoefficients p (OE E₁)) ^ k *
      (mx (inc (h.trans (le_refl E₁)))).B (A₀.val i j) = ∑ ψ, rB p _ (ε ψ) * aB _ (inc (le_refl E₁) (a ψ)))
    (hN : ∀ i j, ∃ (k : ℕ) (a : ZMod F → OE E₁), (p : BmaxPlusWithCoefficients p (OE E₁)) ^ k *
      (mx (inc (h.trans (le_refl E₁)))).B (N i j) = ∑ ψ, rB p _ (ε ψ) * aB _ (inc (le_refl E₁) (a ψ)))
    (hrel : N * A₀.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A₀.val * N.map (fB _))) (hty : TyN J N) :
    ∃ (a : ZMod F → GL (Fin m) E₁) (n : ZMod F → Matrix (Fin m) (Fin m) E₁),
      A₀.val.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
        (fun ψ => (a ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE E₁)))) ∧
      N.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁))) (fun ψ => (n ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁)))) ∧
      (∀ ψ, n ψ * (a ψ).val = (p : E₁) • ((a ψ).val * n (ψ - 1))) ∧ ∀ χ i, (n χ ^ i).rank = rkJ J i := by
  have he := completeOrthogonalIdempotents_eB hε (AlgHom.id ℤ_[p] (OE E₁))
  have hι := e_inj hε
  set ι := ιo (p := p) (AlgHom.id ℤ_[p] (OE E₁))
  set f := (mx (inc h)).B
  obtain ⟨a, ha⟩ := comp h A₀.val hA
  obtain ⟨n, hn⟩ := comp h N hN
  have hinv : cs (eB ε (AlgHom.id ℤ_[p] (OE E₁))) (fun ψ => (a ψ).map ι) * (A₀⁻¹).val.map f = 1 := by
    rw [← ha, ← Matrix.map_mul]; simp
  have hu := cs_unit ι he hι a _ hinv
  refine ⟨fun ψ => (hu ψ).unit, n, ha, hn, fun ψ => ?_, fun χ i => ?_⟩
  · have hr : N.map f * A₀.val.map f = ι (p : E₁) • (A₀.val.map f * (N.map f).map (fB _)) := by
      have h1 := congrArg (fun M => M.map f) hrel
      simp only [Matrix.map_mul] at h1
      rw [h1]; ext i j; simp [f, Matrix.mul_apply, map_sum, ← frobenius_map_comm]
    rw [ha, hn] at hr
    exact cs_rel ι he hι (fB _) (frobenius_idempotent_eq_succ hε _) (fB_fixes_constant _) (p : E₁) n a hr ψ
  · obtain ⟨u, hu⟩ := hty
    have h2 := congrArg (fun M => M.map f) hu
    simp only [Matrix.map_mul] at h2
    rw [hn] at h2
    have hJ : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map f = J.map (Int.castRingHom _) := by ext; simp
    rw [hJ] at h2
    exact cs_rank ι he hι n J _ (u.isUnit.map f.mapMatrix) h2 χ i
end
end FrobeniusComponents
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints

namespace SemistableCompatibility
namespace ParameterCommutingUnits
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyclicProduct_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m F : ℕ}
    (a : ZMod F → Matrix (Fin m) (Fin m) R) (t : ℕ) : (pa a t).map f = pa (fun ψ => (a ψ).map f) t := by
  induction t with
  | zero => simp [pa]
  | succ t ih => rw [pa, pa, Matrix.map_mul, ih]

structure Par (E₂ : PadicCoeffField p) (m F : ℕ) (N₀ : Matrix (Fin m) (Fin m) ℤ) where
  x : Fin m → Qp p
  y : Fin m → Qp p
  v : Qp p
  c : Qp p
  u : Qp p
  η : Matrix (Fin m) (Fin m) (Qp p)
  η' : Matrix (Fin m) (Fin m) (Qp p)
  ix : ∀ i, x i ∈ E₂
  iy : ∀ i, y i ∈ E₂
  iv : v ∈ E₂
  ic : c ∈ E₂
  iu : u ∈ E₂
  iη : ∀ i j, η i j ∈ E₂
  iη' : ∀ i j, η' i j ∈ E₂
  y1 : ∀ i, y i ≠ 1
  y0 : ∀ i, y i ≠ 0
  v1 : v ≠ 1
  v0 : v ≠ 0
  x0 : ∀ i, x i ≠ 0
  c0 : c ≠ 0
  u0 : u ≠ 0
  hu : ∏ i, x i = u ^ m
  step : ∀ i j, N₀ i j ≠ 0 → x j = (p : Qp p) ^ F * x i ∧ y j = y i
  nη : ∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖
  nη' : ∀ i j, ‖η' i j‖ ≤ ‖(p : Qp p)‖
  cη : η * N₀.map (Int.castRingHom (Qp p)) = N₀.map (Int.castRingHom (Qp p)) * η
  cη' : η' * N₀.map (Int.castRingHom (Qp p)) = N₀.map (Int.castRingHom (Qp p)) * η'

theorem p_ne : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem p_mem (L : PadicCoeffField p) : (p : Qp p) ∈ L := natCast_mem L p

def integralDivP {E₂ : PadicCoeffField p} {m : ℕ} (η : Matrix (Fin m) (Fin m) (Qp p)) (iη : ∀ i j, η i j ∈ E₂)
    (nη : ∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) : Matrix (Fin m) (Fin m) (OE E₂) :=
  fun i j => liftToRingOfIntegers E₂ (η i j / p) (div_mem (iη i j) (p_mem E₂)) (by
    rw [norm_div, div_le_one (norm_pos_iff.2 p_ne)]; exact nη i j)

theorem integralDivP_val {E₂ : PadicCoeffField p} {m : ℕ} (η : Matrix (Fin m) (Fin m) (Qp p)) (iη : ∀ i j, η i j ∈ E₂)
    (nη : ∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) (i j : Fin m) : ((integralDivP η iη nη i j : OE E₂) : Qp p) = η i j / p := rfl

theorem integralDivP_comm {E₂ : PadicCoeffField p} {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℤ) (η : Matrix (Fin m) (Fin m) (Qp p))
    (iη : ∀ i j, η i j ∈ E₂) (nη : ∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖)
    (cη : η * N₀.map (Int.castRingHom (Qp p)) = N₀.map (Int.castRingHom (Qp p)) * η) :
    integralDivP η iη nη * N₀.map (Int.castRingHom _) = N₀.map (Int.castRingHom _) * integralDivP η iη nη := by
  ext i j
  have := congrFun (congrFun cη i) j
  simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast] at this ⊢
  push_cast
  simp only [integralDivP_val, div_mul_eq_mul_div, mul_div_assoc']
  rw [← Finset.sum_div, ← Finset.sum_div, this]
end
end ParameterCommutingUnits
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.ParameterCommutingUnits

namespace SemistableCompatibility
namespace ComponentDataExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure SwissCheeseData {E₂ : PadicCoeffField p} {m F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ} (d : Par E₂ m F N₀) {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) where
  M : ℕ
  Mv : ℕ
  zl : Fin m → OE E₂
  zv : OE E₂
  W : Fin m → A
  Wv : A
  κ : Fin m → OE E₂
  κs : Fin m → OE E₂
  hh : ℕ
  hh₂ : ℕ
  hzl : ∀ i, (zl i : Qp p) = (p : Qp p) ^ M * (1 / (1 - d.y i))
  hzv : (zv : Qp p) = (p : Qp p) ^ Mv * (1 / (1 - d.v))
  hW : ∀ i, W i * lf S₂ M zl i = (p : A) ^ (Nc + M)
  hWv : Wv * ((p : A) ^ Mv * S₂.s - S₂.o zv) = (p : A) ^ (Nc + Mv)
  hκ : ∀ i, (κ i : Qp p) = (p : Qp p) ^ hh * (d.x i * ((d.y i - 1) / (p : Qp p) ^ M) ^ m /
      (d.u * ∏ j, ((d.y j - 1) / (p : Qp p) ^ M)))
  hκs : ∀ i, κ i * κs i = (p : OE E₂) ^ (hh + hh₂)
  hκp : ∏ j, κ j = (p : OE E₂) ^ (hh * m)
  stepκ : ∀ i j, N₀ i j ≠ 0 → κ j = (p : OE E₂) ^ F * κ i
  level_eq_of_ne_zero : ∀ i j, N₀ i j ≠ 0 → zl j = zl i

theorem nonempty_Cd {E₂ : PadicCoeffField p} {m F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ} (d : Par E₂ m F N₀) {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ)
    (hch : ∀ z : Qp p, (z = 1 / (1 - d.v) ∨ ∃ i, z = 1 / (1 - d.y i)) → ∀ (M : ℕ) (z' : OE E₂),
      (z' : Qp p) = (p : Qp p) ^ M * z → ∃ w : A, w * ((p : A) ^ M * S₂.s - S₂.o z') = (p : A) ^ (Nc + M)) :
    Nonempty (SwissCheeseData d S₂ Nc) := by
  classical
  have pne := p_ne (p := p)
  have i1 : ∀ i, 1 / (1 - d.y i) ∈ E₂ := fun i => div_mem (one_mem _) (sub_mem (one_mem _) (d.iy i))
  have i1v : 1 / (1 - d.v) ∈ E₂ := div_mem (one_mem _) (sub_mem (one_mem _) d.iv)
  obtain ⟨M, hM⟩ := ex_scale_fin (fun i : Fin m => 1 / (1 - d.y i))
  obtain ⟨Mv, hMv⟩ := ex_scale (1 / (1 - d.v))
  let zl : Fin m → OE E₂ := fun i => liftToRingOfIntegers E₂ _ (mul_mem (pow_mem (p_mem E₂) M) (i1 i)) (hM i)
  let zv : OE E₂ := liftToRingOfIntegers E₂ _ (mul_mem (pow_mem (p_mem E₂) Mv) i1v) (hMv Mv le_rfl)
  have hW0 : ∀ i, ∃ w : A, w * lf S₂ M zl i = (p : A) ^ (Nc + M) := fun i =>
    hch _ (Or.inr ⟨i, rfl⟩) M (zl i) rfl
  choose W hW using hW0
  obtain ⟨Wv, hWv⟩ := hch _ (Or.inl rfl) Mv zv rfl
  let r : Fin m → Qp p := fun i => (d.y i - 1) / (p : Qp p) ^ M
  have r0 : ∀ i, r i ≠ 0 := fun i => div_ne_zero (sub_ne_zero.2 (d.y1 i)) (pow_ne_zero _ pne)
  have ir : ∀ i, r i ∈ E₂ := fun i => div_mem (sub_mem (d.iy i) (one_mem _)) (pow_mem (p_mem E₂) _)
  let K : Fin m → Qp p := fun i => d.x i * r i ^ m / (d.u * ∏ j, r j)
  have iK : ∀ i, K i ∈ E₂ := fun i => div_mem (mul_mem (d.ix i) (pow_mem (ir i) _))
    (mul_mem d.iu (prod_mem fun j _ => ir j))
  have hR : ∏ j, r j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => r0 j
  have K0 : ∀ i, K i ≠ 0 := fun i => div_ne_zero (mul_ne_zero (d.x0 i) (pow_ne_zero _ (r0 i)))
    (mul_ne_zero d.u0 hR)
  obtain ⟨hh, hh₂, κ, κs, hκ, hκs⟩ := ex_kappa E₂ K iK K0
  have hK1 : ∏ i, K i = 1 := by
    simp only [K]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, d.hu, ← mul_pow]
    exact div_self (pow_ne_zero _ (mul_ne_zero d.u0 hR))
  refine ⟨⟨M, Mv, zl, zv, W, Wv, κ, κs, hh, hh₂, fun i => rfl, rfl, hW, hWv, hκ, hκs, ?_, ?_, ?_⟩⟩
  · apply Subtype.ext
    push_cast
    simp only [hκ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK1, mul_one,
      pow_mul]
  · intro i j hij
    obtain ⟨hx, hy⟩ := d.step i j hij
    apply Subtype.ext
    push_cast
    rw [hκ, hκ]
    simp only [K, r, hx, hy]
    ring
  · intro i j hij
    obtain ⟨_, hy⟩ := d.step i j hij
    apply Subtype.ext
    simp only [zl, liftToRingOfIntegers, hy]
end
end ComponentDataExistence
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence

namespace SemistableCompatibility
namespace ParameterPointValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {m F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ} (d : Par E₂ m F N₀) {A : Type} [CommRing A]
  [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc)
abbrev nuQ (i : ℕ) : A := nuF S₂ q.M q.zl q.κ (q.hh + q.hh₂) Nc i
abbrev auxNatConstant : ℕ := q.hh + m * (Nc + q.M)
abbrev kQ' : ℕ := q.hh + q.hh₂ + m * (Nc + q.M)
abbrev alphaSequence (g : ℕ) : ℕ → A := alF (p : A) g (auxNatConstant d S₂ Nc q) (nuQ d S₂ Nc q) (nu2 q.W)
abbrev beQ (g : ℕ) : ℕ → A := betaProduct (p : A) g (kQ' d S₂ Nc q) (nuStar S₂ q.κs q.W) (nu1 S₂ q.M q.zl q.hh)
def uQ : Matrix (Fin m) (Fin m) A :=
  1 + (p : A) • ((1 - S₂.s) • (integralDivP d.η d.iη d.nη).map S₂.o + S₂.s • (integralDivP d.η' d.iη' d.nη').map S₂.o)

theorem h1Q : nu1 S₂ q.M q.zl q.hh * nu2 q.W = (p : A) ^ auxNatConstant d S₂ Nc q := nu1_mul_nu2 S₂ q.M q.zl q.W q.hh Nc q.hW
theorem h2Q : ∀ j, nuQ d S₂ Nc q j * nuStar S₂ q.κs q.W j = (p : A) ^ kQ' d S₂ Nc q :=
  nu_mul_nuStar_eq_prime_pow S₂ q.M q.zl q.κ q.κs q.W (q.hh + q.hh₂) Nc q.hW q.hκs

theorem ab_succ (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (i : ℕ) (hi : i < m) :
    alphaSequence d S₂ Nc q g (i + 1) * beQ d S₂ Nc q g i = (p : A) ^ (2 * g - auxNatConstant d S₂ Nc q) * (nuQ d S₂ Nc q i * nu2 q.W) :=
  alF_succ_mul_betaProduct _ m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg i hi

theorem p_dvd_uQ_sub_one (i j : Fin m) : (p : A) ∣ (uQ d S₂ - 1) i j :=
  ⟨((1 - S₂.s) • (integralDivP d.η d.iη d.nη).map S₂.o + S₂.s • (integralDivP d.η' d.iη' d.nη').map S₂.o) i j,
    by simp only [uQ, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

theorem uQ_mul_comm_map_intCast : uQ d S₂ * N₀.map (Int.castRingHom A) = N₀.map (Int.castRingHom A) * uQ d S₂ := by
  have e1 : ∀ (η : Matrix (Fin m) (Fin m) (OE E₂)), η * N₀.map (Int.castRingHom _) = N₀.map (Int.castRingHom _) * η →
      η.map S₂.o * N₀.map (Int.castRingHom A) = N₀.map (Int.castRingHom A) * η.map S₂.o := fun η hη => by
    have := congrArg (fun M => M.map S₂.o.toRingHom) hη
    simp only [Matrix.map_mul] at this
    have hN : (N₀.map (Int.castRingHom (OE E₂))).map S₂.o.toRingHom = N₀.map (Int.castRingHom A) := by ext; simp
    rw [hN] at this
    exact this
  have c1 := e1 _ (integralDivP_comm N₀ d.η d.iη d.nη d.cη)
  have c2 := e1 _ (integralDivP_comm N₀ d.η' d.iη' d.nη' d.cη')
  have hX : ((1 - S₂.s) • (integralDivP d.η d.iη d.nη).map S₂.o + S₂.s • (integralDivP d.η' d.iη' d.nη').map S₂.o) *
      N₀.map (Int.castRingHom A) = N₀.map (Int.castRingHom A) *
      ((1 - S₂.s) • (integralDivP d.η d.iη d.nη).map S₂.o + S₂.s • (integralDivP d.η' d.iη' d.nη').map S₂.o) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, c1, c2]
  simp only [uQ]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hX]

theorem diag_step (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (i j : Fin m) (hij : N₀ i j ≠ 0) :
    alphaSequence d S₂ Nc q g (j.val + 1) * beQ d S₂ Nc q g j.val =
      (p : A) ^ F * (alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) := by
  rw [ab_succ d S₂ Nc q g hg j.val j.2, ab_succ d S₂ Nc q g hg i.val i.2]
  have := nu_step S₂ q.M q.zl q.κ (q.hh + q.hh₂) Nc i j F (q.stepκ i j hij) (q.level_eq_of_ne_zero i j hij)
  simp only [nuQ] at this ⊢
  rw [this]; ring

theorem smul_cancel (htf : ∀ z : A, (p : A) * z = 0 → z = 0) (n : ℕ) {X Y : Matrix (Fin m) (Fin m) A}
    (h : (p : A) ^ n • X = (p : A) ^ n • Y) : X = Y := by
  have key : ∀ (n : ℕ) (z : A), (p : A) ^ n * z = 0 → z = 0 := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih => intro z hz; exact ih z (htf _ (by rw [← mul_assoc, ← pow_succ']; exact hz))
  ext i j
  have e : (p : A) ^ n * (X i j - Y i j) = 0 := by
    have := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [mul_sub, this, sub_self]
  exact sub_eq_zero.1 (key n _ e)

theorem monodromy_mul_eq_prime_pow_smul_mul (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (P : Matrix (Fin m) (Fin m) A) (c : ℕ)
    (hprd : (p : A) ^ (2 * g) • P = (p : A) ^ c • (Matrix.diagonal (fun i : Fin m =>
      alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) * uQ d S₂))
    (htf : ∀ z : A, (p : A) * z = 0 → z = 0) :
    N₀.map (Int.castRingHom A) * P = (p : A) ^ F • (P * N₀.map (Int.castRingHom A)) := by
  have hD := mul_diag (N₀.map (Int.castRingHom A)) (fun i : Fin m =>
      alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) ((p : A) ^ F) (fun i j hij => diag_step d S₂ Nc q g hg i j
        (fun h0 => hij (by simp [h0])))
  apply smul_cancel htf (2 * g)
  set N := N₀.map (Int.castRingHom A)
  set D := Matrix.diagonal (fun i : Fin m => alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val)
  calc (p : A) ^ (2 * g) • (N * P) = N * ((p : A) ^ (2 * g) • P) := (Matrix.mul_smul _ _ _).symm
    _ = (p : A) ^ c • ((N * D) * uQ d S₂) := by rw [hprd, Matrix.mul_smul, mul_assoc]
    _ = (p : A) ^ c • ((p : A) ^ F • (D * (uQ d S₂ * N))) := by
        rw [hD, Matrix.smul_mul, mul_assoc, uQ_mul_comm_map_intCast d S₂]
    _ = (p : A) ^ F • (((p : A) ^ c • (D * uQ d S₂)) * N) := by
        rw [smul_comm, Matrix.smul_mul, mul_assoc]
    _ = (p : A) ^ (2 * g) • ((p : A) ^ F • (P * N)) := by
        rw [← hprd, Matrix.smul_mul, smul_comm]

theorem val_pt {E₁ : PadicCoeffField p} (h₁₂ : E₁ ≤ E₂) (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (x : S₂.X) (s0 : Qp p)
    (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) (hs0 : ∀ j, 1 + s0 * (d.y j - 1) ≠ 0) (i : Fin m) :
    ((toPointField (resDom h₁₂ S₂) x (alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) : S₂.fld x) : Qp p) =
      (p : Qp p) ^ (2 * g) * (d.x i * (1 + s0 * (d.y i - 1)) ^ m / (d.u * ∏ j, (1 + s0 * (d.y j - 1)))) := by
  rw [ab_succ d S₂ Nc q g hg i.val i.2]
  have hv := nu_val S₂ x s0 hs q.M Nc q.hh (q.hh + q.hh₂) d.y d.x d.u d.y1 d.u0 hs0 q.zl q.hzl q.κ q.hκ q.W q.hW i
  change ((S₂.pt x ((p : A) ^ (2 * g - auxNatConstant d S₂ Nc q) * (nuQ d S₂ Nc q i * nu2 q.W)) : OE (S₂.fld x)) : Qp p) = _
  rw [map_mul, map_pow, map_natCast]
  push_cast
  rw [hv, ← mul_assoc, ← pow_add]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h0 => by subst h0; exact i.elim0)
  have hk : auxNatConstant d S₂ Nc q ≤ m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hm1)
  congr 2
  simp only [auxNatConstant, kQ'] at hg hk ⊢
  omega

theorem map_uQ_at_point {E₁ : PadicCoeffField p} (h₁₂ : E₁ ≤ E₂) (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) :
    ((uQ d S₂).map (toPointField (resDom h₁₂ S₂) x)).map (algebraMap (S₂.fld x) (Qp p)) =
      1 + (1 - s0) • d.η + s0 • d.η' := by
  have hv : ∀ a, ((S₂.pt x (S₂.o a) : OE (S₂.fld x)) : Qp p) = (a : Qp p) := fun a => by
    rw [← AlgHom.comp_apply, S₂.pt_o]; rfl
  have e1 : ∀ a b : Qp p, (p : Qp p) * ((1 - s0) * (a / p) + s0 * (b / p)) = (1 - s0) * a + s0 * b :=
    fun a b => by have := p_ne (p := p); field_simp
  ext i j
  change ((S₂.pt x (uQ d S₂ i j) : OE (S₂.fld x)) : Qp p) = _
  by_cases hij : i = j
  · subst hij
    simp only [uQ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add,
      map_mul, map_sub, map_one, map_natCast]
    push_cast
    rw [hs, hv, hv, integralDivP_val, integralDivP_val, e1]
    ring
  · simp only [uQ, Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_add, map_mul, map_sub, map_one, map_zero, map_natCast]
    push_cast
    rw [hs, hv, hv, integralDivP_val, integralDivP_val, e1]
    ring
end
end
end ParameterPointValues
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues

namespace SemistableCompatibility
namespace FrobeniusTypeParts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {m F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ} (d : Par E₂ m F N₀)
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc)

def eQ : E₂ := ⟨d.c * ((d.v - 1) / (p : Qp p) ^ q.Mv) ^ m,
  mul_mem d.ic (pow_mem (div_mem (sub_mem d.iv (one_mem _)) (pow_mem (p_mem E₂) _)) _)⟩

theorem eQ_ne : eQ d S₂ Nc q ≠ 0 := fun h0 => by
  have := congrArg (fun z : E₂ => (z : Qp p)) h0
  simp only [eQ, ZeroMemClass.coe_zero] at this
  exact mul_ne_zero d.c0 (pow_ne_zero _ (div_ne_zero (sub_ne_zero.2 d.v1) (pow_ne_zero _ p_ne))) this

def monodromyComponentZero : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A) := monodromyScalar S₂ (m := m) q.Mv q.zv (eQ d S₂ Nc q) • N₀.map (Int.castRingHom _)

theorem frobeniusFixed_monodromyComponentZero : InC (monodromyComponentZero d S₂ Nc q) := fun i j => by
  simp only [monodromyComponentZero, Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul]
  exact Subring.mul_mem _ (monodromyScalar_mem S₂ _ _ _) (intCast_mem _ _)

theorem lam_pt (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) :
    ∃ l : S₂.fld x, (l : Qp p) = d.c * (1 + s0 * (d.v - 1)) ^ m ∧
      (mx (S₂.pt x)).B (monodromyScalar S₂ (m := m) q.Mv q.zv (eQ d S₂ Nc q)) = ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x))) l := by
  obtain ⟨l, hl, hl'⟩ := monodromyScalar_at_point S₂ (m := m) x s0 hs q.Mv q.zv (eQ d S₂ Nc q)
  refine ⟨l, ?_, hl'⟩
  rw [hl, q.hzv]
  simp only [eQ]
  rw [mul_assoc, ← mul_pow, key_Y _ _ _ (pow_ne_zero _ p_ne) d.v1]
end

section fam
variable {E E₁ E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] [FiniteDimensional ℚ_[p] E₂] (h : E ≤ E₁) (h₁₂ : E₁ ≤ E₂)
  {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E₁)} (hε : Eps E₁ F ε) {m : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ}
  (d : Par E₂ m F N₀) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc) (g : ℕ)
  (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (F' : ℕ) (hF : F = 2 * F')
  (a b : ZMod F → Matrix (Fin m) (Fin m) A) (kB : ℕ) (hab : ∀ ψ, a ψ * b ψ = (p : A) ^ kB • 1)
  (hprd : (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m =>
        alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) * uQ d S₂))

theorem pa_componentGL : pa (fun ψ => (componentGL a b kB hab ψ).val) F =
    (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod.map (aB A) := by
  rw [pa_period_eq_prod_ofFn, ← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]; rfl

include hg hprd in
theorem phi_part : monodromyComponentZero d S₂ Nc q * pa (fun ψ => (componentGL a b kB hab ψ).val) F =
    (p : BmaxPlusWithCoefficients p A) ^ F • (pa (fun ψ => (componentGL a b kB hab ψ).val) F * monodromyComponentZero d S₂ Nc q) := by
  have hA := monodromy_mul_eq_prime_pow_smul_mul d S₂ Nc q g hg _ _ hprd S₂.coef.1
  rw [pa_componentGL]
  have h2 := congrArg (fun M => M.map (aB (p := p) A)) hA
  simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_natCast] at h2
  have hN : (N₀.map (Int.castRingHom A)).map (aB (p := p) A) = N₀.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) := by ext; simp
  rw [hN] at h2
  simp only [monodromyComponentZero, Matrix.smul_mul, Matrix.mul_smul, h2, smul_comm (monodromyScalar S₂ (m := m) q.Mv q.zv (eQ d S₂ Nc q))]

include hε in
theorem monodromyType_part (J : Matrix (Fin m) (Fin m) ℤ) (lev : Fin m → ℕ) (hlev : ∀ i j, N₀ i j ≠ 0 → lev j = lev i + 1)
    (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (ao : ZMod F → GL (Fin m) E₁)
    (no : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hN : N.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (no ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁)))))
    (hr : ∀ ψ, no ψ * (ao ψ).val = (p : E₁) • ((ao ψ).val * no (ψ - 1))) (hty : TyN J N)
    (Y : GL (Fin m) (Qp p)) (iY : ∀ i j, Y.val i j ∈ E₂) (iYi : ∀ i j, (Y⁻¹).val i j ∈ E₂)
    (hNY : (no 0).map (algebraMap E₁ (Qp p)) * Y.val = Y.val * (d.c • N₀.map (Int.castRingHom (Qp p))))
    (hphi : monodromyComponentZero d S₂ Nc q * pa (fun ψ => (componentGL a b kB hab ψ).val) F =
      (p : BmaxPlusWithCoefficients p A) ^ F • (pa (fun ψ => (componentGL a b kB hab ψ).val) F * monodromyComponentZero d S₂ Nc q)) :
    TyN J (ncF (S₂.o.comp (inc h₁₂)) ε (componentGL a b kB hab) (monodromyComponentZero d S₂ Nc q)) := by
  let o₁ := S₂.o.comp (inc h₁₂)
  let ι₁ := ιo (p := p) o₁
  let ιA := ιo (p := p) S₂.o
  have hι : ∀ z : E₁, ι₁ z = ιA (IntermediateField.inclusion h₁₂ z) := fun z =>
    (ιo_inc h₁₂ o₁ S₂.o (fun _ => rfl) z).symm
  let at' : ZMod F → GL (Fin m) (BmaxPlusWithCoefficients p A) := fun ψ => Units.map (ι₁.mapMatrix : _ →+* _).toMonoidHom (ao ψ)
  let ñ : ZMod F → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A) := fun ψ => (no ψ).map ι₁
  have hñ : ∀ ψ, ñ ψ * (at' ψ).val = (p : BmaxPlusWithCoefficients p A) • ((at' ψ).val * ñ (ψ - 1)) := fun ψ => by
    have := congrArg (fun M => M.map ι₁) (hr ψ)
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul ι₁), map_natCast] at this
    exact this
  have hJt : TyN J (cs (eB ε o₁) ñ) := by
    rw [← dec_ring h o₁ N no hN]
    obtain ⟨u, hu⟩ := hty
    refine ⟨Units.map ((mx (o₁.comp (inc h))).B.mapMatrix : _ →+* _).toMonoidHom u, ?_⟩
    have := congrArg (fun M => M.map (mx (o₁.comp (inc h))).B) hu
    simp only [Matrix.map_mul] at this
    have hJ : (J.map (Int.castRingHom (BmaxPlusWithCoefficients p (OE E)))).map (mx (o₁.comp (inc h))).B = J.map (Int.castRingHom _) := by
      ext; simp
    rw [hJ] at this
    exact this
  let Yl := liftGLToSubfield E₂ Y iY iYi
  let YB : GL (Fin m) (BmaxPlusWithCoefficients p A) := Units.map (ιA.mapMatrix : _ →+* _).toMonoidHom Yl
  let er : E₂ := ⟨((d.v - 1) / (p : Qp p) ^ q.Mv) ^ m, pow_mem (div_mem (sub_mem d.iv (one_mem _))
    (pow_mem (p_mem E₂) _)) _⟩
  have er0 : er ≠ 0 := fun h0 => by
    have := congrArg (fun z : E₂ => (z : Qp p)) h0
    simp only [er, ZeroMemClass.coe_zero] at this
    exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.2 d.v1) (pow_ne_zero _ p_ne)) this
  let cE : E₂ := ⟨d.c, d.ic⟩
  have hμ := isUnit_monodromyScalar S₂ (m := m) q.Mv Nc q.zv er er0 q.Wv q.hWv
  let μu := hμ.unit
  have hlam : monodromyScalar S₂ (m := m) q.Mv q.zv (eQ d S₂ Nc q) = ιA cE * μu.val := by
    simp only [μu, IsUnit.unit_spec, monodromyScalar]
    rw [← mul_assoc, ← map_mul]
    rfl
  let Dm : GL (Fin m) (BmaxPlusWithCoefficients p A) := ⟨Matrix.diagonal (fun i => ((μu⁻¹ ^ lev i : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A)),
    Matrix.diagonal (fun i => ((μu ^ lev i : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]⟩
  have hYl : ((no 0).map (IntermediateField.inclusion h₁₂)) * Yl.val = Yl.val * (cE • N₀.map (Int.castRingHom E₂)) := by
    apply map_inj E₂
    rw [Matrix.map_mul, Matrix.map_mul, liftGLToSubfield_map, Matrix.map_smul' _ _ _ (map_mul _)]
    convert hNY using 2
    · ext; rfl
    · ext; simp [cE]
  have h0 : ñ 0 * YB.val = YB.val * (ιA cE • N₀.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) := by
    have := congrArg (fun M => M.map ιA) hYl
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul ιA)] at this
    have eY : YB.val = Yl.val.map ιA := rfl
    have eN : ñ 0 = ((no 0).map (IntermediateField.inclusion h₁₂)).map ιA := by ext i j; simp [ñ, hι]
    have eC : (N₀.map (Int.castRingHom E₂)).map ιA = N₀.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) := by ext; simp
    rw [eY, eN, ← eC]; exact this
  have hV : monodromyComponentZero d S₂ Nc q = (Dm * YB⁻¹).val * ñ 0 * ((Dm * YB⁻¹)⁻¹).val := by
    have e1 : (YB⁻¹).val * ñ 0 * YB.val = ιA cE • N₀.map (Int.castRingHom (BmaxPlusWithCoefficients p A)) := by
      rw [mul_assoc, h0, ← mul_assoc]; simp
    have e2 := lev_conj (N₀.map (Int.castRingHom (BmaxPlusWithCoefficients p A))) lev μu (fun i j hij => hlev i j (fun h0 => hij (by simp [h0])))
    rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    calc monodromyComponentZero d S₂ Nc q = Dm.val * ((YB⁻¹).val * ñ 0 * YB.val) * (Dm⁻¹).val := by
          rw [e1, Matrix.mul_smul, Matrix.smul_mul]
          change _ = ιA cE • (Matrix.diagonal _ * _ * Matrix.diagonal _)
          rw [e2, smul_smul, ← hlam]; rfl
      _ = _ := by simp only [mul_assoc]
  exact monodromyOfComponents_hasType o₁ hε (componentGL a b kB hab) at' (monodromyComponentZero d S₂ Nc q) (Dm * YB⁻¹) ñ J hphi hñ hV hJt
end fam
end
end FrobeniusTypeParts
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ParameterCommutingUnits

namespace SemistableCompatibility
namespace IdempotentComponentConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cons_q {m : ℕ} (P Φ Y Yi D Uq : Matrix (Fin m) (Fin m) (Qp p)) (t s k : Qp p) (hYi : Yi * Y = 1)
    (hYi' : Y * Yi = 1) (hP : P = t • (s • D * Uq)) (hΦ : Φ * Y = Y * (D * Uq)) (hk : k = t * s) :
    P * Yi = Yi * (k • Φ) := by
  have e : Yi * Φ = D * Uq * Yi := by
    calc Yi * Φ = Yi * (Φ * Y) * Yi := by rw [mul_assoc, mul_assoc, hYi', mul_one]
      _ = D * Uq * Yi := by rw [hΦ, ← mul_assoc, hYi, one_mul]
  rw [Matrix.mul_smul, e, hP, hk]
  simp only [Matrix.smul_mul, smul_smul]

theorem conj_q {m : ℕ} (n Y Yi N : Matrix (Fin m) (Fin m) (Qp p)) (hYi : Yi * Y = 1) (hYi' : Y * Yi = 1)
    (h : n * Y = Y * N) : Yi * n = N * Yi := by
  calc Yi * n = Yi * (n * Y) * Yi := by rw [mul_assoc, mul_assoc, hYi', mul_one]
    _ = N * Yi := by rw [h, ← mul_assoc, hYi, one_mul]

section fld
variable {E₁ L : PadicCoeffField p} (hle : E₁ ≤ L) {m F : ℕ}

theorem inv_map (c0 : GL (Fin m) L) :
    c0.val.map (algebraMap L (Qp p)) * (c0⁻¹).val.map (algebraMap L (Qp p)) = 1 ∧
      (c0⁻¹).val.map (algebraMap L (Qp p)) * c0.val.map (algebraMap L (Qp p)) = 1 :=
  ⟨by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem changeOfBasis_mul_monodromy_eq (c0 : GL (Fin m) L) (n0 : Matrix (Fin m) (Fin m) E₁) (nL0 : Matrix (Fin m) (Fin m) L)
    (hn : nL0 = n0.map (IntermediateField.inclusion hle)) (N₀ : Matrix (Fin m) (Fin m) ℤ) (cL : L)
    (hNY : n0.map (algebraMap E₁ (Qp p)) * ((c0⁻¹).val.map (algebraMap L (Qp p))) =
      ((c0⁻¹).val.map (algebraMap L (Qp p))) * ((cL : Qp p) • N₀.map (Int.castRingHom (Qp p)))) :
    c0.val * nL0 = (cL • N₀.map (Int.castRingHom L)) * c0.val := by
  subst hn
  apply map_inj L
  have e2 : (cL • N₀.map (Int.castRingHom L)).map (algebraMap L (Qp p)) =
      (cL : Qp p) • N₀.map (Int.castRingHom (Qp p)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast, map_intCast]
    rfl
  have e3 : (n0.map (IntermediateField.inclusion hle)).map (algebraMap L (Qp p)) = n0.map (algebraMap E₁ (Qp p)) := by
    ext; rfl
  rw [Matrix.map_mul, Matrix.map_mul, e3, e2]
  exact conj_q _ _ _ _ (inv_map c0).1 (inv_map c0).2 hNY

variable [NeZero F]
theorem mul_changeOfBasis_eq_smul_cyclicProduct (P : Matrix (Fin m) (Fin m) L) (ax : ZMod F → GL (Fin m) E₁) (aL : ZMod F → GL (Fin m) L)
    (haL : ∀ ψ, (aL ψ).val = (ax ψ).val.map (IntermediateField.inclusion hle)) (c0 : GL (Fin m) L)
    (D Uq : Matrix (Fin m) (Fin m) (Qp p)) (t σ : Qp p) (X : Fin m → Qp p)
    (hp : P.map (algebraMap L (Qp p)) = t • (Matrix.diagonal X * Uq)) (hXD : Matrix.diagonal X = σ • D)
    (hΦx : (pa (fun ψ => (ax ψ).val) F).map (algebraMap E₁ (Qp p)) * ((c0⁻¹).val.map (algebraMap L (Qp p))) =
      ((c0⁻¹).val.map (algebraMap L (Qp p))) * (D * Uq))
    (k0 : L) (hk : (k0 : Qp p) ^ F = t * σ) :
    P * c0.val = c0.val * (k0 ^ F • pa (fun ψ => (aL ψ).val) F) := by
  apply map_inj L
  have e1 : (pa (fun ψ => (aL ψ).val) F).map (algebraMap L (Qp p)) =
      (pa (fun ψ => (ax ψ).val) F).map (algebraMap E₁ (Qp p)) := by
    rw [cyclicProduct_map, cyclicProduct_map]; simp only [haL]; rfl
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), e1, map_pow]
  exact cons_q _ _ _ _ D Uq _ σ _ (inv_map c0).1 (inv_map c0).2 (by rw [hp, hXD]) hΦx hk
end fld

variable {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] (h : E ≤ E₁) {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E₁)}
  (hε : Eps E₁ F ε) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E₁ A) {m : ℕ} (F' g : ℕ) (hF : F = 2 * F')
  (a b : ZMod F → Matrix (Fin m) (Fin m) A) (kB : ℕ) (hab : ∀ ψ, a ψ * b ψ = (p : A) ^ kB • 1)
  (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A)
  (hprd : (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m => α (i.val + 1) * β i.val) * U))
include hε hF hprd

omit hF hprd hε in
theorem e1_lem (x : S.X) (X₀ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (ax : ZMod F → GL (Fin m) E₁)
    (hAx : X₀.val.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (ax ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE E₁))))) :
    X₀.val.map (mx (inc (h.trans (S.le x)))).B = cs (eB ε (inc (S.le x)))
      (fun ψ => (glMapA (IntermediateField.inclusion (S.le x)) (ax ψ)).val.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))) :=
  dec_fld h (S.le x) X₀.val (fun ψ => (ax ψ).val) hAx

set_option maxHeartbeats 800000 in
theorem iso_end (x : S.X) (X : Fin m → Qp p)
    (hX : ∀ i : Fin m, ((toPointField S x (α (i.val + 1) * β i.val) : S.fld x) : Qp p) = (p : Qp p) ^ (2 * g) * X i)
    (Uq : Matrix (Fin m) (Fin m) (Qp p)) (hU : (U.map (toPointField S x)).map (algebraMap (S.fld x) (Qp p)) = Uq)
    (N₀ : Matrix (Fin m) (Fin m) ℤ) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (cL : S.fld x)
    (hN0 : N0.map (mx (S.pt x)).B = (cL • N₀.map (Int.castRingHom (S.fld x))).map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))))
    (X₀ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (Nx : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (ax : ZMod F → GL (Fin m) E₁) (nx : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hAx : X₀.val.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (ax ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE E₁)))))
    (hNx : Nx.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (nx ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁)))))
    (hrx : ∀ ψ, nx ψ * (ax ψ).val = (p : E₁) • ((ax ψ).val * nx (ψ - 1)))
    (c0 : GL (Fin m) (S.fld x)) (D : Matrix (Fin m) (Fin m) (Qp p)) (σ : Qp p)
    (hΦx : (pa (fun ψ => (ax ψ).val) F).map (algebraMap E₁ (Qp p)) * ((c0⁻¹).val.map (algebraMap (S.fld x) (Qp p))) =
      ((c0⁻¹).val.map (algebraMap (S.fld x) (Qp p))) * (D * Uq))
    (hXD : Matrix.diagonal X = σ • D)
    (hNYx : (nx 0).map (algebraMap E₁ (Qp p)) * ((c0⁻¹).val.map (algebraMap (S.fld x) (Qp p))) =
      ((c0⁻¹).val.map (algebraMap (S.fld x) (Qp p))) * ((cL : Qp p) • N₀.map (Int.castRingHom (Qp p))))
    (k0 : S.fld x) (hk0 : k0 ≠ 0) (hk : (k0 : Qp p) ^ F = (p : Qp p) ^ ((m - 1) * g * F) * σ) :
    IsSmoothlyIsomorphicPhiN ((cs (eB ε S.o) (fun ψ => (componentGL a b kB hab ψ).val)).map (mx (S.pt x)).B)
        ((ncF S.o ε (componentGL a b kB hab) N0).map (mx (S.pt x)).B)
        (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))) k0 • X₀.val.map (mx (inc (h.trans (S.le x)))).B)
        (Nx.map (mx (inc (h.trans (S.le x)))).B) := by
  let aL : ZMod F → GL (Fin m) (S.fld x) := fun ψ => glMapA (IntermediateField.inclusion (S.le x)) (ax ψ)
  let nL : ZMod F → Matrix (Fin m) (Fin m) (S.fld x) := fun ψ => (nx ψ).map (IntermediateField.inclusion (S.le x))
  have haL : ∀ ψ, (aL ψ).val = (ax ψ).val.map (IntermediateField.inclusion (S.le x)) := fun ψ => rfl
  have hnL : ∀ ψ, nL ψ * (aL ψ).val = (p : S.fld x) • ((aL ψ).val * nL (ψ - 1)) := fun ψ => by
    have := congrArg (fun M => M.map (IntermediateField.inclusion (S.le x))) (hrx ψ)
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul (IntermediateField.inclusion (S.le x))),
      map_natCast] at this
    exact this
  have hp := phi_pt S x F' g hF a b kB hab α β U hprd X hX Uq hU
  have hcons := mul_changeOfBasis_eq_smul_cyclicProduct (S.le x) _ ax aL haL c0 D Uq _ σ X hp hXD hΦx k0 hk
  have hN := changeOfBasis_mul_monodromy_eq (S.le x) c0 (nx 0) (nL 0) rfl N₀ cL hNYx
  have e1 := e1_lem h S x X₀ ax hAx
  have e2 : Nx.map (mx (inc (h.trans (S.le x)))).B = cs (eB ε (inc (S.le x)))
      (fun ψ => (nL ψ).map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))) := dec_fld h (S.le x) Nx nx hNx
  exact iso_x S a b kB hab hε x N0 _ hN0 aL nL hnL k0 hk0 c0 hcons hN _ _ e1 e2
end
end IdempotentComponentConjugation
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace T
variable (p)
def TriOne : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (J : Matrix (Fin m) (Fin m) ℤ)
  (A₀ A₁ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N N' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))), m = 1 → 0 < m → IsNilpotent J →
  IsSmoothMatrix A₀.val → IsSmoothMatrix A₁.val → IsSmoothMatrix N → IsSmoothMatrix N' →
  N * A₀.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A₀.val * N.map (fB _)) →
  N' * A₁.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A₁.val * N'.map (fB _)) → TyN J N → TyN J N' →
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (le : E ≤ E') (A : Type) (_ : CommRing A)
    (_ : Algebra ℤ_[p] A) (S : Dom E' A) (G₀ : ℕ), ∀ G, G₀ ≤ G → Even G →
    ∃ (lam : Sg E' → Fin m → ℕ) (δ : Dat lam S.o) (NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
      (k₀ : BmaxPlusWithCoefficients p (OE (S.fld S.x0))) (k₁ : BmaxPlusWithCoefficients p (OE (S.fld S.x1))),
      (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧
      IsMon δ NC ∧ TyN J NC ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S.pt S.x0)).B) (NC.map (mx (S.pt S.x0)).B)
        (k₀ • A₀.val.map (mx (inc (le.trans (S.le S.x0)))).B) (N.map (mx (inc (le.trans (S.le S.x0)))).B) ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S.pt S.x1)).B) (NC.map (mx (S.pt S.x1)).B)
        (k₁ • A₁.val.map (mx (inc (le.trans (S.le S.x1)))).B) (N'.map (mx (inc (le.trans (S.le S.x1)))).B)

set_option maxHeartbeats 1000000 in
def TriCore : Prop := ∀ (E E₁ E₂ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₁] [FiniteDimensional ℚ_[p] E₂] (h : E ≤ E₁)
  (h₁₂ : E₁ ≤ E₂) (F : ℕ) [NeZero F] (F' : ℕ), F = 2 * F' → ∀ (m : ℕ), m ≤ F' + 1 → 2 ≤ m →
  ∀ (ε : ZMod F → AinfWithCoefficients p (OE E₁)), Eps E₁ F ε → ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A)
  (J : Matrix (Fin m) (Fin m) ℤ), IsNilpotent J → ∀ (N₀ : Matrix (Fin m) (Fin m) ℤ) (lev : Fin m → ℕ),
  (∀ i j, N₀ i j ≠ 0 → lev j = lev i + 1) → ∀ (d : ParameterCommutingUnits.Par E₂ m F N₀) (Nc : ℕ) (q : ComponentDataExistence.SwissCheeseData d S₂ Nc)
  (w0 w1 : Qp p), w0 ∈ E₂ → w1 ∈ E₂ → w0 ≠ 0 → w1 ≠ 0 → w0 ^ F = d.u → w1 ^ F = d.u * ∏ i, d.y i →
  ∀ (A₀ A₁ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N N' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
  (ao ao' : ZMod F → GL (Fin m) E₁) (no no' : ZMod F → Matrix (Fin m) (Fin m) E₁),
  A₀.val.map (mx (inc h)).B = IdempotentSumCyclicRecursion.cs (SmoothElementsIdempotents.eB ε (AlgHom.id ℤ_[p] (OE E₁)))
    (fun ψ => (ao ψ).val.map (SmoothElementsIdempotents.ιo (AlgHom.id ℤ_[p] (OE E₁)))) →
  N.map (mx (inc h)).B = IdempotentSumCyclicRecursion.cs (SmoothElementsIdempotents.eB ε (AlgHom.id ℤ_[p] (OE E₁)))
    (fun ψ => (no ψ).map (SmoothElementsIdempotents.ιo (AlgHom.id ℤ_[p] (OE E₁)))) →
  A₁.val.map (mx (inc h)).B = IdempotentSumCyclicRecursion.cs (SmoothElementsIdempotents.eB ε (AlgHom.id ℤ_[p] (OE E₁)))
    (fun ψ => (ao' ψ).val.map (SmoothElementsIdempotents.ιo (AlgHom.id ℤ_[p] (OE E₁)))) →
  N'.map (mx (inc h)).B = IdempotentSumCyclicRecursion.cs (SmoothElementsIdempotents.eB ε (AlgHom.id ℤ_[p] (OE E₁)))
    (fun ψ => (no' ψ).map (SmoothElementsIdempotents.ιo (AlgHom.id ℤ_[p] (OE E₁)))) →
  (∀ ψ, no ψ * (ao ψ).val = (p : E₁) • ((ao ψ).val * no (ψ - 1))) →
  (∀ ψ, no' ψ * (ao' ψ).val = (p : E₁) • ((ao' ψ).val * no' (ψ - 1))) → TyN J N →
  ∀ (Y Y' : GL (Fin m) (Qp p)), (∀ i j, Y.val i j ∈ E₂) → (∀ i j, (Y⁻¹).val i j ∈ E₂) →
  (∀ i j, Y'.val i j ∈ E₂) → (∀ i j, (Y'⁻¹).val i j ∈ E₂) →
  (IdempotentSumCyclicRecursion.pa (fun ψ => (ao ψ).val) F).map (algebraMap E₁ (Qp p)) * Y.val =
    Y.val * (Matrix.diagonal d.x * (1 + d.η)) →
  (no 0).map (algebraMap E₁ (Qp p)) * Y.val = Y.val * (d.c • N₀.map (Int.castRingHom (Qp p))) →
  (IdempotentSumCyclicRecursion.pa (fun ψ => (ao' ψ).val) F).map (algebraMap E₁ (Qp p)) * Y'.val =
    Y'.val * (Matrix.diagonal (fun i => d.x i * d.y i ^ m) * (1 + d.η')) →
  (no' 0).map (algebraMap E₁ (Qp p)) * Y'.val = Y'.val * ((d.c * d.v ^ m) • N₀.map (Int.castRingHom (Qp p))) →
  ∃ G₀ : ℕ, ∀ G, G₀ ≤ G → Even G →
    ∃ (lam : Sg E₁ → Fin m → ℕ) (δ : Dat lam (RootsScalingFieldAdjunction.resDom h₁₂ S₂).o) (NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
      (k₀ : BmaxPlusWithCoefficients p (OE (S₂.fld S₂.x0))) (k₁ : BmaxPlusWithCoefficients p (OE (S₂.fld S₂.x1))),
      (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧
      IsMon δ NC ∧ TyN J NC ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S₂.pt S₂.x0)).B) (NC.map (mx (S₂.pt S₂.x0)).B)
        (k₀ • A₀.val.map (mx (inc (h.trans (h₁₂.trans (S₂.le S₂.x0))))).B)
        (N.map (mx (inc (h.trans (h₁₂.trans (S₂.le S₂.x0))))).B) ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S₂.pt S₂.x1)).B) (NC.map (mx (S₂.pt S₂.x1)).B)
        (k₁ • A₁.val.map (mx (inc (h.trans (h₁₂.trans (S₂.le S₂.x1))))).B)
        (N'.map (mx (inc (h.trans (h₁₂.trans (S₂.le S₂.x1))))).B)
end T
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts SemistableCompatibility.IdempotentComponentConjugation

namespace SemistableCompatibility
namespace ComponentUnitInverse
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem diag_eq {m : ℕ} (x y : Fin m → Qp p) (s0 u : Qp p) :
    Matrix.diagonal (fun i => x i * (1 + s0 * (y i - 1)) ^ m / (u * ∏ j, (1 + s0 * (y j - 1)))) =
      (u * ∏ j, (1 + s0 * (y j - 1)))⁻¹ • Matrix.diagonal (fun i => x i * (1 + s0 * (y i - 1)) ^ m) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [div_eq_mul_inv, mul_comm]
  · simp [hij]

theorem primePowUnit_inv_val {L : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE L →ₐ[ℤ_[p]] A) (k : ℕ) :
    ((GeneralLinearOfMatrix.primePowUnit A k)⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val = ιo o (((p : L) ^ k)⁻¹) := by
  apply Units.inv_eq_of_mul_eq_one_left
  rw [GeneralLinearOfMatrix.primePowUnit_val, ← map_natCast (ιo o) p, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (fun h0 => natCast_prime_ne_zero_in_subfield L (by rw [h0]; rfl))), map_one]

theorem frobeniusFixed_componentGL {E₁ : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E₁ →ₐ[ℤ_[p]] A) {m F : ℕ}
    (a b : ZMod F → Matrix (Fin m) (Fin m) A) (kB : ℕ) (hab : ∀ ψ, a ψ * b ψ = (p : A) ^ kB • 1) (ψ : ZMod F) :
    InC (componentGL a b kB hab ψ).val ∧ InC ((componentGL a b kB hab ψ)⁻¹).val := by
  have e : (componentGL a b kB hab ψ).val = (a ψ).map (aB A) := rfl
  have e' : ((componentGL a b kB hab ψ)⁻¹).val = ((GeneralLinearOfMatrix.primePowUnit A kB)⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val • (b ψ).map (aB A) := rfl
  rw [e, e', primePowUnit_inv_val o kB]
  exact ⟨fun i j => aB_mem _, fun i j => Subring.mul_mem _ (ιo_mem _ _) (aB_mem _)⟩
end
end ComponentUnitInverse
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts SemistableCompatibility.IdempotentComponentConjugation SemistableCompatibility.ComponentUnitInverse

namespace SemistableCompatibility
namespace IdempotentComponentIso
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {E E₁ E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] [FiniteDimensional ℚ_[p] E₂] (h : E ≤ E₁) (h₁₂ : E₁ ≤ E₂)
  {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E₁)} (hε : Eps E₁ F ε) {m : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ}
  (d : Par E₂ m F N₀) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc) (g : ℕ)
  (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (F' : ℕ) (hF : F = 2 * F')
  (a b : ZMod F → Matrix (Fin m) (Fin m) A) (kB : ℕ) (hab : ∀ ψ, a ψ * b ψ = (p : A) ^ kB • 1)
  (hprd : (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m =>
        alphaSequence d S₂ Nc q g (i.val + 1) * beQ d S₂ Nc q g i.val) * uQ d S₂))
include hε hg hF hprd

set_option maxHeartbeats 800000 in
theorem iso_at (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0)
    (hs0 : ∀ j, 1 + s0 * (d.y j - 1) ≠ 0) (X₀ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (Nx : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (ax : ZMod F → GL (Fin m) E₁) (nx : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hAx : X₀.val.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (ax ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE E₁)))))
    (hNx : Nx.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁)))
      (fun ψ => (nx ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁)))))
    (hrx : ∀ ψ, nx ψ * (ax ψ).val = (p : E₁) • ((ax ψ).val * nx (ψ - 1)))
    (Yx : GL (Fin m) (Qp p)) (iY : ∀ i j, Yx.val i j ∈ E₂) (iYi : ∀ i j, (Yx⁻¹).val i j ∈ E₂)
    (hΦx : (pa (fun ψ => (ax ψ).val) F).map (algebraMap E₁ (Qp p)) * Yx.val =
      Yx.val * (Matrix.diagonal (fun i => d.x i * (1 + s0 * (d.y i - 1)) ^ m) * (1 + (1 - s0) • d.η + s0 • d.η')))
    (hNYx : (nx 0).map (algebraMap E₁ (Qp p)) * Yx.val =
      Yx.val * ((d.c * (1 + s0 * (d.v - 1)) ^ m) • N₀.map (Int.castRingHom (Qp p))))
    (wx : Qp p) (iwx : wx ∈ E₂) (wx0 : wx ≠ 0) (hwx : wx ^ F = d.u * ∏ j, (1 + s0 * (d.y j - 1))) :
    ∃ k : BmaxPlusWithCoefficients p (OE (S₂.fld x)),
      IsSmoothlyIsomorphicPhiN ((cs (eB ε (S₂.o.comp (inc h₁₂))) (fun ψ => (componentGL a b kB hab ψ).val)).map (mx (S₂.pt x)).B)
        ((ncF (S₂.o.comp (inc h₁₂)) ε (componentGL a b kB hab) (monodromyComponentZero d S₂ Nc q)).map (mx (S₂.pt x)).B)
        (k • X₀.val.map (mx (inc (h.trans (h₁₂.trans (S₂.le x))))).B)
        (Nx.map (mx (inc (h.trans (h₁₂.trans (S₂.le x))))).B) := by
  obtain ⟨l, hl, hl'⟩ := lam_pt d S₂ Nc q x s0 hs
  have hN0 : (monodromyComponentZero d S₂ Nc q).map (mx (S₂.pt x)).B =
      (l • N₀.map (Int.castRingHom (S₂.fld x))).map (ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x)))) := by
    ext i j
    simp only [monodromyComponentZero, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hl', eq_intCast, map_intCast]
  let c0 : GL (Fin m) (S₂.fld x) := liftGLToSubfield _ Yx⁻¹ (fun i j => S₂.le x (iYi i j))
    (fun i j => by rw [inv_inv]; exact S₂.le x (iY i j))
  have hc0 : (c0⁻¹).val.map (algebraMap (S₂.fld x) (Qp p)) = Yx.val := by
    rw [liftGLToSubfield_inv_map, inv_inv]
  let k0 : S₂.fld x := ⟨(p : Qp p) ^ ((m - 1) * g) / wx, div_mem (pow_mem (p_mem _) _) (S₂.le x iwx)⟩
  have hk0 : k0 ≠ 0 := fun h0 => by
    have := congrArg (fun z : S₂.fld x => (z : Qp p)) h0
    simp only [k0, ZeroMemClass.coe_zero] at this
    exact div_ne_zero (pow_ne_zero _ p_ne) wx0 this
  have hk : (k0 : Qp p) ^ F = (p : Qp p) ^ ((m - 1) * g * F) * (d.u * ∏ j, (1 + s0 * (d.y j - 1)))⁻¹ := by
    show ((p : Qp p) ^ ((m - 1) * g) / wx) ^ F = _
    rw [div_pow, ← pow_mul, hwx, div_eq_mul_inv]
  refine ⟨ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x))) k0, ?_⟩
  exact iso_end (h := h) (hε := hε) (S := resDom h₁₂ S₂) (F' := F') (g := g) (hF := hF) (a := a) (b := b)
    (kB := kB) (hab := hab) (α := alphaSequence d S₂ Nc q g) (β := beQ d S₂ Nc q g) (U := uQ d S₂) (hprd := hprd) x
    (fun i => d.x i * (1 + s0 * (d.y i - 1)) ^ m / (d.u * ∏ j, (1 + s0 * (d.y j - 1))))
    (val_pt d S₂ Nc q h₁₂ g hg x s0 hs hs0) _ (map_uQ_at_point d S₂ h₁₂ x s0 hs) N₀ (monodromyComponentZero d S₂ Nc q) l hN0 X₀ Nx ax nx
    hAx hNx hrx c0 (Matrix.diagonal (fun i => d.x i * (1 + s0 * (d.y i - 1)) ^ m))
    ((d.u * ∏ j, (1 + s0 * (d.y j - 1)))⁻¹) (by rw [hc0]; exact hΦx) (diag_eq d.x d.y s0 d.u)
    (by rw [hc0, hl]; exact hNYx) k0 hk0 hk
end
end IdempotentComponentIso
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix
  SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts SemistableCompatibility.IdempotentComponentConjugation SemistableCompatibility.ComponentUnitInverse SemistableCompatibility.IdempotentComponentIso

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem triCore (hB : T.ExplicitBreuilKisinFargues p) : T.TriCore p := by
  intro E E₁ E₂ _ _ h h₁₂ F _ F' hF m hm hm2 ε hε A _ _ S₂ J hJ N₀ lev hlev d Nc q w0 w1 iw0 iw1 w00 w10 hw0 hw1
    A₀ A₁ N N' ao ao' no no' hA hN hA' hN' hr hr' hty Y Y' iY iYi iY' iYi' hΦ hNY hΦ' hNY'
  refine ⟨2 * (m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) + 1), fun G hG hGe => ?_⟩
  obtain ⟨g, hgG⟩ := hGe
  subst hgG
  have hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g := by omega
  have h1 := h1Q d S₂ Nc q
  have h2 := h2Q d S₂ Nc q
  obtain ⟨lam, δ, a, b, kB, hlam, hA0, hab, hprd⟩ := hB E₁ F F' ε A (S₂.o.comp (inc h₁₂)) m g
    (alphaSequence d S₂ Nc q g) (beQ d S₂ Nc q g) (uQ d S₂) hε S₂.coef hF hm (by omega) (by omega)
    (fun i hi => ⟨alF_mul_betaProduct _ m g _ _ _ _ _ _ h1 h2 hg i hi, dvd_alphaProduct _ m g _ _ _ _ _ _ h1 h2 hg i hi,
      dvd_betaProduct _ m g _ _ _ _ _ _ h1 h2 hg i hi⟩)
    (betaProduct_zero _ m g _ _ _ _ _ _ h1 h2 hg)
    (alphaProduct_top _ m g _ _ _ _ _ _ h1 h2 hg (nu_prod S₂ q.M q.zl q.κ q.hh (q.hh + q.hh₂) Nc q.hκp))
    (p_dvd_uQ_sub_one d S₂)
  have hA0' : δ.A0.val = cs (eB ε (S₂.o.comp (inc h₁₂))) (fun ψ => (componentGL a b kB hab ψ).val) := hA0
  have hphi := phi_part (d := d) (S₂ := S₂) (Nc := Nc) (q := q) (g := g) (hg := hg) (F' := F') (a := a)
    (b := b) (kB := kB) (hab := hab) (hprd := hprd)
  have hty' := monodromyType_part (h := h) (h₁₂ := h₁₂) (hε := hε) (d := d) (S₂ := S₂) (Nc := Nc) (q := q) (a := a) (b := b)
    (kB := kB) (hab := hab) J lev hlev N ao no hN hr hty Y iY iYi hNY hphi
  have hmon := monodromyOfComponents_isMonodromy (S₂.o.comp (inc h₁₂)) hε δ (componentGL a b kB hab) (monodromyComponentZero d S₂ Nc q) J hJ hA0'
    (frobeniusFixed_componentGL S₂.o a b kB hab) (frobeniusFixed_monodromyComponentZero d S₂ Nc q) hphi hty'
  have hs0 : ((S₂.pt S₂.x0 S₂.s : OE (S₂.fld S₂.x0)) : Qp p) = 0 := by rw [S₂.s0]; rfl
  have e1 : (fun i => d.x i * (1 + 0 * (d.y i - 1)) ^ m) = d.x := by funext i; simp
  have e2 : (1 + (1 - 0 : Qp p) • d.η + (0 : Qp p) • d.η' : Matrix (Fin m) (Fin m) (Qp p)) = 1 + d.η := by simp
  have e3 : d.c * (1 + 0 * (d.v - 1)) ^ m = d.c := by simp
  obtain ⟨k₀, hk₀⟩ := iso_at h h₁₂ hε d S₂ Nc q g hg F' hF a b kB hab hprd S₂.x0 0 hs0 (fun j => by simp)
    A₀ N ao no hA hN hr Y iY iYi (by rw [e1, e2]; exact hΦ) (by rw [e3]; exact hNY) w0 iw0 w00 (by simp [hw0])
  have hs1 : ((S₂.pt S₂.x1 S₂.s : OE (S₂.fld S₂.x1)) : Qp p) = 1 := by rw [S₂.s1]; rfl
  have f1 : (fun i => d.x i * (1 + 1 * (d.y i - 1)) ^ m) = fun i => d.x i * d.y i ^ m := by funext i; simp
  have f2 : (1 + (1 - 1 : Qp p) • d.η + (1 : Qp p) • d.η' : Matrix (Fin m) (Fin m) (Qp p)) = 1 + d.η' := by simp
  have f3 : d.c * (1 + 1 * (d.v - 1)) ^ m = d.c * d.v ^ m := by simp
  obtain ⟨k₁, hk₁⟩ := iso_at h h₁₂ hε d S₂ Nc q g hg F' hF a b kB hab hprd S₂.x1 1 hs1
    (fun j => by simpa using d.y0 j) A₁ N' ao' no' hA' hN' hr' Y' iY' iYi' (by rw [f1, f2]; exact hΦ')
    (by rw [f3]; exact hNY') w1 iw1 w10 (by simp [hw1])
  refine ⟨lam, δ, ncF (S₂.o.comp (inc h₁₂)) ε (componentGL a b kB hab) (monodromyComponentZero d S₂ Nc q), k₀, k₁, fun σ => ?_, hmon,
    hty', ?_, ?_⟩
  · rw [hlam σ, two_mul]
  · rw [hA0']; exact hk₀
  · rw [hA0']; exact hk₁
end
end SemistableCompatibility
end
