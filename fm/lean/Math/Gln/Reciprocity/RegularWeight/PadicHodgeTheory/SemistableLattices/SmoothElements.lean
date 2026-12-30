import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentSums
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
namespace SmoothElementsIdempotents
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section smooth
variable {T : Type} [CommRing T]
def smS (σ : Γ p → T →+* T) : Subring T where
  carrier := {y | Smooth (fun g => σ g) y}
  zero_mem' := ⟨⊤, isOpen_univ, fun g _ => map_zero _⟩
  one_mem' := ⟨⊤, isOpen_univ, fun g _ => map_one _⟩
  add_mem' := by
    rintro a b ⟨H, hH, ha⟩ ⟨H', hH', hb⟩
    exact ⟨H ⊓ H', by simpa using hH.inter hH', fun g hg => by simp [ha g hg.1, hb g hg.2]⟩
  mul_mem' := by
    rintro a b ⟨H, hH, ha⟩ ⟨H', hH', hb⟩
    exact ⟨H ⊓ H', by simpa using hH.inter hH', fun g hg => by simp [ha g hg.1, hb g hg.2]⟩
  neg_mem' := by
    rintro a ⟨H, hH, ha⟩
    exact ⟨H, hH, fun g hg => by simp [ha g hg]⟩
theorem sum_mem_smoothElements (σ : Γ p → T →+* T) {ι : Type} (s : Finset ι) (f : ι → T) (h : ∀ i ∈ s, f i ∈ smS σ) :
    ∑ i ∈ s, f i ∈ smS σ := Subring.sum_mem _ h
end smooth

section field
variable (L : PadicCoeffField p)
def integersToField₃ : OE L →+* L where
  toFun x := ⟨x.1, x.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_jL_apply (x : OE L) : (integersToField₃ L x : Qp p) = x.1 := rfl

theorem jL_injective : Function.Injective (integersToField₃ L) := fun x y h =>
  Subtype.ext (congrArg (fun z : L => (z : Qp p)) h)

theorem natCast_prime_ne_zero_in_subfield : ((p : L) : Qp p) ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]

theorem ex_int (z : L) : ∃ (n : ℕ) (y : OE L), integersToField₃ L y = (p : L) ^ n * z := by
  have hp : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
  have hp0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖(z : Qp p)‖ + 1) by positivity) hp
  refine ⟨n, ⟨(p : Qp p) ^ n * z, mul_mem (pow_mem (natCast_mem _ _) _) z.2, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_mul, norm_pow]
    have : ‖(p : Qp p)‖ ^ n * (‖(z : Qp p)‖ + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hn
    nlinarith [norm_nonneg (z : Qp p), pow_pos hp0 n]
  · simp [integersToField₃]

theorem isLoc : @IsLocalization.Away (OE L) _ (p : OE L) L _ (integersToField₃ L).toAlgebra := by
  letI := (integersToField₃ L).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have : ((algebraMap (OE L) L ((p : OE L) ^ n) : L) : Qp p) = 0 := by rw [h]; rfl
    simp [RingHom.algebraMap_toAlgebra, integersToField₃, (Fact.out : p.Prime).ne_zero] at this
  · intro z
    obtain ⟨n, y, hy⟩ := ex_int L z
    refine ⟨⟨y, ⟨_, n, rfl⟩⟩, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, map_pow, map_natCast, hy]
    ring
  · intro x y h
    exact ⟨1, by simpa using jL_injective L h⟩

variable {L} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
def ιo (o : OE L →ₐ[ℤ_[p]] R) : L →+* BmaxPlusWithCoefficients p R :=
  letI := (integersToField₃ L).toAlgebra
  haveI := isLoc L
  IsLocalization.lift (M := Submonoid.powers (p : OE L)) (g := (aB R).comp o.toRingHom) (by
    rintro ⟨_, n, rfl⟩
    simpa using (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := R)).pow n)

theorem fieldEmbedding_integer_eq_coeff (o : OE L →ₐ[ℤ_[p]] R) (x : OE L) : ιo o (integersToField₃ L x) = aB R (o x) := by
  letI := (integersToField₃ L).toAlgebra
  haveI := isLoc L
  exact IsLocalization.lift_eq (M := Submonoid.powers (p : OE L)) (S := L) _ x

theorem L_ext {T : Type} [CommRing T] (f g : L →+* T) (h : ∀ x : OE L, f (integersToField₃ L x) = g (integersToField₃ L x)) : f = g := by
  letI := (integersToField₃ L).toAlgebra
  haveI := isLoc L
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : OE L)) (RingHom.ext h)

theorem map_ιo {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] (o : OE L →ₐ[ℤ_[p]] R) (f : R →ₐ[ℤ_[p]] R')
    (x : L) : (mx f).B (ιo o x) = ιo (f.comp o) x := by
  refine RingHom.congr_fun (L_ext ((mx f).B.comp (ιo o)) (ιo (f.comp o)) fun y => ?_) x
  simp only [RingHom.comp_apply, fieldEmbedding_integer_eq_coeff, aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

theorem ιo_inc {L' : PadicCoeffField p} (h : L ≤ L') (o : OE L →ₐ[ℤ_[p]] R) (o' : OE L' →ₐ[ℤ_[p]] R)
    (ho : ∀ y, o' (inc h y) = o y) (x : L) : ιo o' (IntermediateField.inclusion h x) = ιo o x := by
  refine RingHom.congr_fun (L_ext ((ιo o').comp (IntermediateField.inclusion h).toRingHom) (ιo o)
    fun y => ?_) x
  have : IntermediateField.inclusion h (integersToField₃ L y) = integersToField₃ L' (inc h y) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this, fieldEmbedding_integer_eq_coeff, ho]

theorem frobenius_coeff₂ (a : R) : fB (p := p) R (aB (p := p) R a) = aB R a := by
  simp only [fB, aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem galoisAction_coeff₂ (g : Γ p) (a : R) : gB R g (aB (p := p) R a) = aB R a := by
  simp only [gB, aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem fB_fixes_constant (o : OE L →ₐ[ℤ_[p]] R) (x : L) : fB R (ιo o x) = ιo o x := by
  refine RingHom.congr_fun (L_ext ((fB R).comp (ιo o)) (ιo o) fun y => ?_) x
  rw [RingHom.comp_apply, fieldEmbedding_integer_eq_coeff]; exact frobenius_coeff₂ _

theorem gB_fixes_constant (o : OE L →ₐ[ℤ_[p]] R) (g : Γ p) (x : L) : gB R g (ιo o x) = ιo o x := by
  refine RingHom.congr_fun (L_ext ((gB R g).comp (ιo o)) (ιo o) fun y => ?_) x
  rw [RingHom.comp_apply, fieldEmbedding_integer_eq_coeff]; exact galoisAction_coeff₂ g _

theorem fieldEmbedding_mem_smoothElements (o : OE L →ₐ[ℤ_[p]] R) (x : L) : ιo o x ∈ smS (fun g => gB R g) :=
  ⟨⊤, isOpen_univ, fun g _ => gB_fixes_constant o g x⟩

theorem coeff_mem_smoothElements (a : R) : aB (p := p) R a ∈ smS (fun g => gB R g) :=
  ⟨⊤, isOpen_univ, fun g _ => galoisAction_coeff₂ g a⟩
end field

section eps
variable {E : PadicCoeffField p} {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E)}
  {R : Type} [CommRing R] [Algebra ℤ_[p] R]
def eB (ε : ZMod F → AinfWithCoefficients p (OE E)) (o : OE E →ₐ[ℤ_[p]] R) (ψ : ZMod F) : BmaxPlusWithCoefficients p R := rB p R ((mx o).R (ε ψ))

variable [FiniteDimensional ℚ_[p] E]

theorem completeOrthogonalIdempotents_eB (he : Eps E F ε) (o : OE E →ₐ[ℤ_[p]] R) : CompleteOrthogonalIdempotents (eB ε o) :=
  he.idem.map ((rB p R).comp (mx o).R)

theorem frobenius_idempotent_eq_succ (he : Eps E F ε) (o : OE E →ₐ[ℤ_[p]] R) (ψ : ZMod F) : fB R (eB ε o ψ) = eB ε o (ψ + 1) := by
  unfold eB
  rw [fB, Mor.morphism_map_toBmax, ← he.phi ψ]
  exact congrArg (rB p R) ((Mor.sq (mx o) (mφ p R) (mφ p _) (mx o) (fun _ => rfl) (fun _ => rfl)).1 _)

theorem eB_mem_smS (he : Eps E F ε) (o : OE E →ₐ[ℤ_[p]] R) (ψ : ZMod F) : eB ε o ψ ∈ smS (fun g => gB R g) := by
  obtain ⟨H, hH, hf⟩ := he.sm ψ
  refine ⟨H, hH, fun g hg => ?_⟩
  change gB R g (eB ε o ψ) = eB ε o ψ
  unfold eB
  rw [gB, Mor.morphism_map_toBmax]
  refine congrArg (rB p R) (((Mor.sq (mx o) (mσ R g) (mσ _ g) (mx o) (fun _ => rfl) (fun _ => rfl)).1 _).trans ?_)
  exact congrArg _ (hf g hg)

theorem map_idempotent_eq_comp {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] (o : OE E →ₐ[ℤ_[p]] R) (f : R →ₐ[ℤ_[p]] R')
    (ψ : ZMod F) : (mx f).B (eB ε o ψ) = eB ε (f.comp o) ψ := by
  unfold eB
  rw [Mor.morphism_map_toBmax, Mor.R_comp (mx o) (mx f) (mx (f.comp o)) (fun _ => rfl) (fun _ => rfl)]

theorem eB_id_eq_rB (ψ : ZMod F) : eB ε (AlgHom.id ℤ_[p] (OE E)) ψ = rB p _ (ε ψ) := by
  unfold eB
  rw [Mor.R_id _ (fun _ => rfl) (fun _ => rfl)]

theorem eq_zero_of_eB_mul_eq_zero (he : Eps E F ε) (ψ : ZMod F) (x : E)
    (h : eB ε (AlgHom.id ℤ_[p] (OE E)) ψ * ιo (AlgHom.id ℤ_[p] (OE E)) x = 0) : x = 0 := by
  by_contra hx
  have u : ιo (AlgHom.id ℤ_[p] (OE E)) x * ιo (AlgHom.id ℤ_[p] (OE E)) x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h1 : rB p _ (ε ψ) = rB p _ 0 := by
    rw [← eB_id_eq_rB, map_zero, ← mul_one (eB ε _ ψ), ← u, ← mul_assoc, h, zero_mul]
  have h2 := completedAinf_to_bmaxPlus_injective (integers_isCoefficientRing (E := E)) h1
  exact one_ne_zero (he.ne ψ 1 (by rw [h2, zero_mul]))

theorem dec (k : ℕ) (a : ZMod F → OE E) (s : BmaxPlusWithCoefficients p (OE E))
    (hs : (p : BmaxPlusWithCoefficients p (OE E)) ^ k * s = ∑ ψ, rB p _ (ε ψ) * aB _ (a ψ)) :
    s = ∑ ψ, eB ε (AlgHom.id ℤ_[p] (OE E)) ψ *
      ιo (AlgHom.id ℤ_[p] (OE E)) (((p : E) ^ k)⁻¹ * integersToField₃ E (a ψ)) := by
  have hp : ((p : E) ^ k) ≠ 0 := pow_ne_zero _ (fun h => natCast_prime_ne_zero_in_subfield E (by rw [h]; rfl))
  have u : ιo (AlgHom.id ℤ_[p] (OE E)) (((p : E) ^ k)⁻¹) * (p : BmaxPlusWithCoefficients p (OE E)) ^ k = 1 := by
    rw [← map_natCast (ιo (AlgHom.id ℤ_[p] (OE E))) p, ← map_pow, ← map_mul, inv_mul_cancel₀ hp, map_one]
  calc s = ιo (AlgHom.id ℤ_[p] (OE E)) (((p : E) ^ k)⁻¹) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ k * s) := by
        rw [← mul_assoc, u, one_mul]
    _ = _ := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [eB_id_eq_rB, map_mul, fieldEmbedding_integer_eq_coeff]
      simp only [AlgHom.id_apply]
      ring
end eps
end
end SmoothElementsIdempotents
end SemistableCompatibility
end
section

open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.SmoothElementsIdempotents

namespace SemistableCompatibility
namespace RootsScalingFieldAdjunction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem root_ne_one (t : Qp p) {m : ℕ} (hm : 2 ≤ m) : ∃ y : Qp p, y ^ m = t ∧ y ≠ 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < m by omega)
  by_cases h1 : r = 1
  · subst h1
    haveI : NeZero ((m : ℕ) : Qp p) := ⟨by exact_mod_cast (show m ≠ 0 by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) m
    exact ⟨ζ, by rw [hζ.pow_eq_one, ← hr, one_pow], hζ.ne_one (by omega)⟩
  · exact ⟨r, hr, h1⟩

theorem ex_scale (x : Qp p) : ∃ M : ℕ, ∀ M', M ≤ M' → ‖(p : Qp p) ^ M' * x‖ ≤ 1 := by
  have hp : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
  have hp0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖x‖ + 1) by positivity) hp
  refine ⟨n, fun M' hM => ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖(p : Qp p)‖ ^ M' ≤ ‖(p : Qp p)‖ ^ n := pow_le_pow_of_le_one hp0.le hp.le hM
  have h2 : ‖(p : Qp p)‖ ^ n * (‖x‖ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hn
  nlinarith [norm_nonneg x, pow_pos hp0 M', pow_pos hp0 n]

theorem ex_scale_fin {ι : Type} [Fintype ι] (x : ι → Qp p) : ∃ M : ℕ, ∀ i, ‖(p : Qp p) ^ M * x i‖ ≤ 1 := by
  choose M hM using fun i => ex_scale (x i)
  exact ⟨∑ i, M i, fun i => hM i _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩

theorem ex_low (z : Qp p) (hz : z ≠ 0) : ∃ N : ℕ, ∀ N', N ≤ N' → ‖(p : Qp p)‖ ^ N' ≤ ‖z‖ := by
  have hp : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
  have hp0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hz) hp
  exact ⟨n, fun N' h => (pow_le_pow_of_le_one hp0.le hp.le h).trans hn.le⟩

theorem ex_low_fin (Z : Finset (Qp p)) (h : ∀ z ∈ Z, z ≠ 0 ∧ 1 - z ≠ 0) :
    ∃ N : ℕ, ∀ z ∈ Z, ‖(p : Qp p)‖ ^ N ≤ ‖z‖ ∧ ‖(p : Qp p)‖ ^ N ≤ ‖1 - z‖ := by
  have : ∀ z : Z, ∃ N : ℕ, ∀ N', N ≤ N' → ‖(p : Qp p)‖ ^ N' ≤ ‖(z : Qp p)‖ ∧ ‖(p : Qp p)‖ ^ N' ≤ ‖1 - (z : Qp p)‖ :=
    fun z => by
      obtain ⟨a, ha⟩ := ex_low _ (h z.1 z.2).1
      obtain ⟨b, hb⟩ := ex_low _ (h z.1 z.2).2
      exact ⟨a + b, fun N' hN => ⟨ha N' (by omega), hb N' (by omega)⟩⟩
  choose N hN using this
  exact ⟨∑ z, N z, fun z hz => hN ⟨z, hz⟩ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨z, hz⟩ : Z)))⟩

def adjF (E₁ : PadicCoeffField p) (T : Finset (Qp p)) : PadicCoeffField p := E₁ ⊔ IntermediateField.adjoin ℚ_[p] (T : Set (Qp p))

theorem finiteDimensional_adjoinFinset (E₁ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₁] (T : Finset (Qp p)) :
    FiniteDimensional ℚ_[p] (adjF E₁ T) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (T : Set (Qp p))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.finiteDimensional_sup _ _

theorem le_adjoinFinset (E₁ : PadicCoeffField p) (T : Finset (Qp p)) : E₁ ≤ adjF E₁ T := le_sup_left

theorem mem_adjoinFinset (E₁ : PadicCoeffField p) {T : Finset (Qp p)} {x : Qp p} (hx : x ∈ T) : x ∈ adjF E₁ T :=
  (le_sup_right : _ ≤ adjF E₁ T) (IntermediateField.subset_adjoin _ _ hx)

abbrev resDom {E₁ E₂ : PadicCoeffField p} (h : E₁ ≤ E₂) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E₂ A) : Dom E₁ A where
  coef := S.coef
  o := S.o.comp (inc h)
  s := S.s
  X := S.X
  𝒜 := S.𝒜
  dom := S.dom
  closed := S.closed
  fld := S.fld
  fin := S.fin
  le x := h.trans (S.le x)
  pt := S.pt
  pt_o x := by rw [← AlgHom.comp_assoc, S.pt_o x]; rfl
  mem := S.mem
  x0 := S.x0
  x1 := S.x1
  s0 := S.s0
  s1 := S.s1
end
end RootsScalingFieldAdjunction
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.SmoothElementsIdempotents

namespace SemistableCompatibility
namespace MatrixLiftToSubfield
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

section lift
variable (L : PadicCoeffField p)
def liftM (Q : Matrix (Fin m) (Fin m) (Qp p)) (h : ∀ i j, Q i j ∈ L) : Matrix (Fin m) (Fin m) L :=
  fun i j => ⟨Q i j, h i j⟩

theorem liftM_map (Q : Matrix (Fin m) (Fin m) (Qp p)) (h : ∀ i j, Q i j ∈ L) :
    (liftM L Q h).map (algebraMap L (Qp p)) = Q := rfl

theorem map_inj {Q Q' : Matrix (Fin m) (Fin m) L}
    (h : Q.map (algebraMap L (Qp p)) = Q'.map (algebraMap L (Qp p))) : Q = Q' :=
  Matrix.map_injective (algebraMap L (Qp p)).injective h

def liftGLToSubfield (Q : GL (Fin m) (Qp p)) (h : ∀ i j, Q.val i j ∈ L) (h' : ∀ i j, (Q⁻¹).val i j ∈ L) : GL (Fin m) L :=
  ⟨liftM L Q.val h, liftM L (Q⁻¹).val h', map_inj L (by rw [Matrix.map_mul, liftM_map, liftM_map, Matrix.map_one _ (map_zero _) (map_one _)]; simp),
    map_inj L (by rw [Matrix.map_mul, liftM_map, liftM_map, Matrix.map_one _ (map_zero _) (map_one _)]; simp)⟩

theorem liftGLToSubfield_map (Q : GL (Fin m) (Qp p)) (h : ∀ i j, Q.val i j ∈ L) (h' : ∀ i j, (Q⁻¹).val i j ∈ L) :
    (liftGLToSubfield L Q h h').val.map (algebraMap L (Qp p)) = Q.val := rfl

theorem liftGLToSubfield_inv_map (Q : GL (Fin m) (Qp p)) (h : ∀ i j, Q.val i j ∈ L) (h' : ∀ i j, (Q⁻¹).val i j ∈ L) :
    ((liftGLToSubfield L Q h h')⁻¹).val.map (algebraMap L (Qp p)) = (Q⁻¹).val := rfl

def glMapA {K K' : Type} [Field K] [Field K'] [Algebra ℚ_[p] K] [Algebra ℚ_[p] K'] (f : K →ₐ[ℚ_[p]] K')
    (a : GL (Fin m) K) : GL (Fin m) K' :=
  ⟨a.val.map f, (a⁻¹).val.map f, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)],
    by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩

def liftToRingOfIntegers (x : Qp p) (h : x ∈ L) (h' : ‖x‖ ≤ 1) : OE L := ⟨x, h, h'⟩
end lift

section val
variable {K : Type} [Field K]
theorem val_X (P : K) (hP : P ≠ 0) (M hh N : ℕ) (x y : Fin m → K) (hy : ∀ i, y i ≠ 1) (u : K) (hu : u ≠ 0)
    (s : K) (hs : ∀ j, 1 + s * (y j - 1) ≠ 0) (i : Fin m) (V : K)
    (hV : V * ∏ j, (P ^ M * s - P ^ M * (1 / (1 - y j))) =
      P ^ hh * (x i * ((y i - 1) / P ^ M) ^ m / (u * ∏ j, ((y j - 1) / P ^ M))) *
        (P ^ M * s - P ^ M * (1 / (1 - y i))) ^ m * P ^ (m * (N + M))) :
    V = P ^ (hh + m * (N + M)) * (x i * (1 + s * (y i - 1)) ^ m / (u * ∏ j, (1 + s * (y j - 1)))) := by
  have hPM : P ^ M ≠ 0 := pow_ne_zero _ hP
  have key : ∀ j, (y j - 1) / P ^ M * (P ^ M * s - P ^ M * (1 / (1 - y j))) = 1 + s * (y j - 1) := by
    intro j
    have h1 : 1 - y j ≠ 0 := sub_ne_zero.2 (Ne.symm (hy j))
    field_simp
    ring
  have hl : ∀ j, (P ^ M * s - P ^ M * (1 / (1 - y j))) ≠ 0 := fun j h => hs j (by rw [← key j, h, mul_zero])
  have hr : ∀ j, (y j - 1) / P ^ M ≠ 0 := fun j => div_ne_zero (sub_ne_zero.2 (hy j)) hPM
  have hprod : (∏ j, ((y j - 1) / P ^ M)) * ∏ j, (P ^ M * s - P ^ M * (1 / (1 - y j))) =
      ∏ j, (1 + s * (y j - 1)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => key j
  have hL : ∏ j, (P ^ M * s - P ^ M * (1 / (1 - y j))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hl j
  have hR : ∏ j, ((y j - 1) / P ^ M) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hr j
  have hV' : V = P ^ hh * (x i * ((y i - 1) / P ^ M) ^ m / (u * ∏ j, ((y j - 1) / P ^ M))) *
        (P ^ M * s - P ^ M * (1 / (1 - y i))) ^ m * P ^ (m * (N + M)) /
        ∏ j, (P ^ M * s - P ^ M * (1 / (1 - y j))) := by
    rw [eq_div_iff hL, hV]
  rw [hV', ← hprod, ← key i, pow_add, mul_pow]
  field_simp
end val

section scale
variable (L : PadicCoeffField p)
theorem ex_kappa (K : Fin m → Qp p) (hK : ∀ i, K i ∈ L) (hK0 : ∀ i, K i ≠ 0) :
    ∃ (h h₂ : ℕ) (κ κs : Fin m → OE L), (∀ i, (κ i : Qp p) = (p : Qp p) ^ h * K i) ∧
      ∀ i, κ i * κs i = (p : OE L) ^ (h + h₂) := by
  have hp : ‖(p : Qp p)‖ < 1 := npQ (p := p) ▸ norm_p_lt
  have hp0 : 0 < ‖(p : Qp p)‖ := npQ (p := p) ▸ norm_p_padicComplex_pos
  have sc : ∀ x : Fin m → Qp p, ∃ M : ℕ, ∀ i, ‖(p : Qp p) ^ M * x i‖ ≤ 1 := fun x => by
    have : ∀ i, ∃ M : ℕ, ∀ M', M ≤ M' → ‖(p : Qp p) ^ M' * x i‖ ≤ 1 := fun i => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖x i‖ + 1) by positivity) hp
      refine ⟨n, fun M' hM => ?_⟩
      rw [norm_mul, norm_pow]
      have h1 : ‖(p : Qp p)‖ ^ M' ≤ ‖(p : Qp p)‖ ^ n := pow_le_pow_of_le_one hp0.le hp.le hM
      have h2 : ‖(p : Qp p)‖ ^ n * (‖x i‖ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hn
      nlinarith [norm_nonneg (x i), pow_pos hp0 M', pow_pos hp0 n]
    choose M hM using this
    exact ⟨∑ i, M i, fun i => hM i _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  obtain ⟨h, hh⟩ := sc K
  obtain ⟨h₂, hh₂⟩ := sc fun i => (K i)⁻¹
  have pL : ((p : Qp p)) ∈ L := natCast_mem _ _
  refine ⟨h, h₂, fun i => ⟨(p : Qp p) ^ h * K i, mul_mem (pow_mem pL _) (hK i), hh i⟩,
    fun i => ⟨(p : Qp p) ^ h₂ * (K i)⁻¹, mul_mem (pow_mem pL _) (inv_mem (hK i)), hh₂ i⟩, fun i => rfl, fun i => ?_⟩
  apply Subtype.ext
  change (p : Qp p) ^ h * K i * ((p : Qp p) ^ h₂ * (K i)⁻¹) = ((p : OE L) ^ (h + h₂) : OE L).1
  push_cast
  rw [pow_add]
  field_simp [hK0 i]
end scale
end
end MatrixLiftToSubfield
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate

namespace SemistableCompatibility
namespace ScalarMultipleMonodromyRecursion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section gl
variable {K : Type} [Field K] {m : ℕ}
def smG (k : K) (hk : k ≠ 0) (a : GL (Fin m) K) : GL (Fin m) K :=
  ⟨k • a.val, k⁻¹ • (a⁻¹).val, by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk],
    by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk]⟩

theorem smulGL_inv_val (k : K) (hk : k ≠ 0) (a : GL (Fin m) K) : ((smG k hk a)⁻¹).val = k⁻¹ • (a⁻¹).val := rfl

theorem itr_scalar_cancel {F : ℕ} (c k : K) (hk : k ≠ 0) (a : ZMod F → GL (Fin m) K) (X0 : Matrix (Fin m) (Fin m) K) (t : ℕ) :
    cyclicRecursion (fun ψ => c • (smG k hk (a ψ)).val) (fun ψ => ((smG k hk (a ψ))⁻¹).val) X0 t =
      cyclicRecursion (fun ψ => c • (a ψ).val) (fun ψ => ((a ψ)⁻¹).val) X0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cyclicRecursion, cyclicRecursion, ih]
    show c • (k • (a _).val) * _ * (k⁻¹ • ((a _)⁻¹).val) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
end gl

variable {E₁ L : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E₁)}
  (hε : Eps E₁ F ε) (o : OE E₁ →ₐ[ℤ_[p]] OE L) {m : ℕ}
include hε

theorem isSmoothMatrix_idempotentSum (x : ZMod F → Matrix (Fin m) (Fin m) L) :
    IsSmoothMatrix (cs (eB ε o) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE L))))) := fun i j => by
  have : (cs (eB ε o) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE L))))) i j ∈ smS (fun g => gB (OE L) g) := by
    simp only [cs, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact Subring.sum_mem _ fun ψ _ => Subring.mul_mem _ (eB_mem_smS hε o ψ) (fieldEmbedding_mem_smoothElements _ _)
  exact this

theorem frobenius_idempotentSum_eq_shift (x : ZMod F → Matrix (Fin m) (Fin m) L) :
    (cs (eB ε o) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE L))))).map (fB _) =
      cs (eB ε o) (fun ψ => (x (ψ - 1)).map (ιo (AlgHom.id ℤ_[p] (OE L)))) :=
  cs_shift (fB _) (frobenius_idempotent_eq_succ hε o) _ (fun ψ => by ext i j; simp [fB_fixes_constant])

theorem iso_pt (ac ao : ZMod F → GL (Fin m) L) (no : ZMod F → Matrix (Fin m) (Fin m) L)
    (N0 : Matrix (Fin m) (Fin m) L) (k0 : L) (hk : k0 ≠ 0) (c0 : GL (Fin m) L)
    (hno : ∀ ψ, no ψ * (ao ψ).val = (p : L) • ((ao ψ).val * no (ψ - 1)))
    (hcons : pa (fun ψ => (ac ψ).val) F * c0.val = c0.val * (k0 ^ F • pa (fun ψ => (ao ψ).val) F))
    (hN : c0.val * no 0 = N0 * c0.val) :
    IsSmoothlyIsomorphicPhiN (cs (eB ε o) (fun ψ => (ac ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE L)))))
      (cs (eB ε o) (fun ψ => (cyclicRecursion (fun ψ => (p : L) • (ac ψ).val) (fun ψ => ((ac ψ)⁻¹).val) N0 ψ.val).map
        (ιo (AlgHom.id ℤ_[p] (OE L)))))
      (ιo (AlgHom.id ℤ_[p] (OE L)) k0 • cs (eB ε o) (fun ψ => (ao ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE L)))))
      (cs (eB ε o) (fun ψ => (no ψ).map (ιo (AlgHom.id ℤ_[p] (OE L))))) := by
  have he := completeOrthogonalIdempotents_eB hε o
  let ι := ιo (p := p) (AlgHom.id ℤ_[p] (OE L))
  let a' : ZMod F → GL (Fin m) L := fun ψ => smG k0 hk (ao ψ)
  let cG : ZMod F → GL (Fin m) L := fun ψ => conjIterate ac a' c0 ψ.val
  have hpa : pa (fun ψ => (a' ψ).val) F = k0 ^ F • pa (fun ψ => (ao ψ).val) F := cyclicProduct_smul _ _ _
  have h1 : ∀ ψ, (cG ψ).val * (a' ψ).val = (ac ψ).val * (cG (ψ - 1)).val :=
    cyc_iso ac a' c0 (by rw [hpa]; exact hcons)
  have hno' : ∀ ψ, no ψ = ((p : L) • (ao ψ).val) * no (ψ - 1) * ((ao ψ)⁻¹).val := fun ψ => by
    rw [Matrix.smul_mul, ← hno ψ, mul_assoc]; simp
  have h2 : ∀ ψ, (cG ψ).val * no ψ = cyclicRecursion (fun ψ => (p : L) • (ac ψ).val) (fun ψ => ((ac ψ)⁻¹).val) N0 ψ.val *
      (cG ψ).val := fun ψ => by
    have hc : N0 = c0.val * no 0 * (c0⁻¹).val := by rw [hN, mul_assoc]; simp
    rw [hc, itr_eq_conjIterate_conj ac a' (p : L) c0 (no 0) ψ.val, itr_scalar_cancel, itr_eq_of_recursion _ _ no hno' ψ.val,
      ZMod.natCast_zmod_val]
    simp [cG, mul_assoc]
  refine ⟨⟨cs (eB ε o) (fun ψ => (cG ψ).val.map ι), cs (eB ε o) (fun ψ => ((cG ψ)⁻¹).val.map ι),
    cs_inv he _ _ (fun ψ => by rw [← Matrix.map_mul]; simp),
    cs_inv he _ _ (fun ψ => by rw [← Matrix.map_mul]; simp)⟩, isSmoothMatrix_idempotentSum hε o _, ?_, ?_⟩
  · change cs _ _ * _ = cs _ _ * (cs _ _).map (fB _)
    rw [frobenius_idempotentSum_eq_shift hε o, cs_smul, cs_mul he, cs_mul he]
    congr 1
    funext ψ
    have e1 : ((cG ψ).val * (a' ψ).val).map ι = (cG ψ).val.map ι * ι k0 • (ao ψ).val.map ι := by
      rw [Matrix.map_mul]; congr 1; ext i j; simp [a', smG]
    exact e1.symm.trans ((congrArg (fun M => M.map ι) (h1 ψ)).trans (Matrix.map_mul))
  · change cs _ _ * _ = cs _ _ * cs _ _
    rw [cs_mul he, cs_mul he]
    congr 1
    funext ψ
    rw [← Matrix.map_mul, ← Matrix.map_mul, h2 ψ]
end
end ScalarMultipleMonodromyRecursion
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate

namespace SemistableCompatibility
namespace FrobeniusFixedSmoothConstants
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section sub
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
def frobeniusFixedSmooth : Subring (BmaxPlusWithCoefficients p A) := smS (fun g => gB A g) ⊓ RingHom.eqLocus (fB A) (RingHom.id _)
variable {A} {m : ℕ}
def InC (M : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) : Prop := ∀ i j, M i j ∈ frobeniusFixedSmooth A

theorem frobeniusFixedMatrix_mul {M M' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)} (h : InC M) (h' : InC M') : InC (M * M') :=
  fun i j => by rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h i k) (h' k j)

theorem frobeniusFixedMatrix_smul {M : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)} (c : BmaxPlusWithCoefficients p A) (hc : c ∈ frobeniusFixedSmooth A) (h : InC M) : InC (c • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ hc (h i j)

theorem p_mem : (p : BmaxPlusWithCoefficients p A) ∈ frobeniusFixedSmooth A := natCast_mem (frobeniusFixedSmooth A) p

theorem inC_itr_of_inC {F : ℕ} (a b : ZMod F → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (X0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (ha : ∀ ψ, InC (a ψ)) (hb : ∀ ψ, InC (b ψ)) (hX : InC X0) (t : ℕ) : InC (cyclicRecursion a b X0 t) := by
  induction t with
  | zero => exact hX
  | succ t ih => exact frobeniusFixedMatrix_mul (frobeniusFixedMatrix_mul (ha _) ih) (hb _)

theorem map_frobenius_eq_of_frobeniusFixedMatrix {M : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)} (h : InC M) : M.map (fB A) = M := by
  ext i j; exact (h i j).2

theorem aB_mem (a : A) : aB (p := p) A a ∈ frobeniusFixedSmooth A := ⟨coeff_mem_smoothElements a, frobenius_coeff₂ a⟩

theorem ιo_mem {L : PadicCoeffField p} (o : OE L →ₐ[ℤ_[p]] A) (x : L) : ιo o x ∈ frobeniusFixedSmooth A := ⟨fieldEmbedding_mem_smoothElements o x, fB_fixes_constant o x⟩
end sub

variable {E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E₁)}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E₁ →ₐ[ℤ_[p]] A) {m : ℕ}

def ncF (ε : ZMod F → AinfWithCoefficients p (OE E₁)) (AC : ZMod F → GL (Fin m) (BmaxPlusWithCoefficients p A)) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) :
    Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A) :=
  cs (eB ε o) (fun ψ => cyc (fun ψ => (p : BmaxPlusWithCoefficients p A) • (AC ψ).val) (fun ψ => ((AC ψ)⁻¹).val) N0 ψ)

variable (hε : Eps E₁ F ε)
include hε

theorem isSmoothMatrix_idempotentSum_of_fixed (x : ZMod F → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (hx : ∀ ψ, InC (x ψ)) : IsSmoothMatrix (cs (eB ε o) x) :=
  fun i j => by
    have : (cs (eB ε o) x) i j ∈ smS (fun g => gB A g) := by
      simp only [cs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Subring.sum_mem _ fun ψ _ => Subring.mul_mem _ (eB_mem_smS hε o ψ) (hx ψ i j).1
    exact this

theorem monodromyOfComponents_hasType (AC at' : ZMod F → GL (Fin m) (BmaxPlusWithCoefficients p A)) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (V0 : GL (Fin m) (BmaxPlusWithCoefficients p A))
    (ñ : ZMod F → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (J : Matrix (Fin m) (Fin m) ℤ)
    (hphi : N0 * pa (fun ψ => (AC ψ).val) F = (p : BmaxPlusWithCoefficients p A) ^ F • (pa (fun ψ => (AC ψ).val) F * N0))
    (hñ : ∀ ψ, ñ ψ * (at' ψ).val = (p : BmaxPlusWithCoefficients p A) • ((at' ψ).val * ñ (ψ - 1)))
    (hV : N0 = V0.val * ñ 0 * (V0⁻¹).val) (hJ : TyN J (cs (eB ε o) ñ)) : TyN J (ncF o ε AC N0) := by
  have he := completeOrthogonalIdempotents_eB hε o
  have hñ' : ∀ ψ, ñ ψ = ((p : BmaxPlusWithCoefficients p A) • (at' ψ).val) * ñ (ψ - 1) * ((at' ψ)⁻¹).val := fun ψ => by
    rw [Matrix.smul_mul, ← hñ ψ, mul_assoc]; simp
  have hF : cyclicRecursion (fun ψ => (p : BmaxPlusWithCoefficients p A) • (AC ψ).val) (fun ψ => ((AC ψ)⁻¹).val) N0 F = N0 := by
    rw [itr_eq_pa_mul_pb, cyclicProduct_smul, Matrix.smul_mul, ← hphi, mul_assoc, (pa_mul_pb_and_pb_mul_pa_units AC F).1, mul_one]
  let V : ZMod F → GL (Fin m) (BmaxPlusWithCoefficients p A) := fun ψ => conjIterate AC at' V0 ψ.val
  have hc : ∀ ψ, cyc (fun ψ => (p : BmaxPlusWithCoefficients p A) • (AC ψ).val) (fun ψ => ((AC ψ)⁻¹).val) N0 ψ =
      (V ψ).val * ñ ψ * ((V ψ)⁻¹).val := fun ψ => by
    unfold cyc
    rw [hV, itr_eq_conjIterate_conj AC at' _ V0 (ñ 0) ψ.val, itr_eq_of_recursion _ _ ñ hñ' ψ.val, ZMod.natCast_zmod_val]
  obtain ⟨u, hu⟩ := hJ
  let Vc : GL (Fin m) (BmaxPlusWithCoefficients p A) := ⟨cs (eB ε o) (fun ψ => (V ψ).val), cs (eB ε o) (fun ψ => ((V ψ)⁻¹).val),
    cs_inv he _ _ (fun ψ => by simp), cs_inv he _ _ (fun ψ => by simp)⟩
  refine ⟨Vc * u, ?_⟩
  have e1 : ncF o ε AC N0 = Vc.val * cs (eB ε o) ñ * (Vc⁻¹).val := by
    unfold ncF
    simp only [hc]
    change _ = cs _ _ * cs _ _ * cs _ _
    rw [cs_mul he, cs_mul he]
  rw [e1, Units.val_mul]
  calc Vc.val * cs (eB ε o) ñ * (Vc⁻¹).val * (Vc.val * u.val) = Vc.val * (cs (eB ε o) ñ * u.val) := by
        simp [mul_assoc]
    _ = _ := by rw [hu, mul_assoc]

theorem monodromyOfComponents_isMonodromy {lam : Sg E₁ → Fin m → ℕ} (δ : Dat lam o) (AC : ZMod F → GL (Fin m) (BmaxPlusWithCoefficients p A))
    (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (J : Matrix (Fin m) (Fin m) ℤ) (hJn : IsNilpotent J)
    (hA0 : δ.A0.val = cs (eB ε o) (fun ψ => (AC ψ).val))
    (hAC : ∀ ψ, InC (AC ψ).val ∧ InC ((AC ψ)⁻¹).val) (hN0 : InC N0)
    (hphi : N0 * pa (fun ψ => (AC ψ).val) F = (p : BmaxPlusWithCoefficients p A) ^ F • (pa (fun ψ => (AC ψ).val) F * N0))
    (hty : TyN J (ncF o ε AC N0)) : IsMon δ (ncF o ε AC N0) := by
  have he := completeOrthogonalIdempotents_eB hε o
  have hx : ∀ ψ, InC (cyc (fun ψ => (p : BmaxPlusWithCoefficients p A) • (AC ψ).val) (fun ψ => ((AC ψ)⁻¹).val) N0 ψ) := fun ψ =>
    inC_itr_of_inC _ _ _ (fun ψ => frobeniusFixedMatrix_smul _ p_mem (hAC ψ).1) (fun ψ => (hAC ψ).2) hN0 _
  refine ⟨?_, isSmoothMatrix_idempotentSum_of_fixed o hε _ hx, ?_⟩
  · obtain ⟨u, hu⟩ := hty
    obtain ⟨k, hk⟩ := hJn
    refine ⟨k, ?_⟩
    have e1 : ncF o ε AC N0 = u.val * J.map (Int.castRingHom _) * (u⁻¹).val := by
      rw [← hu, mul_assoc]; simp
    rw [e1]
    rw [Units.conj_pow, ← Matrix.map_pow, hk]; simp
  · rw [hA0]
    unfold ncF
    rw [cs_shift (fB A) (frobenius_idempotent_eq_succ hε o) _ (fun ψ => map_frobenius_eq_of_frobeniusFixedMatrix (hx ψ)), cs_mul he, cs_mul he, cs_smul]
    congr 1
    funext ψ
    exact cyc_mon AC N0 _ hphi ψ
end
end FrobeniusFixedSmoothConstants
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.ScalarMultipleMonodromyRecursion SemistableCompatibility.FrobeniusFixedSmoothConstants

namespace SemistableCompatibility
namespace GeneralLinearOfMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section gl
variable {R T : Type} [CommRing R] [CommRing T] {m : ℕ}
def glOf (f : R →+* T) (a b : Matrix (Fin m) (Fin m) R) (k : R) (u : Tˣ) (hu : f k = u) (h : a * b = k • 1) :
    GL (Fin m) T :=
  ⟨a.map f, (u⁻¹ : Tˣ).val • b.map f, by
    rw [Matrix.mul_smul, ← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_one _ (map_zero f) (map_one f),
      smul_smul, hu, Units.inv_mul, one_smul],
    mul_eq_one_comm.1 (by
    rw [Matrix.mul_smul, ← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_one _ (map_zero f) (map_one f),
      smul_smul, hu, Units.inv_mul, one_smul])⟩

theorem glOf_val (f : R →+* T) (a b : Matrix (Fin m) (Fin m) R) (k : R) (u : Tˣ) (hu : f k = u) (h : a * b = k • 1) :
    (glOf f a b k u hu h).val = a.map f := rfl
theorem glOf_inv (f : R →+* T) (a b : Matrix (Fin m) (Fin m) R) (k : R) (u : Tˣ) (hu : f k = u) (h : a * b = k • 1) :
    ((glOf f a b k u hu h)⁻¹).val = (u⁻¹ : Tˣ).val • b.map f := rfl

theorem glOf_map {T' : Type} [CommRing T'] (f : R →+* T) (g : T →+* T') (f' : R →+* T')
    (hf : ∀ r, g (f r) = f' r) (a b : Matrix (Fin m) (Fin m) R) (k : R) (u : Tˣ) (hu : f k = u) (u' : T'ˣ)
    (hu' : f' k = u') (h : a * b = k • 1) :
    (glOf f a b k u hu h).val.map g = (glOf f' a b k u' hu' h).val ∧
      ((glOf f a b k u hu h)⁻¹).val.map g = ((glOf f' a b k u' hu' h)⁻¹).val := by
  have e : g (u⁻¹ : Tˣ).val = (u'⁻¹ : T'ˣ).val := by
    have h1 : g (u⁻¹ : Tˣ).val * u'.val = 1 := by
      rw [← hu', ← hf, hu, ← map_mul, Units.inv_mul, map_one]
    calc g (u⁻¹ : Tˣ).val = g (u⁻¹ : Tˣ).val * (u'.val * (u'⁻¹ : T'ˣ).val) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  refine ⟨?_, ?_⟩
  · ext i j; simp [glOf, hf]
  · ext i j; simp [glOf, hf, e]
end gl

variable {E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E₁)} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E₁ A) {m : ℕ}

def primePowUnit (A : Type) [CommRing A] [Algebra ℤ_[p] A] (k : ℕ) : (BmaxPlusWithCoefficients p A)ˣ := (isUnit_p_bmaxPlusWithCoefficients.pow k).unit

theorem primePowUnit_val (A : Type) [CommRing A] [Algebra ℤ_[p] A] (k : ℕ) : (primePowUnit A k).val = (p : BmaxPlusWithCoefficients p A) ^ k := rfl

theorem coeff_prime_pow (A : Type) [CommRing A] [Algebra ℤ_[p] A] (k : ℕ) : aB (p := p) A ((p : A) ^ k) = (primePowUnit A k).val := by
  rw [primePowUnit_val, map_pow, map_natCast]

def pL (L : PadicCoeffField p) (k : ℕ) : Lˣ := Units.mk0 ((p : L) ^ k) (pow_ne_zero _ (fun h => natCast_prime_ne_zero_in_subfield L (by rw [h]; rfl)))

def toPointField (x : S.X) : A →+* S.fld x := (integersToField₃ (S.fld x)).comp (S.pt x).toRingHom

theorem jpi_p_pow (x : S.X) (k : ℕ) : toPointField S x ((p : A) ^ k) = (pL (S.fld x) k).val := by
  simp [toPointField, pL]

theorem map_point_coeff_eq_fieldEmbedding (x : S.X) (a : A) :
    (mx (S.pt x)).B (aB A a) = ιo (AlgHom.id ℤ_[p] (OE (S.fld x))) (toPointField S x a) := by
  show _ = ιo _ (integersToField₃ (S.fld x) (S.pt x a))
  rw [fieldEmbedding_integer_eq_coeff]
  simp only [aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

variable (a b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ) (h : ∀ ψ, a ψ * b ψ = (p : A) ^ k • 1)
def componentGL (ψ : ZMod F) : GL (Fin m) (BmaxPlusWithCoefficients p A) := glOf (aB A) (a ψ) (b ψ) _ (primePowUnit A k) (coeff_prime_pow A k) (h ψ)
def acL (x : S.X) (ψ : ZMod F) : GL (Fin m) (S.fld x) := glOf (toPointField S x) (a ψ) (b ψ) _ _ (jpi_p_pow S x k) (h ψ)

theorem componentGL_map_point (x : S.X) (ψ : ZMod F) :
    (componentGL a b k h ψ).val.map (mx (S.pt x)).B = (acL S a b k h x ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))) ∧
      ((componentGL a b k h ψ)⁻¹).val.map (mx (S.pt x)).B =
        ((acL S a b k h x ψ)⁻¹).val.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))) := by
  have h1 := glOf_map (aB A) (mx (S.pt x)).B ((ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))).comp (toPointField S x))
    (fun r => map_point_coeff_eq_fieldEmbedding S x r) (a ψ) (b ψ) _ (primePowUnit A k) (coeff_prime_pow A k) (primePowUnit _ k) (by
      rw [RingHom.comp_apply, jpi_p_pow, primePowUnit_val, pL]; simp) (h ψ)
  have h2 := glOf_map (toPointField S x) (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))
    ((ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))).comp (toPointField S x))
    (fun r => rfl) (a ψ) (b ψ) _ _ (jpi_p_pow S x k) (primePowUnit _ k) (by
      rw [RingHom.comp_apply, jpi_p_pow, primePowUnit_val, pL]; simp) (h ψ)
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

variable (hε : Eps E₁ F ε)
include hε

theorem a0_map (x : S.X) :
    (cs (eB ε S.o) (fun ψ => (componentGL a b k h ψ).val)).map (mx (S.pt x)).B =
      cs (eB ε (inc (S.le x))) (fun ψ => (acL S a b k h x ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))) := by
  rw [cs_map]
  congr 1
  · funext ψ; rw [map_idempotent_eq_comp, S.pt_o]
  · funext ψ; exact (componentGL_map_point S a b k h x ψ).1

theorem monodromyOfComponents_map_point (x : S.X) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (N0L : Matrix (Fin m) (Fin m) (S.fld x))
    (hN0 : N0.map (mx (S.pt x)).B = N0L.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))) :
    (ncF S.o ε (componentGL a b k h) N0).map (mx (S.pt x)).B =
      cs (eB ε (inc (S.le x))) (fun ψ => (cyclicRecursion (fun ψ => (p : S.fld x) • (acL S a b k h x ψ).val)
        (fun ψ => ((acL S a b k h x ψ)⁻¹).val) N0L ψ.val).map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))) := by
  unfold ncF
  rw [cs_map]
  congr 1
  · funext ψ; rw [map_idempotent_eq_comp, S.pt_o]
  · funext ψ
    unfold cyc
    rw [map_itr, map_itr, hN0]
    congr 1
    · funext χ
      rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), (componentGL_map_point S a b k h x χ).1]
      simp
    · funext χ; exact (componentGL_map_point S a b k h x χ).2

theorem iso_x (x : S.X) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) (N0L : Matrix (Fin m) (Fin m) (S.fld x))
    (hN0 : N0.map (mx (S.pt x)).B = N0L.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))))
    (ao : ZMod F → GL (Fin m) (S.fld x)) (no : ZMod F → Matrix (Fin m) (Fin m) (S.fld x))
    (hno : ∀ ψ, no ψ * (ao ψ).val = (p : S.fld x) • ((ao ψ).val * no (ψ - 1)))
    (k0 : S.fld x) (hk : k0 ≠ 0) (c0 : GL (Fin m) (S.fld x))
    (hcons : pa (fun ψ => (acL S a b k h x ψ).val) F * c0.val = c0.val * (k0 ^ F • pa (fun ψ => (ao ψ).val) F))
    (hN : c0.val * no 0 = N0L * c0.val) (TA TN : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE (S.fld x))))
    (hTA : TA = cs (eB ε (inc (S.le x))) (fun ψ => (ao ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))))))
    (hTN : TN = cs (eB ε (inc (S.le x))) (fun ψ => (no ψ).map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))))) :
    IsSmoothlyIsomorphicPhiN ((cs (eB ε S.o) (fun ψ => (componentGL a b k h ψ).val)).map (mx (S.pt x)).B)
      ((ncF S.o ε (componentGL a b k h) N0).map (mx (S.pt x)).B)
      (ιo (AlgHom.id ℤ_[p] (OE (S.fld x))) k0 • TA) TN := by
  subst hTA hTN
  rw [a0_map S a b k h hε x, monodromyOfComponents_map_point S a b k h hε x N0 N0L hN0]
  exact iso_pt hε (inc (S.le x)) (acL S a b k h x) ao no N0L k0 hk c0 hno hcons hN
end
end GeneralLinearOfMatrix
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.GeneralLinearOfMatrix

namespace SemistableCompatibility
namespace IdempotentRingDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₁] (h : E ≤ E₁) {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E₁)} {m : ℕ}

theorem B_comp_inc {L : PadicCoeffField p} (hle : E₁ ≤ L) (y : BmaxPlusWithCoefficients p (OE E)) :
    (mx (inc hle)).B ((mx (inc h)).B y) = (mx (inc (h.trans hle))).B y :=
  Mor.B_comp (mx (inc h)) (mx (inc hle)) (mx (inc (h.trans hle))) (fun _ => Subtype.ext rfl) (fun _ => rfl) y

theorem mx_B_eB_id {R : Type} [CommRing R] [Algebra ℤ_[p] R] (o : OE E₁ →ₐ[ℤ_[p]] R) (ψ : ZMod F) :
    (mx o).B (eB ε (AlgHom.id ℤ_[p] (OE E₁)) ψ) = eB ε o ψ := by
  unfold eB
  rw [Mor.morphism_map_toBmax, Mor.R_comp (mx (AlgHom.id ℤ_[p] (OE E₁))) (mx o) (mx o) (fun _ => rfl) (fun _ => rfl)]

theorem ιo_map_id {R : Type} [CommRing R] [Algebra ℤ_[p] R] (o : OE E₁ →ₐ[ℤ_[p]] R) (x : E₁) :
    (mx o).B (ιo (AlgHom.id ℤ_[p] (OE E₁)) x) = ιo o x := by
  rw [map_ιo, AlgHom.comp_id]

theorem ιo_incl {L : PadicCoeffField p} (hle : E₁ ≤ L) (x : E₁) :
    (mx (inc hle)).B (ιo (AlgHom.id ℤ_[p] (OE E₁)) x) = ιo (AlgHom.id ℤ_[p] (OE L)) (IntermediateField.inclusion hle x) := by
  rw [ιo_map_id]
  exact (ιo_inc hle _ _ (fun _ => rfl) _).symm

theorem dec_fld {L : PadicCoeffField p} (hle : E₁ ≤ L) (X : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (x : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hX : X.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁))) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁))))) :
    X.map (mx (inc (h.trans hle))).B = cs (eB ε (inc hle))
      (fun ψ => ((x ψ).map (IntermediateField.inclusion hle)).map (ιo (AlgHom.id ℤ_[p] (OE L)))) := by
  have e1 : X.map (mx (inc (h.trans hle))).B = (X.map (mx (inc h)).B).map (mx (inc hle)).B := by
    ext i j; exact (B_comp_inc h hle _).symm
  rw [e1, hX, cs_map]
  congr 1
  · funext ψ; exact mx_B_eB_id _ ψ
  · funext ψ; ext i j
    simp only [Matrix.map_apply]
    exact ιo_incl hle _

theorem dec_ring {A : Type} [CommRing A] [Algebra ℤ_[p] A] (o : OE E₁ →ₐ[ℤ_[p]] A) (X : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (x : ZMod F → Matrix (Fin m) (Fin m) E₁)
    (hX : X.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE E₁))) (fun ψ => (x ψ).map (ιo (AlgHom.id ℤ_[p] (OE E₁))))) :
    X.map (mx (o.comp (inc h))).B = cs (eB ε o) (fun ψ => (x ψ).map (ιo o)) := by
  have e1 : X.map (mx (o.comp (inc h))).B = (X.map (mx (inc h)).B).map (mx o).B := by
    ext i j; simp [Mor.B_comp (mx (inc h)) (mx o) (mx (o.comp (inc h))) (fun _ => rfl) (fun _ => rfl)]
  rw [e1, hX, cs_map]
  congr 1
  · funext ψ; exact mx_B_eB_id _ ψ
  · funext ψ; ext i j
    simp only [Matrix.map_apply]
    exact ιo_map_id _ _

theorem phi_pt {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E₁ A) (x : S.X) (F' g : ℕ) (hF : F = 2 * F')
    (a b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ) (hab : ∀ ψ, a ψ * b ψ = (p : A) ^ k • 1)
    (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A)
    (hprod : (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m => α (i.val + 1) * β i.val) * U))
    (X : Fin m → Qp p) (hX : ∀ i : Fin m, ((toPointField S x (α (i.val + 1) * β i.val) : S.fld x) : Qp p) = (p : Qp p) ^ (2 * g) * X i)
    (Uq : Matrix (Fin m) (Fin m) (Qp p)) (hU : (U.map (toPointField S x)).map (algebraMap (S.fld x) (Qp p)) = Uq) :
    (pa (fun ψ => (acL S a b k hab x ψ).val) F).map (algebraMap (S.fld x) (Qp p)) =
      (p : Qp p) ^ ((m - 1) * g * F) • (Matrix.diagonal X * Uq) := by
  let f : A →+* Qp p := (algebraMap (S.fld x) (Qp p)).comp (toPointField S x)
  have e1 : (pa (fun ψ => (acL S a b k hab x ψ).val) F).map (algebraMap (S.fld x) (Qp p)) =
      (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod.map f := by
    rw [pa_period_eq_prod_ofFn, ← RingHom.mapMatrix_apply, map_list_prod, ← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn,
      List.map_ofFn]
    congr 1
  have e2 := congrArg (fun M => M.map f) hprod
  simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, map_pow, map_natCast] at e2
  have hp : ((p : Qp p)) ^ (2 * g) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [e1]
  have e3 : (Matrix.diagonal (fun i : Fin m => α (i.val + 1) * β i.val)).map f =
      (p : Qp p) ^ (2 * g) • Matrix.diagonal X := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      exact hX i
    · simp [hij]
  have e4 : U.map f = Uq := by rw [← hU]; ext; rfl
  rw [e3, e4] at e2
  apply smul_right_injective _ hp
  simp only
  rw [e2, smul_smul, Matrix.smul_mul, smul_smul, hF]
  congr 1
  have : (m - 1) * g * (2 * F') = (m - 1) * (2 * g) * F' := by ring
  rw [this, mul_comm]
end
end IdempotentRingDecomposition
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate

namespace SemistableCompatibility
namespace ScalarFamilyRecursion
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E₂ : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom E₂ A) {m : ℕ}
  (M : ℕ) (zl : Fin m → OE E₂)

def lf (i : Fin m) : A := (p : A) ^ M * S.s - S.o (zl i)

variable (κ κs : Fin m → OE E₂) (W : Fin m → A) (hh hh' N : ℕ)
def nuF (i : ℕ) : A := if h : i < m then S.o (κ ⟨i, h⟩) * lf S M zl ⟨i, h⟩ ^ m else (p : A) ^ (hh' + m * (N + M))
def nuStar (i : ℕ) : A := if h : i < m then S.o (κs ⟨i, h⟩) * W ⟨i, h⟩ ^ m else 1
def nu1 : A := (p : A) ^ hh * ∏ j, lf S M zl j
def nu2 : A := ∏ j, W j

variable (hW : ∀ i, W i * lf S M zl i = (p : A) ^ (N + M))
include hW

theorem nu1_mul_nu2 : nu1 S M zl hh * nu2 W = (p : A) ^ (hh + m * (N + M)) := by
  unfold nu1 nu2
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [mul_comm (lf S M zl _), hW]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, mul_comm (N + M)]

theorem nu_mul_nuStar_eq_prime_pow (hκ : ∀ i, κ i * κs i = (p : OE E₂) ^ hh') (j : ℕ) :
    nuF S M zl κ hh' N j * nuStar S κs W j = (p : A) ^ (hh' + m * (N + M)) := by
  unfold nuF nuStar
  split_ifs with h
  · calc S.o (κ ⟨j, h⟩) * lf S M zl ⟨j, h⟩ ^ m * (S.o (κs ⟨j, h⟩) * W ⟨j, h⟩ ^ m) =
        S.o (κ ⟨j, h⟩ * κs ⟨j, h⟩) * (W ⟨j, h⟩ * lf S M zl ⟨j, h⟩) ^ m := by rw [map_mul]; ring
      _ = _ := by rw [hκ, hW, map_pow, map_natCast, ← pow_mul, ← pow_add, mul_comm (N + M) m]
  · rw [mul_one]
omit hW

theorem nu_prod (hp : ∏ j, κ j = (p : OE E₂) ^ (hh * m)) :
    ∏ j ∈ Finset.range m, nuF S M zl κ hh' N j = nu1 S M zl hh ^ m := by
  rw [← Fin.prod_univ_eq_prod_range]
  unfold nuF nu1
  simp only [Fin.is_lt, dite_true, Fin.eta]
  rw [Finset.prod_mul_distrib, ← map_prod, hp, map_pow, map_natCast, mul_pow, ← pow_mul, Finset.prod_pow]

theorem nu_step (i j : Fin m) (F : ℕ) (hk : κ j = (p : OE E₂) ^ F * κ i) (hz : zl j = zl i) :
    nuF S M zl κ hh' N j = (p : A) ^ F * nuF S M zl κ hh' N i := by
  unfold nuF
  simp only [Fin.is_lt, dite_true, Fin.eta]
  unfold lf
  rw [hk, hz, map_mul, map_pow, map_natCast]; ring

include hW in
theorem nu_pt {L : PadicCoeffField p} (π : A →ₐ[ℤ_[p]] OE L) (hle : E₂ ≤ L) (ho : π.comp S.o = inc hle) (s0 : Qp p)
    (hs : ((π S.s : OE L) : Qp p) = s0) (i : Fin m) :
    ((π (nuF S M zl κ hh' N i * nu2 W) : OE L) : Qp p) * ∏ j, ((p : Qp p) ^ M * s0 - (zl j : Qp p)) =
      (κ i : Qp p) * ((p : Qp p) ^ M * s0 - (zl i : Qp p)) ^ m * (p : Qp p) ^ (m * (N + M)) := by
  have hv : ∀ a, ((π (S.o a) : OE L) : Qp p) = (a : Qp p) := fun a => by
    rw [← AlgHom.comp_apply, ho]; rfl
  have hl : ∀ j, ((π (lf S M zl j) : OE L) : Qp p) = (p : Qp p) ^ M * s0 - (zl j : Qp p) := fun j => by
    unfold lf; rw [map_sub, map_mul, map_pow, map_natCast]; push_cast; rw [hs, hv]
  have hw : ∀ j, ((π (W j) : OE L) : Qp p) * ((p : Qp p) ^ M * s0 - (zl j : Qp p)) = (p : Qp p) ^ (N + M) := by
    intro j
    have := congrArg (fun a => ((π a : OE L) : Qp p)) (hW j)
    simp only [map_mul, map_pow, map_natCast] at this
    push_cast at this
    rw [← hl, ← this]
  unfold nuF nu2
  simp only [Fin.is_lt, dite_true, Fin.eta]
  rw [map_mul, map_mul, map_pow, map_prod]
  push_cast
  rw [hv, hl, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hw]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (N + M), mul_assoc]
end
end ScalarFamilyRecursion
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix

namespace SemistableCompatibility
namespace ScalarFamilyAtPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) {m : ℕ}

theorem key_Y (P s y : Qp p) (hP : P ≠ 0) (hy : y ≠ 1) :
    (y - 1) / P * (P * s - P * (1 / (1 - y))) = 1 + s * (y - 1) := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  field_simp
  ring

theorem nu_val (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) (M N hh hh' : ℕ)
    (y xx : Fin m → Qp p) (u : Qp p) (hy : ∀ i, y i ≠ 1) (hu : u ≠ 0) (hs0 : ∀ j, 1 + s0 * (y j - 1) ≠ 0)
    (zl : Fin m → OE E₂) (hzl : ∀ i, (zl i : Qp p) = (p : Qp p) ^ M * (1 / (1 - y i)))
    (κ : Fin m → OE E₂)
    (hκ : ∀ i, (κ i : Qp p) = (p : Qp p) ^ hh * (xx i * ((y i - 1) / (p : Qp p) ^ M) ^ m /
      (u * ∏ j, ((y j - 1) / (p : Qp p) ^ M))))
    (W : Fin m → A) (hW : ∀ i, W i * lf S₂ M zl i = (p : A) ^ (N + M)) (i : Fin m) :
    ((S₂.pt x (nuF S₂ M zl κ hh' N i * nu2 W) : OE (S₂.fld x)) : Qp p) =
      (p : Qp p) ^ (hh + m * (N + M)) * (xx i * (1 + s0 * (y i - 1)) ^ m / (u * ∏ j, (1 + s0 * (y j - 1)))) := by
  have h1 := nu_pt S₂ M zl κ W hh' N hW (S₂.pt x) (S₂.le x) (S₂.pt_o x) s0 hs i
  simp only [hzl, hκ] at h1
  exact val_X (p : Qp p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) M hh N xx y hy u hu s0 hs0 i _ h1

def monodromyScalar (M : ℕ) (zv : OE E₂) (e : E₂) : BmaxPlusWithCoefficients p A :=
  ιo S₂.o e * aB A ((p : A) ^ M * S₂.s - S₂.o zv) ^ m

theorem unit_of (a b : BmaxPlusWithCoefficients p A) (h : a * b = 1) : IsUnit a := ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem isUnit_monodromyScalar (M N : ℕ) (zv : OE E₂) (e : E₂) (he : e ≠ 0) (Wv : A)
    (hWv : Wv * ((p : A) ^ M * S₂.s - S₂.o zv) = (p : A) ^ (N + M)) : IsUnit (monodromyScalar S₂ (m := m) M zv e) := by
  refine IsUnit.mul ?_ (IsUnit.pow _ ?_)
  · exact unit_of _ (ιo S₂.o e⁻¹) (by rw [← map_mul, mul_inv_cancel₀ he, map_one])
  · have : aB (p := p) A Wv * aB A ((p : A) ^ M * S₂.s - S₂.o zv) = (primePowUnit A (N + M)).val := by
      rw [← map_mul, hWv, coeff_prime_pow]
    exact unit_of _ (((primePowUnit A (N + M))⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val * aB A Wv) (by rw [mul_comm, mul_assoc, this, Units.inv_mul])

theorem monodromyScalar_mem (M : ℕ) (zv : OE E₂) (e : E₂) : monodromyScalar S₂ (m := m) M zv e ∈ SemistableCompatibility.FrobeniusFixedSmoothConstants.frobeniusFixedSmooth A :=
  Subring.mul_mem _ (SemistableCompatibility.FrobeniusFixedSmoothConstants.ιo_mem _ _) (Subring.pow_mem _ (SemistableCompatibility.FrobeniusFixedSmoothConstants.aB_mem _) _)

theorem monodromyScalar_at_point (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) (M : ℕ) (zv : OE E₂)
    (e : E₂) : ∃ l : S₂.fld x, (l : Qp p) = (e : Qp p) * ((p : Qp p) ^ M * s0 - (zv : Qp p)) ^ m ∧
      (mx (S₂.pt x)).B (monodromyScalar S₂ (m := m) M zv e) = ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x))) l := by
  refine ⟨IntermediateField.inclusion (S₂.le x) e * integersToField₃ _ (S₂.pt x ((p : A) ^ M * S₂.s - S₂.o zv)) ^ m, ?_, ?_⟩
  · have hv : ((S₂.pt x (S₂.o zv) : OE (S₂.fld x)) : Qp p) = (zv : Qp p) := by
      rw [← AlgHom.comp_apply, S₂.pt_o]; rfl
    have e1 : ((integersToField₃ _ (S₂.pt x ((p : A) ^ M * S₂.s - S₂.o zv)) : S₂.fld x) : Qp p) =
        (p : Qp p) ^ M * s0 - (zv : Qp p) := by
      rw [coe_jL_apply, map_sub, map_mul, map_pow, map_natCast]; push_cast; rw [hs, hv]
    rw [IntermediateField.coe_mul, IntermediateField.coe_pow, e1]; rfl
  · unfold monodromyScalar
    rw [map_mul, map_pow, map_ιo, map_mul, map_pow]
    congr 1
    · rw [← ιo_inc (S₂.le x) ((S₂.pt x).comp S₂.o) (AlgHom.id ℤ_[p] (OE (S₂.fld x))) (fun y => by rw [S₂.pt_o]; rfl)]
    · congr 1
      exact map_point_coeff_eq_fieldEmbedding S₂ x _
end
end ScalarFamilyAtPoints
end SemistableCompatibility
end
