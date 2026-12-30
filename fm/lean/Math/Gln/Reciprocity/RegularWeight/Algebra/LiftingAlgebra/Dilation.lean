import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Localization.FractionRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
section

noncomputable section
namespace FramedDeformation
namespace GaloisMovePrimes

theorem lift_hom {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed M] (f : K →+* M) :
    ∃ g : L →+* M, ∀ x, g (algebraMap K L x) = f x := by
  let := f.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] M).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem move {S K L : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field K] [Field L]
    [Algebra S K] [IsFractionRing S K] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [IsGalois K L]
    (P Q : Ideal (integralClosure S L)) [P.IsPrime] [Q.IsPrime]
    (h : P.under S = Q.under S) :
    ∃ τ : integralClosure S L ≃ₐ[S] integralClosure S L, ∀ b, b ∈ Q ↔ τ b ∈ P := by
  have := integralClosure.isFractionRing_of_finite_extension (A := S) K L
  let := IsIntegralClosure.MulSemiringAction S K L (integralClosure S L)
  have := Algebra.isInvariant_of_isGalois S K L (integralClosure S L)
  have : SMulCommClass Gal(L/K) S (integralClosure S L) := ⟨fun g s b => by
    show galRestrict S K L _ g (s • b) = s • galRestrict S K L _ g b
    exact map_smul _ _ _⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq S (integralClosure S L) Gal(L/K) P Q h
  refine ⟨galRestrict S K L _ g⁻¹, fun b => ?_⟩
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl


theorem core {S A K L M : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [CommRing A]
    [IsDomain A] [Algebra S A] [Algebra.IsIntegral S A] [Field K] [Field L] [Field M]
    [Algebra S K] [IsFractionRing S K] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [Algebra S M] [FaithfulSMul S M] [FiniteDimensional K L] [IsGalois K L]
    (σ : S →+* S) (q : Ideal S) [q.IsPrime] (hq : q.comap σ = q) (p : Ideal A) [p.IsPrime]
    (hp : p.comap (algebraMap S A) = q) (eL : A →+* L) (he : ∀ s, eL (algebraMap S A s) = algebraMap S L s)
    (hinj : Function.Injective eL) (g : L →+* M) (hg : ∀ s, g (algebraMap S L s) = algebraMap S M (σ s)) :
    ∃ (f : A →+* integralClosure S M) (Pb : Ideal (integralClosure S M)), Pb.IsPrime ∧
      Pb.comap (algebraMap S (integralClosure S M)) = q ∧ Pb.comap f = p ∧
      ∀ s, f (algebraMap S A s) = algebraMap S (integralClosure S M) (σ s) := by
  have hgi : ∀ b : integralClosure S L, g b ∈ integralClosure S M := fun b =>
    IsIntegral.map_of_comp_eq σ g (RingHom.ext fun s => (hg s).symm) b.2
  have hei : ∀ a : A, eL a ∈ integralClosure S L := fun a =>
    IsIntegral.map_of_comp_eq (RingHom.id S) eL (RingHom.ext fun s => (he s).symm)
      (Algebra.IsIntegral.isIntegral a)
  let gB : integralClosure S L →+* integralClosure S M :=
    (g.comp (algebraMap (integralClosure S L) L)).codRestrict (integralClosure S M) hgi
  let aB : A →+* integralClosure S L := eL.codRestrict (integralClosure S L) hei
  have haB : ∀ s, aB (algebraMap S A s) = algebraMap S _ s := fun s => Subtype.ext (he s)
  have hgB : ∀ s, gB (algebraMap S _ s) = algebraMap S (integralClosure S M) (σ s) :=
    fun s => Subtype.ext (hg s)
  have hW : FaithfulSMul S (integralClosure S M) := (faithfulSMul_iff_algebraMap_injective _ _).2
    (fun x y h => FaithfulSMul.algebraMap_injective S M (congrArg Subtype.val h))
  obtain ⟨Pb, hPb, hPq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure S M) q (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective S _)]; exact bot_le)
  let _ : Algebra A (integralClosure S L) := aB.toAlgebra
  have : IsScalarTower S A (integralClosure S L) :=
    IsScalarTower.of_algebraMap_eq fun s => (haB s).symm
  have : Algebra.IsIntegral A (integralClosure S L) := Algebra.IsIntegral.tower_top S
  obtain ⟨r, hr, hrp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure S L) p (by
      have : RingHom.ker (algebraMap A (integralClosure S L)) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).1 fun x y h => hinj (congrArg Subtype.val h)
      rw [this]; exact bot_le)
  have hr' : (Pb.comap gB).IsPrime := Ideal.comap_isPrime _ _
  have hund : (Pb.comap gB).under S = r.under S := by
    ext s
    have h1 : s ∈ (Pb.comap gB).under S ↔ σ s ∈ q := by
      rw [← hPq]
      show gB (algebraMap S _ s) ∈ Pb ↔ _
      rw [hgB]; rfl
    have h2 : s ∈ r.under S ↔ s ∈ q := by
      rw [← hp, ← hrp, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap,
        ← IsScalarTower.algebraMap_apply]
    rw [h1, h2, ← Ideal.mem_comap, hq]
  obtain ⟨τ, hτ⟩ := move (K := K) (Pb.comap gB) r hund
  refine ⟨gB.comp ((τ : _ →+* _).comp aB), Pb, hPb, hPq, ?_, fun s => ?_⟩
  · ext a
    rw [← hrp, Ideal.mem_comap, Ideal.mem_comap, hτ]
    rfl
  · show gB (τ (aB (algebraMap S A s))) = _
    rw [haB, AlgEquiv.commutes, hgB]

theorem exists_gal {S A K : Type} [CommRing S] [IsDomain S] [CommRing A] [IsDomain A] [Field K]
    [Algebra S A] [FaithfulSMul S A] [Module.Finite S A] [Algebra S K] [IsFractionRing S K]
    [CharZero K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra S L) (_ : IsScalarTower S K L)
      (_ : FiniteDimensional K L) (_ : IsGalois K L) (eL : A →+* L),
      Function.Injective eL ∧ ∀ s, eL (algebraMap S A s) = algebraMap S L s := by
  have hSK : FaithfulSMul S (AlgebraicClosure K) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq S K (AlgebraicClosure K)]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective S K))
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
  let e : A →ₐ[S] AlgebraicClosure K := IsAlgClosed.lift
  have hfg : (⊤ : Submodule S A).FG := Module.Finite.fg_top
  obtain ⟨t, ht⟩ := hfg
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (e '' (t : Set A))
  have := (t.finite_toSet.image e).to_subtype
  have hE : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure K E (AlgebraicClosure K)
  have hEL : E ≤ L := IntermediateField.le_normalClosure E
  have hmem : ∀ a, e a ∈ L := fun a => by
    have ha : a ∈ Submodule.span S (t : Set A) := ht ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact hEL (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx =>
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply S K]
      exact mul_mem (L.algebraMap_mem _) hx
  have hgal : IsGalois K L := {}
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hgal,
    (e : A →+* AlgebraicClosure K).codRestrict L hmem, ?_, fun s => Subtype.ext (e.commutes s)⟩
  have h0 : RingHom.ker (e : A →+* AlgebraicClosure K) = ⊥ := by
    have := RingHom.ker_isPrime (e : A →+* AlgebraicClosure K)
    refine Ideal.eq_bot_of_comap_eq_bot (R := S) ?_
    rw [eq_bot_iff]
    intro s hs
    have h1 : algebraMap S (AlgebraicClosure K) s = 0 := by
      rw [← e.commutes]; exact hs
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective S _)).1 h1
  intro x y h
  exact (RingHom.injective_iff_ker_eq_bot _).2 h0 (congrArg Subtype.val h)

theorem exists_dom {S A : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [CharZero S]
    [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A] [Module.Finite S A]
    (σ : S →+* S) (hσ : Function.Injective σ) (q : Ideal S) [q.IsPrime] (hq : q.comap σ = q)
    (p : Ideal A) [p.IsPrime] (hp : p.comap (algebraMap S A) = q) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra S C) (ι : A →+* C) (P : Ideal C),
      Function.Injective (algebraMap S C) ∧ Module.Finite S C ∧ P.IsPrime ∧
      P.comap (algebraMap S C) = q ∧ P.comap ι = p ∧
      (∀ s, ι (algebraMap S A s) = algebraMap S C (σ s)) ∧
      Algebra.adjoin S (Set.range ι) = ⊤ := by
  let K := FractionRing S
  have : CharZero K := IsFractionRing.charZero S
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
  obtain ⟨L, _, _, _, _, _, _, eL, hinj, he⟩ := exists_gal (S := S) (A := A) (K := K)
  let M := AlgebraicClosure K
  have hSM : Function.Injective (algebraMap S M) := by
    rw [IsScalarTower.algebraMap_eq S K M]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective S K)
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective _ _).2 hSM
  let σK : K →+* M := IsFractionRing.lift (g := (algebraMap S M).comp σ) (hSM.comp hσ)
  obtain ⟨g, hg⟩ := lift_hom (L := L) σK
  obtain ⟨f, Pb, hPb, hPq, hPp, hf⟩ := core (K := K) (M := M) σ q hq p hp eL he hinj g (fun s => by
    rw [IsScalarTower.algebraMap_apply S K L, hg]
    exact IsFractionRing.lift_algebraMap _ _)
  have hfg : (⊤ : Submodule S A).FG := Module.Finite.fg_top
  obtain ⟨t, ht⟩ := hfg
  let C : Subalgebra S (integralClosure S M) := Algebra.adjoin S (f '' (t : Set A))
  have hmem : ∀ a, f a ∈ C := fun a => by
    have ha : a ∈ Submodule.span S (t : Set A) := ht ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx =>
      rw [Algebra.smul_def, map_mul, hf]
      exact mul_mem (C.algebraMap_mem _) hx
  have hfin : Module.Finite S C := by
    have h1 : C.FG := by
      classical
      exact ⟨t.image f, by rw [Finset.coe_image]⟩
    have h2 : Algebra.FiniteType S C := (Subalgebra.fg_iff_finiteType C).1 h1
    have h3 : Algebra.IsIntegral S C := ⟨fun x => by
      have := (Algebra.IsIntegral.isIntegral (R := S) (x : integralClosure S M))
      exact (CompatibilityTheory.isIntegral_algebraMap_iff (B := integralClosure S M) Subtype.val_injective).1 this⟩
    exact Algebra.IsIntegral.finite
  let ι : A →+* C := f.codRestrict C hmem
  have hι : ∀ a, ((ι a : C) : integralClosure S M) = f a := fun _ => rfl
  have hcomap : ∀ s, ((algebraMap S C s : C) : integralClosure S M) = algebraMap S _ s := fun _ => rfl
  refine ⟨C, inferInstance, inferInstance, inferInstance, ι, Pb.comap (algebraMap C _), ?_, hfin,
    Ideal.comap_isPrime _ _, ?_, ?_, fun s => Subtype.ext (hf s), ?_⟩
  · intro x y h
    exact FaithfulSMul.algebraMap_injective S (integralClosure S M) (by
      have := congrArg Subtype.val h
      exact this)
  · rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, hPq]
  · rw [Ideal.comap_comap, ← hPp]; rfl
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, -, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap s => exact Subalgebra.algebraMap_mem _ s
    | add x y hx hy h1 h2 => exact add_mem h1 h2
    | mul x y hx hy h1 h2 => exact mul_mem h1 h2

end GaloisMovePrimes
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace PointOfQuotient

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def epsA (e : ℕ) : PS E e →ₐ[OE E] OE E :=
  { (MvPowerSeries.constantCoeff : PS E e →+* OE E) with
    commutes' := fun o => MvPowerSeries.constantCoeff_C o }

theorem epsA_scale (e : ℕ) (c : OE E) (f : PS E e) : epsA e (DilatationStatements.sc e c f) = epsA e f := by
  show MvPowerSeries.constantCoeff _ = MvPowerSeries.constantCoeff _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.rescaleAlgHom_apply,
    MvPowerSeries.coeff_rescale]
  simp

theorem sc_inj (e : ℕ) {c : OE E} (hc : c ≠ 0) : Function.Injective (DilatationStatements.sc e c) := fun f g h => by
  refine MvPowerSeries.ext fun n => ?_
  have := congrArg (MvPowerSeries.coeff n) h
  rw [MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.rescaleAlgHom_apply,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale] at this
  have hne : (n.prod fun _ m => c ^ m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hc
  exact mul_left_cancel₀ hne this

theorem z_phi (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (e : ℕ) (φ : PS E e →ₐ[OE E] A.R)
    (z : OPt A) (hX : ∀ i, z (φ (MvPowerSeries.X i)) = 0) (s : PS E e) : z (φ s) = epsA e s := by
  have h : (Algebra.ofId (OE E) A.R).comp (z.comp φ) = (Algebra.ofId (OE E) A.R).comp (epsA e) :=
    PolarisedDeformation.ca2.ps_ext fd fun i => by
      have h1 : epsA e (MvPowerSeries.X i : PS E e) = 0 := MvPowerSeries.constantCoeff_X i
      simp only [AlgHom.comp_apply, hX, h1, map_zero]
  have h2 := congrArg z (DFunLike.congr_fun h s)
  simpa [Algebra.ofId_apply] using h2

theorem pt_of_quot {C : Type} [CommRing C] [Algebra (OE E) C] (P : Ideal C) [P.IsPrime]
    (h1 : ∀ x : C, ∃ o : OE E, x - algebraMap (OE E) C o ∈ P)
    (h2 : ∀ o : OE E, algebraMap (OE E) C o ∈ P → o = 0) :
    ∃ z' : C →ₐ[OE E] OE E, ∀ x o, x - algebraMap (OE E) C o ∈ P → z' x = o := by
  let u : OE E →ₐ[OE E] C ⧸ P := Algebra.ofId _ _
  have hu : ∀ o, u o = Ideal.Quotient.mk P (algebraMap (OE E) C o) := fun _ => rfl
  have hb : Function.Bijective u := by
    refine ⟨(injective_iff_map_eq_zero u).2 fun o ho => h2 o ?_, fun y => ?_⟩
    · rw [hu] at ho; exact Ideal.Quotient.eq_zero_iff_mem.1 ho
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨o, ho⟩ := h1 x
      exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  let w := AlgEquiv.ofBijective u hb
  refine ⟨(w.symm : C ⧸ P →ₐ[OE E] OE E).comp (Ideal.Quotient.mkₐ (OE E) P), fun x o h => ?_⟩
  show w.symm (Ideal.Quotient.mk P x) = o
  rw [AlgEquiv.symm_apply_eq]
  exact Ideal.Quotient.eq.2 h

end PointOfQuotient

namespace DilatationStatements
open PointOfQuotient

theorem compPt_holds : CompPt := by
  intro l _ E A e φ z c fd hA hinj hfin hX hc0 hc1
  have : IsDomain (PS E e) := NoZeroDivisors.to_isDomain _
  have : IsIntegrallyClosed (PS E e) := (PolarisedDeformation.ca2.isCompletelyIntegrallyClosed_powerSeries e).closed
  have hO : Function.Injective (algebraMap (OE E) (PS E e)) := fun a b h => by
    have := congrArg (epsA e) h
    simpa using this
  have : CharZero (PS E e) := charZero_of_injective_algebraMap hO
  let _ : Algebra (PS E e) A.R := (φ : PS E e →+* A.R).toAlgebra
  have : FaithfulSMul (PS E e) A.R := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (PS E e) A.R := hfin
  have hq0 : (RingHom.ker (epsA e : PS E e →ₐ[OE E] OE E)).IsPrime := RingHom.ker_isPrime _
  have hp0 : (RingHom.ker z).IsPrime := RingHom.ker_isPrime _
  obtain ⟨C, _, _, _, ι, P, hCi, hCf, hP, hPq, hPp, hι, hadj⟩ :=
    GaloisMovePrimes.exists_dom (S := PS E e) (A := A.R) (sc e c : PS E e →+* PS E e) (sc_inj e hc0)
      (RingHom.ker (epsA e : PS E e →ₐ[OE E] OE E))
      (by ext f; show epsA e (sc e c f) = 0 ↔ epsA e f = 0; rw [epsA_scale]) (RingHom.ker z)
      (by ext s; show z (φ s) = 0 ↔ epsA e s = 0; rw [z_phi fd A e φ z hX])
  let _ : Algebra (OE E) C := ((algebraMap (PS E e) C).comp (algebraMap (OE E) (PS E e))).toAlgebra
  have hts : IsScalarTower (OE E) (PS E e) C := .of_algebraMap_eq' rfl
  have hιO : ∀ o : OE E, ι (algebraMap (OE E) A.R o) = algebraMap (OE E) C o := fun o => by
    have h1 : algebraMap (OE E) A.R o = algebraMap (PS E e) A.R (algebraMap (OE E) (PS E e) o) :=
      (φ.commutes o).symm
    rw [h1, hι]
    show algebraMap (PS E e) C (sc e c _) = _
    rw [AlgHom.commutes]; rfl
  let ι' : A.R →ₐ[OE E] C := { ι with commutes' := hιO }
  have hmemP : ∀ s : PS E e, epsA e s = 0 → algebraMap (PS E e) C s ∈ P := fun s hs => by
    have : s ∈ P.comap (algebraMap (PS E e) C) := hPq ▸ hs
    exact this
  have h1 : ∀ x : C, ∃ o : OE E, x - algebraMap (OE E) C o ∈ P := fun x => by
    have hx : x ∈ Algebra.adjoin (PS E e) (Set.range ι) := hadj ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      refine ⟨z a, ?_⟩
      have h2 : a - algebraMap (OE E) A.R (z a) ∈ P.comap ι := by
        rw [hPp]
        show z _ = 0
        rw [map_sub, AlgHom.commutes]
        exact sub_eq_zero.2 rfl
      rw [Ideal.mem_comap, map_sub, hιO] at h2
      exact h2
    | algebraMap s =>
      refine ⟨epsA e s, ?_⟩
      have h2 := hmemP (s - algebraMap (OE E) (PS E e) (epsA e s)) (by
        rw [map_sub, AlgHom.commutes]; exact sub_eq_zero.2 rfl)
      rw [map_sub, ← IsScalarTower.algebraMap_apply] at h2
      exact h2
    | add x y _ _ hx hy =>
      obtain ⟨o₁, h₁⟩ := hx
      obtain ⟨o₂, h₂⟩ := hy
      refine ⟨o₁ + o₂, ?_⟩
      have := add_mem h₁ h₂
      rw [map_add]
      convert this using 1
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨o₁, h₁⟩ := hx
      obtain ⟨o₂, h₂⟩ := hy
      refine ⟨o₁ * o₂, ?_⟩
      have := add_mem (P.mul_mem_right y h₁) (P.mul_mem_left (algebraMap (OE E) C o₁) h₂)
      rw [map_mul]
      convert this using 1
      ring
  have h2 : ∀ o : OE E, algebraMap (OE E) C o ∈ P → o = 0 := fun o ho => by
    have h3 : algebraMap (OE E) (PS E e) o ∈ P.comap (algebraMap (PS E e) C) := ho
    rw [hPq] at h3
    have h4 : epsA e (algebraMap (OE E) (PS E e) o) = 0 := h3
    simpa using h4
  obtain ⟨z', hz'⟩ := PointOfQuotient.pt_of_quot P h1 h2
  refine ⟨C, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom (OE E) (PS E e) C, ι', z',
    hCi, RingHom.finite_algebraMap.2 hCf, AlgHom.ext fun s => hι s, AlgHom.ext fun a => hz' _ _ ?_⟩
  have h5 : a - algebraMap (OE E) A.R (z a) ∈ P.comap ι := by
    rw [hPp]
    show z _ = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_eq_zero.2 rfl
  rw [Ideal.mem_comap, map_sub, hιO] at h5
  exact h5

end DilatationStatements
end FramedDeformation

end
end
section

open IsLocalRing Polynomial
open scoped PowerSeries

noncomputable section
namespace FramedDeformation
namespace IntegralScalingDenominators

theorem wp {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] (F : S[X])
    (k : ℕ) (hk : IsUnit (F.coeff k)) :
    ∃ G Q : S[X], G.Monic ∧ F = G * Q ∧ IsUnit (Q.coeff 0) := by
  have hne : (F : S⟦X⟧).map (residue S) ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, map_zero] at h1
    exact (residue_eq_zero_iff _).1 h1 |> fun h2 => (mem_maximalIdeal _).1 h2 hk
  obtain ⟨G, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  have hD := H.isDistinguishedAt
  have hm : G.Monic := hD.monic
  have hW := hD.isWeierstrassDivisorAt'
  have hI : maximalIdeal S ≠ ⊤ := Ideal.IsPrime.ne_top'
  have hord : G.natDegree = (((G : S⟦X⟧)).map (Ideal.Quotient.mk (maximalIdeal S))).order.toNat := by
    have h0 := hD.coe_natDegree_eq_order_map (G : S⟦X⟧) 1
      (by rwa [map_one, ← Ideal.ne_top_iff_one]) (by simp)
    have h1 := congrArg ENat.toNat h0
    simpa using h1
  have hdeg : (F %ₘ G).degree <
      (((G : S⟦X⟧)).map (Ideal.Quotient.mk (maximalIdeal S))).order.toNat := by
    rw [← hord, ← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt F hm
  have hd0 : (0 : S[X]).degree <
      (((G : S⟦X⟧)).map (Ideal.Quotient.mk (maximalIdeal S))).order.toNat := by
    rw [degree_zero]; exact WithBot.bot_lt_coe _
  have heq : (G : S⟦X⟧) * h + ((0 : S[X]) : S⟦X⟧) =
      (G : S⟦X⟧) * ((F /ₘ G : S[X]) : S⟦X⟧) + ((F %ₘ G : S[X]) : S⟦X⟧) := by
    rw [Polynomial.coe_zero, add_zero, ← H.eq_mul, ← Polynomial.coe_mul, ← Polynomial.coe_add,
      add_comm, modByMonic_add_div]
  obtain ⟨h1, h2⟩ := hW.eq_of_mul_add_eq_mul_add hd0 hdeg heq
  refine ⟨G, F /ₘ G, hm, ?_, ?_⟩
  · have h3 := modByMonic_add_div F G
    rw [← h2, zero_add] at h3
    exact h3.symm
  · have h3 := H.isUnit
    rw [h1] at h3
    have h4 := h3.map (PowerSeries.constantCoeff (R := S))
    simpa using h4

variable {S C O : Type} [CommRing S] [CommRing C] [IsDomain C] [CommRing O]

theorem pw {K : Type} [CommRing K] (A y B : K) (M d j : ℕ) (hj : j ≤ d) (hy : A ^ M * y = B) :
    A ^ (M * d) * y ^ j = A ^ (M * (d - j)) * B ^ j := by
  subst hy
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

theorem clr {K : Type} [Field K] (a : C →+* K) (ψ : S →+* C) (W β : C) (y : K) (M : ℕ)
    (hy : a W ^ M * y = a β) (P : S[X]) :
    ∃ c : C, a W ^ (M * P.natDegree) * eval₂ (a.comp ψ) y P =
      a (ψ (P.coeff 0) * W ^ (M * P.natDegree) + β * c) := by
  refine ⟨∑ j ∈ Finset.range P.natDegree,
    ψ (P.coeff (j + 1)) * W ^ (M * (P.natDegree - (j + 1))) * β ^ j, ?_⟩
  have hs : ∀ j ∈ Finset.range P.natDegree, a W ^ (M * P.natDegree) *
      ((a.comp ψ) (P.coeff (j + 1)) * y ^ (j + 1)) =
      a β * a (ψ (P.coeff (j + 1)) * W ^ (M * (P.natDegree - (j + 1))) * β ^ j) := by
    intro j hj
    rw [mul_left_comm, pw _ y _ M _ _ (Finset.mem_range.1 hj) hy]
    simp only [RingHom.comp_apply, map_mul, map_pow, Nat.succ_eq_add_one]
    generalize M * (P.natDegree - (j + 1)) = m
    ring
  rw [eval₂_eq_sum_range, Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.sum_congr rfl hs,
    ← Finset.mul_sum, map_add, map_mul, map_mul, map_pow, map_sum, RingHom.comp_apply, pow_zero,
    mul_one]
  ring

theorem core [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] [IsDomain O] (ψ : S →+* C)
    (zc : C →+* O) (w : S) (β : C) (M c N k : ℕ) (Pc Fc : ℕ → S)
    (hP : ∑ i ∈ Finset.range N, ψ (Pc i) * β ^ i = 0)
    (hF : ∀ i, w ^ c * Fc i = Pc i * w ^ (M * i)) (hkN : k < N) (hk : IsUnit (Fc k))
    (hw : zc (ψ w) ≠ 0) (hβ : zc β = 0) :
    ∃ (n : ℕ) (g : Fin n → S),
      β ^ n + ∑ i : Fin n, ψ (g i) * ψ w ^ (M * (n - i)) * β ^ (i : ℕ) = 0 := by
  have hW : ψ w ≠ 0 := fun h => hw (by rw [h, map_zero])
  let a : C →+* FractionRing C := algebraMap C (FractionRing C)
  have ha : Function.Injective a := IsFractionRing.injective C (FractionRing C)
  have haW : a (ψ w) ≠ 0 := (map_ne_zero_iff a ha).2 hW
  obtain ⟨y, hy⟩ : ∃ y, a (ψ w) ^ M * y = a β :=
    ⟨a β / a (ψ w) ^ M, mul_div_cancel₀ _ (pow_ne_zero _ haW)⟩
  let F : S[X] := ∑ i ∈ Finset.range N, monomial i (Fc i)
  have hFk : F.coeff k = Fc k := by
    simp [F, coeff_monomial, hkN]
  obtain ⟨G, Q, hG, hFG, hQ⟩ := wp F k (hFk ▸ hk)
  have h1 : eval₂ (a.comp ψ) y F = 0 := by
    have h3 : a (ψ w) ^ c * eval₂ (a.comp ψ) y F = a (∑ i ∈ Finset.range N, ψ (Pc i) * β ^ i) := by
      simp only [F, eval₂_finsetSum, eval₂_monomial, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 := congrArg (a.comp ψ) (hF i)
      simp only [map_mul, map_pow, RingHom.comp_apply] at h4 ⊢
      rw [← mul_assoc, h4, ← hy, mul_pow, ← pow_mul]
      ring
    rw [hP, map_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ haW)
  rw [hFG, eval₂_mul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · refine ⟨G.natDegree, fun i => G.coeff i, ?_⟩
    have key : β ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree,
        ψ (G.coeff i) * ψ w ^ (M * (G.natDegree - i)) * β ^ i = 0 := by
      apply ha
      have h3 : a (ψ w) ^ (M * G.natDegree) * eval₂ (a.comp ψ) y G = 0 := by rw [h2, mul_zero]
      rw [map_zero, ← h3, eval₂_eq_sum_range, Finset.sum_range_succ, coeff_natDegree,
        hG.leadingCoeff, map_one, one_mul, mul_add, pw _ y _ M _ _ le_rfl hy, Nat.sub_self,
        mul_zero, pow_zero, one_mul, Finset.mul_sum, map_add, map_pow, map_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_left_comm, pw _ y _ M _ _ (Finset.mem_range.1 hi).le hy]
      simp only [RingHom.comp_apply, map_mul, map_pow]
      ring
    rw [Finset.sum_range] at key
    exact key
  · exfalso
    obtain ⟨c', hc'⟩ := clr a ψ (ψ w) β y M hy Q
    rw [h2, mul_zero] at hc'
    have h3 := ha (hc'.symm.trans (map_zero a).symm)
    have h4 := congrArg zc h3
    ((first | rewrite [map_add] at h4 | erw [map_add] at h4 | simp only [map_add] at h4 | skip); (first | rewrite [map_mul] at h4 | erw [map_mul] at h4 | simp only [map_mul] at h4 | skip); (first | rewrite [map_mul] at h4 | erw [map_mul] at h4 | simp only [map_mul] at h4 | skip); (first | rewrite [hβ] at h4 | erw [hβ] at h4 | simp only [hβ] at h4 | skip); (first | rewrite [zero_mul] at h4 | erw [zero_mul] at h4 | simp only [zero_mul] at h4 | skip); (first | rewrite [add_zero] at h4 | erw [add_zero] at h4 | simp only [add_zero] at h4 | skip); simp only [map_zero] at h4; (first | rewrite [map_pow] at h4 | erw [map_pow] at h4 | simp only [map_pow] at h4 | skip); (try with_reducible rfl))
    have h5 : IsUnit (zc (ψ (Q.coeff 0))) := (hQ.map ψ).map zc
    exact (mul_ne_zero h5.ne_zero (pow_ne_zero _ hw)) (by first | exact (h4) | apply (h4) | (unfold MvPolynomial.coeff at *; exact (h4)))

end IntegralScalingDenominators
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation
namespace IntegralScalingCoefficients

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sc_dec (e : ℕ) (c : OE E) (a : PS E e) : ∃ t : PS E e, DilatationStatements.sc e c a =
    algebraMap (OE E) (PS E e) (MvPowerSeries.constantCoeff a) +
      algebraMap (OE E) (PS E e) c * t := by
  let t : PS E e := fun n => if n = 0 then 0 else c ^ ((n.sum fun _ m => m) - 1) * MvPowerSeries.coeff n a
  have ht : ∀ n, MvPowerSeries.coeff n t =
      if n = 0 then 0 else c ^ ((n.sum fun _ m => m) - 1) * MvPowerSeries.coeff n a := fun n => rfl
  refine ⟨t, ?_⟩
  rw [show algebraMap (OE E) (PS E e) c = MvPowerSeries.C c from rfl,
    show algebraMap (OE E) (PS E e) (MvPowerSeries.constantCoeff a) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff a) from rfl]
  ext n
  rw [MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.coeff_rescale, map_add,
    MvPowerSeries.coeff_C_mul, ht, MvPowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hs : (n.prod fun _ m => c ^ m) = c ^ (n.sum fun _ m => m) := by
      simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have hpos : (n.sum fun _ m => m) ≠ 0 := by
      intro h
      apply hn
      ext i
      by_contra hi
      have h1 : n i ≤ n.support.sum n :=
        Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
      have h2 : n.support.sum n = 0 := h
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      omega
    rw [if_neg hn, if_neg hn, hs, zero_add, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]

theorem uni_dec {ϖ : OE E} (hϖ : Unif ϖ) (h : OE E) (h0 : h ≠ 0) :
    ∃ (v : ℕ) (u : OE E), IsUnit u ∧ h = ϖ ^ v * u := by
  have hn : 0 < ‖(h : Ql l)‖ := norm_pos_iff.2 (fun h1 => h0 (Subtype.ext h1))
  obtain ⟨n, hn1⟩ := exists_pow_lt_of_lt_one hn hϖ.1
  have hex : ∃ n, ¬ ϖ ^ n ∣ h := ⟨n, fun hd => by
    have := norm_of_dvd hd
    simp only [SubmonoidClass.coe_pow, norm_pow] at this
    linarith⟩
  classical
  have hf := Nat.find_spec hex
  have hz : Nat.find hex ≠ 0 := fun h1 => hf (by rw [h1, pow_zero]; exact one_dvd _)
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hd : ϖ ^ v ∣ h := not_not.1 (Nat.find_min hex (by omega))
  obtain ⟨u, hu⟩ := hd
  refine ⟨v, u, unit_iff.2 fun h1 => hf ?_, hu⟩
  obtain ⟨x, hx⟩ := hϖ.2 u h1
  exact ⟨x, by rw [hv, hu, hx, Nat.succ_eq_add_one, pow_succ, mul_assoc]⟩

theorem unit_add {S : Type} [CommRing S] [IsLocalRing S] {u d : S} (hu : IsUnit u)
    (hd : d ∈ maximalIdeal S) : IsUnit (u + d) := by
  by_contra h
  exact (mem_maximalIdeal _).1 ((Ideal.add_mem_iff_left _ hd).1 ((mem_maximalIdeal _).2 h)) hu

theorem coefs {ϖ : OE E} (hϖ : Unif ϖ) (fd : FiniteDimensional ℚ_[l] E) {e : ℕ} (f : (PS E e)[X])
    (k v M₁ c M' : ℕ) (u : OE E) (hu : IsUnit u) (hv : v ≤ M₁) (hc : c = M₁ * k + v) (hM' : c + 1 ≤ M')
    (hlow : ∀ i, i < k → MvPowerSeries.constantCoeff (f.coeff i) = 0)
    (hk : MvPowerSeries.constantCoeff (f.coeff k) = ϖ ^ v * u) (i : ℕ) :
    ∃ Fi : PS E e, algebraMap (OE E) (PS E e) ϖ ^ c * Fi =
      DilatationStatements.sc e (ϖ ^ M') (f.coeff i) * algebraMap (OE E) (PS E e) ϖ ^ (M₁ * i) ∧
      (i = k → IsUnit Fi) := by
  obtain ⟨t, ht⟩ := sc_dec e (ϖ ^ M') (f.coeff i)
  obtain ⟨w, hw⟩ : ∃ w, w = algebraMap (OE E) (PS E e) ϖ := ⟨_, rfl⟩
  have hwm : w ∈ maximalIdeal (PS E e) := hw ▸ (mvPowerSeriesCompleteLocal fd (Fin e)).lam ϖ hϖ.1
  rw [map_pow, ← hw] at ht
  rw [← hw, ht]
  rcases lt_trichotomy i k with h | h | h
  · refine ⟨w ^ (M' - c) * t * w ^ (M₁ * i), ?_, fun h' => absurd h' h.ne⟩
    have h1 : w ^ M' = w ^ c * w ^ (M' - c) := by rw [← pow_add]; congr 1; omega
    rw [hlow i h, map_zero, zero_add, h1]
    ring
  · subst h
    refine ⟨algebraMap (OE E) (PS E e) u + w ^ (M' - v) * t, ?_, fun _ =>
      unit_add (hu.map _) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hwm _ (by omega)))⟩
    have h1 : w ^ M' = w ^ v * w ^ (M' - v) := by rw [← pow_add]; congr 1; omega
    have h2 : w ^ c = w ^ (M₁ * i) * w ^ v := by rw [← pow_add, hc]
    rw [hk, map_mul, map_pow, ← hw, h1, h2]
    ring
  · have h0 : c ≤ M₁ * i := by
      have h1 := Nat.mul_le_mul_left M₁ (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h1
      omega
    refine ⟨(algebraMap (OE E) (PS E e) (MvPowerSeries.constantCoeff (f.coeff i)) + w ^ M' * t) *
      w ^ (M₁ * i - c), ?_, fun h' => absurd h' h.ne'⟩
    have h1 : w ^ (M₁ * i) = w ^ c * w ^ (M₁ * i - c) := by rw [← pow_add]; congr 1; omega
    rw [h1]
    ring

end IntegralScalingCoefficients

namespace DilatationStatements
open IntegralScalingCoefficients

theorem intSc_holds : IntSc := by
  intro l _ E ϖ A e φ z M b fd hϖ hA hinj hfin hX hzb
  have hl : ((l : OE E) : Ql l) ≠ 0 := by simpa using l_ne (l := l)
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hϖ.2 (l : OE E) norm_natCast_coefficientRing_lt_one
    exact hl (by rw [hx]; simp)
  obtain ⟨f, hf, hfb⟩ := (hfin.to_isIntegral) b
  have hmap : (f.map (MvPowerSeries.constantCoeff (R := OE E))).Monic := hf.map _
  obtain ⟨fb, hfbd⟩ : ∃ fb, fb = f.map (MvPowerSeries.constantCoeff (R := OE E)) := ⟨_, rfl⟩
  rw [← hfbd] at hmap
  have hk0 : fb.coeff fb.natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hmap.ne_zero
  obtain ⟨k, hkd⟩ : ∃ k, k = fb.natTrailingDegree := ⟨_, rfl⟩
  rw [← hkd] at hk0
  have hkN : k < f.natDegree + 1 := by
    have h1 := natTrailingDegree_le_natDegree fb
    rw [hfbd, hf.natDegree_map, ← hfbd, ← hkd] at h1
    omega
  obtain ⟨v, u, hu, huv⟩ := uni_dec hϖ _ hk0
  have hlow : ∀ i, i < k → MvPowerSeries.constantCoeff (f.coeff i) = 0 := fun i hi => by
    have h1 := coeff_eq_zero_of_lt_natTrailingDegree (hkd ▸ hi)
    rwa [hfbd, coeff_map] at h1
  have hkc : MvPowerSeries.constantCoeff (f.coeff k) = ϖ ^ v * u := by
    rw [hfbd, coeff_map] at huv
    exact huv
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + v := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = M₁ * k + v := ⟨_, rfl⟩
  refine ⟨c + 1, fun M' hM' C _ _ _ ψ ι z' hcomp hzc => ?_⟩
  have hcp : IsAdicComplete (maximalIdeal (PS E e)) (PS E e) := (mvPowerSeriesCompleteLocal fd (Fin e)).complete
  choose Fc hF hFu using coefs hϖ fd f k v M₁ c M' u hu (by omega) hc hM' hlow hkc
  have hψw : ψ (algebraMap (OE E) (PS E e) ϖ) = algebraMap (OE E) C ϖ := ψ.commutes ϖ
  have hP : ∑ i ∈ Finset.range (f.natDegree + 1),
      (ψ : PS E e →+* C) (sc e (ϖ ^ M') (f.coeff i)) * ι b ^ i = 0 := by
    have h1 := congrArg ι hfb
    rw [eval₂_eq_sum_range, map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := AlgHom.congr_fun hcomp (f.coeff i)
    simp only [AlgHom.comp_apply] at h2
    rw [map_mul, map_pow]
    exact congrArg (· * ι b ^ i) h2.symm
  have hw : (z' : C →+* OE E) ((ψ : PS E e →+* C) (algebraMap (OE E) (PS E e) ϖ)) ≠ 0 := by
    have h1 : (z' : C →+* OE E) ((ψ : PS E e →+* C) (algebraMap (OE E) (PS E e) ϖ)) = ϖ := by
      show z' (ψ (algebraMap (OE E) (PS E e) ϖ)) = ϖ
      rw [hψw]; exact z'.commutes ϖ
    rwa [h1]
  have hβ : (z' : C →+* OE E) (ι b) = 0 := by
    have h1 := AlgHom.congr_fun hzc b
    simp only [AlgHom.comp_apply] at h1
    show z' (ι b) = 0
    rw [h1, hzb]
  obtain ⟨n, g, hg⟩ := IntegralScalingDenominators.core (ψ : PS E e →+* C) (z' : C →+* OE E)
    (algebraMap (OE E) (PS E e) ϖ) (ι b) M₁ c (f.natDegree + 1) k
    (fun i => sc e (ϖ ^ M') (f.coeff i)) Fc hP hF hkN (hFu k rfl) hw hβ
  refine ⟨n, fun i => g i * algebraMap (OE E) (PS E e) ϖ ^ ((M₁ - M) * (n - i)), ?_⟩
  rw [← hg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show ψ (g i * algebraMap (OE E) (PS E e) ϖ ^ ((M₁ - M) * (n - i))) *
    algebraMap (OE E) C (ϖ ^ (M * (n - i))) * ι b ^ (i : ℕ) =
    ψ (g i) * ψ (algebraMap (OE E) (PS E e) ϖ) ^ (M₁ * (n - i)) * ι b ^ (i : ℕ)
  have h1 : M₁ * (n - i) = (M₁ - M) * (n - i) + M * (n - i) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [map_mul, map_pow, hψw, map_pow, h1, pow_add, mul_assoc (ψ (g i))]

end DilatationStatements
end FramedDeformation

end
end
section

theorem FramedDeformation.dilate_holds : FramedDeformation.T.Dilate :=
  FramedDeformation.DilatationAssembly.dilate_of FramedDeformation.NoetherNormalizationAtPoint.normPt FramedDeformation.DilatationStatements.finiteLocalCNL_holds FramedDeformation.DilatationStatements.compPt_holds FramedDeformation.DilatationStatements.intSc_holds
    FramedDeformation.AdjoinScaling.adjSc FramedDeformation.LastCoordinatePoint.lastPt

end
