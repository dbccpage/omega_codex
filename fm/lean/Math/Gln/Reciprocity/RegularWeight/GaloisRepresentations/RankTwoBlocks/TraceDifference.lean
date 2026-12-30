import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TensorProductIrreducibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.Reduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity

theorem untensoringTransfer_holds : UntensoringTransfer :=
  FillerStages.first_untensoring_of_filler_induction FirstFillerConstruction.firstFillerExists_holds NextFillerConstruction.nextFillerExists_holds FillerStages.untensoringGivesForm_holds

end DeRhamReciprocity

end
end
section

namespace DeRhamReciprocity

theorem uninducingTransfer_holds : UninducingTransfer :=
  InducedFillerUntensoring.second_untensoring_of_removeInducedFiller InducedTensorStatements.compositeFieldAdmissible_holds fun 𝓛 b => InducedFillerRemoval.removeInducedFiller_of InducedTensorStatements.x_holds InducedAutomorphyRemoval.removeFillerGivenInduction_holds 𝓛 b

theorem pAg_holds : PAg := FieldChainAgreement.pAg

theorem extSym_holds : ExtSym := SymmetricMonodromyExtension.extSym

end DeRhamReciprocity

end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockInductionStep
namespace UnipotentTorsionTrivial

lemma one_add_pow {p : ℕ} [Fact p.Prime] {N : Matrix (Fin 2) (Fin 2) (Ql p)} (hN : N ^ 2 = 0) (m : ℕ) :
    (1 + N) ^ m = 1 + (m : Ql p) • N := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, ← sq, hN, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

lemma unip_eq_one {p : ℕ} [Fact p.Prime] {u : Matrix (Fin 2) (Fin 2) (Ql p)} (hu : (u - 1) ^ 2 = 0) {m : ℕ}
    (hm : 0 < m) (h : u ^ m = 1) : u = 1 := by
  have e : u = 1 + (u - 1) := by abel
  rw [e, one_add_pow hu, add_eq_left, smul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (Nat.cast_ne_zero.2 hm.ne')
  · rw [e, h, add_zero]

end UnipotentTorsionTrivial
open UnipotentTorsionTrivial

theorem finitelyManyPlaceOrbits_holds : FinitelyManyPlaceOrbits := by
  intro K B₀ hK
  obtain ⟨T, h1, -, h3⟩ := reps hK (fun P => P.IsMaximal ∧ ¬ Off B₀ P) B₀ (fun P h => h)
  refine ⟨T, h1, fun P hP hO => ?_⟩
  obtain ⟨P', hP', g, hg, e⟩ := h3 P ⟨hP, hO⟩
  exact ⟨P', hP', g, hg, e⟩

theorem nZc_holds : NZc := by
  intro p _ K₁ F ρ P t h hKF hF hρ htI htK hρt hu hh N hN
  have hxI : h * t * h⁻¹ ∈ Ine (h • P) := mem_Ine_smul.2 (by simpa [mul_assoc] using htI)
  have hxK : h * t * h⁻¹ ∈ Gal K₁ := mul_mem (mul_mem hh htK) (inv_mem hh)
  have := hF
  have := hN
  have ho : IsOpen ((Gal (F ⊔ N) : Subgroup G) : Set G) := isOpen_Gal _
  have : Finite (G ⧸ Gal (F ⊔ N)) := Subgroup.quotient_finite_of_isOpen _ ho
  obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := Gal (F ⊔ N))) (h * t * h⁻¹)
  refine ⟨(h * t * h⁻¹) ^ m, ⟨⟨pow_mem hxI m, ?_⟩, ?_⟩, ?_⟩
  · exact IntermediateField.fixingSubgroup_antitone (le_sup_left : F ≤ F ⊔ N) hm
  · exact IntermediateField.fixingSubgroup_antitone (le_sup_right : N ≤ F ⊔ N) hm
  · intro h1
    have e : ρ ((h * t * h⁻¹) ^ m) = ρ h * ρ t ^ m * (ρ h)⁻¹ := by
      rw [hρ.1.pow hxK, hρ.1 _ (mul_mem hh htK) _ (inv_mem hh), hρ.1 _ hh _ htK, hρ.1.inv hh, conj_pow]
    rw [e, mul_inv_eq_one, mul_eq_left] at h1
    have h2 : gen ρ t ^ m = 1 := by
      have := congrArg (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p))) h1
      rwa [map_pow, map_one] at this
    have h3 : (gen ρ t).val = 1 := unip_eq_one hu hm0 (by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one])
    apply hρt
    apply gen_inj
    rw [map_one]
    exact Units.ext h3

end DeRhamReciprocity.F.BlockInductionStep
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.NonzeroTraceDifference

theorem trace_ne {F : Type} [Field F] {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) F))
    (hS : Submodule.span F S = ⊤) (A : Matrix (Fin m) (Fin m) F) (hA : A ≠ 0) :
    ∃ B ∈ S, (A * B).trace ≠ 0 := by
  by_contra hc
  push Not at hc
  let f : Matrix (Fin m) (Fin m) F →ₗ[F] F := (Matrix.traceLinearMap (Fin m) F F).comp (LinearMap.mulLeft F A)
  have h1 : Submodule.span F S ≤ LinearMap.ker f := Submodule.span_le.2 fun B hB => by
    simpa [f] using hc B hB
  rw [hS] at h1
  apply hA
  ext i j
  have := h1 (Submodule.mem_top (x := Matrix.single j i (1 : F)))
  simpa [f, Matrix.trace_mul_single] using this

variable {p n : ℕ} [Fact p.Prime]

theorem gen_val (E : Rep n (Ol p)) (g : G) :
    (gen E g).val = (E g).val.map (algebraMap (Ol p) (Ql p)) := rfl

theorem alg_inj : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective

theorem trace_gen (E : Rep n (Ol p)) (g : G) :
    (gen E g).val.trace = algebraMap (Ol p) (Ql p) (E g).val.trace := by
  rw [gen_val, Matrix.trace, Matrix.trace, map_sum]
  rfl

theorem gen_hom (K : Fld) (E : Rep n (Ol p)) (hE : IsRep (Gal K) E) : IsHom (Gal K) (gen E) := by
  intro a ha b hb
  apply Units.ext
  simp only [gen_val, Units.val_mul, hE.1 a ha b hb]
  exact Matrix.map_mul

theorem gen_ne_one (E : Rep n (Ol p)) (t : G) (h1 : E t ≠ 1) : (gen E t).val - 1 ≠ 0 := by
  intro h0
  apply h1
  apply Units.ext
  apply Matrix.map_injective (alg_inj (p := p))
  show (E t).val.map _ = (1 : GL (Fin n) (Ol p)).val.map _
  rw [← gen_val, sub_eq_zero.1 h0, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_h (K : Fld) (E : Rep n (Ol p)) (hn : 0 < n) (hE : IsRep (Gal K) E) (hI : Irr (Gal K) (gen E))
    (t : G) (ht : t ∈ Gal K) (h1 : E t ≠ 1) :
    ∃ h ∈ Gal K, (E (t * h)).val.trace - (E h).val.trace ≠ 0 := by
  have hs := burnside hn (gen_hom K E hE) hI
  obtain ⟨B, ⟨g, hg, rfl⟩, hB⟩ := trace_ne _ hs _ (gen_ne_one E t h1)
  refine ⟨g, hg, fun h0 => hB ?_⟩
  rw [sub_mul, one_mul, Matrix.trace_sub, ← Units.val_mul, ← gen_hom K E hE t ht g hg, trace_gen, trace_gen,
    ← map_sub, h0, map_zero]

end DeRhamReciprocity.F.NonzeroTraceDifference
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.TraceDifferenceProducts

variable {p n : ℕ} [Fact p.Prime]

def cf (E : Rep n (Ol p)) (f : G → G) (t : G) : Ol p := (E (t * f t)).val.trace - (E (f t)).val.trace

theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem split_prod (T : Finset G) (P : G → Prop) (c : G → Ol p) :
    ∏ t ∈ T, c t = (∏ t ∈ T, if P t then c t else 1) * ∏ t ∈ T, (if P t then 1 else c t) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

end DeRhamReciprocity.F.TraceDifferenceProducts

namespace DeRhamReciprocity.F.BlockInductionStep
open DeRhamReciprocity.F.TraceDifferenceProducts

theorem wNe_holds : WNe := by
  intro hF p n _ K E T hn hK hE hI hT
  have hex : ∀ t, ∃ h : G, t ∈ T → h ∈ Gal K ∧ cf E (fun _ => h) t ≠ 0 := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨h, hh, hc⟩ := NonzeroTraceDifference.exists_h K E hn hE hI t (hT t ht).1 (hT t ht).2
      exact ⟨h, fun _ => ⟨hh, hc⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  choose hf hhf using hex
  have hprod : ∏ t ∈ T, cf E hf t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht => (hhf t ht).2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ (p : Ol p) ^ k ∣ ∏ t ∈ T, cf E hf t := by
    by_contra h0
    push Not at h0
    exact hprod (UnipotentOfCongruence.zero_of_all _ fun k => Ideal.mem_span_singleton.2 (h0 k))
  have : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨Y, hY, -, hYL⟩ := hF p K Unit (fun _ => n) (fun _ => E) K hK (fun _ => hE) inferInstance
  refine ⟨k, Y, hY, fun L hKL hL hD => ?_⟩
  have : FiniteDimensional ℚ L := hL.1.fd
  have hGL : Gal L ≤ Gal K := gal_anti hKL
  have hex2 : ∀ t, ∃ h' : G, t ∈ T → h' ∈ Gal L ∧ E h' = E (hf t) := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨h', hh', -, -, he⟩ := hYL L hKL inferInstance hD (hf t) (hhf t ht).1
      exact ⟨h', fun _ => ⟨hh', he ()⟩⟩
    · exact ⟨1, fun h => absurd h ht⟩
  choose h' hh' using hex2
  let fQ : G → MvPolynomial (Gal L) (Ol p) := fun t =>
    if ht : t ∈ T ∧ t ∈ Gal L then
      MvPolynomial.X ⟨t * h' t, mul_mem ht.2 (hh' t ht.1).1⟩ - MvPolynomial.X ⟨h' t, (hh' t ht.1).1⟩
    else 1
  refine ⟨∏ t ∈ T, fQ t, ?_, ?_⟩
  · rw [map_prod]
    intro hdv
    apply hk
    have he : ∀ t ∈ T, MvPolynomial.eval (fun g : Gal L => (E g).val.trace) (fQ t) =
        if t ∈ Gal L then cf E hf t else 1 := by
      intro t ht
      by_cases htL : t ∈ Gal L
      · simp only [fQ, dif_pos (And.intro ht htL), if_pos htL, map_sub, MvPolynomial.eval_X, cf]
        rw [hE.1 t (hT t ht).1 (h' t) (hGL (hh' t ht).1), (hh' t ht).2,
          ← hE.1 t (hT t ht).1 (hf t) (hhf t ht).1]
      · simp [fQ, htL]
    rw [Finset.prod_congr rfl he] at hdv
    rw [split_prod T (· ∈ Gal L)]
    exact dvd_mul_of_dvd_left hdv _
  · intro r' hr' _ hne t ht htL h1
    apply hne
    rw [map_prod]
    apply Finset.prod_eq_zero ht
    simp only [fQ, dif_pos (And.intro ht htL), map_sub, MvPolynomial.eval_X]
    rw [hr'.1 t htL (h' t) (hh' t ht).1, h1, one_mul, sub_self]

end DeRhamReciprocity.F.BlockInductionStep

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockAscent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BigImagePurityAscent

theorem nz_up {p n : ℕ} [Fact p.Prime] {K N : Fld} (hN : FiniteDimensional ℚ N) {P : Ideal Zb}
    {Y : Rep n (Ol p)} (h : InertiaImageInfinite K P Y) : InertiaImageInfinite (K ⊔ N) P Y := by
  intro N' hN'
  have := hN
  have := hN'
  obtain ⟨g, hg, hY⟩ := h (N ⊔ N') inferInstance
  refine ⟨g, ?_, hY⟩
  obtain ⟨hIK, hNN⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨hI, hK⟩ := Subgroup.mem_inf.mp hIK
  have h2 : g ∈ (N ⊔ N').fixingSubgroup := hNN
  rw [IntermediateField.fixingSubgroup_sup] at h2
  have h3 : g ∈ (K ⊔ N).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact Subgroup.mem_inf.mpr ⟨hK, h2.1⟩
  exact Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨hI, h3⟩, h2.2⟩

theorem pol_up {p n : ℕ} [Fact p.Prime] {K K' : Fld} (h : K ≤ K') {e : ℤ} {r : Rep n (Ol p)}
    (hP : IsSymmetricallyPolarised K e r) : IsSymmetricallyPolarised K' e r := by
  unfold IsSymmetricallyPolarised AutomorphicRepresentationsGL.PolOddE at *
  intro c hc
  obtain ⟨J, h1, h2, h3⟩ := hP c hc
  exact ⟨J, h1, h2, fun g hg => h3 g (IntermediateField.fixingSubgroup_le h hg)⟩

theorem one (hBc : BcX) (h1 : BigUp) (h2 : PurityAscends) (h3 : IrrBig) (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (L M Yv : Fld) [NumberField M] (B₀ : Finset ℕ) (U : Set (Ideal Zb)) (w : ℤ) (a b : (Qb →+* Ql p) → ℤ)
    (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)) (hL : Fd L) (hM : Fd M) (hLM : GalOver L M) (hYv : IsAvoidField L Yv)
    (hMY : M ≤ Yv) (hB : Blk ι M B₀ U w a b Y π) :
    ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)), FieldTower₃ L L' → Fd L' →
      Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z → ∃ π' : Cusp (M ⊔ L' : Fld) (Fin 2), Blk ι (M ⊔ L') B₀ U w a b Y π' := by
  obtain ⟨Z1, hZ1, hYZ1, norms_le_uniformBound⟩ := h1 p ι L M Yv B₀ U w a b Y π hL hM hLM hYv hMY hB
  obtain ⟨Z2, hZ2, hZ12, hpur⟩ := h2 p ι L M Z1 B₀ U w a b Y π hL hM hLM hZ1 (hMY.trans hYZ1) hB
  refine ⟨Z2, hZ2, hYZ1.trans hZ12, ?_⟩
  intro L' iL hT hF' hFM hD
  have hD1 : LinearlyDisjointFromGalois L L' Z1 := BlockFamilyStatements.disj_mono hZ12 hD
  have hBig := norms_le_uniformBound L' hT hF' hFM hD1
  have hIrr := h3 p (M ⊔ L') Y hBig
  obtain ⟨π', hA, hS⟩ := hBc p 2 ι M (M ⊔ L') w (fun j => {a j, b j}) Y π two_pos hM hFM le_sup_left hB.aut hIrr
  refine ⟨π', ⟨hA, hBig, pol_up le_sup_left hB.pol, ?_, ?_, hpur L' hT hF' hFM hD⟩⟩
  · intro P hP
    exact nz_up hF'.1.fd (hB.nz P hP)
  · intro P hP hU
    exact hS P hP (hB.sph P hP hU)

theorem blkUp_of (hBc : BcX) (h1 : BigUp) (h2 : PurityAscends) (h3 : IrrBig) : BlockFamilyStatements.BlkUp := by
  intro p s _ ι L M Yv _ B₀ U w a b Y πY hL hM hLM hYv hMY hB
  have key : ∀ k : ℕ, ∃ Z : Fld, IsAvoidField L Z ∧ Yv ≤ Z ∧ ∀ t : Fin s, t.val < k → ∀ (L' : Fld)
      (_ : NumberField (M ⊔ L' : Fld)), FieldTower₃ L L' → Fd L' → Fd (M ⊔ L') → LinearlyDisjointFromGalois L L' Z →
      ∃ π' : Cusp (M ⊔ L' : Fld) (Fin 2), Blk ι (M ⊔ L') B₀ (U t) (w t) (a t) (b t) (Y t) π' := by
    intro k
    induction k with
    | zero => exact ⟨Yv, hYv, le_rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨Z, hZ, hYZ, hk⟩ := ih
      by_cases hks : k < s
      · obtain ⟨Z', hZ', hZZ', hnew⟩ := one hBc h1 h2 h3 p ι L M Z B₀ (U ⟨k, hks⟩) (w ⟨k, hks⟩) (a ⟨k, hks⟩)
          (b ⟨k, hks⟩) (Y ⟨k, hks⟩) (πY ⟨k, hks⟩) hL hM hLM hZ (hMY.trans hYZ) (hB _)
        refine ⟨Z', hZ', hYZ.trans hZZ', ?_⟩
        intro t ht L' iL hT hF' hFM hD
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact hk t h L' iL hT hF' hFM (BlockFamilyStatements.disj_mono hZZ' hD)
        · have ht' : t = ⟨k, hks⟩ := Fin.ext h
          subst ht'
          exact hnew L' iL hT hF' hFM hD
      · exact ⟨Z, hZ, hYZ, fun t ht => hk t (by omega)⟩
  obtain ⟨Z, hZ, hYZ, hall⟩ := key s
  refine ⟨Z, hZ, hYZ, ?_⟩
  intro L' iL hT hF' hFM hD
  have hex := fun t : Fin s => hall t t.isLt L' iL hT hF' hFM hD
  choose πY' hπ using hex
  exact ⟨πY', hπ⟩

end DeRhamReciprocity.F.BlockAscent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.InvariantLineConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BigImagePurityAscent

variable {F : Type} [Field F]

theorem par {V : Submodule F (Fin 2 → F)} (hV : V ≠ ⊤) {v u : Fin 2 → F} (hv : v ∈ V) (hu : u ∈ V) :
    v 0 * u 1 - v 1 * u 0 = 0 := by
  by_contra h
  obtain ⟨D, hD⟩ : ∃ D, D = v 0 * u 1 - v 1 * u 0 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hD ▸ h
  apply hV
  rw [eq_top_iff]
  intro w _
  have hw : w = ((w 0 * u 1 - w 1 * u 0) / D) • v + ((v 0 * w 1 - v 1 * w 0) / D) • u := by
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp <;> rw [hD] <;> ring
  rw [hw]
  exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hu)

theorem inv_mem (A : GL (Fin 2) F) {V : Submodule F (Fin 2 → F)} (hA : ∀ u ∈ V, A.val *ᵥ u ∈ V)
    {u : Fin 2 → F} (hu : u ∈ V) : (A⁻¹).val *ᵥ u ∈ V := by
  have hadj : (A⁻¹).val = (A.val.det)⁻¹ • A.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hadj2 : A.val.adjugate *ᵥ u = A.val.trace • u - A.val *ᵥ u := by
    rw [Matrix.adjugate_fin_two]
    funext i
    fin_cases i <;> simp [Matrix.trace_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hadj, Matrix.smul_mulVec, hadj2]
  exact V.smul_mem _ (V.sub_mem (V.smul_mem _ hu) (hA u hu))

def TraceZeroMatricesKillingSubspace (V : Submodule F (Fin 2 → F)) : Submodule F (Matrix (Fin 2) (Fin 2) F) where
  carrier := {X | X.trace = 0 ∧ (∀ u, X *ᵥ u ∈ V) ∧ ∀ u ∈ V, X *ᵥ u = 0}
  add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero],
    fun u => by rw [Matrix.add_mulVec]; exact V.add_mem (hX.2.1 u) (hY.2.1 u),
    fun u hu => by rw [Matrix.add_mulVec, hX.2.2 u hu, hY.2.2 u hu, add_zero]⟩
  zero_mem' := ⟨by simp, fun u => by rw [Matrix.zero_mulVec]; exact V.zero_mem, fun u _ => Matrix.zero_mulVec u⟩
  smul_mem' := fun c X hX => ⟨by rw [Matrix.trace_smul, hX.1, smul_zero],
    fun u => by rw [Matrix.smul_mulVec]; exact V.smul_mem c (hX.2.1 u),
    fun u hu => by rw [Matrix.smul_mulVec, hX.2.2 u hu, smul_zero]⟩

theorem mem_traceZeroMatricesKillingSubspace {V : Submodule F (Fin 2 → F)} {X : Matrix (Fin 2) (Fin 2) F} :
    X ∈ TraceZeroMatricesKillingSubspace V ↔ X.trace = 0 ∧ (∀ u, X *ᵥ u ∈ V) ∧ ∀ u ∈ V, X *ᵥ u = 0 := Iff.rfl

theorem conj_mem (A : GL (Fin 2) F) {V : Submodule F (Fin 2 → F)} (hA : ∀ u ∈ V, A.val *ᵥ u ∈ V)
    {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ TraceZeroMatricesKillingSubspace V) : A.val * X * (A⁻¹).val ∈ TraceZeroMatricesKillingSubspace V := by
  rw [mem_traceZeroMatricesKillingSubspace] at hX ⊢
  refine ⟨?_, fun u => ?_, fun u hu => ?_⟩
  · rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul, hX.1]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hA _ (hX.2.1 _)
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX.2.2 _ (inv_mem A hA hu), Matrix.mulVec_zero]

end DeRhamReciprocity.F.InvariantLineConjugation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IrreducibleBigImage
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BigImagePurityAscent DeRhamReciprocity.F.InvariantLineConjugation

theorem irrBig_holds : IrrBig := by
  intro p _ K Y hB
  obtain ⟨-, N, hKN, -, hAd, -⟩ := hB
  intro V hV
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hb, ht⟩ := hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hinv : ∀ g ∈ Gal N, ∀ X ∈ TraceZeroMatricesKillingSubspace V, (gen Y g).val * X * (gen Y g)⁻¹.val ∈ TraceZeroMatricesKillingSubspace V := fun g hg X hX =>
    conj_mem (gen Y g) (hV g (IntermediateField.fixingSubgroup_le hKN hg)) hX
  let X₀ : Matrix (Fin 2) (Fin 2) (Ql p) := Matrix.of ![![-(v 0 * v 1), v 0 * v 0], ![-(v 1 * v 1), v 1 * v 0]]
  have hX₀ : ∀ u, X₀ *ᵥ u = (v 0 * u 1 - v 1 * u 0) • v := by
    intro u
    funext i
    fin_cases i <;> simp [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hX₀W : X₀ ∈ TraceZeroMatricesKillingSubspace V := by
    refine ⟨?_, fun u => ?_, fun u hu => ?_⟩
    · simp [X₀, Matrix.trace_fin_two]
      ring
    · rw [hX₀]
      exact V.smul_mem _ hv
    · rw [hX₀, par ht hv hu, zero_smul]
  rcases hAd (TraceZeroMatricesKillingSubspace V) (fun X hX => hX.1) hinv with hW | hW
  · rw [hW, Submodule.mem_bot] at hX₀W
    have h0 := congrFun (congrFun hX₀W 0) 1
    have h1 := congrFun (congrFun hX₀W 1) 0
    simp [X₀] at h0 h1
    apply hv0
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · have hD := hW (Matrix.diagonal ![1, -1]) (by simp)
    have hk := hD.2.2 v hv
    apply hv0
    funext i
    have := congrFun hk i
    fin_cases i <;> simpa [Matrix.mulVec_diagonal] using this

end DeRhamReciprocity.F.IrreducibleBigImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem blkUp_holds (hBc : BcX) (h1 : BigImagePurityAscent.BigUp) (h2 : BigImagePurityAscent.PurityAscends) : BlkUp :=
  BlockAscent.blkUp_of hBc h1 h2 IrreducibleBigImage.irrBig_holds

end DeRhamReciprocity.F.BlockFamilyStatements

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BigImageJointAscent

theorem bigUpJ_holds : BigUpJ := by
  intro h0 p _ ι L M Yv _ B₀ U w a b Y π _hL hM _hLM hAv _hMY hB
  refine ⟨Yv, hAv, le_rfl, fun L' _ _ hML' _ => ?_⟩
  have hMf : FiniteDimensional ℚ M := hM.1.fd
  have hr : IsRep (Gal M) Y := hB.aut.att.1
  exact ((DeRhamReciprocity.jointDensityByDimension_holds h0 p 2 2 M Y Y hMf hr hr hB.big).2.2.2 (M ⊔ L') le_sup_left hML'.1.fd).2

end DeRhamReciprocity.F.BigImageJointAscent

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FiniteDegreeOverRationals

theorem fdFin {F : Fld} (h : Fd F) : FiniteDimensional ℚ F := h.1.fd

end FiniteDegreeOverRationals

open FiniteDegreeOverRationals in
theorem irreducibleBigWitness_of_jointDensity (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hB : DeRhamReciprocity.BigImageHasWitnesses) (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) : IrreducibleBigWitness := by
  intro p s _ ι L M K _ B₀ Un Y μ E πE hC
  obtain ⟨k, Yv, hAv, hw⟩ := hB hX p 2 K E hC.fd hC.aut.att.1 hC.big
  refine ⟨k, Yv, hAv, fun F hKF hFd hD => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hw F hKF hFd hD
  refine ⟨Q, hQ, fun r' c1 c2 c3 => ?_⟩
  have hb := hQ' r' c1 c2 c3
  exact ⟨(h1 h0 p 2 2 F r' r' (fdFin hFd) c1 c1 hb).2.1 F le_rfl (fdFin hFd), hb⟩

theorem wPl_holds (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hP : DeRhamReciprocity.PolarisationSignInherited) : WPl := by
  intro p s _ ι L M K _ B₀ Un Y μ E πE hC
  exact hP hX p 2 K 1 E (by norm_num) hC.fd hC.aut.att.1 (hC.stronglyIrreducible K le_rfl inferInstance) hC.pol

end DeRhamReciprocity.F.BlockFamilyStatements

end
end
section

open scoped Pointwise

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
namespace ChebotarevPlaceExistence
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem place_exists (M : Fld) [FiniteDimensional ℚ M] (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ q ∈ B, q.Prime → (q : Zb) ∉ P) ∧ Dec P ≤ Gal M := by
  obtain ⟨N, hN, hle, hn⟩ := exists_normal M
  obtain ⟨P, hP, hoff, hI, φ, hφ, hφN⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N hN
    ⟨bot_le, fun g _ h hh => hn g h hh⟩ 1 (Gal_bot 1) (B.filter Nat.Prime)
    (fun q hq => (Finset.mem_filter.1 hq).2)
  refine ⟨P, hP, fun q hq hqp => hoff q (Finset.mem_filter.2 ⟨hq, hqp⟩), ?_⟩
  have hI' : Ine P ≤ Gal N := fun g hg => hI ⟨hg, Gal_bot g⟩
  have hφ' : φ ∈ Gal N := by simpa using inv_mem hφN
  exact (dec_le hN hP hI' hφ hφ').trans (Gal_anti hle)

theorem gal_smul_natCast (g : G) (n : ℕ) : g • (n : Zb) = n :=
  map_natCast (MulSemiringAction.toRingHom G Zb g) n

theorem unramified_conjRep {p : ℕ} [Fact p.Prime] {L M : Fld} (hLM : GalOver L M) (Y : Rep 2 (Ol p)) (Bt : Finset ℕ)
    (hY : ∀ P : Ideal Zb, P.IsMaximal → Off Bt P → Unram M P Y) {P : Ideal Zb} (hP : P.IsMaximal)
    (hoff : Off Bt P) : ∀ x ∈ Gal L, Unram M P (cjR x Y) := by
  intro x hx g hg
  have h1 : (x⁻¹ • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  have h2 : Off Bt (x⁻¹ • P) := fun q hq hqp hmem => hoff q hq hqp (by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, gal_smul_natCast] at hmem
    exact hmem)
  have h3 : x⁻¹ * g * x ∈ Ine (x⁻¹ • P) := mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1)
  have h4 : x⁻¹ * g * x ∈ Gal M := by simpa using hLM.2 x⁻¹ (inv_mem hx) g hg.2
  exact hY _ h1 h2 _ ⟨h3, h4⟩

end ChebotarevPlaceExistence
end DeRhamReciprocity.F.BlockFamilyStatements
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem auxiliaryPlaceExists_holds : AuxiliaryPlaceExists := by
  intro p s _ ι L M _ B₀ B₁ U w a b Y πY _ _ hLM hY
  choose Bt hBt using fun t => (hY t).aut.att.2
  obtain ⟨P, hP, hoff, hdec⟩ := ChebotarevPlaceExistence.place_exists M (insert p (B₀ ∪ B₁ ∪ Finset.univ.biUnion Bt))
  refine ⟨P, hP, hoff p (by simp) Fact.out, fun q hq hqp => hoff q (by simp [hq]) hqp,
    fun q hq hqp => hoff q (by simp [hq]) hqp, hdec, fun x hx t => ?_⟩
  refine ChebotarevPlaceExistence.unramified_conjRep hLM (Y t) (Bt t) (fun P' hP' h' => (hBt t P' hP' h').2.1) hP
    (fun q hq hqp => hoff q ?_ hqp) x hx
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr ⟨t, hq⟩)

end DeRhamReciprocity.F.BlockFamilyStatements

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.F.OrdinaryCurveGlobalisation

def OrdinaryCurveOverFiniteField : Prop := ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [CharP K p], p.Prime →
  ∃ W₀ : WeierstrassCurve K, W₀.Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ ((Nat.card K : ℤ) + 1 - Nat.card (EllipticTateModule.Pt W₀))

def Glob : Prop := OrdinaryCurveOverFiniteField → EllipticCurveWithReduction

theorem ellipticCurveWithReduction_of (h₁ : OrdinaryCurveOverFiniteField) (h₂ : Glob) : EllipticCurveWithReduction := h₂ h₁

end DeRhamReciprocity.F.OrdinaryCurveGlobalisation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeierstrassCurve

noncomputable section
namespace DeRhamReciprocity.F.ModelWeierstrassCurves

def nodalCubicCurve (R : Type) [CommRing R] : WeierstrassCurve R := ⟨1, 0, 0, 0, 0⟩
def curveDiscriminant37 (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0, 0, 1, -1, 0⟩
def curveDiscriminantNeg11 (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0, -1, 1, 0, 0⟩

variable {R : Type} [CommRing R]

theorem nodalCubicCurve_c₄ : (nodalCubicCurve R).c₄ = 1 := by simp [nodalCubicCurve, c₄, b₂, b₄]
theorem nodalCubicCurve_Δ : (nodalCubicCurve R).Δ = 0 := by simp [nodalCubicCurve, Δ, b₂, b₄, b₆, b₈]
theorem curveDiscriminant37_Δ : (curveDiscriminant37 R).Δ = 37 := by simp [curveDiscriminant37, Δ, b₂, b₄, b₆, b₈]; norm_num
theorem curveDiscriminantNeg11_Δ : (curveDiscriminantNeg11 R).Δ = -11 := by simp [curveDiscriminantNeg11, Δ, b₂, b₄, b₆, b₈]; norm_num

theorem map_eq (I : Ideal R) (V T : WeierstrassCurve R) (h1 : V.a₁ - T.a₁ ∈ I) (h2 : V.a₂ - T.a₂ ∈ I)
    (h3 : V.a₃ - T.a₃ ∈ I) (h4 : V.a₄ - T.a₄ ∈ I) (h6 : V.a₆ - T.a₆ ∈ I) :
    V.map (Ideal.Quotient.mk I) = T.map (Ideal.Quotient.mk I) := by
  ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] <;> exact Ideal.Quotient.eq.2 ‹_›

theorem mem_iff {I : Ideal R} {V T : WeierstrassCurve R}
    (h : V.map (Ideal.Quotient.mk I) = T.map (Ideal.Quotient.mk I)) :
    (V.Δ ∈ I ↔ T.Δ ∈ I) ∧ (V.c₄ ∈ I ↔ T.c₄ ∈ I) := by
  have e1 := congrArg WeierstrassCurve.Δ h
  have e2 := congrArg WeierstrassCurve.c₄ h
  simp only [map_Δ, map_c₄] at e1 e2
  exact ⟨by rw [← Ideal.Quotient.eq_zero_iff_mem, e1, Ideal.Quotient.eq_zero_iff_mem],
    by rw [← Ideal.Quotient.eq_zero_iff_mem, e2, Ideal.Quotient.eq_zero_iff_mem]⟩

theorem not_both (I : Ideal R) (hI : I ≠ ⊤) : ¬ ((37 : R) ∈ I ∧ (-11 : R) ∈ I) := fun ⟨a, b⟩ =>
  hI ((Ideal.eq_top_iff_one _).2 (by
    have := I.add_mem (I.mul_mem_left 3 a) (I.mul_mem_left 10 b)
    norm_num at this
    exact this))

theorem exists_lift_ordinary_curve (hFF : OrdinaryCurveGlobalisation.OrdinaryCurveOverFiniteField) (p : ℕ) (hp : p.Prime) (I : Ideal R) :
    ∃ V : WeierstrassCurve R, ∀ (hI : I.IsMaximal), (p : R) ∈ I → Finite (R ⧸ I) → V.Δ ∉ I ∧
      (letI := @Ideal.Quotient.field _ _ I hI
       ¬ (p : ℤ) ∣ ((Nat.card (R ⧸ I) : ℤ) + 1 - Nat.card (EllipticTateModule.Pt (V.map (Ideal.Quotient.mk I))))) := by
  by_cases hI : I.IsMaximal ∧ (p : R) ∈ I ∧ Finite (R ⧸ I)
  · obtain ⟨hI, hpI, hfin⟩ := hI
    let := @Ideal.Quotient.field _ _ I hI
    have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]; exact hpI)
    obtain ⟨W₀, h0, h1⟩ := hFF (R ⧸ I) p hp
    obtain ⟨V, rfl⟩ : ∃ V : WeierstrassCurve R, V.map (Ideal.Quotient.mk I) = W₀ := by
      obtain ⟨b1, e1⟩ := Ideal.Quotient.mk_surjective W₀.a₁
      obtain ⟨b2, e2⟩ := Ideal.Quotient.mk_surjective W₀.a₂
      obtain ⟨b3, e3⟩ := Ideal.Quotient.mk_surjective W₀.a₃
      obtain ⟨b4, e4⟩ := Ideal.Quotient.mk_surjective W₀.a₄
      obtain ⟨b6, e6⟩ := Ideal.Quotient.mk_surjective W₀.a₆
      exact ⟨⟨b1, b2, b3, b4, b6⟩, by ext <;> simp [e1, e2, e3, e4, e6]⟩
    refine ⟨V, fun _ _ _ => ⟨fun h => h0 ?_, h1⟩⟩
    rw [map_Δ, Ideal.Quotient.eq_zero_iff_mem]; exact h
  · exact ⟨nodalCubicCurve R, fun hI' hp' hf => absurd ⟨hI', hp', hf⟩ hI⟩

end DeRhamReciprocity.F.ModelWeierstrassCurves
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeierstrassCurve
open DeRhamReciprocity.F.IntegerRingReduction DeRhamReciprocity.F.GoodMultiplicativeReduction DeRhamReciprocity.F.ModelWeierstrassCurves

noncomputable section
namespace DeRhamReciprocity.F.CurveGlobalisation

theorem under_p {F : Fld} {P : Ideal Zb} (p : ℕ) : (p : 𝓞 F) ∈ P.under (𝓞 F) ↔ (p : Zb) ∈ P := by
  rw [Ideal.under, Ideal.mem_comap, map_natCast]

theorem coe_ne {F : Fld} {x : 𝓞 F} (h : x ≠ 0) : ιF F x ≠ 0 := fun e => h (by
  have : (x : F) = 0 := Subtype.ext e
  exact_mod_cast this)

theorem glob : OrdinaryCurveGlobalisation.Glob := by
  intro hFF p _ F Um Ug hTR hUU hmg
  have hp : p.Prime := Fact.out
  have := hTR.1
  have : NumberField F := ⟨⟩
  have hnf := RingOfIntegers.not_isField F
  let p0 : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : p0.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let Sp : Finset (Ideal (𝓞 F)) := (IsDedekindDomain.primesOver_finite p0 (𝓞 F)).toFinset
  have hSp : ∀ I : Ideal (𝓞 F), I.IsPrime → (I ∈ Sp ↔ (p : 𝓞 F) ∈ I) := fun I hI => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨-, hl⟩
      have h1 : (p : ℤ) ∈ I.under ℤ := hl.over ▸ Ideal.subset_span rfl
      rwa [Ideal.under, Ideal.mem_comap, map_natCast] at h1
    · intro h
      refine ⟨hI, ⟨(hp0.eq_of_le (Ideal.IsPrime.under ℤ I).ne_top ?_)⟩⟩
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
  let m : Ideal Zb → Ideal (𝓞 F) := fun P => P.under (𝓞 F)
  have hmax : ∀ P : Ideal Zb, P.IsMaximal → (m P).IsMaximal := fun P hP => by
    have := hP; exact Ideal.IsMaximal.under (𝓞 F) P
  have hfin : ∀ I : Ideal (𝓞 F), I.IsMaximal → Finite (𝓞 F ⧸ I) := fun I hI =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ring.ne_bot_of_isMaximal_of_not_isField hI hnf)
  let s : Finset (Ideal (𝓞 F)) := (Um ∪ Ug).image m ∪ Sp
  have hpr : ∀ I ∈ s, Prime I := fun I hI => by
    rcases Finset.mem_union.1 hI with h | h
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 h
      have hM := hmax P (hUU P hP).1
      exact Ideal.prime_of_isPrime (Ring.ne_bot_of_isMaximal_of_not_isField hM hnf) hM.isPrime
    · obtain ⟨hI1, -⟩ := (Set.Finite.mem_toFinset _).1 h
      refine Ideal.prime_of_isPrime (fun e => ?_) hI1
      have h2 := (hSp I hI1).1 h
      rw [e, Ideal.mem_bot] at h2
      exact hp.ne_zero (by exact_mod_cast h2)
  choose Vp hVp using fun I : Ideal (𝓞 F) => exists_lift_ordinary_curve hFF p hp I
  let Tg : Ideal (𝓞 F) → WeierstrassCurve (𝓞 F) := fun I =>
    if ∃ P ∈ Um, m P = I then nodalCubicCurve _ else if ∃ P ∈ Ug, m P = I then
      (if (37 : 𝓞 F) ∈ I then curveDiscriminantNeg11 _ else curveDiscriminant37 _) else Vp I
  have crt : ∀ f : WeierstrassCurve (𝓞 F) → 𝓞 F, ∃ y, ∀ I ∈ s, y - f (Tg I) ∈ I := fun f => by
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => 1) hpr
      (fun i _ j _ h => h) (fun I => f (Tg I))
    exact ⟨y, fun I hI => by simpa using hy I hI⟩
  obtain ⟨y1, h1⟩ := crt (·.a₁)
  obtain ⟨y2, h2⟩ := crt (·.a₂)
  obtain ⟨y3, h3⟩ := crt (·.a₃)
  obtain ⟨y4, h4⟩ := crt (·.a₄)
  obtain ⟨y6, h6⟩ := crt (·.a₆)
  let V : WeierstrassCurve (𝓞 F) := ⟨y1, y2, y3, y4, y6⟩
  have hV : ∀ I ∈ s, V.map (Ideal.Quotient.mk I) = (Tg I).map (Ideal.Quotient.mk I) := fun I hI =>
    map_eq I V (Tg I) (h1 I hI) (h2 I hI) (h3 I hI) (h4 I hI) (h6 I hI)
  have hpl : ∀ I : Ideal (𝓞 F), I.IsMaximal → (p : 𝓞 F) ∈ I → I ∈ s ∧ Tg I = Vp I := fun I hI hpI => by
    refine ⟨Finset.mem_union_right _ ((hSp I hI.isPrime).2 hpI), ?_⟩
    have n : ∀ P ∈ Um ∪ Ug, m P ≠ I := fun P hP e => (hUU P hP).2 ((under_p p).1 (e ▸ hpI))
    have a1 : ¬ ∃ P ∈ Um, m P = I := fun ⟨P, hP, e⟩ => n P (Finset.mem_union_left _ hP) e
    have a2 : ¬ ∃ P ∈ Ug, m P = I := fun ⟨P, hP, e⟩ => n P (Finset.mem_union_right _ hP) e
    simp only [Tg]
    rw [if_neg a1, if_neg a2]
  have hΔp : ∀ I : Ideal (𝓞 F), I.IsMaximal → (p : 𝓞 F) ∈ I → V.Δ ∉ I := fun I hI hpI => by
    obtain ⟨hs, ht⟩ := hpl I hI hpI
    rw [(mem_iff (hV I hs)).1, ht]
    exact (hVp I hI hpI (hfin I hI)).1
  obtain ⟨Q, hQ, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p0
  have hpQ : (p : 𝓞 F) ∈ Q := (hSp Q hQ.isPrime).1 ((Set.Finite.mem_toFinset _).2 ⟨hQ.isPrime, hQl⟩)
  have hV0 : V.Δ ≠ 0 := fun e => hΔp Q hQ hpQ (e ▸ Q.zero_mem)
  have hW0 : (V.map (ιF F)).Δ ≠ 0 := by rw [map_Δ]; exact coe_ne hV0
  refine ⟨V.map (ιF F), ⟨hTR.1, ιF_mem _, ιF_mem _, ιF_mem _, ιF_mem _, ιF_mem _, hW0⟩, ?_, ?_, ?_⟩
  · intro P hP
    have hPU : P ∈ Um ∪ Ug := Finset.mem_union_left _ hP
    have hs : m P ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem m hPU)
    have ht : Tg (m P) = nodalCubicCurve _ := if_pos ⟨P, hP, rfl⟩
    have hmi := mem_iff (hV _ hs)
    rw [ht, nodalCubicCurve_c₄, nodalCubicCurve_Δ] at hmi
    exact mult V P (hUU P hPU).1 (fun h => (hmax P (hUU P hPU).1).ne_top
      ((Ideal.eq_top_iff_one _).2 (hmi.2.1 h))) (hmi.1.2 (m P).zero_mem) hW0
  · intro P hP
    have hPU : P ∈ Um ∪ Ug := Finset.mem_union_right _ hP
    have hs : m P ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem m hPU)
    have hM := hmax P (hUU P hPU).1
    have ht : Tg (m P) = if (37 : 𝓞 F) ∈ m P then curveDiscriminantNeg11 _ else curveDiscriminant37 _ := by
      have a1 : ¬ ∃ P' ∈ Um, m P' = m P := fun ⟨P', hP', e⟩ => hmg P' hP' P hP e
      have a2 : ∃ P' ∈ Ug, m P' = m P := ⟨P, hP, rfl⟩
      simp only [Tg]
      rw [if_neg a1, if_pos a2]
    have hΔ : V.Δ ∉ m P := by
      rw [(mem_iff (hV _ hs)).1, ht]
      split_ifs with h37
      · rw [curveDiscriminantNeg11_Δ]; exact fun h => not_both _ hM.ne_top ⟨h37, h⟩
      · rwa [curveDiscriminant37_Δ]
    let := Ideal.Quotient.field (m P)
    exact ⟨_, good V P (hUU P hPU).1 hΔ _ (Ideal.Quotient.mk (m P)) Ideal.Quotient.mk_surjective
      (Ideal.mk_ker)⟩
  · intro P hP hpP
    have hM := hmax P hP
    have hpI : (p : 𝓞 F) ∈ m P := (under_p p).2 hpP
    obtain ⟨hs, ht⟩ := hpl _ hM hpI
    let := Ideal.Quotient.field (m P)
    refine ⟨_, good V P hP (hΔp _ hM hpI) _ (Ideal.Quotient.mk (m P)) Ideal.Quotient.mk_surjective
      (Ideal.mk_ker), ?_⟩
    rw [hV _ hs, ht]
    exact (hVp _ hM hpI (hfin _ hM)).2

end DeRhamReciprocity.F.CurveGlobalisation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n : ℕ} [Fact p.Prime]

def wtB (aθ : (Qb →+* Ql p) → ℤ) (ν : HodgeTateWeightFamily p) (d : ℕ) : HodgeTateWeightFamily p := fun j =>
  (ν j).bind fun x => (Multiset.range (d + 1)).map fun v : ℕ => aθ j + x + v

structure AlgebraicCharacterData (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (w : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ)
    (χ : Cusp M (Fin 1)) : Prop where
  aut : Aut M ι w (fun j => {aθ j}) (c1 θ) χ
  pol : IsSymmetricallyPolarised M w (c1 θ)
  sph : IsSphericalOverP p χ
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ChW ι M P θ w
  pcr : IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ)

def ExactWeightsRankTwoBlock : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U U' : Set (Ideal Zb)) (a b : ℤ) (Y E : Rep 2 (Ol p)) (π πE : Cusp M (Fin 2)),
  Fd M → (∀ P ∈ U ∪ U', (p : Zb) ∉ P) →
  Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Y π → Blk ι M B₀ U' 1 (fun _ => 0) (fun _ => 1) E πE →
  IsPotCrystallineWithWeights M (fun _ => {0, 1}) E → Sep M Y E → Sep M E Y →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → InertiaImageInfinite M P Y → InertiaImageInfinite M P E → False) →
  (∃ (aθ : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)), AlgebraicCharacterData ι M (|b - a| - 1).toNat aθ θ χ) →
  IsPotCrystallineWithWeights M (fun _ => {a, b}) Y

def BigIrr : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (r : Rep 2 (Ol p)), HasBigAdjointImage K r → Irr (Gal K) (gen r)

def TwistedSymPowerProductAutomorphic : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U U' : Set (Ideal Zb)) (a b : ℤ) (Y E : Rep 2 (Ol p)) (π πE : Cusp M (Fin 2)) (d : ℕ)
  (aθ : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)),
  Fd M → (∀ P ∈ U ∪ U', (p : Zb) ∉ P) → (d : ℤ) < |b - a| →
  Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Y π → Blk ι M B₀ U' 1 (fun _ => 0) (fun _ => 1) E πE →
  Sep M Y E → Sep M E Y → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → InertiaImageInfinite M P Y → InertiaImageInfinite M P E → False) →
  AlgebraicCharacterData ι M d aθ θ χ →
  ∃ (D N : ℕ) (k : Fin 2 → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ Unit × Fin D) (Z : Rep D (Ol p))
    (B : Rep N (Ol p)) (Ψ : Cusp M (Fin N)), k 0 = 1 ∧ k 1 = d ∧ N = 2 * (d + 1) ∧
    IsPrd (Gal M) θ ![Y, E] k eZ Z ∧ IsInducedInBasis M M (fun _ : Unit => (1 : G)) eB Z B ∧ IsRep (Gal M) B ∧
    Aut M ι (AutomorphyLifting.E.hf N) (wtB aθ (fun _ => {a, b}) d) B Ψ ∧ IsSphericalOverP p Ψ ∧ IsSymmetricallyPolarised M (AutomorphyLifting.E.hf N) B ∧ RegularElementsSpan₂ M B B ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPotentiallyGenericAt M P B

def HodgeTateWeightsTensorSymPower : Prop := ∀ (p D N d : ℕ) [Fact p.Prime] (M : Fld) (Y E : Rep 2 (Ol p)) (aθ : (Qb →+* Ql p) → ℤ)
  (θ : G → (Ol p)ˣ) (k : Fin 2 → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ Unit × Fin D) (Z : Rep D (Ol p))
  (B : Rep N (Ol p)) (P : Ideal Zb) (ν : HodgeTateWeightFamily p), k 0 = 1 → k 1 = d → IsPrd (Gal M) θ ![Y, E] k eZ Z →
  IsInducedInBasis M M (fun _ : Unit => (1 : G)) eB Z B → IsRep (Gal M) B → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) →
  IsPotCrystallineWithWeights M (fun _ => {0, 1}) E → P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.dR 2 p M P Y ν → PadicHodge.D.dR N p M P B (wtB aθ ν d)

def ExactWeightsRankTwoAssembly : Prop := BigAutomorphicHodgeTateRegular → CrystallineOverP₂ → BigIrr → TwistedSymPowerProductAutomorphic → HodgeTateWeightsTensorSymPower → ExactWeightsRankTwoBlock
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PotentiallyCrystallineWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def HodgeTateWeightsZeroOne : Prop := BigAutomorphicHodgeTateRegular → CrystallineOverP₂ → FilCore → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M]
  (B₀ : Finset ℕ) (E : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), Fd M → Blk ι M B₀ ∅ 1 (fun _ => 0) (fun _ => 1) E π →
  IsPotCrystallineWithWeights M (fun _ => {0, 1}) E
def EvenCyclotomicPowers : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (d : ℕ), Fd M → Even d →
  ∃ (aθ : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1)), AlgebraicCharacterData ι M d aθ θ χ
def PotentiallyCrystallineDescent : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K L : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), K ≤ L → FiniteDimensional ℚ L →
  IsRep (Gal K) r → IsPotCrystallineWithWeights L μ r → IsPotCrystallineWithWeights K μ r
def ExactWeightsConstantBlocks : Prop := ∀ (p s : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (I : Type)
  [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (U : Fin s → Set (Ideal Zb)) (an bn : Fin s → (Qb →+* Ql p) → ℤ)
  (Y : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)),
  Fd L → ContainsTwoPRootsOfUnity p L → Fd M → GalOver L M → GalOver (kp L) M → FieldTower₃ L M → IsCosetRepresentativeSystem L M σ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) →
  (∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Y t) (πY t)) → (∀ t, ∀ P ∈ U t, (p : Zb) ∉ P) →
  (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Y t)) (cjR (σ i') (Y t'))) →
  (∀ t j, an t j + bn t j = 1) → (∀ t j j', an t j = an t j' ∧ bn t j = bn t j') →
  ∀ t, IsPotCrystallineWithWeights M (fun j => {an t j, bn t j}) (Y t)
def ExactWeightsConstantAssembly : Prop := RankTwoBlockExtension → AvoidFieldsAndWitnesses → SphericalLocalCompatibility₂ → ExactWeightsRankTwoBlock → BigIrr → BigAutomorphicHodgeTateRegular → CrystallineOverP₂ → FilCore → HodgeTateWeightsZeroOne → EvenCyclotomicPowers → PotentiallyCrystallineDescent → ExactWeightsConstantBlocks
end DeRhamReciprocity.F.PotentiallyCrystallineWeights
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace FillerHypotheses
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights

structure HypT : Prop where
  pre : FilPre
  productAndInducedReps : ProductAndInducedRepsExist
  symmetricPairingInduction : SymmetricPairingBlocksInduction
  auxiliaryHypothesis₃ : TnL
  exactWeightsConstantBlocks₂ : PotentiallyCrystallineWeights.ExactWeightsConstantBlocks
  loc : ∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.P.PDp p ∧ PadicHodge.T.LocalPotDiagonalizable p ∧ RelCl (p := p)
  core : FilCore
  ystep : RankTwoBlockExtension
  cyclicTotallyRealExtension₃ : CyclicTotallyRealExtension₂
  ellipticCurveWithReduction₂ : EllipticCurveWithReduction
  w2i : W2I
  jd0 : JointDensityDichotomy
  jd1 : JointDensityByDimension
  fratx : FrattiniAvoidFieldKeepsJointImage
  avoidFieldsAndWitnesses₂ : AvoidFieldsAndWitnesses
  indx : IndX
  bcx : BcX
  tensorProductProperties₃ : TensorProductProperties
  twistDatum₃ : TwX
  existsCrystallineCharacter₂ : ExistsCrystallineAlgebraicCharacter
  chr0 : AlgebraicCharactersSplitOverP
  characterPure : AlgebraicCharacterPure
  fl : PolarisedDeformation.K.Fl
  hasRegX : BigAutomorphicHodgeTateRegular
  crystallineOverP : CrystallineOverP₂
  sphericalLocalCompatibility₃ : SphericalLocalCompatibility₂
  jordanTypeFirst : JTa
  irrfil : RegularReciprocity.IrrFil
  comparisonHypothesis₂ : BrG
  potentiallyCrystallineLaws₂ : PotentiallyCrystallineLaws

structure St4T {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (b : Prop) extends St4 ι K Y e μ r b where
  potCrystalline_blocks : ∀ t, IsPotCrystallineWithWeights M (fun j => {an t j, bn t j}) (Yb t)
  potCrystalline_character : IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ)
  polθ' : IsSymmetricallyPolarised M' (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (c1 θ')
  unrθ' : AutomorphyLifting.UnrAe M' (c1 θ')
  spl' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ Spl M' P ∧ loc L P ≤ Gal M'
  cl : Cl toSt4

def TowerDataFourthStage : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r →
  DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → Nonempty (St4T ι K Y e μ r b)

def InducedPotentiallyCrystalline : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4T ι K Y e μ r b) (W : Rep (2 * Nat.factorial n) (Ol p)), 1 < n →
  TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W → AutomorphyLifting.UnrAe d.L W ∧ IsPotCrystallineWithWeights d.L d.ν W

def WeightClusterArgument : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (d : St4T ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
  (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (W : Rep (2 * Nat.factorial n) (Ol p)), Cl d.toSt4 → 1 < n →
  DworkFamily.IsRegularHodgeTate n μ → IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z → IsRep (Gal d.M) Z →
  IsInducedInBasis d.L d.M d.σ d.eB Z B → IsRep (Gal d.L) B → TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W → IsRep (Gal d.L) W →
  IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) → IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B → IsConnectedOverP B (tn r W)

def TowerDataFifthStage : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → DworkFamily.IsRegularHodgeTate n μ → St4T ι K Y e μ r b → Nonempty (Dat ι K Y e μ r b)

theorem towerDataSixthStage_holds : AuxiliaryFactorFinalStep := by
  intro hC p n _ ι K Y e μ r b hn d
  letI := d.nL
  letI := d.nM
  letI := d.nM'
  letI := d.fI
  obtain ⟨Ψ, hA, hP, hS, -, -, hM, hSp⟩ := hC p d.s d.D (n * d.c) ι d.L d.M d.I d.σ d.Yb d.πY d.w d.a d.b' d.θ d.χ
    d.wθ d.aθ d.k d.eZ d.eB d.Z d.B (tn r d.W) (fun j => multisetSumset (μ j) (d.ν j)) d.core d.prd d.ind d.repB d.repZ
    d.polZ d.odd d.wt d.rep d.irr d.jt
  rw [d.hw] at hA hP
  refine ⟨d.c, d.L, d.M', d.nL, d.nM', d.σ', d.θ', d.a', d.χ', d.W, d.ν, d.B, Ψ, d.cpos, d.extL, d.extM, d.fil,
    ?_, d.pol⟩
  exact ⟨d.rep, d.unr, d.pcr, d.potCrystallineWithWeights, hA, hP, fun _ P hP hp => hSp P hP (d.inertiaConditionAtP P hP hp), hS, hM, d.rel⟩

def FilEnd : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (b : Prop),
  1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → FilOut potCrystallineLocalTheory b K Y ι e μ r

theorem filEnd_of_t (h4 : TowerDataFourthStage) (h5 : TowerDataFifthStage) (hH : HypT) : FilEnd := by
  intro p n _ ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  obtain ⟨d4⟩ := h4 hH p n ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  obtain ⟨d⟩ := h5 hH p n ι K Y e μ r b hn hreg d4
  exact towerDataSixthStage_holds hH.core p n ι K Y e μ r b hn d

end FillerHypotheses
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace LastTowerStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂

structure TowerCrystallineData {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (q : Q4 ι K Y e μ r) : Prop where
  fieldTower₄ : FieldTower₃ q.L q.M
  notOffAndPrimeToP : ∀ t, ∀ P ∈ q.U t, ¬ Off q.B₀ P ∧ (p : Zb) ∉ P
  pcr : ∀ t, IsPotCrystallineWithWeights q.M (fun j => {q.an t j, q.bn t j}) (q.Yb t)

structure LastTowerData {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (c : FieldWeightCharacterData ι K Y e μ r) where
  L : Fld
  M : Fld
  M' : Fld
  [nL : NumberField L]
  [nM : NumberField M]
  [nM' : NumberField M']
  σ : Fin (2 * n) → G
  σ' : Fin (2 * Nat.factorial n) → G
  πY : Fin (n - 1) → Cusp M (Fin 2)
  leL : c.q.L ≤ L
  twM : FieldTower₃ c.q.M M
  twM' : FieldTower₃ c.q.M' M'
  σc : ∀ i, (c.q.σ i)⁻¹ * σ i ∈ Gal c.q.M
  σc' : ∀ i, (c.q.σ' i)⁻¹ * σ' i ∈ Gal c.q.M'
  fdL : Fd L
  fdM : Fd M
  gal : GalOver L M
  galoisOverBase : GalOver (kp L) M
  cosetRepresentatives : IsCosetRepresentativeSystem L M σ
  cyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M
  blk : ∀ t, Blk ι M c.q.B₀ (c.q.U t) 1 (c.q.an t) (c.q.bn t) (c.q.Yb t) (πY t)
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (c.q.Yb t)) (cjR (σ i') (c.q.Yb t'))
  extL : Ext K L Y
  extM : Ext K M' Y
  fd' : Fd M'
  secondTower : FieldTower₃ L M'
  gal' : GalOver (kp L) M'
  galL' : GalOver L M'
  mem' : ∀ i, σ' i ∈ CyclotomicTowerGalois p L
  reps' : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M'
  irr : IsIrreducibleOnCyclotomicTower M' r
  locN : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc M P ≤ Gal c.N
  locN' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc M' P ≤ Gal c.N'
  inertiaConditionAtP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧
    ∀ t, Sph (πY t) (g • P)
  spl' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ Spl M' P ∧ loc L P ≤ Gal M'

def LastTowerExists : Prop := FillerHypotheses.HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → IsIrreducibleOnCyclotomicTower K r → (c : FieldWeightCharacterData ι K Y e μ r) →
  TowerCrystallineData c.q → Nonempty (LastTowerData c)

def CharactersOverTower : Prop := FillerHypotheses.HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (c : FieldWeightCharacterData ι K Y e μ r) (T : LastTowerData c),
  letI := T.nM; letI := T.nM'; ∃ (χ : Cusp T.M (Fin 1)) (χ' : Cusp T.M' (Fin 1)),
    Aut T.M ι c.q.wθ (fun j => {c.q.aθ j}) (c1 c.θ) χ ∧ IsPotCrystallineWithWeights T.M (fun j => {c.q.aθ j}) (c1 c.θ) ∧ IsSymmetricallyPolarised T.M c.q.wθ (c1 c.θ) ∧ IsRep (Gal T.M) (c1 c.θ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType T.M P (c1 c.θ) {1} ∧ ChW ι T.M P c.θ c.q.wθ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Gal T.L, Sph χ (g • P)) ∧
    Aut T.M' ι (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (fun j => {c.q.a' j}) (c1 c.θ') χ' ∧ IsSphericalOverP p χ' ∧
    IsPotCrystallineWithWeights T.M' (fun j => {c.q.a' j}) (c1 c.θ') ∧ IsRep (Gal T.M') (c1 c.θ') ∧
    IsSymmetricallyPolarised T.M' (AutomorphyLifting.E.hf (n * (2 * Nat.factorial n)) - e) (c1 c.θ') ∧ AutomorphyLifting.UnrAe T.M' (c1 c.θ') ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType T.M' P (c1 c.θ') {1}

def RestrictionJordanTypesOverTower : Prop := FillerHypotheses.HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop) (c : FieldWeightCharacterData ι K Y e μ r) (T : LastTowerData c), 1 < n → Fd K → IsRep (Gal K) r →
  AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → (b → IsSymmetricallyPolarised K e r) →
  IsRep (Gal T.L) r ∧ AutomorphyLifting.UnrAe T.L r ∧ IsPotCrystallineWithWeights T.L μ r ∧ (b → IsSymmetricallyPolarised T.L e r) ∧
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ t t', InertiaImageInfinite T.M P (c.q.Yb t) → InertiaImageInfinite T.M P (c.q.Yb t') → t = t') ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType T.L P r β ∧
    (∀ i t t', InertiaImageInfinite T.M ((T.σ i)⁻¹ • P) (c.q.Yb t) → InertiaImageInfinite T.M ((T.σ i)⁻¹ • P) (c.q.Yb t') → t = t') ∧
    (2 * Nat.factorial n) • β = ∑ i, symPowerProductJordanType T.M ((T.σ i)⁻¹ • P) c.q.Yb (fun t => t.val + 1) (Nat.factorial n)

def BlocksCrystallineOverTower : Prop := FillerHypotheses.HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (c : FieldWeightCharacterData ι K Y e μ r) (T : LastTowerData c), TowerCrystallineData c.q →
  ∀ t, IsPotCrystallineWithWeights T.M (fun j => {c.q.an t j, c.q.bn t j}) (c.q.Yb t)

def WeightsIndependentOfRepresentatives : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (c : FieldWeightCharacterData ι K Y e μ r) (T : LastTowerData c),
  (∀ j, multisetSumset (μ j) (c.q.ν j) = inducedWeights T.σ (symPowerProductWeights₂ c.q.aθ c.q.an c.q.bn fun t => t.val + 1) j ∧
    (multisetSumset (μ j) (c.q.ν j)).Nodup) ∧
  ∀ j, c.q.ν j = Finset.univ.val.map fun i => c.q.a' (j.comp (T.σ' i : Qb →+* Qb))

theorem card_fin_factorial_eq_card_pi (n : ℕ) (hn : 1 < n) :
    Fintype.card (Fin (Nat.factorial n)) = Fintype.card (∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) := by
  rw [Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1 + 1) (n - 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ']
  simp

def eZ (n : ℕ) (hn : 1 < n) : Fin (Nat.factorial n) ≃ ∀ t : Fin (n - 1), Fin (t.val + 1 + 1) :=
  Fintype.equivOfCardEq (card_fin_factorial_eq_card_pi n hn)

def eB (n : ℕ) : Fin (n * (2 * Nat.factorial n)) ≃ Fin (2 * n) × Fin (Nat.factorial n) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod]; ring)

end LastTowerStatements
end WeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ClusteredWeightChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights WeightChoice FillerHypotheses CyclicStepExtension LastTowerStatements

def ClR {p n : ℕ} [Fact p.Prime] (μ : HodgeTateWeightFamily p) (σ : Fin (2 * n) → G) (σ' : Fin (2 * Nat.factorial n) → G)
    (aθ a' : (Qb →+* Ql p) → ℤ) (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  ∃ (j₁ j₂ : Qb →+* Ql p) (S : Finset (Fin (2 * n))) (S' : Finset (Fin (2 * Nat.factorial n))),
    PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧
    TwoCl (fun j i => symPowerProductWeights₂ aθ an bn (fun t => t.val + 1) (j.comp (σ i : Qb →+* Qb))) S j₁ j₂ ∧
    TwoCl (fun j i => multisetSumset (μ j) {a' (j.comp (σ' i : Qb →+* Qb))}) S' j₁ j₂

theorem cl_iff {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {b : Prop} (d : St4 ι K Y e μ r b) : Cl d ↔ ClR μ d.σ d.σ' d.aθ d.a' d.an d.bn := Iff.rfl

def WeightChoiceWithClusters : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ →
  ∃ an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ, RankTwoBlockWeights K n an bn ∧ (∀ t j j', an t j = an t j' ∧ bn t j = bn t j') ∧
    ∀ (L M M' : Fld) (σ : Fin (2 * n) → G) (σ' : Fin (2 * Nat.factorial n) → G), Ext K L Y → Ext K M Y →
      GalOver L M → GalOver (kp L) M → IsCosetRepresentativeSystem L M σ →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) →
      Fd M' → FieldTower₃ L M' → GalOver (kp L) M' → (∀ i, σ' i ∈ CyclotomicTowerGalois p L) →
      (∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') → Ext K M' Y →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl M' P ∧ loc L P ≤ Gal M') →
      ∃ (wθ : ℤ) (aθ a' : (Qb →+* Ql p) → ℤ) (ν : HodgeTateWeightFamily p), CharacterWeightEquations n e μ M M' σ σ' an bn wθ aθ a' ν ∧
        ClR μ σ σ' aθ a' an bn

structure CrystallineTowerDatum {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    extends Q4 ι K Y e μ r where
  cl : ClR μ σ σ' aθ a' an bn
  x : TowerCrystallineData toQ4

structure ClusteredFieldWeightData {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    extends FieldWeightCharacterData ι K Y e μ r where
  cl : ClR μ q.σ q.σ' q.aθ q.a' q.an q.bn
  x : TowerCrystallineData q

def ExistsClusteredFieldsAndWeights : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → DworkFamily.IsRegularHodgeTate n μ →
  AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → Nonempty (CrystallineTowerDatum ι K Y e μ r)

def TowerBaseChangeClustered : Prop := HypT → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (e : ℤ) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (b : Prop), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r →
  DworkFamily.IsRegularHodgeTate n μ → AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r → (b → IsSymmetricallyPolarised K e r) → ClusteredFieldWeightData ι K Y e μ r →
  Nonempty (St4T ι K Y e μ r b)

theorem irreducible_cyclotomicTower_of_le {p n : ℕ} [Fact p.Prime] {L M : Fld} {r : Rep n (Ol p)} (h : L ≤ M) (hr : IsIrreducibleOnCyclotomicTower M r) :
    IsIrreducibleOnCyclotomicTower L r := by
  unfold IsIrreducibleOnCyclotomicTower Spans at hr ⊢
  refine eq_top_iff.2 (hr ▸ Submodule.span_mono (Set.image_mono fun g hg => ⟨Gal_anti h hg.1, hg.2⟩))

theorem clusteredFieldsAndWeights_of_weights_of_field (hw : WeightChoiceWithClusters) (hm : ExistsSplitExtensionIrreducible) : ExistsClusteredFieldsAndWeights := by
  intro hH p n _ ι K Y e μ r hn hK hmu hav hr hu hreg hwok hih hsym
  obtain ⟨an, bn, hwy, hconst, hyp441⟩ := hw p n K Y e μ hn hK hmu hav hreg hwok
  obtain ⟨L, M, _, _, σ, B₀, U, Yb, πY, hextL, hextM, hbf, hgal, hgalk, htwr, hrps, hpB, hcyc, hirrM, hsplp, hblk, huB,
    hsep, hjt⟩ := hH.pre p n ι K Y (⊥ : Fld) r an bn hn hK hmu hav inferInstance hr hu hih hsym hwy
  obtain ⟨M', σ', hfd', htwr', hgal', hmem', hreps', hextM', hirr', hspl'⟩ :=
    hm hH.cyclicTotallyRealExtension₃ hH.fratx hH.avoidFieldsAndWitnesses₂ p n (2 * Nat.factorial n) K L Y r (by positivity) hK hav hextL hr
      (irreducible_cyclotomicTower_of_le hgal.1 hirrM)
  have hs : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M :=
    fun P hP hpP => ⟨(hsplp P hP hpP).1, le_trans (hsplp P hP hpP).2 inf_le_left⟩
  obtain ⟨wθ, aθ, a', ν, hwt, hcl⟩ := hyp441 L M M' σ σ' hextL hextM hgal hgalk hrps hs hfd' htwr' hgal' hmem' hreps'
    hextM' (fun P hP hpP => hspl' P hP hpP (hsplp P hP hpP).1)
  have hKL : K ≤ L := hH.avoidFieldsAndWitnesses₂.2.2.2.1 K L Y hextL
  have hpcr := hH.exactWeightsConstantBlocks₂ p (n - 1) ι L M (Fin (2 * n)) σ B₀ U an bn Yb πY hextL.fd (fun z hz => hKL (hmu z hz)) hextM.fd hgal
    hgalk htwr hrps hs hblk (fun t P hP => (huB t P hP).2) hsep (fun t => (hwy t).2.1) hconst
  exact ⟨⟨⟨L, M, M', σ, B₀, U, Yb, πY, an, bn, σ', wθ, aθ, a', ν, hwy, hwt, hextL, hextM, hbf, hgal, hgalk, hrps,
    hpB, hcyc, hirrM, hs, hblk, huB, hsep, hjt, hfd', htwr', hgal', hmem', hreps', hextM', hirr', hspl'⟩, hcl, ⟨htwr, huB, hpcr⟩⟩⟩

open TowerRepresentativesSplitting in
theorem nonempty_clusteredFieldWeightData (hH : HypT) {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} (q : CrystallineTowerDatum ι K Y e μ r) : Nonempty (ClusteredFieldWeightData ι K Y e μ r) := by
  have := q.nL; have := q.nM
  have : NumberField q.M' := nf' q.toQ4
  obtain ⟨θ, χ, N, h1, h2, h3, h4, h5⟩ :=
    hH.chr0 p ι q.M q.wθ q.aθ q.extM₀.fd (splM q.toQ4) q.wt.2.2.2.1
  obtain ⟨th2, chi2, N2, k1, k2, k3, k4, k5⟩ :=
    hH.chr0 p ι q.M' _ q.a' q.fd' (fun P hP hp => (q.splM' P hP hp (q.splitAboveP P hP hp).1).1) q.wt.2.2.2.2
  exact ⟨⟨FieldWeightCharacterData.mk q.toQ4 θ χ N th2 chi2 N2 ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩, q.cl, q.x⟩⟩

theorem towerDataFourthStage_of_fields_of_tower (hq : ExistsClusteredFieldsAndWeights) (hl : TowerBaseChangeClustered) : TowerDataFourthStage := by
  intro hH p n _ ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition
  obtain ⟨q⟩ := hq hH p n ι K Y e μ r hn hK hmu hav hr hu hreg hwok hih hsym
  obtain ⟨c⟩ := nonempty_clusteredFieldWeightData hH q
  exact hl hH p n ι K Y e μ r b hn hK hmu hav hr hu hpc hreg hwok hih hsym polarization_condition c

end ClusteredWeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace ClusterDataAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights TensorInducedUnramified ProductCrystallineReduction FillerHypotheses

theorem potCrystalline_induced_of (hz : SymProductPotCrystalline) (hi : InductionPotCrystalline) {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {b : Prop} (d : St4T ι K Y e μ r b) (Z : Rep (Nat.factorial n) (Ol p))
    (B : Rep (n * (2 * Nat.factorial n)) (Ol p)) (hprd : IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z)
    (hZ : IsRep (Gal d.M) Z) (hind : IsInducedInBasis d.L d.M d.σ d.eB Z B) (hB : IsRep (Gal d.L) B) :
    IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B := by
  have := d.nL
  have := d.nM
  have hw : (fun j => multisetSumset (μ j) (d.ν j)) = inducedWeights d.σ (symPowerProductWeights₂ d.aθ d.an d.bn fun t => t.val + 1) :=
    funext fun j => (d.wt j).1
  rw [hw]
  exact hi p _ _ d.L d.M _ d.σ d.eB _ Z B inferInstance inferInstance d.core.gal d.core.cosetRepresentatives hind hZ hB
    (hz p _ _ d.M d.θ d.Yb _ d.eZ Z d.aθ d.an d.bn inferInstance hprd hZ d.repθ (fun t => (d.blk t).aut.att.1) d.potCrystalline_character
      d.potCrystalline_blocks)

theorem tensor_unramified_potCrystalline_of (hw : InducedPotentiallyCrystalline) (hz : SymProductPotCrystalline) (hi : InductionPotCrystalline) (hr : WeightClusterArgument) (hH : HypT) {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
    {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop} (d : St4T ι K Y e μ r b)
    (Z : Rep (Nat.factorial n) (Ol p)) (B : Rep (n * (2 * Nat.factorial n)) (Ol p))
    (W : Rep (2 * Nat.factorial n) (Ol p)) (hn : 1 < n) (hreg : DworkFamily.IsRegularHodgeTate n μ)
    (hprd : IsPrd (Gal d.M) d.θ d.Yb (fun t => t.val + 1) d.eZ Z) (hZ : IsRep (Gal d.M) Z)
    (hind : IsInducedInBasis d.L d.M d.σ d.eB Z B) (hB : IsRep (Gal d.L) B) (hI : TensorProductLifting.IsInd d.L d.M' d.σ' d.θ' W)
    (hW : IsRep (Gal d.L) W) :
    IsRep (Gal d.L) (tn r W) ∧ AutomorphyLifting.UnrAe d.L (tn r W) ∧
    IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) (tn r W) ∧ IsPotCrystallineWithWeights d.L (fun j => multisetSumset (μ j) (d.ν j)) B ∧ IsConnectedOverP B (tn r W) := by
  have fdL : Fd d.L := d.extL.fd
  obtain ⟨hWu, hWp⟩ := hw hH p n ι K Y e μ r b d W hn hI hW
  have ht := hH.auxiliaryHypothesis₃ p n (2 * Nat.factorial n) d.L r r W fdL d.rep d.rep hW
  have hrr : IsConnectedOverP r r := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have hpc := ((hH.potentiallyCrystallineLaws₂ p n d.L r r μ fdL d.rep d.rep d.pcr d.pcr hrr).2.1 _ W d.ν hW hWp).1
  have hpb := potCrystalline_induced_of hz hi d Z B hprd hZ hind hB
  exact ⟨ht.1, ht.2.2.2.1 d.unr hWu, hpc, hpb, hr hH p n ι K Y e μ r b d Z B W d.cl hn hreg hprd hZ hind hB hI hW hpc hpb⟩

theorem tensorProperties_of_jordan_irred_polarised (hZ : JordanTypeSymmetricPowerTensor) (hJ : JordanTypeTensorInduced) (hI : TensorInducedIrreducibleOfUnramified) (hP : TensorInducedPolarisedOfGalois) (hw : InducedPotentiallyCrystalline) (hz : SymProductPotCrystalline) (hi : InductionPotCrystalline) (hr : WeightClusterArgument) :
    TowerDataFifthStage := by
  intro hH p n _ ι K Y e μ r b hn hreg d
  letI := d.nL
  letI := d.nM
  letI := d.nM'
  have hLM : d.L ≤ d.M := d.core.gal.1
  have hY : ∀ t, IsRep (Gal d.M) (d.Yb t) := fun t => (d.blk t).aut.att.1
  obtain ⟨⟨Z, hZp, hZr, B, hBi, hBr⟩, -⟩ := hH.productAndInducedReps p (n - 1) (Nat.factorial n) (n * (2 * Nat.factorial n))
    (2 * Nat.factorial n) d.L d.M (Fin (2 * n)) d.σ d.θ d.Yb (fun t => t.val + 1) d.eZ d.eB d.σ' inferInstance hLM
    inferInstance d.core.cosetRepresentatives d.repθ hY
  have hRp' : IsCosetRepresentativeSystem d.L d.M' d.σ' := ⟨fun i => (d.mem' i).1, d.reps'⟩
  obtain ⟨-, hW⟩ := hH.productAndInducedReps p 0 1 (2 * Nat.factorial n * 1) (2 * Nat.factorial n) d.L d.M' (Fin (2 * Nat.factorial n))
    d.σ' d.θ' Fin.elim0 (fun t => Fin.elim0 t) (Equiv.ofUnique _ _) finProdFinEquiv.symm d.σ' inferInstance d.galL'.1
    inferInstance hRp' d.repθ' (fun t => Fin.elim0 t)
  obtain ⟨W, hWi, hWr⟩ := hW hRp'
  obtain ⟨hTr, hTu, hTp, hBp, hRel⟩ := tensor_unramified_potCrystalline_of hw hz hi hr hH d Z B W hn hreg hZp hZr hBi hBr hWi hWr
  have hpolZ := (hH.symmetricPairingInduction p (n - 1) (Nat.factorial n) (n * (2 * Nat.factorial n)) d.L d.M (Fin (2 * n)) d.σ d.Yb
    (fun _ => 1) d.θ d.wθ (fun t => t.val + 1) d.eZ d.eB Z B 0 d.core.fdL d.core.fdM d.core.gal d.core.gal' d.core.cosetRepresentatives).1
    (fun t => (d.blk t).pol) d.polθ hZp
  have hnd : ∀ j, (multisetSumset (μ j) (Finset.univ.val.map fun i => d.a' (j.comp (d.σ' i : Qb →+* Qb)))).Nodup := by
    intro j
    rw [← d.wt' j]
    exact (d.wt j).2
  have hirr := hI hH.irrfil hH.comparisonHypothesis₂ p n (2 * Nat.factorial n) d.L d.M' d.σ' d.θ' d.a' μ r W (by omega) d.core.fdL d.fd'
    d.galL' d.mem' d.reps' d.rep d.unr d.pcr hreg d.irr d.repθ' d.unrθ' d.potCrystallineCharacter hWi hWr hnd
  refine ⟨{ c := 2 * Nat.factorial n, L := d.L, M := d.M, M' := d.M', I := Fin (2 * n), σ := d.σ, s := n - 1,
            Yb := d.Yb, πY := d.πY, w := fun _ => 1, a := d.an, b' := d.bn, θ := d.θ, χ := d.χ, wθ := d.wθ, aθ := d.aθ,
            k := fun t => t.val + 1, D := Nat.factorial n, eZ := d.eZ, eB := d.eB, Z := Z, B := B, σ' := d.σ', θ' := d.θ',
            a' := d.a', χ' := d.χ', W := W, ν := d.ν, core := d.core, prd := hZp, ind := hBi, repB := hBr, repZ := hZr,
            polZ := hpolZ, odd := ⟨⟨0, by omega⟩, by norm_num⟩, hw := d.hw, wt := d.wt,
            cpos := Nat.mul_pos two_pos (Nat.factorial_pos n), extL := d.extL, extM := d.extM,
            fil := ⟨d.fd', d.secondTower, d.gal', fun i => (d.mem' i).1, d.reps', hWi, hWr, d.aut', d.sph', d.potCrystallineCharacter, d.wt'⟩,
            rep := hTr, unr := hTu, irr := hirr, pcr := hTp, potCrystallineWithWeights := hBp, rel := hRel, jt := ?_, inertiaConditionAtP := d.inertiaConditionAtP,
            pol := fun hb => hP hH.auxiliaryHypothesis₃ hH.symmetricPairingInduction p n (2 * Nat.factorial n) ι d.L d.M' d.σ' d.θ' d.a' d.χ' e r W d.core.fdL d.fd'
              d.gal' d.galL' (fun i => (d.mem' i).1) d.reps' d.rep d.irr (d.polarisedCondition hb) d.aut' d.polθ' hWi hWr }⟩
  intro P hP hp
  obtain ⟨β, hβ, h1, hsum⟩ := d.jt P hP hp
  refine ⟨fun i => symPowerProductJordanType d.M ((d.σ i)⁻¹ • P) d.Yb (fun t => t.val + 1) (Nat.factorial n), ?_, fun i => ?_⟩
  · rw [← hsum]
    exact hJ hH.jordanTypeFirst p n (2 * Nat.factorial n) d.L d.M' d.σ' d.θ' r W P β inferInstance inferInstance d.galL'
      (fun i => (d.mem' i).1) d.reps' hWi hWr d.rep d.repθ' d.jtθ' hP hp hβ
  · exact hZ hH.jordanTypeFirst p (n - 1) (Nat.factorial n) d.M P d.θ d.Yb (fun t => t.val + 1) d.eZ Z inferInstance hP hp hZp hZr
      d.repθ hY d.jtθ (d.σ i)⁻¹ (h1 i)

end ClusterDataAssembly
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ TensorInducedUnramified ProductCrystallineReduction CyclicStepExtension FillerHypotheses ClusteredWeightChoice ClusterDataAssembly

theorem filEnd_of (hw : WeightChoiceWithClusters) (hm : ExistsSplitExtensionIrreducible) (hl : TowerBaseChangeClustered) (hJ : JordanTypeTensorInduced) (hW : InducedPotentiallyCrystalline) (hz : SymProductPotCrystalline) (hi : InductionPotCrystalline)
    (hr : WeightClusterArgument) : HypT → FilEnd :=
  filEnd_of_t (towerDataFourthStage_of_fields_of_tower (clusteredFieldsAndWeights_of_weights_of_field hw hm) hl) (tensorProperties_of_jordan_irred_polarised jordanTypeSymmetricPowerTensor_holds hJ tensorInducedIrreducibleOfUnramified_holds₂ tensorInducedPolarisedOfGalois_holds₂ hW hz hi hr)


end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.GenericityTrivialTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p : ℕ} [Fact p.Prime]

def trivialRankOneRep : Rep 1 (Ol p) := fun _ => 1

theorem pure_trivial_character (ι : Ql p ≃+* ℂ) (K : Fld) (fd : FiniteDimensional ℚ K) (P : Ideal Zb) :
    IsPotentiallyUnramifiedPure ι K P (trivialRankOneRep (p := p)) := by
  refine ⟨K, le_rfl, fd, fun g _ => rfl, fun φ _ α β hα hβ => ?_⟩
  have h1 : (gen (trivialRankOneRep (p := p)) φ : Matrix (Fin 1) (Fin 1) (Ql p)) = 1 := by
    simp [gen, trivialRankOneRep]
  rw [h1, Matrix.charpoly_one] at hα hβ
  simp only [Fintype.card_fin, pow_one, IsRoot.def, eval_sub, eval_X, eval_one, sub_eq_zero] at hα hβ
  rw [hα, hβ]

theorem val_kronecker_one {N : ℕ} (x : GL (Fin N) (Ol p)) :
    ((x.kronecker (1 : GL (Fin 1) (Ol p)) : GL _ (Ol p)) : Matrix (Fin N × Fin 1) (Fin N × Fin 1) (Ol p)) =
      (x : Matrix (Fin N) (Fin N) (Ol p)) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) (Ol p)) := rfl

theorem gen_tensor_trivialRankOneRep {N : ℕ} (B : Rep N (Ol p)) (g : G) :
    (gen (tn B (trivialRankOneRep (p := p))) g : Matrix (Fin (N * 1)) (Fin (N * 1)) (Ql p)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((gen B g : Matrix (Fin N) (Fin N) (Ql p)) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) (Ql p))) := by
  ext i j
  simp only [gen, tn, trivialRankOneRep]
  simp [val_kronecker_one, Matrix.kroneckerMap_apply, Subsingleton.elim i.modNat j.modNat]

theorem isPotentiallyGenericAt_of_isGenericAfterTensoring {ι : Ql p ≃+* ℂ} {K : Fld} {P : Ideal Zb} {N : ℕ} {B : Rep N (Ol p)}
    (fd : FiniteDimensional ℚ K) (h : IsGenericAfterTensoring ι K P B) : IsPotentiallyGenericAt K P B := by
  have hA := h 1 K trivialRankOneRep le_rfl fd (PolarisedDeformation.mt1.isRep_one _) (pure_trivial_character ι K fd P)
  intro N' T fN hT
  have h0 := hA N' (Matrix.reindex finProdFinEquiv finProdFinEquiv (T ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) (Ql p)))) fN
    (fun g hg => by
      rw [gen_tensor_trivialRankOneRep]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one,
        Matrix.submatrix_smul, hT g hg, Matrix.smul_kronecker]
      rfl)
  ext i j
  have := congrFun (congrFun h0 (finProdFinEquiv (i, 0))) (finProdFinEquiv (j, 0))
  simpa [Matrix.kroneckerMap_apply] using this

end DeRhamReciprocity.F.GenericityTrivialTensor
end
end
