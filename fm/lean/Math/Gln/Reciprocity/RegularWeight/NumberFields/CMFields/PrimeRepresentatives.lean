import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.Parts.Part03
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.SplittingTower
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace FinitePrimesOverSet
open CyclicStepExtension

theorem underInt (F : Fld) (P : Ideal Zb) [hP : P.IsPrime] (q : ℕ) (hq : q.Prime) (hqP : (q : Zb) ∈ P) :
    Ideal.span {(q : ℤ)} = (P.under (𝓞 F)).under ℤ := by
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simpa [Ideal.under, Ideal.mem_comap] using hqP

theorem finitePlaceRepresentativesOver_holds : FinitePlaceRepresentativesOver := by
  intro F B hF
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  have hT : (⋃ q ∈ (B : Set ℕ), (Ideal.span {(q : ℤ)}).primesOver (𝓞 F)).Finite :=
    Set.Finite.biUnion B.finite_toSet fun q _ => Algebra.QuasiFinite.finite_primesOver _
  let f : Ideal (𝓞 F) → Ideal Zb := fun Q =>
    if h : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F) = Q then h.choose else ⊤
  refine ⟨(hT.toFinset.image f).filter (fun P => P.IsMaximal), fun P hP => (Finset.mem_filter.1 hP).2, ?_⟩
  intro P hP ho
  simp only [Off, not_forall, not_not, exists_prop] at ho
  obtain ⟨q, hqB, hq, hqP⟩ := ho
  have := hP.isPrime
  have hex : ∃ P' : Ideal Zb, P'.IsMaximal ∧ P'.under (𝓞 F) = P.under (𝓞 F) := ⟨P, hP, rfl⟩
  have hfm : (f (P.under (𝓞 F))).IsMaximal ∧ (f (P.under (𝓞 F))).under (𝓞 F) = P.under (𝓞 F) := by
    simp only [f, dif_pos hex]; exact hex.choose_spec
  have hmem : P.under (𝓞 F) ∈ ⋃ q ∈ (B : Set ℕ), (Ideal.span {(q : ℤ)}).primesOver (𝓞 F) :=
    Set.mem_biUnion (x := q) hqB ⟨inferInstance, ⟨underInt F P q hq hqP⟩⟩
  refine ⟨f (P.under (𝓞 F)), Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 hmem, rfl⟩, hfm.1⟩, ?_⟩
  have := hfm.1.isPrime
  exact trans_primes F _ P hfm.2

end FinitePrimesOverSet
end DeRhamReciprocity.F
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace CyclicTowerConstruction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CyclicStepExtension

theorem goodOne (L X : Fld) (S : Finset (Ideal Zb)) (hL : Fd L) : Good L X S 1 (kp L) (fun _ => 1) := by
  have hk : kp L ≤ L := by unfold kp; exact inf_le_left
  have hs : L ⊔ kp L = L := sup_eq_left.2 hk
  refine ⟨hL.1.tr, ⟨le_rfl, fun g hg x hx =>
    (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem hg hx) ((Gal (kp L)).inv_mem hg)⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact Relation.ReflTransGen.refl
  · intro g hg
    exact ⟨g, hg, by rw [inv_mul_cancel]; exact (Gal X).one_mem⟩
  · exact ⟨fun _ => (Gal L).one_mem, fun g hg => ⟨0, by simpa using hg, fun i _ => Subsingleton.elim _ _⟩⟩
  · intro P _ g _ x hx
    exact (Subgroup.mem_inf.1 hx).2

theorem existsTotallyRealTowerOfDegree_of_step (hs : TotallyRealTowerCyclotomicStep) (hc : CyclicTotallyRealExtension₂) : ExistsTotallyRealTowerOfDegree := by
  intro L X d S hL hd hLX hX hXg hS
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h1 : d = 1
    · subst h1
      exact ⟨kp L, _, goodOne L X S hL⟩
    · have hq : (Nat.minFac d).Prime := Nat.minFac_prime h1
      have e : Nat.minFac d * (d / Nat.minFac d) = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
      obtain ⟨Mp, σ, hg⟩ := ih (d / Nat.minFac d) (Nat.div_lt_self hd hq.one_lt)
        (Nat.div_pos (Nat.minFac_le hd) hq.pos)
      obtain ⟨Mp₂, σ₂, hg₂⟩ := hs hc L X S _ _ Mp σ hL hLX hX hXg hS hq hg
      rw [← e]
      exact ⟨Mp₂, σ₂, hg₂⟩

end CyclicTowerConstruction
end DeRhamReciprocity.F
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.CyclicStepExtension
namespace CosetRepresentativesCompositum
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem totallyReal_sup {a b : Fld} (ha : TR a) (hb : TR b) : TR (a ⊔ b) := by
  haveI := ha.1; haveI := hb.1
  refine PolarisedDeformation.hf.tr_of (IntermediateField.finiteDimensional_sup a b) fun c hc => ?_
  rw [Gal_sup]
  exact ⟨PolarisedDeformation.hf.tr_conj ha hc, PolarisedDeformation.hf.tr_conj hb hc⟩

theorem isCosetRepresentativeSystem_mul {I J : Type} {A B C : Fld} {σ : I → G} {τ : J → G} (h1 : IsCosetRepresentativeSystem A B σ) (h2 : IsCosetRepresentativeSystem B C τ)
    (hBA : Gal B ≤ Gal A) (hCB : Gal C ≤ Gal B) : IsCosetRepresentativeSystem A C (fun x : I × J => σ x.1 * τ x.2) := by
  refine ⟨fun x => mul_mem (h1.1 x.1) (hBA (h2.1 x.2)), fun g hg => ?_⟩
  obtain ⟨i, hi, hu⟩ := h1.2 g hg
  obtain ⟨j, hj, hv⟩ := h2.2 _ hi
  refine ⟨(i, j), by simpa [mul_inv_rev, mul_assoc] using hj, ?_⟩
  rintro ⟨i', j'⟩ h
  have e1 : (σ i')⁻¹ * g ∈ Gal B := by
    have := mul_mem (h2.1 j') (hCB h)
    simpa [mul_inv_rev, mul_assoc] using this
  have hi' : i' = i := hu i' e1
  have e2 : (τ j')⁻¹ * ((σ i)⁻¹ * g) ∈ Gal C := by
    rw [← hi']; simpa [mul_inv_rev, mul_assoc] using h
  exact Prod.ext hi' (hv j' e2)

theorem isCosetRepresentativeSystem_comp_equiv {I J : Type} {A C : Fld} {σ : I → G} (h : IsCosetRepresentativeSystem A C σ) (e : J ≃ I) : IsCosetRepresentativeSystem A C (σ ∘ e) := by
  refine ⟨fun j => h.1 _, fun g hg => ?_⟩
  obtain ⟨i, hi, hu⟩ := h.2 g hg
  refine ⟨e.symm i, by simpa using hi, fun j hj => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact hu _ hj

theorem rps_sup_of_inv_mul_mem {I : Type} {F F' B : Fld} {τ₀ τ : I → G} (h0 : IsCosetRepresentativeSystem F F' τ₀) (hB : Gal B ≤ Gal F)
    (hτB : ∀ j, τ j ∈ Gal B) (hτ : ∀ j, (τ₀ j)⁻¹ * τ j ∈ Gal F') : IsCosetRepresentativeSystem B (B ⊔ F') τ := by
  refine ⟨hτB, fun g hg => ?_⟩
  have key : ∀ j, (τ j)⁻¹ * g ∈ Gal F' ↔ (τ₀ j)⁻¹ * g ∈ Gal F' := fun j => by
    have a := hτ j
    constructor
    · intro h
      have := mul_mem a h
      simpa [mul_assoc] using this
    · intro h
      have := mul_mem (inv_mem a) h
      simpa [mul_inv_rev, mul_assoc] using this
  rw [Gal_sup]
  obtain ⟨j, hj, hu⟩ := h0.2 g (hB hg)
  exact ⟨j, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (hτB j)) hg, (key j).2 hj⟩,
    fun j' hj' => hu j' ((key j').1 (Subgroup.mem_inf.1 hj').2)⟩

theorem exists_rps_of_relIndex_eq {F F' : Fld} {q : ℕ} (h : (Gal F').relIndex (Gal F) = q) (hq : 0 < q) :
    ∃ τ : Fin q → G, IsCosetRepresentativeSystem F F' τ := by
  have hQ : Nat.card (Gal F ⧸ (Gal F').subgroupOf (Gal F)) = q := h
  haveI : Finite (Gal F ⧸ (Gal F').subgroupOf (Gal F)) := Nat.finite_of_card_ne_zero (by omega)
  let e := (Finite.equivFin (Gal F ⧸ (Gal F').subgroupOf (Gal F))).trans (finCongr hQ)
  refine ⟨fun j => ((Quotient.out (e.symm j) : Gal F) : G), fun j => (Quotient.out (e.symm j)).2,
    fun g hg => ?_⟩
  have mem : ∀ j, ((Quotient.out (e.symm j) : Gal F) : G)⁻¹ * g ∈ Gal F' ↔
      e.symm j = ((⟨g, hg⟩ : Gal F) : Gal F ⧸ (Gal F').subgroupOf (Gal F)) := fun j => by
    generalize e.symm j = c
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp
  refine ⟨e ((⟨g, hg⟩ : Gal F) : Gal F ⧸ (Gal F').subgroupOf (Gal F)), (mem _).2 (by simp), fun j hj => ?_⟩
  rw [← (mem j).1 hj]
  simp

end CosetRepresentativesCompositum
end DeRhamReciprocity.F.CyclicStepExtension
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.CyclicStepExtension
namespace CharacterStepSplitting
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem charEx {F F' : Fld} {q : ℕ} (hq : q.Prime) (hG : GalOver F F') (hi : (Gal F').relIndex (Gal F) = q) :
    ∃ φ : ↥(Gal F) →* Multiplicative (ZMod q), (∀ g : ↥(Gal F), φ g = 1 ↔ (g : G) ∈ Gal F') ∧
      Function.Surjective φ := by
  haveI : ((Gal F').subgroupOf (Gal F)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hG.2 g g.2 n hn⟩
  have hc : Nat.card (Gal F ⧸ (Gal F').subgroupOf (Gal F)) = q := hi
  haveI : Fact (Nat.card (Gal F ⧸ (Gal F').subgroupOf (Gal F))).Prime := ⟨hc ▸ hq⟩
  have hcy : IsCyclic (Gal F ⧸ (Gal F').subgroupOf (Gal F)) := isCyclic_of_prime_card rfl
  subst hc
  refine ⟨(zmodCyclicMulEquiv hcy).symm.toMonoidHom.comp (QuotientGroup.mk' _), fun g => ?_, ?_⟩
  · simp [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  · exact (zmodCyclicMulEquiv hcy).symm.surjective.comp (QuotientGroup.mk'_surjective _)

theorem stepOf {F F' K Y : Fld} {q : ℕ} (hq : q.Prime) (hK : Fd K) (hK' : Fd (K ⊔ F')) (hFK : F ≤ K)
    (hG : GalOver F F') (hi : (Gal F').relIndex (Gal F) = q) (hYK : Gal Y ≤ Gal K)
    (hD : LinearlyDisjointFromGalois F F' Y) (hram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal F ≤ Gal F') :
    Step q K (K ⊔ F') := by
  obtain ⟨φ, hk, hs⟩ := charEx hq hG hi
  have hKF : Gal K ≤ Gal F := Gal_anti hFK
  refine ⟨hK, hK', hq, le_sup_left, ⟨fun g => if h : g ∈ Gal F then φ ⟨g, h⟩ else 1, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb
    beta_reduce
    rw [dif_pos (hKF ha), dif_pos (hKF hb), dif_pos (mul_mem (hKF ha) (hKF hb)), ← map_mul]
    rfl
  · intro g hg
    beta_reduce
    rw [dif_pos (hKF hg), hk, Gal_sup]
    exact ⟨fun h => ⟨hg, h⟩, fun h => (Subgroup.mem_inf.1 h).2⟩
  · obtain ⟨⟨g, hg⟩, hg1⟩ := hs (Multiplicative.ofAdd 1)
    obtain ⟨h, hh, hhY⟩ := hD g hg
    have hhF : h ∈ Gal F := Gal_anti hG.1 hh
    refine ⟨h⁻¹ * g, hYK hhY, ?_⟩
    beta_reduce
    rw [dif_pos (hKF (hYK hhY))]
    have e : (⟨h⁻¹ * g, hKF (hYK hhY)⟩ : ↥(Gal F)) = (⟨h, hhF⟩ : ↥(Gal F))⁻¹ * ⟨g, hg⟩ := rfl
    rw [e, map_mul, map_inv, (hk _).2 hh, inv_one, one_mul, hg1]
  · intro P hP
    rcases hram P hP with h | h
    · exact Or.inl h
    · refine Or.inr fun x hx => ?_
      rw [Gal_sup]
      exact ⟨(Subgroup.mem_inf.1 hx).2, h (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, hKF (Subgroup.mem_inf.1 hx).2⟩)⟩

theorem splSup {L Mp : Fld} {P : Ideal Zb} (hT : TR Mp) (h : Spl L P) : Spl (L ⊔ Mp) P := by
  intro x hx
  rw [Gal_sup]
  exact ⟨h ⟨hx.1, Gal_anti (hu.totally_real_subfield_mono le_sup_left) hx.2⟩, Gal_anti (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield hT le_sup_right) hx.2⟩

theorem goodOne (L X : Fld) (S : Finset (Ideal Zb)) (hL : Fd L) : Good L X S 1 (kp L) (fun _ => 1) := by
  have hk : kp L ≤ L := by unfold kp; exact inf_le_left
  have hs : L ⊔ kp L = L := sup_eq_left.2 hk
  refine ⟨hL.1.tr, ⟨le_rfl, fun g hg x hx =>
    (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem hg hx) ((Gal (kp L)).inv_mem hg)⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact Relation.ReflTransGen.refl
  · intro g hg
    exact ⟨g, hg, by rw [inv_mul_cancel]; exact (Gal X).one_mem⟩
  · exact ⟨fun _ => (Gal L).one_mem, fun g hg => ⟨0, by simpa using hg, fun i _ => Subsingleton.elim _ _⟩⟩
  · intro P _ g _ x hx
    exact (Subgroup.mem_inf.1 hx).2

end CharacterStepSplitting
end DeRhamReciprocity.F.CyclicStepExtension
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.CyclicStepExtension
namespace GoodCyclicStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F CosetRepresentativesCompositum CharacterStepSplitting

theorem stepGood (hC : CyclicTotallyRealExtension₂) {L X : Fld} {S : Finset (Ideal Zb)} {d q : ℕ} {Mp : Fld} {σ : Fin d → G}
    (hL : Fd L) (hLX : L ≤ X) (hX : FiniteDimensional ℚ X) (hXo : GalOver (kp L) X)
    (hS : ∀ P ∈ S, P.IsMaximal) (hq : q.Prime) (hg : Good L X S d Mp σ) :
    ∃ (Mp₂ : Fld) (σ₂ : Fin (q * d) → G), Good L X S (q * d) Mp₂ σ₂ := by
  obtain ⟨hT, hMo, hTw, hD, hR, hsp⟩ := hg
  haveI := hT.1
  haveI : FiniteDimensional ℚ (X ⊔ Mp : Fld) := IntermediateField.finiteDimensional_sup X Mp
  have hXMo : GalOver (kp L) (X ⊔ Mp) := ⟨le_sup_of_le_left hXo.1, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢; exact ⟨hXo.2 g hg h hh.1, hMo.2 g hg h hh.2⟩⟩
  obtain ⟨F', hFT, hFo, hidx, -, hFD, hFS, hram⟩ :=
    hC (kp L) L (X ⊔ Mp) q S hL.1.tr hL rfl hq inferInstance hXMo hS
  have hkL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  have hLM : Gal (L ⊔ Mp) ≤ Gal L := Gal_anti le_sup_left
  have hXM : Gal (X ⊔ Mp) ≤ Gal (L ⊔ Mp) := by
    rw [Gal_sup, Gal_sup]; exact inf_le_inf_right _ (Gal_anti hLX)
  have e : L ⊔ (Mp ⊔ F') = L ⊔ Mp ⊔ F' := (sup_assoc ..).symm
  have hK : Fd (L ⊔ Mp) := by rw [sup_comm]; exact PolarisedDeformation.hg.fd_tr hL hT
  have hK' : Fd (L ⊔ Mp ⊔ F') := by rw [sup_assoc, sup_comm L]; exact PolarisedDeformation.hg.fd_tr hL (totallyReal_sup hT hFT)
  have hst : Step q (L ⊔ Mp) (L ⊔ Mp ⊔ F') :=
    stepOf hq hK hK' (le_sup_of_le_left inf_le_left) hFo hidx hXM hFD
      fun P hP => (hram P hP).imp_left (splSup hT)
  obtain ⟨τ₀, h0⟩ := exists_rps_of_relIndex_eq hidx hq.pos
  choose k hkF hkX using fun j => hFD (τ₀ j) (h0.1 j)
  have hR2 : IsCosetRepresentativeSystem (L ⊔ Mp) (L ⊔ Mp ⊔ F') (fun j => (k j)⁻¹ * τ₀ j) := by
    refine rps_sup_of_inv_mul_mem h0 (hLM.trans hkL) (fun j => hXM (hkX j)) fun j => ?_
    have := hFo.2 _ (inv_mem (h0.1 j)) _ (inv_mem (hkF j))
    simpa [mul_assoc] using this
  let ex : Fin (q * d) ≃ Fin d × Fin q := (finCongr (Nat.mul_comm q d)).trans finProdFinEquiv.symm
  have hR3 := isCosetRepresentativeSystem_comp_equiv (isCosetRepresentativeSystem_mul hR hR2 hLM (Gal_anti le_sup_left)) ex
  refine ⟨Mp ⊔ F', (fun x : Fin d × Fin q => σ x.1 * ((k x.2)⁻¹ * τ₀ x.2)) ∘ ex,
    totallyReal_sup hT hFT, ⟨le_sup_of_le_left hMo.1, fun g hg h hh => ?_⟩, ?_, ?_, by rw [e]; exact hR3, ?_⟩
  · rw [Gal_sup] at hh ⊢; exact ⟨hMo.2 g hg h hh.1, hFo.2 g hg h hh.2⟩
  · rw [e]; exact hTw.tail ⟨q, hst⟩
  · intro g hg
    obtain ⟨h', hh', hX'⟩ := hD g hg
    obtain ⟨h, hhF, hhX⟩ := hFD h' (hkL (hLM hh'))
    have a : h ∈ Gal (L ⊔ Mp) := by
      have := mul_mem hh' (inv_mem (hXM hhX))
      simpa using this
    refine ⟨h, ?_, ?_⟩
    · rw [e, Gal_sup]; exact ⟨a, hhF⟩
    · have := mul_mem (Gal_anti le_sup_left hhX) hX'
      simpa [mul_assoc] using this
  · intro P hP g hg x hx
    rw [e, Gal_sup]
    refine ⟨hsp P hP g hg hx, ?_⟩
    have h1 : g⁻¹ * x * g ∈ Dec P := mem_Dec_smul.1 (Subgroup.mem_inf.1 hx).1
    have h2 : g⁻¹ * x * g ∈ Gal (kp L) :=
      mul_mem (mul_mem (inv_mem hg) (hkL (Subgroup.mem_inf.1 hx).2)) hg
    have h3 := hFo.2 g hg _ (hFS P hP (Subgroup.mem_inf.2 ⟨h1, h2⟩))
    simpa [mul_assoc] using h3

end GoodCyclicStep

theorem fStep_holds : TotallyRealTowerCyclotomicStep := fun hC L X S d q Mp σ hL hLX hX hXo hS hq hg =>
  GoodCyclicStep.stepGood hC hL hLX hX hXo hS hq hg

theorem existsTotallyRealTowerOfDegree_holds (hC : CyclicTotallyRealExtension₂) : ExistsTotallyRealTowerOfDegree := by
  intro L X d S hL hd hLX hX hXo hS
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h1 : d = 1
    · subst h1
      exact ⟨PolarisedDeformation.kp L, _, CharacterStepSplitting.goodOne L X S hL⟩
    · have hq : (Nat.minFac d).Prime := Nat.minFac_prime h1
      have e : Nat.minFac d * (d / Nat.minFac d) = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
      obtain ⟨Mp, σ, hg⟩ := ih (d / Nat.minFac d) (Nat.div_lt_self hd hq.one_lt)
        (Nat.div_pos (Nat.minFac_le hd) hq.pos)
      obtain ⟨Mp₂, σ₂, hg₂⟩ := fStep_holds hC L X S _ _ Mp σ hL hLX hX hXo hS hq hg
      rw [← e]
      exact ⟨Mp₂, σ₂, hg₂⟩

end DeRhamReciprocity.F.CyclicStepExtension

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ChainGaloisWeightsUp
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels
open DworkFamily.BrauerDescentCMFields (maximalRealSubfield_mono₂ cm_key loc_anti spl_mono divisionPlaces_mono)

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1

theorem gal_sup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := by
  simp only [CharactersWithLocalConditions.Gal]
  exact IntermediateField.fixingSubgroup_sup

theorem disj_trans {K L₀ L Y Yv : Fld} (h1 : LinearlyDisjointFromGalois K L₀ Y) (h2 : LinearlyDisjointFromGalois L₀ L Yv) (hY : Y ≤ Yv) : LinearlyDisjointFromGalois K L Y := by
  intro g hg
  obtain ⟨h, hh, hm⟩ := h1 g hg
  obtain ⟨l, hl, hy⟩ := h2 h hh
  refine ⟨l, hl, ?_⟩
  have e : l⁻¹ * g = (l⁻¹ * h) * (h⁻¹ * g) := by simp [mul_assoc]
  rw [e]
  exact mul_mem (Gal_anti hY hy) hm

theorem disj_sup {K L₀ L M₀ Y Yv : Fld} (h1 : LinearlyDisjointFromGalois K M₀ Y) (h2 : LinearlyDisjointFromGalois L₀ L Yv) (hY : Y ≤ Yv) (hM : M₀ ≤ Yv)
    (hL : L₀ ≤ M₀) : LinearlyDisjointFromGalois K (M₀ ⊔ L) Y := by
  intro g hg
  obtain ⟨m, hm, hmg⟩ := h1 g hg
  obtain ⟨l, hl, hy⟩ := h2 m (Gal_anti hL hm)
  have hlM : l ∈ Gal M₀ := by
    have e : l = m * (l⁻¹ * m)⁻¹ := by simp
    rw [e]
    exact mul_mem hm (inv_mem (Gal_anti hM hy))
  refine ⟨l, ?_, ?_⟩
  · rw [gal_sup]
    exact ⟨hlM, hl⟩
  · have e : l⁻¹ * g = (l⁻¹ * m) * (m⁻¹ * g) := by simp [mul_assoc]
    rw [e]
    exact mul_mem (Gal_anti hY hy) hmg

theorem conj_mem_gal_of_mem_gal_maxReal {L : Fld} (hL : Fd L) {g h : G} (hg : g ∈ Gal (kp L)) (hh : h ∈ Gal L) :
    g * h * g⁻¹ ∈ Gal L := by
  by_cases hgL : g ∈ Gal L
  · exact mul_mem (mul_mem hgL hh) (inv_mem hgL)
  · have hkL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
    have ha : g * h ∈ Gal (kp L) := mul_mem hg (hkL hh)
    have han : g * h ∉ Gal L := fun m => hgL (by simpa using mul_mem m (inv_mem hh))
    exact hL.1.two _ ha _ (inv_mem hg) han (fun m => hgL (by simpa using inv_mem m))

theorem weightCondition_mono {l : ℕ} [Fact l.Prime] {K M : Fld} (hK : Fd K) (hM : Fd M) (h : K ≤ M) {f : ℤ} {w : HodgeTateWeightFamily l}
    (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights K f w) : AutomorphyLifting.X.IsConjugateSymmetricWeights M f w := fun τ =>
  ⟨fun g hg => (hw τ).1 g (Gal_anti h hg),
    fun s hs sn => (hw τ).2 s (Gal_anti (maximalRealSubfield_mono₂ h) hs) (fun m => sn (cm_key hK hM h ⟨hs, m⟩))⟩

theorem labelPredictedJordanType_congr {s : ℕ} {Q Q' : Ideal Zb} {U : Fin s → Set (Ideal Zb)} (D : ℕ)
    (hd : ∀ t t', t ≠ t' → Disjoint (U t) (U t')) (h : ∀ t, Q ∈ U t ↔ Q' ∈ U t) : labelPredictedJordanType Q U D = labelPredictedJordanType Q' U D := by
  unfold labelPredictedJordanType
  have hiff : (∃ t, Q ∈ U t) ↔ ∃ t, Q' ∈ U t := exists_congr h
  by_cases hq : ∃ t, Q' ∈ U t
  · have hq' := hiff.mpr hq
    rw [dif_pos hq', dif_pos hq]
    have e : Classical.choose hq' = Classical.choose hq := by
      by_contra hne
      exact Set.disjoint_left.mp (hd _ _ hne) ((h _).mp (Classical.choose_spec hq')) (Classical.choose_spec hq)
    rw [e]
  · rw [dif_neg (fun h' => hq (hiff.mp h')), dif_neg hq]

end DeRhamReciprocity.F.ChainGaloisWeightsUp
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsSplitStatement
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport

def ExistsFirstFieldsSplit : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p))
  (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → FiniteDimensional ℚ N₀ →
  IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsIrreducibleOnCyclotomicTower K r → ConjugateMonodromyAgrees K r →
  (∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j})) →
  ∃ (L₀ M₀ Yv : Fld) (_ : NumberField L₀) (_ : NumberField M₀) (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ)
    (U : Fin (n - 1) → Set (Ideal Zb)),
    Fd L₀ ∧ L₀ ≤ M₀ ∧ FieldTower₃ L₀ M₀ ∧ IsCosetRepresentativeSystem L₀ M₀ σ₀ ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L₀ P ∧ loc L₀ P ≤ Gal M₀) ∧ p ∉ B₀ ∧ IsAvoidField L₀ Yv ∧
    (∀ t, ∀ P ∈ U t, ¬ Off B₀ P) ∧ (∀ t t', t ≠ t' → Disjoint (U t) (U t')) ∧
    ∀ (L M : Fld) (σ : Fin (2 * n) → G), Ext L₀ L Yv → M = M₀ ⊔ L → IsCosetRepresentativeSystem L M σ → (∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M₀) →
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L P ∧ loc L P ≤ Gal (M₀ ⊔ L)) →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P) → Good p K Y N₀ r an bn B₀ U L M σ

end DeRhamReciprocity.F.FirstFieldsSplitStatement
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def FTw : Prop := ∀ (K X N₀ : Fld) (B : Finset ℕ), Fd K → IsAvoidField K X → FiniteDimensional ℚ N₀ →
  ∃ L₀ : Fld, Ext K L₀ X ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl L₀ P ∧ loc L₀ P ≤ Gal N₀

def FinitePlaceRepresentatives : Prop := ∀ (F : Fld) (B : Finset ℕ), FiniteDimensional ℚ F → ∃ S : Finset (Ideal Zb),
  (∀ P ∈ S, P.IsMaximal) ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∃ P' ∈ S, ∃ g ∈ Gal F, P = g • P'

def ExistsTotallyRealFieldOfDegree : Prop := ∀ (L X : Fld) (d : ℕ) (S : Finset (Ideal Zb)), Fd L → 0 < d → L ≤ X → FiniteDimensional ℚ X →
  GalOver (kp L) X → (∀ P ∈ S, P.IsMaximal) →
  ∃ (Mp : Fld) (σ : Fin d → G), FieldTower₃ L (L ⊔ Mp) ∧ TR Mp ∧ GalOver (kp L) Mp ∧ LinearlyDisjointFromGalois L (L ⊔ Mp) X ∧ IsCosetRepresentativeSystem L (L ⊔ Mp) σ ∧
    ∀ P ∈ S, ∀ g ∈ Gal (kp L), loc L (g • P) ≤ Gal (L ⊔ Mp)

def AvoidFieldKeepsIrreducible : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r → IsIrreducibleOnCyclotomicTower K r →
  ∃ Y₁ : Fld, IsAvoidField K Y₁ ∧ ∀ L : Fld, K ≤ L → FiniteDimensional ℚ L → LinearlyDisjointFromGalois K L Y₁ → IsIrreducibleOnCyclotomicTower L r

def ExistsAvoidingFieldCyclotomic : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : Fld), Fd L → ∃ Y₂ : Fld, IsAvoidField L Y₂ ∧
  ∀ M : Fld, L ≤ M → FiniteDimensional ℚ M → LinearlyDisjointFromGalois L M Y₂ → ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M

def FBf : Prop := ∀ (p : ℕ) [Fact p.Prime] (L Mp : Fld) (B : Finset ℕ) (d : ℕ) (σ : Fin d → G), Fd L → TR Mp →
  2 ≤ d → IsCosetRepresentativeSystem L (L ⊔ Mp) σ → p ∈ B → (∀ q < 25, q.Prime → q ∈ B) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl L P ∧ loc L P ≤ Gal (L ⊔ Mp)) → AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 (L ⊔ Mp)

end DeRhamReciprocity.F.FirstFieldsStatements
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace IrreducibilityAvoidingField

theorem fRep_of (hf : PolarisedDeformation.K.Fl) : FinitePlaceRepresentatives := by
  intro F B fF
  obtain ⟨T, -, -, hTD, hT⟩ := hf.2.2.1 {P | P.IsMaximal ∧ ¬ Off B P} F B ∅ fF (fun P hP => hP)
    ⟨fun P hP => absurd hP (Finset.notMem_empty P), fun P hP => absurd hP (Finset.notMem_empty P)⟩
    (fun P hP => absurd hP (Finset.notMem_empty P))
  refine ⟨T, fun P hP => (hTD P hP).1, fun P hP ho => ?_⟩
  have h := hT P ⟨hP, ho⟩
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h
  obtain ⟨P', hP', g, hg, e⟩ := h
  exact ⟨P', hP', g, hg, e⟩

theorem fIrr_of (hx : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) : AvoidFieldKeepsIrreducible := by
  intro p n _ K r hK hrep hirr
  have := hK.1.fd
  obtain ⟨Y₁, hY₁, -, hY⟩ := hx p K Unit (fun _ => n) (fun _ => r) K hK (fun _ => hrep) inferInstance
  refine ⟨Y₁, hY₁, fun L hKL fL hd => ?_⟩
  unfold IsIrreducibleOnCyclotomicTower Spans at *
  rw [eq_top_iff, ← hirr]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
  obtain ⟨h, hh, e1, -, e3⟩ := hY L hKL fL hd g hg
  refine ⟨h, ⟨hh, e1.trans he⟩, ?_⟩
  simp only [gen, e3 ()]

theorem existsAvoidingFieldCyclotomic_of (hx : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) : ExistsAvoidingFieldCyclotomic := by
  intro p _ L hL
  have := hL.1.fd
  obtain ⟨Y₂, hY₂, -, hY⟩ := hx p L Empty (fun _ => 0) (fun i => i.elim) L hL (fun i => i.elim) inferInstance
  refine ⟨Y₂, hY₂, fun M hLM fM hd g hg => ?_⟩
  obtain ⟨h, hh, e1, -, -⟩ := hY M hLM fM hd g hg
  have hhL : h ∈ Gal L := Gal_anti hLM hh
  refine ⟨g * h⁻¹, ⟨(Gal L).mul_mem hg ((Gal L).inv_mem hhL), ?_⟩, by simpa [mul_assoc] using hh⟩
  calc eps p (g * h⁻¹) = eps p (g * h⁻¹) * (eps p h * eps p h⁻¹) := by
        rw [← PolarisedDeformation.hf.eps_mul, mul_inv_cancel, PolarisedDeformation.hf.eps_one, mul_one]
    _ = eps p g * eps p h⁻¹ := by rw [← mul_assoc, ← PolarisedDeformation.hf.eps_mul, inv_mul_cancel_right]
    _ = 1 := by rw [← e1, ← PolarisedDeformation.hf.eps_mul, mul_inv_cancel, PolarisedDeformation.hf.eps_one]

end IrreducibilityAvoidingField

end DeRhamReciprocity.F.FirstFieldsStatements
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FirstFieldsTower

theorem fTw_of (hf : PolarisedDeformation.K.Fl) (hk : DeRhamReciprocity.AvoidFieldsAndWitnesses) : FTw := by
  intro K X N₀ B hK hX hN
  have fkp : FiniteDimensional ℚ (kp K) := hK.1.tr.1
  obtain ⟨T, -, hTr, -, hT⟩ := hf.2.2.1 {P | P.IsMaximal ∧ ¬ Off B P} (kp K) B ∅ fkp (fun P hP => hP)
    ⟨fun P hP => absurd hP (Finset.notMem_empty P), fun P hP => absurd hP (Finset.notMem_empty P)⟩
    (fun P hP => absurd hP (Finset.notMem_empty P))
  obtain ⟨Z, hZ, hNZ⟩ := hk.1 K N₀ hK hN
  obtain ⟨K', htw, -, -, hdisj, hsp⟩ := hf.1 K X T (fun _ => Z) hK hX.fin hX.gal hTr
    (fun _ _ => ⟨hZ.fin, fun g hg h hh => hZ.gal.2 g (loc_le hg) h hh.2⟩)
  refine ⟨K', hk.2.2.1 K K' X hK htw hdisj, fun P hP ho => ?_⟩
  have h := hT P ⟨hP, ho⟩
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h
  obtain ⟨P', hP', g, hg, rfl⟩ := h
  refine ⟨(hsp P' hP' g hg).1, fun x hx => ?_⟩
  have hy := ((hsp P' hP' g hg).2 (g⁻¹ * x * g)).1 (by simpa [mul_assoc] using hx)
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact Gal_anti hNZ (hZ.gal.2 g hg _ hy.2)

end FirstFieldsTower

end DeRhamReciprocity.F.FirstFieldsStatements
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace RealSubfieldSplittingUp

theorem maximalRealSubfield_le (K : Fld) : kp K ≤ K := by unfold kp; exact inf_le_left

theorem spl_up {L M : Fld} {P : Ideal Zb} (hLM : L ≤ M) (hS : Spl L P) (hl : loc L P ≤ Gal M) : Spl M P := by
  intro x hx
  have h1 : x ∈ loc (kp L) P := loc_mono (PolarisedDeformation.hu.totally_real_subfield_mono hLM) hx
  exact hl ⟨hx.1, hS h1⟩

theorem gal_maxReal_sup_inf_gal_le {L Mp : Fld} (hMp : TR Mp) : Gal (kp (L ⊔ Mp)) ⊓ Gal L ≤ Gal (L ⊔ Mp) := by
  intro g hg
  rw [Gal_sup]
  exact ⟨hg.2, Gal_anti (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield hMp le_sup_right) hg.1⟩

theorem second {L Mp : Fld} {P : Ideal Zb} {σ : G} (hMp : TR Mp) (hσ : σ ∈ Gal L) (hσM : σ ∉ Gal (L ⊔ Mp))
    (hS : Spl L P) (hl : loc L P ≤ Gal (L ⊔ Mp)) : ¬ Same (kp (L ⊔ Mp)) P (σ • P) := by
  rintro ⟨g, hg, e⟩
  have hd : g⁻¹ * σ ∈ Dec P := by
    show (g⁻¹ * σ) • P = P
    rw [mul_smul, e, inv_smul_smul]
  have hgk : g ∈ Gal (kp L) := Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono le_sup_left) hg
  have hσk : σ ∈ Gal (kp L) := Gal_anti (maximalRealSubfield_le L) hσ
  have h1 : g⁻¹ * σ ∈ Gal L := hS ⟨hd, (Gal (kp L)).mul_mem ((Gal (kp L)).inv_mem hgk) hσk⟩
  have hgL : g ∈ Gal L := by
    have := (Gal L).mul_mem h1 ((Gal L).inv_mem hσ)
    rw [mul_inv_cancel_right] at this
    exact inv_mem_iff.1 this
  have hgM : g ∈ Gal (L ⊔ Mp) := gal_maxReal_sup_inf_gal_le hMp ⟨hg, hgL⟩
  have h2 : g⁻¹ * σ ∈ Gal (L ⊔ Mp) := hl ⟨hd, h1⟩
  apply hσM
  have := (Gal (L ⊔ Mp)).mul_mem hgM h2
  rwa [mul_inv_cancel_left] at this

theorem two_mul_le {F E : Fld} (h : F ≤ E) (hne : F ≠ E) [FiniteDimensional ℚ E] :
    2 * Module.finrank ℚ F ≤ Module.finrank ℚ E := by
  have : FiniteDimensional ℚ F := PolarisedDeformation.hf.fd_le h
  obtain ⟨c, hc⟩ := IntermediateField.finrank_dvd_of_le_right (K := ℚ) h
  have hF : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hE : 0 < Module.finrank ℚ E := Module.finrank_pos
  have c0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have c1 : c ≠ 1 := by
    rintro rfl
    exact hne (IntermediateField.eq_of_le_of_finrank_eq h (by rw [hc, mul_one]))
  rw [hc]
  have : 2 ≤ c := by omega
  nlinarith

end RealSubfieldSplittingUp

end DeRhamReciprocity.F.FirstFieldsStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels

def JordanTypesAtPlaces : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p)) (L₀ Mp Yv : Fld)
  (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → ConjugateMonodromyAgrees K r →
  FirstFieldsProperties p K Y N₀ r L₀ Mp Yv σ₀ B₀ →
  ∃ β : Ideal Zb → Multiset ℕ, ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType L₀ P r (β P) ∧
    (β P).sum = n ∧ (∀ j ∈ β P, 1 ≤ j) ∧ (Off B₀ P → β P = Multiset.replicate n 1) ∧
    ∀ g ∈ Gal (kp L₀), β (g • P) = β P

def PlacesOverRealSubfieldPlace : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K Y N₀ : Fld) (r : Rep n (Ol p)) (L₀ Mp Yv : Fld)
  (σ₀ : Fin (2 * n) → G) (B₀ : Finset ℕ), 1 < n → FirstFieldsProperties p K Y N₀ r L₀ Mp Yv σ₀ B₀ →
  (∀ i, σ₀ i ∈ Gal (kp L₀)) ∧ Gal (kp (L₀ ⊔ Mp)) ≤ Gal (kp L₀) ∧
  (∀ (g : G) (P : Ideal Zb), (g • P).IsMaximal ↔ P.IsMaximal) ∧
  (∀ (g : G) (P : Ideal Zb) (q : ℕ), (q : Zb) ∈ g • P ↔ (q : Zb) ∈ P) ∧
  ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl (L₀ ⊔ Mp) P ∧
    ∀ g ∈ Gal (kp L₀), ∃! k, ∃ a ∈ Gal (kp (L₀ ⊔ Mp)), g • P = a • (σ₀ k)⁻¹ • P

end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.LabelCodeSums

def code (n j : ℕ) : Option (Fin (n - 1)) := if h : 2 ≤ j ∧ j ≤ n then some ⟨j - 2, by omega⟩ else none

def fF (n : ℕ) : Option (Fin (n - 1)) → Multiset ℕ
  | some t => (Nat.factorial n / (t.val + 2)) • {t.val + 2}
  | none => Multiset.replicate (Nat.factorial n) 1

def placeLabelList (n : ℕ) (l : List ℕ) : List (Option (Fin (n - 1))) := l.flatMap fun j => List.replicate (2 * j) (code n j)

theorem fF_code_eq_smul_singleton (n j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) : fF n (code n j) = (Nat.factorial n / j) • {j} := by
  unfold code
  split_ifs with h
  · simp only [fF]
    have : j - 2 + 2 = j := by omega
    rw [this]
  · have : j = 1 := by omega
    subst this
    simp [fF, Multiset.nsmul_singleton]

theorem length_lst_eq_two_mul_sum (n : ℕ) (l : List ℕ) : (placeLabelList n l).length = 2 * l.sum := by
  induction l with
  | nil => simp [placeLabelList]
  | cons a l ih =>
    simp only [placeLabelList, List.flatMap_cons, List.length_append, List.length_replicate, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem sum_map_fF_lst (n : ℕ) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ≤ n) :
    ((placeLabelList n l).map (fF n)).sum = (2 * Nat.factorial n) • (l : Multiset ℕ) := by
  induction l with
  | nil => simp [placeLabelList]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj]))
    simp only [placeLabelList, List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate] at ih' ⊢
    rw [ih', fF_code_eq_smul_singleton n a ha.1 ha.2, ← Multiset.cons_coe, ← Multiset.singleton_add, smul_add, smul_smul]
    congr 2
    have hd : a ∣ Nat.factorial n := Nat.dvd_factorial (by omega) ha.2
    rw [mul_assoc, Nat.mul_div_cancel' hd]

theorem sum_getD {α : Type} (f : α → Multiset ℕ) (d : α) :
    ∀ (L : List α) (m : ℕ), L.length = m → ∑ k : Fin m, f (L.getD k d) = (L.map f).sum
  | [], m, h => by subst h; simp
  | a :: L, m, h => by
    subst h
    show ∑ k : Fin (L.length + 1), f ((a :: L).getD k d) = _
    rw [Fin.sum_univ_succ]
    simp

open CharactersWithLocalConditions in
theorem labelPredictedJordanType_factorial_eq (n : ℕ) (Q : Ideal Zb) (U : Fin (n - 1) → Set (Ideal Zb)) (o : Option (Fin (n - 1)))
    (h : ∀ t, Q ∈ U t ↔ o = some t) : DeRhamReciprocity.F.BlockMonodromySupport.labelPredictedJordanType Q U (Nat.factorial n) = fF n o := by
  unfold DeRhamReciprocity.F.BlockMonodromySupport.labelPredictedJordanType
  split_ifs with hh
  · rw [(h _).1 (Classical.choose_spec hh)]; rfl
  · cases o with
    | none => rfl
    | some t => exact absurd ⟨t, (h t).2 rfl⟩ hh

end DeRhamReciprocity.F.LabelCodeSums
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels DeRhamReciprocity.F.PlaceLabelStatements DeRhamReciprocity.F.LabelCodeSums

theorem not_mem_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (Q : Ideal Zb) (hQ : Q.IsMaximal)
    (hqQ : (q : Zb) ∈ Q) : (p : Zb) ∉ Q := by
  intro hpQ
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 (Ne.symm hne))
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom Zb)
  have h1 : (1 : Zb) ∈ Q := by
    rw [← huv]
    exact Q.add_mem (Q.mul_mem_left _ (by simpa using hpQ)) (Q.mul_mem_left _ (by simpa using hqQ))
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)

theorem existsPlaceLabels_of (hb : JordanTypesAtPlaces) (hg : PlacesOverRealSubfieldPlace) : ExistsPlaceLabels := by
  intro p n _ K Y N₀ r L₀ Mp Yv σ₀ B₀ hn hK hmu hr hua hsym hF
  obtain ⟨β, hβ⟩ := hb p n K Y N₀ r L₀ Mp Yv σ₀ B₀ hn hK hmu hr hua hsym hF
  obtain ⟨hσ, hAB, hmax, hmem, hpl⟩ := hg p n K Y N₀ r L₀ Mp Yv σ₀ B₀ hn hF
  have hoff : ∀ (g : G) (P : Ideal Zb), Off B₀ (g • P) ↔ Off B₀ P := by
    intro g P; unfold Off; simp only [hmem]
  let S : Ideal Zb → Prop := fun P => P.IsMaximal ∧ ¬ Off B₀ P
  have hS : ∀ (g : G) (P : Ideal Zb), S (g • P) ↔ S P := by
    intro g P; simp only [S, hmax, hoff]
  let orb : Ideal Zb → Ideal Zb → Prop := fun P Q => ∃ g ∈ Gal (kp L₀), Q = g • P
  let rep : Ideal Zb → Ideal Zb := fun P => Classical.epsilon (orb P)
  have hro : ∀ P, orb P (rep P) := fun P => Classical.epsilon_spec ⟨P, 1, one_mem _, (one_smul _ _).symm⟩
  have hre : ∀ P, ∀ g ∈ Gal (kp L₀), rep (g • P) = rep P := by
    intro P g hg'
    show Classical.epsilon (orb (g • P)) = Classical.epsilon (orb P)
    congr 1
    funext Q
    apply propext
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g, mul_mem hh hg', (mul_smul _ _ _).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g⁻¹, mul_mem hh (inv_mem hg'), by rw [mul_smul, inv_smul_smul]⟩
  have hSr : ∀ Q, S Q → S (rep Q) := by
    intro Q hQ
    obtain ⟨g, -, hg'⟩ := hro Q
    rw [hg', hS]; exact hQ
  have hback : ∀ Q, ∃ g ∈ Gal (kp L₀), Q = g • rep Q := by
    intro Q
    obtain ⟨g, hg', he⟩ := hro Q
    exact ⟨g⁻¹, inv_mem hg', by rw [he, inv_smul_smul]⟩
  have hex : ∀ Q, S Q → ∃ k, ∃ a ∈ Gal (kp (L₀ ⊔ Mp)), Q = a • (σ₀ k)⁻¹ • rep Q := by
    intro Q hQ
    obtain ⟨g, hg', he⟩ := hback Q
    obtain ⟨k, hk, -⟩ := (hpl (rep Q) (hSr Q hQ).1 (hSr Q hQ).2).2 g hg'
    exact ⟨k, by rw [← he] at hk; exact hk⟩
  have huq : ∀ Q, S Q → ∀ k k', (∃ a ∈ Gal (kp (L₀ ⊔ Mp)), Q = a • (σ₀ k)⁻¹ • rep Q) →
      (∃ a ∈ Gal (kp (L₀ ⊔ Mp)), Q = a • (σ₀ k')⁻¹ • rep Q) → k = k' := by
    intro Q hQ k k' h1 h2
    obtain ⟨g, hg', he⟩ := hback Q
    have hu := (hpl (rep Q) (hSr Q hQ).1 (hSr Q hQ).2).2 g hg'
    rw [← he] at hu
    exact hu.unique h1 h2
  let lab : Ideal Zb → Fin (2 * n) → Option (Fin (n - 1)) := fun R k => (placeLabelList n (β R).toList).getD k none
  let U : Fin (n - 1) → Set (Ideal Zb) := fun t =>
    {Q | S Q ∧ ∃ k, lab (rep Q) k = some t ∧ ∃ a ∈ Gal (kp (L₀ ⊔ Mp)), Q = a • (σ₀ k)⁻¹ • rep Q}
  have hU : ∀ Q, S Q → ∀ k, (∃ a ∈ Gal (kp (L₀ ⊔ Mp)), Q = a • (σ₀ k)⁻¹ • rep Q) →
      ∀ t, Q ∈ U t ↔ lab (rep Q) k = some t := by
    intro Q hQ k hk t
    constructor
    · rintro ⟨-, k', hl, hk'⟩
      rw [huq Q hQ k k' hk hk']; exact hl
    · intro hl; exact ⟨hQ, k, hl, hk⟩
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro t Q hQ; exact hQ.1.2
  · intro t t' htt'
    rw [Set.disjoint_left]
    intro Q h1 h2
    obtain ⟨hQ, k, hl, hk⟩ := h1
    have h3 := (hU Q hQ k hk t').1 h2
    rw [hl] at h3
    exact htt' (Option.some_injective _ h3)
  · intro t
    refine ⟨fun Q hQ => hQ.1.1, fun Q hQ => (hpl Q hQ.1.1 hQ.1.2).1, fun Q hQ => ?_, ⟨B₀, fun Q hQ => hQ.1.2⟩, ?_⟩
    · have h := hQ.1.2
      unfold Off at h
      push Not at h
      obtain ⟨q, hqB, hq, hqQ⟩ := h
      exact not_mem_of_prime Fact.out hq (fun h => hF.p0 (by rw [← h]; exact hqB)) Q hQ.1.1 hqQ
    · intro Q hQ a ha
      obtain ⟨hSQ, k, hl, a', ha', he⟩ := hQ
      have hr' : rep (a • Q) = rep Q := hre Q a (hAB ha)
      refine ⟨(hS a Q).2 hSQ, k, by rw [hr']; exact hl, a * a', mul_mem ha ha', ?_⟩
      rw [hr', mul_smul, ← he]
  · intro P hP hp
    obtain ⟨hJ, hsum, hpos, hof, hinv⟩ := hβ P hP hp
    refine ⟨β P, hJ, ?_⟩
    by_cases ho : Off B₀ P
    · have hn1 : ∀ i, labelPredictedJordanType ((σ₀ i)⁻¹ • P) U (Nat.factorial n) = fF n none := by
        intro i
        apply labelPredictedJordanType_factorial_eq
        intro t
        exact ⟨fun h => absurd ((hoff _ _).2 ho) h.1.2, fun h => by cases h⟩
      rw [Finset.sum_congr rfl (fun i _ => hn1 i), hof ho]
      simp only [fF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Multiset.nsmul_replicate]
      congr 1
      ring
    · have hSP : S P := ⟨hP, ho⟩
      obtain ⟨g, hg', he⟩ := hro P
      have hRi : ∀ i, rep ((σ₀ i)⁻¹ • P) = rep P := fun i => hre P _ (inv_mem (hσ i))
      have hSi : ∀ i, S ((σ₀ i)⁻¹ • P) := fun i => (hS _ P).2 hSP
      choose kk hkk using fun i => hex _ (hSi i)
      have hty : ∀ i, labelPredictedJordanType ((σ₀ i)⁻¹ • P) U (Nat.factorial n) = fF n (lab (rep P) (kk i)) := by
        intro i
        apply labelPredictedJordanType_factorial_eq
        intro t
        rw [hU _ (hSi i) (kk i) (hkk i) t, hRi]
      have hinj : Function.Injective kk := by
        intro i j hij
        obtain ⟨a, ha, hai⟩ := hkk i
        obtain ⟨b, hb', hbj⟩ := hkk j
        rw [hRi] at hai hbj
        rw [hij] at hai
        have hu := (hpl P hP ho).2 _ (inv_mem (hσ i))
        refine hu.unique ⟨1, one_mem _, by rw [one_smul]⟩ ⟨a * b⁻¹, mul_mem ha (inv_mem hb'), ?_⟩
        rw [hai, hbj, mul_smul, inv_smul_smul]
      have hbij : Function.Bijective kk := Finite.injective_iff_bijective.1 hinj
      rw [Finset.sum_congr rfl (fun i _ => hty i)]
      rw [Fintype.sum_bijective kk hbij (fun i => fF n (lab (rep P) (kk i))) (fun k => fF n (lab (rep P) k))
        (fun i => rfl)]
      have hRP : β (rep P) = β P := by rw [he]; exact hinv g hg'
      have hlen : (placeLabelList n (β (rep P)).toList).length = 2 * n := by
        rw [length_lst_eq_two_mul_sum, Multiset.sum_toList, hRP, hsum]
      show _ = ∑ k : Fin (2 * n), fF n ((placeLabelList n (β (rep P)).toList).getD k none)
      rw [sum_getD (fF n) none _ _ hlen, sum_map_fF_lst n _ ?_, Multiset.coe_toList, hRP]
      intro j hj
      rw [Multiset.mem_toList, hRP] at hj
      exact ⟨hpos j hj, hsum ▸ Multiset.le_sum_of_mem hj⟩

end DeRhamReciprocity.F.PlaceLabelAssembly
end
end
section

namespace DeRhamReciprocity.F.FirstFieldsAndLabels

theorem existsPlaceLabels_holds (hb : DeRhamReciprocity.F.PlaceLabelStatements.JordanTypesAtPlaces) (hg : DeRhamReciprocity.F.PlaceLabelStatements.PlacesOverRealSubfieldPlace) : ExistsPlaceLabels :=
  DeRhamReciprocity.F.PlaceLabelAssembly.existsPlaceLabels_of hb hg

end DeRhamReciprocity.F.FirstFieldsAndLabels

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels

namespace MonodromyConjugateRepresentation
variable {p n : ℕ} [Fact p.Prime]

theorem le_of_chain {K L : Fld} (h : DeRhamReciprocity.Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hg ih => exact ih.trans hg.1

theorem isRep_mono {H H' : Subgroup G} {r : Rep n (Ol p)} (h : H ≤ H') (hr : IsRep H' r) : IsRep H r :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem nrm {L : Fld} (hL : Fd L) {g h : G} (hg : g ∈ Gal (kp L)) (hh : h ∈ Gal L) : g * h * g⁻¹ ∈ Gal L := by
  by_cases hgL : g ∈ Gal L
  · exact mul_mem (mul_mem hgL hh) (inv_mem hgL)
  · have hkL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
    have ha : g * h ∈ Gal (kp L) := mul_mem hg (hkL hh)
    have han : g * h ∉ Gal L := fun m => hgL (by simpa using mul_mem m (inv_mem hh))
    exact hL.1.two _ ha _ (inv_mem hg) han (fun m => hgL (by simpa using inv_mem m))

theorem gen_mul {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, hr a ha b hb, map_mul]

theorem gen_conj {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {d y : G} (hd : d ∈ H) (hy : y ∈ H) :
    gen r (d * y * d⁻¹) = gen r d * gen r y * (gen r d)⁻¹ := by
  have hm : d * y * d⁻¹ ∈ H := mul_mem (mul_mem hd hy) (inv_mem hd)
  have e : gen r (d * y * d⁻¹) * gen r d = gen r d * gen r y := by
    rw [← gen_mul hr hm hd, ← gen_mul hr hd hy]
    congr 1
    group
  exact eq_mul_inv_of_mul_eq e

theorem exists_cc : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  exact ⟨c, _, hc⟩

theorem cc_mem {L : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp L) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun _ hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)

theorem cc_inv {c : G} (hc : GreenbergWilesCohomology.Conj c) : c⁻¹ = c := by
  have h : c * c = 1 := by
    obtain ⟨φ, hφ⟩ := hc
    ext x
    simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply]
    apply φ.injective
    rw [hφ, hφ, Complex.conj_conj]
  exact inv_eq_of_mul_eq_one_right h

theorem monEq_rfl {L : Fld} (hL : Fd L) {P : Ideal Zb} (r : Rep n (Ol p)) : MonEq L P r r :=
  ⟨L, 1, hL.1.fd, fun _ _ => by simp⟩

theorem isRep_decomposition_conjRep {K L : Fld} (hL : Fd L) (hLK : Gal L ≤ Gal K) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r)
    {g : G} (hg : g ∈ Gal (kp L)) (P : Ideal Zb) : IsRep (loc L P) (cjR g⁻¹ r) := by
  have hle : loc L P ≤ Gal L := inf_le_right
  have hmap : ∀ x ∈ loc L P, g⁻¹⁻¹ * x * g⁻¹ ∈ Gal K := fun x hx => by
    rw [inv_inv]; exact hLK (nrm hL hg (hle hx))
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show r (g⁻¹⁻¹ * (a * b) * g⁻¹) = r (g⁻¹⁻¹ * a * g⁻¹) * r (g⁻¹⁻¹ * b * g⁻¹)
    rw [← hr.1 _ (hmap a ha) _ (hmap b hb)]
    congr 1
    group
  · have hc : Continuous fun x : G => g⁻¹⁻¹ * x * g⁻¹ := by fun_prop
    exact hr.2.comp hc.continuousOn fun x hx => hmap x hx

end MonodromyConjugateRepresentation
end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels

namespace MonodromyPlaceConjugation
open MonodromyConjugateRepresentation
variable {p n : ℕ} [Fact p.Prime]

def JordanTypeProperties (L : Fld) (B : Finset ℕ) (r : Rep n (Ol p)) (Q : Ideal Zb) (b : Multiset ℕ) : Prop :=
  HasJordanType L Q r b ∧ b.sum = n ∧ (∀ j ∈ b, 1 ≤ j) ∧ (Off B Q → b = Multiset.replicate n 1)

def bt (L : Fld) (B : Finset ℕ) (r : Rep n (Ol p)) (Q : Ideal Zb) : Multiset ℕ :=
  if h : ∃ b, JordanTypeProperties L B r Q b then h.choose else 0

theorem bt_eq_of_unique {L : Fld} {B : Finset ℕ} {r : Rep n (Ol p)} {Q : Ideal Zb} {b : Multiset ℕ} (hb : JordanTypeProperties L B r Q b)
    (hu : ∀ b', JordanTypeProperties L B r Q b' → b' = b) : bt L B r Q = b := by
  have hx : ∃ b, JordanTypeProperties L B r Q b := ⟨b, hb⟩
  rw [bt, dif_pos hx]
  exact hu _ hx.choose_spec

theorem jordanTypeProperties_of_hasJordanType {L K : Fld} (hLK : Gal L ≤ Gal K) (B : Finset ℕ) {r : Rep n (Ol p)} {P : Ideal Zb}
    {b : Multiset ℕ} (hb : HasJordanType L P r b) (hur : Off B P → Unram K P r) : JordanTypeProperties L B r P b := by
  by_cases hz : InertiaImageInfinite L P r
  · obtain ⟨N, hN, hall⟩ := hb.1 hz
    obtain ⟨g, hg, hne⟩ := hz N hN
    obtain ⟨-, h0, hsum, -⟩ := (hall g hg).resolve_left hne
    refine ⟨hb, hsum, fun j hj => Nat.pos_of_ne_zero fun e => h0 (e ▸ hj), fun hoff => ?_⟩
    exfalso
    have h1 := Subgroup.mem_inf.1 hg
    have h2 := Subgroup.mem_inf.1 h1.1
    exact hne (hur hoff g (Subgroup.mem_inf.2 ⟨h2.1, hLK h2.2⟩))
  · have e := hb.2 hz
    refine ⟨hb, by simp [e], fun j hj => ?_, fun _ => e⟩
    rw [e] at hj
    exact (Multiset.eq_of_mem_replicate hj).ge

theorem uniq (hj : JTa) {L : Fld} (hfd : FiniteDimensional ℚ L) {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) {r r' : Rep n (Ol p)} (hr : IsRep (loc L P) r) (hr' : IsRep (loc L P) r')
    {b b' : Multiset ℕ} (hb : HasJordanType L P r b) (hb' : HasJordanType L P r' b') (hm : MonEq L P r r') : b = b' :=
  ((hj p).2.1 n L P r r' b b' hfd hP hp hr hr' hb hb').2 hm

theorem natCast_mem (g : G) (P : Ideal Zb) (q : ℕ) : (q : Zb) ∈ g • P ↔ (q : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (q : Zb) = q := by
    exact map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) q
  rw [e]

theorem off_smul {B : Finset ℕ} {g : G} {P : Ideal Zb} (h : Off B (g • P)) : Off B P :=
  fun q hq hpr hm => h q hq hpr ((natCast_mem g P q).2 hm)

theorem nrm_iff {L : Fld} (hL : Fd L) {g : G} (hg : g ∈ Gal (kp L)) (h : G) :
    h ∈ Gal L ↔ g⁻¹⁻¹ * h * g⁻¹ ∈ Gal L := by
  rw [inv_inv]
  refine ⟨fun hh => nrm hL hg hh, fun hh => ?_⟩
  have h1 := nrm hL (inv_mem hg) hh
  have e : g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h := by group
  rwa [e] at h1

theorem monodromy_eq_conjRep {K L : Fld} (hL : Fd L) (hLK : Gal L ≤ Gal K) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r)
    (hs : ConjugateMonodromyAgrees K r) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {g : G} (hg : g ∈ Gal (kp L)) :
    MonEq L P r (cjR g⁻¹ r) := by
  by_cases hgL : g ∈ Gal L
  · refine ⟨L, (gen r g)⁻¹, hL.1.fd, fun h hh => ?_⟩
    have hhL : h ∈ Gal L := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hh).1).2
    show gen r h = (gen r g)⁻¹ * gen r (g⁻¹⁻¹ * h * g⁻¹) * (gen r g)⁻¹⁻¹
    simp only [inv_inv]
    rw [gen_conj hr.1 (hLK hgL) (hLK hhL)]
    group
  · obtain ⟨c, hc⟩ := MonodromyConjugateRepresentation.exists_cc
    have hcm : c ∈ Gal (kp L) := cc_mem hc
    have hci : c⁻¹ = c := cc_inv hc
    have hd : g * c ∈ Gal L := hL.1.two g hg c hcm hgL (hL.1.cx c hc)
    obtain ⟨N, X, hN, hX⟩ := hs c hc P hP hp
    refine ⟨N, X * (gen r (g * c))⁻¹, hN, fun h hh => ?_⟩
    have h1 := Subgroup.mem_inf.1 hh
    have h2 := Subgroup.mem_inf.1 h1.1
    have hhL : h ∈ Gal L := h2.2
    have hy := nrm hL hcm hhL
    rw [hci] at hy
    have e : g * h * g⁻¹ = (g * c) * (c * h * c) * (g * c)⁻¹ := by
      have e' : g * h * g⁻¹ = (g * c) * (c⁻¹ * h * c) * (g * c)⁻¹ := by group
      rw [hci] at e'
      exact e'
    have hX' : gen r h = X * gen r (c * h * c) * X⁻¹ :=
      hX h (Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨h2.1, hLK hhL⟩, h1.2⟩)
    show gen r h = X * (gen r (g * c))⁻¹ * gen r (g⁻¹⁻¹ * h * g⁻¹) * (X * (gen r (g * c))⁻¹)⁻¹
    rw [inv_inv g, e, gen_conj hr.1 (hLK hd) (hLK hy), hX']
    group

end MonodromyPlaceConjugation
end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels

open MonodromyConjugateRepresentation MonodromyPlaceConjugation in
theorem jordanTypesAtPlaces_holds (hj : JTa) : JordanTypesAtPlaces := by
  intro p n _ K Y N₀ r L₀ Mp Yv σ₀ B₀ _ _ _ hr _ hsym F
  have hL : Fd L₀ := F.fd
  have hfd : FiniteDimensional ℚ L₀ := hL.1.fd
  have hLK : Gal L₀ ≤ Gal K := Gal_anti (le_of_chain F.ext.chain)
  have hrl : ∀ Q, IsRep (loc L₀ Q) r := fun Q => isRep_mono (inf_le_right.trans hLK) hr
  refine ⟨bt L₀ B₀ r, fun P hP hp => ?_⟩
  have hex : ∃ b, JordanTypeProperties L₀ B₀ r P b := by
    obtain ⟨b, hb⟩ := (hj p).1 n L₀ P r hfd hP hp (hrl P)
    exact ⟨b, jordanTypeProperties_of_hasJordanType hLK B₀ hb fun ho => F.ur P hP ho hp⟩
  obtain ⟨b₀, hb₀⟩ := hex
  have hβP : bt L₀ B₀ r P = b₀ :=
    bt_eq_of_unique hb₀ fun b hb => uniq hj hfd hP hp (hrl P) (hrl P) hb.1 hb₀.1 (monEq_rfl hL r)
  rw [hβP]
  refine ⟨hb₀.1, hb₀.2.1, hb₀.2.2.1, hb₀.2.2.2, fun g hg => ?_⟩
  have hcr := isRep_decomposition_conjRep hL hLK hr hg P
  obtain ⟨b', hb'⟩ := (hj p).1 n L₀ P (cjR g⁻¹ r) hfd hP hp hcr
  have hm := monodromy_eq_conjRep hL hLK hr hsym hP hp hg
  have e1 : b₀ = b' := uniq hj hfd hP hp (hrl P) hcr hb₀.1 hb' hm
  have hcj : ∀ b, HasJordanType L₀ (g • P) r b ↔ HasJordanType L₀ P (cjR g⁻¹ r) b := by
    intro b
    have h4 := (hj p).2.2.2.1 n L₀ P r g⁻¹ hfd hP hp (inv_mem hg) (nrm_iff hL hg) b
    simpa only [inv_inv] using h4
  have hpr : JordanTypeProperties L₀ B₀ r (g • P) b₀ := by
    refine ⟨(hcj b₀).2 (by rw [e1]; exact hb'), hb₀.2.1, hb₀.2.2.1, fun ho => hb₀.2.2.2 (off_smul ho)⟩
  exact bt_eq_of_unique hpr fun b hb => (uniq hj hfd hP hp (hrl P) hcr hb₀.1 ((hcj b).1 hb.1) hm).symm

end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

open scoped Pointwise

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
namespace RealSubfieldGaloisInclusions
open CharactersWithLocalConditions AutomorphyLiftingStatement DeRhamReciprocity.F

theorem gal_le_gal_maxReal (K : Fld) : CharactersWithLocalConditions.Gal K ≤ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp K) := Gal_anti inf_le_left

theorem gal_maximalRealSubfield_anti {K K' : Fld} (h : K ≤ K') : CharactersWithLocalConditions.Gal (PolarisedDeformation.kp K') ≤ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp K) :=
  Gal_anti (PolarisedDeformation.mh1.maximalReal_mono h)

theorem max_of (g : G) (P : Ideal Zb) (h : P.IsMaximal) : (g • P).IsMaximal := by
  have := h
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem max_iff (g : G) (P : Ideal Zb) : (g • P).IsMaximal ↔ P.IsMaximal :=
  ⟨fun h => by simpa using max_of g⁻¹ (g • P) h, fun h => max_of g P h⟩

theorem nat_mem (g : G) (P : Ideal Zb) (q : ℕ) : (q : Zb) ∈ g • P ↔ (q : Zb) ∈ P := by
  have e : g⁻¹ • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) q
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]

theorem spl_M {L₀ Mp : Fld} {P : Ideal Zb} (hs : PolarisedDeformation.Spl L₀ P) (hl : AutomorphyLiftingStatement.loc L₀ P ≤ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp)) :
    PolarisedDeformation.Spl (L₀ ⊔ Mp) P := fun _ hx =>
  hl ⟨hx.1, hs ⟨hx.1, gal_maximalRealSubfield_anti (le_sup_left : L₀ ≤ L₀ ⊔ Mp) hx.2⟩⟩

theorem nml {L₀ Mp : Fld} (gal : GalOver (PolarisedDeformation.kp L₀) Mp) {g h : G} (hg : g ∈ CharactersWithLocalConditions.Gal L₀)
    (hh : h ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp)) : g * h * g⁻¹ ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) := by
  rw [TameTaylorWilesSystems.UnitaryFormTowers.Gal_sup] at hh ⊢
  exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg (Subgroup.mem_inf.1 hh).1) (inv_mem hg),
    gal.2 g (gal_le_gal_maxReal L₀ hg) h (Subgroup.mem_inf.1 hh).2⟩

theorem conj_tr {k : Fld} (tr : TR k) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ CharactersWithLocalConditions.Gal k := by
  obtain ⟨φ, hφ⟩ := hc
  have := tr.1; have := nf k; have := tr.2
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1
    (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp k.val.toRingHom))) ⟨x, hx⟩

theorem totallyReal_le_maxReal_sup {L₀ Mp : Fld} (tr : TR Mp) : Mp ≤ PolarisedDeformation.kp (L₀ ⊔ Mp) := by
  intro x hx
  have hc : Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ CharactersWithLocalConditions.Gal Mp :=
    (Subgroup.closure_le _).2 fun c hc => conj_tr tr hc
  refine ⟨(le_sup_right : Mp ≤ L₀ ⊔ Mp) hx, ?_⟩
  show x ∈ IntermediateField.fixedField (Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c})
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun s hs => ?_
  exact mem_Gal.1 (hc hs) x hx

theorem gal_M {L₀ Mp : Fld} (tr : TR Mp) {s : G} (h1 : s ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)))
    (h2 : s ∈ CharactersWithLocalConditions.Gal L₀) : s ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) := by
  rw [TameTaylorWilesSystems.UnitaryFormTowers.Gal_sup]
  exact Subgroup.mem_inf.2 ⟨h2, Gal_anti (totallyReal_le_maxReal_sup tr) h1⟩

end RealSubfieldGaloisInclusions
end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

open scoped Pointwise

noncomputable section
namespace DeRhamReciprocity.F.PlaceLabelStatements
namespace PlaceOrbitRepresentatives
open CharactersWithLocalConditions AutomorphyLiftingStatement DeRhamReciprocity.F DeRhamReciprocity.F.PlaceLabelStatements.RealSubfieldGaloisInclusions

variable {I : Type} {σ : I → G} {L₀ Mp : Fld}

theorem ex_rep (cosetRepresentatives : IsCosetRepresentativeSystem L₀ (L₀ ⊔ Mp) σ) (fd : PolarisedDeformation.Fd L₀) {g : G} (hg : g ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp L₀)) :
    ∃ k, ∃ a ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)), a * (σ k)⁻¹ = g := by
  have hMk : CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) ≤ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)) := Gal_anti inf_le_left
  have base : ∀ l ∈ CharactersWithLocalConditions.Gal L₀, ∃ k, l * σ k ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) := fun l hl => by
    obtain ⟨k, hk, -⟩ := cosetRepresentatives.2 l⁻¹ (inv_mem hl)
    exact ⟨k, by simpa using inv_mem hk⟩
  by_cases h : g ∈ CharactersWithLocalConditions.Gal L₀
  · obtain ⟨k, hk⟩ := base g h
    exact ⟨k, g * σ k, hMk hk, by group⟩
  · obtain ⟨c, hc⟩ := PolarisedDeformation.mh1.exists_conj
    have c1 : c ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)) := PolarisedDeformation.kb.conj_mem hc
    have c2 : c⁻¹ ∉ CharactersWithLocalConditions.Gal L₀ := fun z => fd.1.cx c hc (by simpa using inv_mem z)
    have hl : c⁻¹ * g ∈ CharactersWithLocalConditions.Gal L₀ :=
      fd.1.two _ (inv_mem (gal_maximalRealSubfield_anti (le_sup_left : L₀ ≤ L₀ ⊔ Mp) c1)) _ hg c2 h
    obtain ⟨k, hk⟩ := base _ hl
    exact ⟨k, c * (c⁻¹ * g * σ k), mul_mem c1 (hMk hk), by group⟩

theorem uniq (cosetRepresentatives : IsCosetRepresentativeSystem L₀ (L₀ ⊔ Mp) σ) (gal : GalOver (PolarisedDeformation.kp L₀) Mp) (tr : TR Mp) {P : Ideal Zb}
    (hs : PolarisedDeformation.Spl L₀ P) (hl : AutomorphyLiftingStatement.loc L₀ P ≤ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp)) {a b : G} {j k : I}
    (ha : a ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp))) (hb : b ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)))
    (e : (b * (σ j)⁻¹) • P = (a * (σ k)⁻¹) • P) : j = k := by
  have hH : CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)) ≤ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp L₀) := gal_maximalRealSubfield_anti le_sup_left
  have hMk : CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) ≤ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)) := Gal_anti inf_le_left
  have hσ : ∀ i, σ i ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp L₀) := fun i => gal_le_gal_maxReal L₀ (cosetRepresentatives.1 i)
  set x := (a * (σ k)⁻¹)⁻¹ * (b * (σ j)⁻¹) with hxd
  have xD : x ∈ Dec P := by
    show x ∈ MulAction.stabilizer G P
    rw [MulAction.mem_stabilizer_iff, hxd, mul_smul, e, inv_smul_smul]
  have xH : x ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp L₀) :=
    mul_mem (inv_mem (mul_mem (hH ha) (inv_mem (hσ k)))) (mul_mem (hH hb) (inv_mem (hσ j)))
  have xL : x ∈ CharactersWithLocalConditions.Gal L₀ := hs ⟨xD, xH⟩
  have xM : x ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) := hl ⟨xD, xL⟩
  have yM := nml gal (inv_mem (cosetRepresentatives.1 k)) xM
  have ez : (σ j)⁻¹ * σ k = b⁻¹ * a * ((σ k)⁻¹ * x * (σ k)⁻¹⁻¹) := by rw [hxd]; group
  have zH : (σ j)⁻¹ * σ k ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)) := by
    rw [ez]; exact mul_mem (mul_mem (inv_mem hb) ha) (hMk yM)
  have zM : (σ j)⁻¹ * σ k ∈ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp) :=
    gal_M tr zH (mul_mem (inv_mem (cosetRepresentatives.1 j)) (cosetRepresentatives.1 k))
  obtain ⟨i, -, hu⟩ := cosetRepresentatives.2 (σ j) (cosetRepresentatives.1 j)
  have h1 : j = i := hu j (by show (σ j)⁻¹ * σ j ∈ _; rw [inv_mul_cancel]; exact one_mem _)
  have h2 : k = i := hu k (by
    show (σ k)⁻¹ * σ j ∈ _
    rw [show (σ k)⁻¹ * σ j = ((σ j)⁻¹ * σ k)⁻¹ by group]; exact inv_mem zM)
  exact h1.trans h2.symm

theorem orb (cosetRepresentatives : IsCosetRepresentativeSystem L₀ (L₀ ⊔ Mp) σ) (gal : GalOver (PolarisedDeformation.kp L₀) Mp) (tr : TR Mp) (fd : PolarisedDeformation.Fd L₀)
    {P : Ideal Zb} (hs : PolarisedDeformation.Spl L₀ P) (hl : AutomorphyLiftingStatement.loc L₀ P ≤ CharactersWithLocalConditions.Gal (L₀ ⊔ Mp)) {g : G}
    (hg : g ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp L₀)) :
    ∃! k, ∃ a ∈ CharactersWithLocalConditions.Gal (PolarisedDeformation.kp (L₀ ⊔ Mp)), g • P = a • (σ k)⁻¹ • P := by
  obtain ⟨k, a, ha, e⟩ := ex_rep cosetRepresentatives fd hg
  refine ⟨k, ⟨a, ha, by rw [← e, mul_smul]⟩, fun j ⟨b, hb, e'⟩ => ?_⟩
  exact uniq cosetRepresentatives gal tr hs hl ha hb (by rw [mul_smul, ← e', e])

end PlaceOrbitRepresentatives
end DeRhamReciprocity.F.PlaceLabelStatements
end
end
section

namespace DeRhamReciprocity.F.PlaceLabelStatements

theorem placesOverRealSubfieldPlace_holds : PlacesOverRealSubfieldPlace := by
  intro p n _ K Y N₀ r L₀ Mp Yv σ₀ B₀ _ hF
  refine ⟨fun i => RealSubfieldGaloisInclusions.gal_le_gal_maxReal L₀ (hF.cosetRepresentatives.1 i), RealSubfieldGaloisInclusions.gal_maximalRealSubfield_anti le_sup_left, RealSubfieldGaloisInclusions.max_iff,
    RealSubfieldGaloisInclusions.nat_mem, fun P hP hB => ?_⟩
  obtain ⟨hs, hl⟩ := hF.spl P hP (Or.inl hB)
  exact ⟨RealSubfieldGaloisInclusions.spl_M hs hl, fun g hg => PlaceOrbitRepresentatives.orb hF.cosetRepresentatives hF.gal hF.tr hF.fd hs hl hg⟩

end DeRhamReciprocity.F.PlaceLabelStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.BlockMonodromySupport
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem blockMonodromyOfLocalGlobal_holds : BlockMonodromyOfLocalGlobal := by
  intro hL p _ ι M _ B₀ U a b Y π hFd hB P g hP hpP
  have hQ : (g • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  have hpQ : (p : Zb) ∉ g • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
    rw [e]
    exact hpP
  constructor
  · intro hN
    by_contra hU
    have hIrr : Irr (Gal M) (gen Y) := by
      obtain ⟨_, N, hMN, _, hA, _⟩ := hB.big
      have hle : Gal N ≤ Gal M := IntermediateField.fixingSubgroup_antitone hMN
      exact fun V hV => DeRhamReciprocity.F.IrreducibleOfAdjoint.irr_of_adIrr hA V fun h hh => hV h (hle hh)
    have hu := ((hL p 2 ι M 1 (fun j => {a j, b j}) Y π (by norm_num) hFd hB.aut hIrr (g • P) hQ hpQ).1
      (by norm_num) (hB.sph _ hQ hU)).1
    obtain ⟨h, hh, hne⟩ := hN ⊥ inferInstance
    exact hne (hu h hh.1)
  · intro hU
    exact hB.nz _ hU

end DeRhamReciprocity.F.BlockMonodromySupport

end
end
