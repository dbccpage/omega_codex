import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.CohomologyComparison
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Projection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
section
open scoped Classical
open ArithmeticGroupCohomology (Level)
open MvPolynomial (X C)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractCohomologyComparison
open HeckeProjectionAwayFactor
section bc
variable {Λ T Γ 𝒢 N N' T' : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Algebra Λ ℂ] [Group Γ] [Group 𝒢]
  [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module ℂ N'] [Module Λ N'] [IsScalarTower Λ ℂ N'] [CommRing T'] [Algebra ℂ T']
theorem transl_u (u : N →ₗ[Λ] N') (t : MonoidAlgebra Λ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' (MonoidAlgebra.mapRingHom 𝒢 (algebraMap Λ ℂ) t) (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
      map_add, hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
variable {K : Subgroup 𝒢} (a : (Level.triv Λ K).Act T) (a' : (Level.triv ℂ K).Act T') (u : N →ₗ[Λ] N')
def functionAddHom : ArithmeticGroupCohomology.Fn a N →+ ArithmeticGroupCohomology.Fn a' N' where
  toFun f := ⟨fun g => u (f.val g), fun k g => by
    have : f.val (g * k) = (1 : Λ) • f.val g := f.2 k g
    show u (f.val (g * k)) = (1 : ℂ) • u (f.val g)
    rw [this, one_smul, one_smul]⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero u
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => map_add u _ _
theorem beta_ex (ρ : Representation Λ Γ N) (ρ' : Representation ℂ Γ N') (ι : Γ →* 𝒢) (h : ∀ γ v, ρ' γ (u v) = u (ρ γ v)) (k : ℕ) :
    ∃ β : coefficientCohomology a ρ ι k →+ coefficientCohomology a' ρ' ι k, IntegralDuality.IsInducedCohomologyMap a a' ρ ρ' ι u.toAddMonoidHom k β ∧
      (∀ t t', a'.op t' - MonoidAlgebra.mapRingHom 𝒢 (algebraMap Λ ℂ) (a.op t) ∈ (Level.triv ℂ K).ideal →
        ∀ y, β (t • y) = t' • β y) ∧ ∀ (c : Λ) y, β (algebraMap Λ T c • y) = algebraMap ℂ T' (algebraMap Λ ℂ c) • β y := by
  obtain ⟨β, h1, h2, -⟩ := ArithmeticGroupCohomology.semiMap T' T Γ Γ (MonoidHom.id Γ) (coefficientModule a ρ ι) (coefficientModule a' ρ' ι) (functionAddHom a a' u) k
    fun γ x => ArithmeticGroupCohomology.Fn.ext (a := a') fun g => (h γ _).symm
  refine ⟨β, fun b hb => ?_, fun t t' ht => h2 t' t fun x => ArithmeticGroupCohomology.Fn.ext (a := a') fun g => ?_,
    fun c => h2 _ _ fun x => ArithmeticGroupCohomology.Fn.ext (a := a') fun g => ?_⟩
  · have : b = functionAddHom a a' u := AddMonoidHom.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => hb f g
    rw [this]; exact h1
  · show u (ArithmeticGroupCohomology.transl N (a.op t) (ArithmeticGroupCohomology.Fn.val (a := a) x) g) = ArithmeticGroupCohomology.transl N' (a'.op t') (functionAddHom a a' u x).val g
    exact (transl_u u _ _ g).symm.trans (congrFun (Level.Act.congr N' ht (functionAddHom a a' u x).2).symm g)
  · show u (ArithmeticGroupCohomology.Fn.val (a := a) (algebraMap Λ T c • (x : ArithmeticGroupCohomology.Fn a N)) g) =
      ArithmeticGroupCohomology.Fn.val (a := a') (algebraMap ℂ T' (algebraMap Λ ℂ c) • (functionAddHom a a' u x : ArithmeticGroupCohomology.Fn a' N')) g
    rw [algebraMap_smul, algebraMap_smul T']
    show u (c • ArithmeticGroupCohomology.Fn.val (a := a) x g) = algebraMap Λ ℂ c • u (ArithmeticGroupCohomology.Fn.val (a := a) x g)
    rw [map_smul, algebraMap_smul]
end bc
section pi
variable {Γ 𝒢 I T : Type} [Group Γ] [Group 𝒢] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [CommRing T] [Algebra ℂ T]
def piRep (σ : ∀ i, Representation ℂ Γ (V i)) : Representation ℂ Γ (∀ i, V i) where
  toFun γ := LinearMap.pi fun i => (σ i γ).comp (LinearMap.proj i)
  map_one' := by ext v i; simp
  map_mul' x y := by ext v i; simp
def twRep {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ Γ W) (c : Γ →* ℂˣ) : Representation ℂ Γ W where
  toFun γ := (c γ : ℂ) • σ γ
  map_one' := by simp
  map_mul' x y := by simp [smul_smul, mul_comm]
variable {L : Level ℂ 𝒢} (a : L.Act T) (σ : ∀ i, Representation ℂ Γ (V i)) (ι : Γ →* 𝒢)
theorem translate_pi_apply (i : I) (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → ∀ i, V i) (g : 𝒢) :
    ArithmeticGroupCohomology.transl (V i) t (fun y => f y i) g = ArithmeticGroupCohomology.transl _ t f g i := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def prF (i : I) : ArithmeticGroupCohomology.Fn a (∀ i, V i) →ₗ[T] ArithmeticGroupCohomology.Fn a (V i) where
  toFun f := ⟨fun g => f.val g i, fun k g => congrFun (f.2 k g) i⟩
  map_add' _ _ := rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => (translate_pi_apply i _ _ g).symm
def prH (i : I) : coefficientModule a (piRep σ) ι ⟶ coefficientModule a (σ i) ι := Rep.ofHom ⟨prF a i, fun _ => rfl⟩
theorem coh_pi (hC : CohIso) (k : ℕ) : Nonempty (coefficientCohomology a (piRep σ) ι k ≃ₗ[T] ∀ i, coefficientCohomology a (σ i) ι k) :=
  hC.2.2 T Γ I _ _ (prH a σ ι) ⟨fun x y h => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => funext fun i =>
    congrFun (congrArg (ArithmeticGroupCohomology.Fn.val (a := a)) (congrFun h i)) g,
    fun y => ⟨⟨fun g i => ArithmeticGroupCohomology.Fn.val (a := a) (y i) g, fun k g => funext fun i => (y i).2 k g⟩, rfl⟩⟩ k
end pi
theorem bridgeOf : CharZeroLiftStatements.BridgeOf := by
  intro hB hS hC Λ T Γ 𝒢 N Y I _ _ _ _ _ _ _ _ _ V _ _ _ _ ι K Kp Γ' _ e 𝒮 n a ρ L σ u hP hw hG hF hu hfr hfi hK hχ hq
  have he : Idem e := ⟨hP.idem, hP.comm⟩
  have eKp : ∀ g, e g ∈ Kp := fun g => (hP.memP _).2 (by rw [hP.idem, inv_mul_cancel]; exact one_mem _)
  have pK : ∀ k ∈ Kp, proj he k ∈ Kp := fun k hk => mul_mem (inv_mem (eKp k)) hk
  have f0 : Fit he Kp (Level.triv ℂ Kp) := ⟨pK, pK, fun _ _ => rfl⟩
  have f1 : ∀ i, Fit he Kp (L i) := fun i => ⟨fun k hk => by rw [hK]; exact (hP.memP k).1 hk, fun k hk => by
    rw [hK] at hk
    refine (hP.memP _).2 ?_
    rw [e_proj, inv_one, one_mul]
    exact mul_mem (inv_mem (hP.eK k hk)) hk, hχ i⟩
  obtain ⟨a0, h0, h0'⟩ := exists_projected_polynomial_action (algebraMap Λ ℂ) f0 a
  choose a' h1 h1' using fun i => exists_projected_polynomial_action (algebraMap Λ ℂ) (f1 i) a
  refine ⟨a', fun i t x hx hs => by rw [h1']; exact phi_op _ (f1 i) hx hs, fun k => ?_⟩
  have hm : ∀ i (γ : Γ'), (e.comp (ι.comp Γ'.subtype)) γ ∈ (L i).K := fun i γ => by rw [hK]; exact (hP.memG _).1 γ.2
  let σ' : ∀ i, Representation ℂ Γ' (V i) := fun i => twRep ((σ i).comp Γ'.subtype)
    ((L i).χ.comp ((e.comp (ι.comp Γ'.subtype)).codRestrict _ (hm i)))⁻¹
  have hE : ∀ i, Nonempty (coefficientCohomology (a' i) (σ i) ι k ≃ₗ[MvPolynomial T ℂ] coefficientCohomology a0 (σ' i) (ι.comp Γ'.subtype) k) := fun i => by
    have hP' : IntegralDuality.SPartProjection ι (L i).K (Level.triv ℂ Kp).K Γ' e := by rw [hK]; exact hP
    refine hS ℂ _ Γ 𝒢 (V i) ι (L i) (Level.triv ℂ Kp) Γ' e (a' i) a0 (σ i) (σ' i) hP' (by rw [hK]; exact hw)
      (fun x h => (hχ i _ (e_inv_e_mul_eq_one he x)).symm) (fun γ v h => rfl) (fun t => ⟨a0.op t, ?_, ?_, by simp⟩) k
    · rw [h0]; exact (ArithmeticGroupCohomology.actMk ℂ 𝒢 T (L i)).2.2.1 _ e.ker (fun t => phi_supp he _ _) t
    · rw [h0, h1]; simp
  obtain ⟨E0⟩ := coh_pi a0 σ' (ι.comp Γ'.subtype) hC k
  let E1 := E0.trans (LinearEquiv.piCongrRight fun i => (hE i).some.symm)
  have hq' : ∀ γ v, piRep σ' γ (u v) = u (ρ γ v) := fun γ v => funext fun i => (hq i γ (hm i γ) v).symm
  obtain ⟨β, b1, b2, b3⟩ := beta_ex a a0 u ρ (piRep σ') (ι.comp Γ'.subtype) hq' k
  obtain ⟨c1, c2⟩ := hB Λ T Γ' 𝒢 N Y (Level.triv Λ Kp) a ρ _ 𝒮 n hG
    rfl ℂ _ _ (Level.triv ℂ Kp) a0 (piRep σ') u k β
    hF hu hfr hfi rfl (fun k h h' => by rw [triv_chi, triv_chi, map_one]) hq' b1
  refine ⟨fun i => (((LinearMap.proj i).comp E1.toLinearMap).toAddMonoidHom).comp β, fun i t y => ?_, fun i c y => ?_,
    fun i => ?_, fun y hy => ?_⟩
  · show E1 (β _) i = _ • E1 (β y) i
    rw [b2 t (X t) (by rw [h0']; exact phi_sub _ eKp _), map_smul]; rfl
  · show E1 (β _) i = _ • E1 (β y) i
    rw [b3, map_smul]; rfl
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨m, c, y, hy⟩ := c1 (E1.symm (Pi.single i x))
    have : x = ∑ j, algebraMap ℂ (MvPolynomial T ℂ) (c j) • E1 (β (y j)) i := by
      have := congrFun (congrArg E1 hy) i
      simpa [map_sum, Finset.sum_apply] using this
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y j, rfl⟩)
  · have : β y = 0 := E1.injective (by rw [map_zero]; exact funext hy)
    obtain ⟨m, A, d, h1, h2⟩ := c2 1 (fun _ => 1) (fun _ => y) (by simp [this])
    by_contra hc
    push Not at hc
    have : ∀ l, A 0 l = 0 := fun l => by
      by_contra h
      exact hc _ h (by have := h2 l; rwa [Fin.sum_univ_one] at this)
    simpa [this] using h1 0
end AbstractCohomologyComparison
end AutomorphicCohomology
end
end
section
open scoped Classical
open MvPolynomial (X C)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace MultiplicativeActionEigenvalues
open CharZeroLiftStatements
variable {Λ T I : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (f : Λ →+* ℂ)
def Mult (T : Type) [CommRing T] [Algebra Λ T] (M : Type) [AddCommGroup M] [Module (MvPolynomial T ℂ) M] : Prop :=
  ∃ ψ : T →+* Module.End (MvPolynomial T ℂ) M, (∀ t m, ψ t m = (X t : MvPolynomial T ℂ) • m) ∧
    ∀ c m, ψ (algebraMap Λ T c) m = (C (f c) : MvPolynomial T ℂ) • m
variable {f} {H : Type} [AddCommGroup H] [Module T H]
    {H' : I → Type} [∀ i, AddCommGroup (H' i)] [∀ i, Module (MvPolynomial T ℂ) (H' i)] {β : ∀ i, H →+ H' i}
theorem mult_of (h : Cmp (T := T) f β) (i : I) : Mult f T (H' i) := by
  have ex : ∀ {u v : Module.End (MvPolynomial T ℂ) (H' i)}, (∀ y, u (β i y) = v (β i y)) → u = v :=
    fun hy => LinearMap.ext_on_range (h.span i) hy
  refine ⟨{ toFun := fun t => LinearMap.lsmul _ _ (X t), map_one' := ex fun y => ?_, map_mul' := fun s t => ex fun y => ?_
            map_zero' := ex fun y => ?_, map_add' := fun s t => ex fun y => ?_ }, fun _ _ => rfl, fun c m => ?_⟩
  · simp [← h.act]
  · simp only [LinearMap.lsmul_apply, Module.End.mul_apply, ← h.act, mul_smul]
  · simp [← h.act]
  · simp only [LinearMap.lsmul_apply, LinearMap.add_apply, ← h.act, add_smul, map_add]
  · have : LinearMap.lsmul (MvPolynomial T ℂ) (H' i) (X (algebraMap Λ T c)) = LinearMap.lsmul _ _ (C (f c)) := ex fun y => by
      simp only [LinearMap.lsmul_apply, ← h.act, h.sca]
    exact LinearMap.congr_fun this m
theorem kill_of (h : Cmp (T := T) f β) (i : I) (t : T) (ht : ∀ y : H, t • y = 0) (m : H' i) : (X t : MvPolynomial T ℂ) • m = 0 := by
  have : LinearMap.lsmul (MvPolynomial T ℂ) (H' i) (X t) = 0 := LinearMap.ext_on_range (h.span i) fun y => by
    simp [← h.act, ht]
  exact LinearMap.congr_fun this m
variable {M M' : Type} [AddCommGroup M] [Module (MvPolynomial T ℂ) M] [AddCommGroup M'] [Module (MvPolynomial T ℂ) M']
theorem Mult.mul (h : Mult f T M) (s t : T) (m : M) :
    (X (s * t) : MvPolynomial T ℂ) • m = (X s : MvPolynomial T ℂ) • (X t : MvPolynomial T ℂ) • m := by
  obtain ⟨ψ, h, -⟩ := h
  rw [← h, map_mul, Module.End.mul_apply, h, h]
theorem Mult.add (h : Mult f T M) (s t : T) (m : M) :
    (X (s + t) : MvPolynomial T ℂ) • m = (X s : MvPolynomial T ℂ) • m + (X t : MvPolynomial T ℂ) • m := by
  obtain ⟨ψ, h, -⟩ := h
  rw [← h, map_add, LinearMap.add_apply, h, h]
theorem Mult.sca (h : Mult f T M) (c : Λ) (m : M) :
    (X (algebraMap Λ T c) : MvPolynomial T ℂ) • m = (C (f c) : MvPolynomial T ℂ) • m := by
  obtain ⟨ψ, h, h'⟩ := h
  rw [← h, h']
theorem Mult.eig_mul (h : Mult f T M) {s t : T} {m : M} {c d : ℂ} (hs : (X s : MvPolynomial T ℂ) • m = (C c : MvPolynomial T ℂ) • m)
    (ht : (X t : MvPolynomial T ℂ) • m = (C d : MvPolynomial T ℂ) • m) :
    (X (s * t) : MvPolynomial T ℂ) • m = (C (c * d) : MvPolynomial T ℂ) • m := by
  rw [h.mul, ht, smul_comm, hs, smul_smul, ← map_mul, mul_comm]
theorem Mult.eig_add (h : Mult f T M) {s t : T} {m : M} {c d : ℂ} (hs : (X s : MvPolynomial T ℂ) • m = (C c : MvPolynomial T ℂ) • m)
    (ht : (X t : MvPolynomial T ℂ) • m = (C d : MvPolynomial T ℂ) • m) :
    (X (s + t) : MvPolynomial T ℂ) • m = (C (c + d) : MvPolynomial T ℂ) • m := by
  rw [h.add, ht, hs, map_add, add_smul]
theorem Mult.eig_aeval (h : Mult f T M) {Z : Type} (s : Z → T) (c : Z → ℂ) {m : M}
    (hs : ∀ x, (X (s x) : MvPolynomial T ℂ) • m = (C (c x) : MvPolynomial T ℂ) • m) (Q : MvPolynomial Z Λ) :
    (X (MvPolynomial.aeval s Q) : MvPolynomial T ℂ) • m = (C (MvPolynomial.eval₂ f c Q) : MvPolynomial T ℂ) • m := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval₂_C, h.sca]
  | add p q hp hq => rw [map_add, MvPolynomial.eval₂_add]; exact h.eig_add hp hq
  | mul_X p x hp => rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_X]; exact h.eig_mul hp (hs x)
def commonEigenvalueSubring (h : Mult f T M) (h' : Mult f T M') (m : M) (m' : M') : Subring T where
  carrier := {t | ∃ c : ℂ, (X t : MvPolynomial T ℂ) • m = (C c : MvPolynomial T ℂ) • m ∧
    (X t : MvPolynomial T ℂ) • m' = (C c : MvPolynomial T ℂ) • m'}
  mul_mem' := fun ⟨c, a, a'⟩ ⟨d, b, b'⟩ => ⟨c * d, h.eig_mul a b, h'.eig_mul a' b'⟩
  add_mem' := fun ⟨c, a, a'⟩ ⟨d, b, b'⟩ => ⟨c + d, h.eig_add a b, h'.eig_add a' b'⟩
  one_mem' := ⟨1, by simpa using h.sca 1 m, by simpa using h'.sca 1 m'⟩
  zero_mem' := ⟨0, by simpa using h.sca 0 m, by simpa using h'.sca 0 m'⟩
  neg_mem' := fun {t} ⟨c, a, a'⟩ => ⟨f (-1) * c, by simpa using h.eig_mul (h.sca (-1) m) a,
    by simpa using h'.eig_mul (h'.sca (-1) m') a'⟩
theorem zero_of (h : Mult f T M) (h' : Mult f T M') {m : M} {m' : M'} {g : T} (hg : g ∈ commonEigenvalueSubring h h' m m') (n : ℕ)
    (h0 : (X g : MvPolynomial T ℂ) • m ≠ 0) (h1 : (X (g ^ n) : MvPolynomial T ℂ) • m' = 0) : m' = 0 := by
  obtain ⟨c, a, a'⟩ := hg
  have c0 : c ≠ 0 := by rintro rfl; exact h0 (by simpa using a)
  have : ∀ n : ℕ, (X (g ^ n) : MvPolynomial T ℂ) • m' = (C (c ^ n) : MvPolynomial T ℂ) • m' := fun n => by
    induction n with
    | zero => simpa using h'.sca 1 m'
    | succ n ih => rw [pow_succ, pow_succ]; exact h'.eig_mul ih a'
  rw [this] at h1
  have e : (C (c ^ n)⁻¹ : MvPolynomial T ℂ) • (C (c ^ n) : MvPolynomial T ℂ) • m' = 0 := by rw [h1, smul_zero]
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero n c0), map_one, one_smul] at e
end MultiplicativeActionEigenvalues
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace SphericalOperatorEigenvalues
open CharZeroLiftStatements MultiplicativeActionEigenvalues CongruenceLevelGeometry
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem sph_of (h4 : SphSc) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T]
    {a : L.Act T} {w : Pl E} {n : ℕ} {t : T} (hn : n ≤ 2 * Rank.r)
    (h : LocOp a w (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) n))) t) :
    SphOp a w n t := by
  obtain ⟨s, j, hj, ho⟩ := h
  refine ⟨s, hn, j, hj, ?_⟩
  rw [(h4 E w n).2.1 j, ← (h4 E w n).2.2 p ι]
  exact ho
theorem noLow (h1 : BrU) (h3 : ShrunkLevelAction) (h4 : SphSc) (h5 : Small) (hU : IntegralDuality.UnitarySPartExists) (hE : UnitaryLift.Unr E) {p : ℕ} [Fact p.Prime]
    {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E} (ι : Ql p ≃+* ℂ) {T N : Type} [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
    [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) {g : T} {I : Type} [Fintype I]
    {l : I → UnitaryWeight E} {L u} {ℓ n₁ : ℕ} {v : Pl E} (hS : LevelShape p S₀ S J) (hg : IsGen a ℓ g) (hp : IsPadicallyContinuous p ρ) (hf : Module.Free (Ol p) N)
    (hf' : Module.Finite (Ol p) N) (D : WeightTypeDecomposition ι ρ I l L u) (hv : v ∉ S) (hs : cP v ≠ v)
    (hℓ : ∀ w ∈ insert v (insert (cP v) S), (ℓ : 𝓞 E) ∉ w.asIdeal)
    (van : LevelShape p S₀ (insert v (insert (cP v) S)) (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) →
      ∀ (a₁ : (unitaryLevelAwayFrom (Ol p) S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))).Act T)
        (ρ₁ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1))) N), IsGen a₁ ℓ g → IsPadicallyContinuous p ρ₁ →
        ∀ b < middleDegree E, ∀ x : coefficientCohomology a₁ ρ₁ (ιU S₀ _) b, g ^ n₁ • x = 0)
    (i : I) (a' : (L i).Act (MvPolynomial T ℂ)) (hl : ∀ w z t, w ∉ S₀ → LocOp a w z t → LocOp a' w (zC ι z) (X t))
    {M : Type} [AddCommGroup M] [Module (MvPolynomial T ℂ) M] (hM : Mult (toC ι) T M) (x : M) (θ : MvPolynomial T ℂ → ℂ)
    (hθ : ∀ t w n, w ∉ S → SphOp a' w n t → t • x = algebraMap ℂ (MvPolynomial T ℂ) (θ t) • x)
    (h0 : (X g : MvPolynomial T ℂ) • x ≠ 0) : NoLowF a' (matRep (l i).ρ) S θ v := by
  obtain ⟨shp, hle, a₁, ha₁⟩ := h3 hU E p S₀ S J v (Ol p) T a hS hv hs
  have hc : unitaryCongruenceSubgroup₂ S₀ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) ≤ unitaryCongruenceSubgroup₂ S₀ J := fun γ hγ =>
    (mem_cong _).2 fun w hw => hle w ((mem_cong _).1 hγ w hw)
  have hk : ∀ i, unitaryProductLevel₂ (Function.update J v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) ≤ (L i).K := fun i x hx => by
    rw [D.K]; exact (mem_prod _).2 fun w => hle w ((mem_prod _).1 hx w)
  let L₁ : I → Level ℂ (UUa E) := fun i => ⟨_, (L i).χ.comp (Subgroup.inclusion (hk i))⟩
  have D₁ : WeightTypeDecomposition ι (ρ.comp (Subgroup.inclusion hc)) I l L₁ u :=
    ⟨fun _ => rfl, fun i k h => D.off i ⟨k.1, hk i k.2⟩ h, fun i γ k h w => D.eqv i ⟨γ.1, hc γ.2⟩ ⟨k.1, hk i k.2⟩ h w, D.bc⟩
  obtain ⟨a₂, hl₂, hβ⟩ := h1 E p S₀ _ _ ι T N a₁ _ I l L₁ u hE shp hf hf' D₁
  obtain ⟨t, e, ht⟩ := hg
  have nS : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ insert v (insert (cP v) S) := fun w hw h => hℓ w h hw
  have hv₁ := van shp a₁ (ρ.comp (Subgroup.inclusion hc))
    ⟨t, e, fun w hw => ⟨(ht w hw).1, fun n h h' => ha₁ w _ _ (nS w hw) ((ht w hw).2 n h h')⟩⟩
    fun s => (hp s).imp fun m hm γ hγ => hm ⟨γ.1, hc γ.2⟩ hγ
  have key : ∀ q : {q : Pl E × ℕ // (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r},
      q.1.1 ∉ S ∧ q.1.1 ≠ v ∧ q.1.1 ≠ cP v ∧ SphOp a' q.1.1 q.1.2 (X (t q.1.1 q.1.2)) ∧
        SphOp (a₂ i) q.1.1 q.1.2 (X (t q.1.1 q.1.2)) := fun ⟨⟨w, n⟩, hw, h, h'⟩ => by
    have h2 := nS w hw
    have h3 := h2
    simp only [Finset.mem_insert, not_or] at h3
    have h6 : w ∉ S₀ := fun h => h3.2.2 (hS.sub h)
    exact ⟨h3.2.2, h3.1, h3.2.1, sph_of h4 ι h' (hl w _ _ h6 ((ht w hw).2 n h h')),
      sph_of h4 ι h' (hl₂ i w _ _ h6 (ha₁ w _ _ h2 ((ht w hw).2 n h h')))⟩
  refine ⟨L₁ i, MvPolynomial T ℂ, inferInstance, inferInstance, a₂ i, hk i, fun y hy hy' => (mem_prod _).2 fun w => ?_,
    fun y hy => ?_, fun _ => rfl, {q : Pl E × ℕ // (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r},
    fun q => q.1.1, fun q => q.1.2, fun q => X (t q.1.1 q.1.2), fun q => X (t q.1.1 q.1.2),
    key, fun k hk' x' hx' => ?_⟩
  · by_cases e : w = v
    · subst e; rw [Function.update_self]; exact hy'
    · rw [Function.update_of_ne e]
      rw [D.K] at hy
      exact (mem_prod _).1 hy w
  · have := (mem_prod _).1 hy v
    rwa [Function.update_self] at this
  obtain ⟨β, hβ⟩ := hβ k
  refine zero_of hM (mult_of hβ i) ?_ n₁ h0 (kill_of hβ i _ (hv₁ k hk') x')
  rw [e]
  refine finprod_mem_induction (· ∈ commonEigenvalueSubring hM (mult_of hβ i) x x') (one_mem _) (fun _ _ => mul_mem) fun w hw =>
    h5.2.1 T _ _ _ _ fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [(ht w hw).1]; exact one_mem _
  · exact ⟨θ (X (t w n)), hθ _ w n (key ⟨⟨w, n⟩, hw, h, hn⟩).1 (key ⟨⟨w, n⟩, hw, h, hn⟩).2.2.2.1, hx' ⟨⟨w, n⟩, hw, h, hn⟩⟩
theorem alg_iso {H : Type} [Group H] {σ σ' : Rp H} (e : σ.Y ≃ₗ[ℂ] σ'.Y) (he : ∀ g y, e (σ.π g y) = σ'.π g (e y))
    (z : MonoidAlgebra ℂ H) (y : σ.Y) : e (σ.π.asAlgebraHom z y) = σ'.π.asAlgebraHom z (e y) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [he]
variable {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) {M : Type} [AddCommGroup M] [Module T M]
def Loc (S : Finset (Pl E)) (x : M) (σ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)) : Prop :=
  ∀ w j, cP w ≠ w → IsLocalUnitaryEmbedding w j → (w ∉ S → (σ w).Sph) ∧ (∃ y, y ≠ 0 ∧ IsoAt L j (σ w) y) ∧
    ∀ t z (c : ℂ), a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal →
      (∀ y, IsoAt L j (σ w) y → (σ w).π.asAlgebraHom z y = c • y) → t • x = algebraMap ℂ T c • x
theorem Loc.iso {S : Finset (Pl E)} {x : M} {σ σ'} (h : Loc a S x σ) (hi : ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (σ w) (σ' w)) :
    Loc a S x σ' := by
  intro w j hw hj
  obtain ⟨e, he⟩ := hi w hw
  obtain ⟨h1, ⟨y, y0, hy⟩, h3⟩ := h w j hw hj
  have tr : ∀ y, IsoAt L j (σ w) y → IsoAt L j (σ' w) (e y) := fun y hy z hz => by rw [← he, hy z hz, map_smul]
  refine ⟨fun hS => ?_, ⟨e y, by simpa using y0, tr y hy⟩, fun t z c ho hz => h3 t z c ho fun y hy => e.injective ?_⟩
  · obtain ⟨y, y0, hy⟩ := h1 hS
    exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩
  · rw [alg_iso e he, hz _ (tr y hy), map_smul]
theorem theta (h4 : SphSc) {S : Finset (Pl E)} (hL : UnitaryProductLevel L S) {x : M} {σ} (h : Loc a S x σ)
    (hg : ∀ w, cP w ≠ w → (σ w).Good) :
    ∃ θ : T → ℂ, ∀ t w n, w ∉ S → SphOp a w n t → t • x = algebraMap ℂ T (θ t) • x := by
  have : ∀ t : T, ∃ c : ℂ, ∀ w n, w ∉ S → SphOp a w n t → t • x = algebraMap ℂ T c • x := fun t => by
    by_cases h' : ∃ w n, w ∉ S ∧ SphOp a w n t
    · obtain ⟨w, n, hw, s, hn, j, hj, ho⟩ := h'
      obtain ⟨h1, -, h3⟩ := h w j s hj
      obtain ⟨c, hc⟩ := (h4 E w n).1 L S j (σ w) hL hw hj (hg w s) (h1 hw) hn
      exact ⟨c, fun _ _ _ _ => h3 t _ c (by rw [← (h4 E w n).2.1 j]; exact ho) hc⟩
    · exact ⟨0, fun w n hw hs => (h' ⟨w, n, hw, hs⟩).elim⟩
  exact ⟨_, fun t => (this t).choose_spec⟩
end SphericalOperatorEigenvalues
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace TorsionFiniteness
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues
variable [Rank]
theorem tors {p : ℕ} [Fact p.Prime] (h5 : Small) {T H : Type} [CommRing T] [Algebra (Ol p) T] [AddCommGroup H] [Module T H]
    {c : Ol p} (c0 : c ≠ 0) {y : H} (h : algebraMap (Ol p) T c • y = 0) : y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) H := by
  obtain ⟨k, d, hd⟩ := h5.2.2 p c c0
  exact ⟨k, by rw [← map_pow, hd, mul_comm, map_mul, mul_smul, h, smul_zero]⟩
theorem fin_abs (h5 : Small) (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S₀ S : Finset (Pl E)}
    (ι : Ql p ≃+* ℂ) {T : Type} [CommRing T] [Algebra (Ol p) T] {L₀ : Level (Ol p) (UUa E)} (a : L₀.Act T) (g : T)
    {I : Type} [Fintype I] (l : I → UnitaryWeight E) (L : I → Level ℂ (UUa E)) (a' : ∀ i, (L i).Act (MvPolynomial T ℂ))
    (hl : ∀ i w z t, w ∉ S₀ → LocOp a w z t → LocOp (a' i) w (zC ι z) (X t))
    {H : Type} [AddCommGroup H] [Module T H] {H' : I → Type} [∀ i, AddCommGroup (H' i)] [∀ i, Module (MvPolynomial T ℂ) (H' i)]
    {β : ∀ i, H →+ H' i} (hβ : Cmp (T := T) (toC ι) β) (s : ∀ i, Finset (H' i))
    (hs1 : ∀ i x, ∃ z : H' i → ℂ, x = ∑ y ∈ s i, algebraMap ℂ (MvPolynomial T ℂ) (z y) • y)
    (out : ∀ q : {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0}, ∃ Pi : Cusp E (Fin (2 * Rank.r)),
      UnitaryTraceFormula.Coh (l q.1.1).a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ Loc (a' q.1.1) S q.1.2.1 Pi.loc) :
    ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ (Z : Type) (t : Z → T) (pl : Z → Pl E) (z : ∀ x, MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) (pl x))) (c : Fin m → Z → ℂ)
      (Q : MvPolynomial Z (Ol p)), (∀ x, pl x ∉ S₀ ∧ LocOp a (pl x) (z x) (t x)) →
      (∀ j x e y, IsLocalUnitaryEmbedding (pl x) e → IsoAt (L (i j)) e ((Pi j).loc (pl x)) y →
        ((Pi j).loc (pl x)).π.asAlgebraHom (zC ι (z x)) y = c j x • y) →
      (∀ j, MvPolynomial.eval₂ (toC ι) (c j) Q = 0) →
      ∀ y : H, (g * MvPolynomial.aeval t Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) H := by
  choose Pi o1 o2 o3 using out
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0}
  refine ⟨m, fun j => (e.symm j).1.1, fun j => Pi (e.symm j), fun j => ⟨o1 _, o2 _, fun w hw => ?_,
    fun w k hw hk => (o3 _ w k hw hk).2.1⟩, fun Z t pl z c Q hz hc hQ y => ?_⟩
  · by_cases hw' : cP w = w
    · exact o2 _ w hw'
    · exact (o3 _ w _ hw' (lu E w hw').exists.choose_spec).1 hw
  have key : ∀ q : {q : Σ i, s i // (X g : MvPolynomial T ℂ) • q.2.1 ≠ 0},
      (X (g * MvPolynomial.aeval t Q) : MvPolynomial T ℂ) • q.1.2.1 = 0 := e.symm.surjective.forall.2 fun j => by
    have ev : ∀ k, (X (t k) : MvPolynomial T ℂ) • (e.symm j).1.2.1 = (C (c j k) : MvPolynomial T ℂ) • (e.symm j).1.2.1 := fun k => by
      obtain ⟨sp, f, hf, ho⟩ := hl (e.symm j).1.1 _ _ _ (hz k).1 (hz k).2
      exact (o3 (e.symm j) _ f sp hf).2.2 _ _ _ ho fun y hy => hc j k f y hf hy
    rw [(mult_of hβ _).mul, (mult_of hβ _).eig_aeval t (c j) ev Q, hQ j, map_zero, zero_smul, smul_zero]
  obtain ⟨c', c0, hc'⟩ := hβ.ker ((g * MvPolynomial.aeval t Q) • y) fun i => by
    obtain ⟨r, hr⟩ := hs1 i (β i y)
    rw [hβ.act, hr, Finset.smul_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [smul_comm]
    refine smul_eq_zero_of_right _ ?_
    by_cases h0 : (X g : MvPolynomial T ℂ) • x = 0
    · rw [mul_comm, (mult_of hβ i).mul, h0, smul_zero]
    exact key ⟨⟨i, x, hx⟩, h0⟩
  exact tors h5 c0 hc'
end TorsionFiniteness
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace CuspFormFromEigensystem
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues TorsionFiniteness
variable [Rank]
theorem wt {E : Fld} [NumberField E] [IsCMField E] (l : UnitaryWeight E) : IsUnitaryGroupWeightRep l.a (matRep l.ρ) :=
  ⟨l, LinearEquiv.refl _ _, rfl, fun γ v => Matrix.toLinAlgEquiv'_apply _ _⟩
theorem chr_out (h4 : SphSc) (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (hC : UnitaryCohomologyFiniteSpanning) {E : Fld} [NumberField E] [IsCMField E] (hE : UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r))
    (l : UnitaryWeight E) {L : Level ℂ (UUa E)} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (hL : UnitaryProductLevel L S)
    (hT : ∃ w ∈ S, TypeAt L w) {v v' : Pl E} (aux : Aux S v v') (k : ℕ) :
    ∃ s : Finset (coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k), (∀ x, ∃ z : coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k → ℂ,
      x = ∑ y ∈ s, algebraMap ℂ T (z y) • y) ∧ ∀ x ∈ s,
      (∀ θ : T → ℂ, (∀ t w n, w ∉ S → SphOp a w n t → t • x = algebraMap ℂ T (θ t) • x) →
        NoLowF a (matRep l.ρ) S θ v ∧ NoLowF a (matRep l.ρ) S θ v') →
      ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh l.a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ Loc a S x Pi.loc := by
  obtain ⟨s, h1, h2⟩ := hC E hE l.a _ (matRep l.ρ) L S T a (wt l) hL hT k
  refine ⟨s, h1, fun x hx hn => ?_⟩
  obtain ⟨-, σ, hσ, hn'⟩ := h2 x hx
  have lc : Loc a S x σ := fun w j hw hj => (hσ w j hw hj).2
  obtain ⟨θ, hθ⟩ := theta a h4 hL lc fun w hw => (hσ w _ hw (lu E w hw).exists.choose_spec).1
  obtain ⟨-, Pi, c1, c2, c3⟩ := hn' θ v v' hθ aux (hn θ hθ).1 (hn θ hθ).2
  exact ⟨Pi, c1, c2, Loc.iso a lc c3⟩
end CuspFormFromEigensystem
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MvPolynomial (X C)
namespace AutomorphicCohomology
namespace FunctionComparison
open CharZeroLiftStatements MultiplicativeActionEigenvalues SphericalOperatorEigenvalues TorsionFiniteness CuspFormFromEigensystem
variable [Rank]
theorem final : Final := by
  intro h1 h3 h4 h5 hV hC _ _ hU _ _ lu _ d
  obtain ⟨n₁, hV⟩ := hV d
  refine ⟨n₁, fun E _ _ p _ S J₀ hd hq hE => ?_⟩
  obtain ⟨v, v', aux⟩ := (h5.1 E S).1
  choose b0 hb0 using fun v : Pl E => (h5.1 E (insert v (insert (cP v) S))).2
  choose b1 hb1 using fun v : Pl E =>
    hV E p (insert v (insert (cP v) S)) (Function.update J₀ v (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)) hd hq hE
  refine ⟨(b0 v ∪ b1 v) ∪ (b0 v' ∪ b1 v'), fun ℓ hℓ hb hs S₀ J hS hJ => ?_⟩
  simp only [Finset.mem_union, not_or] at hb
  intro ι T N _ _ _ _ a ρ g I _ l L u hg _ hp hf hf' D
  have D' : WeightTypeDecomposition ι ρ I l L u := ⟨D.K, D.off, D.eqv, D.bc⟩
  obtain ⟨a', hl, hβ⟩ := h1 E p S₀ S J ι T N a ρ I l L u hE.1.1 hS hf hf' D'
  obtain ⟨β, hβ⟩ := hβ (middleDegree E)
  have nl : ∀ v, v ∉ S → cP v ≠ v → ℓ ∉ b0 v → ℓ ∉ b1 v → ∀ i (x : coefficientCohomology (a' i) (matRep (l i).ρ) (rationalToAdelicUnitary₂ E) (middleDegree E)) θ,
      (∀ t w n, w ∉ S → SphOp (a' i) w n t → t • x = algebraMap ℂ (MvPolynomial T ℂ) (θ t) • x) →
      (X g : MvPolynomial T ℂ) • x ≠ 0 → NoLowF (a' i) (matRep (l i).ρ) S θ v := fun v hv hv' e0 e1 i x θ hθ h0 =>
    noLow h1 h3 h4 h5 hU hE.1.1 ι a ρ hS hg hp hf hf' D' hv hv' (hb0 v ℓ hℓ e0) (n₁ := n₁)
      (fun shp a₁ ρ₁ g₁ p₁ => (hb1 v ℓ hℓ e1 hs S₀ _ shp (fun w hw => by
        by_cases e : w = v
        · subst e; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne e, hJ w hw]) T N a₁ ρ₁ g g₁ p₁ hf hf').1)
      i (a' i) (hl i) (mult_of hβ i) x θ hθ h0
  choose s hs1 hs2 using fun i => chr_out h4 lu hC hE (l i) (a' i) (D.lev i).1 (D.lev i).2 aux (middleDegree E)
  exact fin_abs h5 lu ι a g l L a' hl hβ s hs1 fun q => hs2 q.1.1 q.1.2.1 q.1.2.2 fun θ hθ =>
    ⟨nl v aux.1 aux.2.2.1 hb.1.1 hb.1.2 _ _ θ hθ q.2, nl v' aux.2.1 aux.2.2.2.1 hb.2.1 hb.2.2 _ _ θ hθ q.2⟩
end FunctionComparison
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ComplexBaseChangeFlat
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem toComplex_injective₂ : Function.Injective (toC ι) := by
  intro a b h
  have h2 : algebraMap (Ol p) (Ql p) a = algebraMap (Ol p) (Ql p) b := ι.injective h
  exact Subtype.ext h2

theorem flat_C : @Module.Flat (Ol p) ℂ _ _ (@Algebra.toModule _ _ _ _ (toC ι).toAlgebra) := by
  let _ : Algebra (Ol p) ℂ := (toC ι).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 ?_
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨⟨c, hc⟩, h⟩ := (Submodule.mem_torsion_iff x).1 hx
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h' : toC ι c * x = 0 := h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd ((toComplex_injective₂ ι) (h1.trans (map_zero _).symm)) hc0
  · exact (Submodule.mem_bot _).2 h1

theorem complexTransport_eq_mapRingHom {G : Type} [Monoid G] (z : MonoidAlgebra (Ol p) G) :
    zC ι z = MonoidAlgebra.mapRingHom G (toC ι) z := by
  ext g
  simp only [zC, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]
  intro hg
  simp [hg]

theorem mapRingHom_mapDomain_eq_zC {G H : Type} [Monoid G] [Monoid H] (j : G →* H) (z : MonoidAlgebra (Ol p) G) :
    MonoidAlgebra.mapRingHom H (toC ι) (MonoidAlgebra.mapDomain j z) = MonoidAlgebra.mapDomain j (zC ι z) := by
  rw [complexTransport_eq_mapRingHom]
  ext h
  simp [MonoidAlgebra.mapDomain]
  have hc : ((MonoidAlgebra.mapRingHom G (toC ι)) z).coeff = Finsupp.mapRange (toC ι) (map_zero _) z.coeff := by
    ext; simp
  rw [hc, Finsupp.mapDomain_mapRange _ _ _ _ (map_add (toC ι)), Finsupp.mapRange_apply]

theorem baseChange_of_basis {R S N V : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N] [AddCommGroup V]
    [Module S V] [Module R V] [IsScalarTower R S V] [Module.Free R N] [Module.Finite R N] (u : N →ₗ[R] V)
    (h : ∀ (m : ℕ) (b : Module.Basis (Fin m) R N), LinearIndependent S (fun j => u (b j)) ∧
      Submodule.span S (Set.range fun j => u (b j)) = ⊤) : IsBaseChange S u := by
  let b := (Module.Free.chooseBasis R N).reindex (Fintype.equivFin _)
  obtain ⟨hli, hsp⟩ := h _ b
  let b' := Module.Basis.mk hli hsp.ge
  let bt := Algebra.TensorProduct.basis S b
  refine IsBaseChange.of_equiv (bt.equiv b' (Equiv.refl _)) fun x => ?_
  let f1 : N →ₗ[R] V := ((bt.equiv b' (Equiv.refl _)).toLinearMap.restrictScalars R).comp (TensorProduct.mk R S N 1)
  have : f1 = u := b.ext fun j => by
    show (bt.equiv b' (Equiv.refl _)) (1 ⊗ₜ b j) = u (b j)
    rw [← Algebra.TensorProduct.basis_apply, Module.Basis.equiv_apply, Module.Basis.mk_apply]
    rfl
  exact LinearMap.congr_fun this x

end ComplexBaseChangeFlat
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ValuationDivisibilityGenericElement

section ol
variable (p : ℕ) [Fact p.Prime]

theorem vp : Valued.v ((p : Ol p) : Ql p) = 1 / (p : NNReal) := by
  have : ((p : Ol p) : Ql p) = (p : Ql p) := by simp
  rw [this]; exact PadicAlgCl.valuation_p p

theorem one_div_prime_lt_one : (1 / (p : NNReal)) < 1 := by
  have h1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [div_lt_one (by positivity)]; exact h1

theorem dvd_pow (c : Ol p) (hc : c ≠ 0) : ∃ k : ℕ, c ∣ (p : Ol p) ^ k := by
  have hc' : (c : Ql p) ≠ 0 := fun h => hc (Subtype.ext h)
  have hv : 0 < Valued.v (c : Ql p) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hc'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hv (one_div_prime_lt_one p)
  have hq : ((p : Ol p) : Ql p) ^ k / (c : Ql p) ∈ Ol p := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow, vp]
    exact (div_le_one hv).2 hk.le
  refine ⟨k, ⟨⟨_, hq⟩, Subtype.ext ?_⟩⟩
  change _ = (c : Ql p) * (((p : Ol p) : Ql p) ^ k / (c : Ql p))
  rw [mul_div_cancel₀ _ hc']
  first | rfl | simp | norm_cast
end ol

theorem gen_mem {T : Type} [CommRing T] (R : Subring T) (N ℓ : ℕ) (t : ℕ → T) (ht : ∀ i ≤ N, t i ∈ R) :
    WeightedShifting.heckeResultantGenericElement N ℓ t ∈ R := by
  let t' : ℕ → R := fun i => if h : i ≤ N then ⟨t i, ht i h⟩ else 0
  have e : ∀ j ≤ N, t j = (R.subtype ∘ t') j := fun j hj => by simp [t', hj]
  have key : WeightedShifting.heckeResultantGenericElement N ℓ t = R.subtype (WeightedShifting.heckeResultantGenericElement N ℓ t') := by
    unfold WeightedShifting.heckeResultantGenericElement
    rw [map_mul, map_prod, UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.hpoly_congr e]
    have h1 : ∀ i, R.subtype ((ℓ : R) ^ i - 1) = (ℓ : T) ^ i - 1 := fun i => by simp
    simp only [h1]
    congr 1
    rw [← Polynomial.resultant_map_map, UnitarySimilitudeShimura.CC.hpoly_map, Polynomial.map_comp, UnitarySimilitudeShimura.CC.hpoly_map]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    simp
  rw [key]; exact (WeightedShifting.heckeResultantGenericElement N ℓ t').2

end ValuationDivisibilityGenericElement
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AuxiliaryPrimeExistence₂
variable [Rank]

theorem aux_ex {E : Fld} [NumberField E] [IsCMField E] (S : Finset (Pl E)) : ∃ v v', Aux S v v' := by
  have hA := UnitaryTraceComparison.Gl.split_inf E
  obtain ⟨v, hv, hvS⟩ := (hA.diff S.finite_toSet).nonempty
  obtain ⟨v', hv', hv'S⟩ := (hA.diff (S.finite_toSet.union (Set.toFinite ({v, cP v} : Set (Pl E))))).nonempty
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Finset.mem_coe] at hv'S
  exact ⟨v, v', hvS, hv'S.1, hv, hv', hv'S.2.1, hv'S.2.2⟩

theorem bad_ex {E : Fld} [NumberField E] (S : Finset (Pl E)) :
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ w ∈ S, (ℓ : 𝓞 E) ∉ w.asIdeal := by
  refine ⟨S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors, fun ℓ hℓ hb w hw hm => hb ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨w, hw, ?_⟩
  have hN : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  rw [Nat.mem_primeFactors]
  refine ⟨hℓ, ?_, hN⟩
  by_contra hd
  have hcop : IsCoprime (ℓ : ℤ) (Ideal.absNorm w.asIdeal : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hd)
  obtain ⟨a, b, e⟩ := hcop
  have hmN : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem _
  have e' := congrArg (Int.cast : ℤ → 𝓞 E) e
  push_cast at e'
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← e']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hmN)

end AuxiliaryPrimeExistence₂
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalLevelStatements
section defs
variable {F : Fld} [NumberField F] [IsCMField F]
abbrev sphericalLevelOverRing (Λ : Type) [CommRing Λ] (n : ℕ) (S : Finset (Pl F)) : Level Λ (GLa F n) :=
  Level.triv Λ (prodGL fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n))
def IsSphericalActionOverRing {Λ : Type} [CommRing Λ] {n : ℕ} {S : Finset (Pl F)} (a : (sphericalLevelOverRing Λ n S).Act (MvPolynomial (IxG n S) Λ)) : Prop :=
  ∀ x : IxG n S, a.op (MvPolynomial.X x) - dbl Λ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ (sphericalLevelOverRing Λ n S).ideal
def thC {n : ℕ} (S : Finset (Pl F)) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (x : IxG n S) : ℂ :=
  UnitaryTraceFormula.ev x.1.1 n x.2.1 (if x.2.2 then AutomorphicTensorProduct.sat (P.loc x.1.1) else (AutomorphicTensorProduct.sat (P.loc x.1.1)).map (·⁻¹))
abbrev weightEntry {n : ℕ} (l : GeneralLinearWeight F n) (γ : GLq F n) (i j : l.δ) : ℂ :=
  l.ent (fun c => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) γ) i j
def Vec {n : ℕ} (S : Finset (Pl F)) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (m : Pl F → ℕ) (y : ∀ w, (P.loc w).Y) : Prop :=
  (∀ w, y w ≠ 0) ∧ (∀ w ∈ S, ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w), (P.loc w).π z (y w) = y w) ∧
  (∀ w ∉ S, ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), (P.loc w).π z (y w) = y w) ∧
  ∀ x : IxG n S, (P.loc x.1.1).π.asAlgebraHom (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) (y x.1.1) = thC S P x • y x.1.1
end defs
def IntegralWeightModelExists : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
  (wt : (F →+* ℂ) → Fin n → ℤ), 0 < n → (∀ τ, Antitone (wt τ)) → ∃ l : GeneralLinearWeight F n, l.a = wt ∧
  (∃ (E₀ : IntermediateField ℚ_[p] (Ql p)) (W₀ : GLq F n →* Matrix l.δ l.δ E₀), FiniteDimensional ℚ_[p] E₀ ∧
    ∀ γ i j, ι (W₀ γ i j : Ql p) = weightEntry l γ i j) ∧
  ∃ c : ℕ, ∀ (k : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ), UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
    c ≤ k → ∃ W : cong n S m →* Matrix l.δ l.δ (Ol p), (∀ γ i j, ι (W γ i j : Ql p) = weightEntry l γ.1 i j) ∧
      ∀ γ i j, (W γ - 1) i j ∈ Ideal.span {(p : Ol p) ^ (k - c)}
def LocalFixedVectorsExist : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (S : Finset (Pl F)), 0 < n →
  (∀ w ∉ S, (P.loc w).Sph) → ∃ (m₁ : Pl F → ℕ) (y : ∀ w, (P.loc w).Y), ∀ m : Pl F → ℕ, (∀ w, m₁ w ≤ m w) → Vec S P m y
def SphericalActionExists : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (Λ : Type) [CommRing Λ] (n : ℕ) (S : Finset (Pl F)),
  ∃ a : (sphericalLevelOverRing Λ n S).Act (MvPolynomial (IxG n S) Λ), IsSphericalActionOverRing a
def EigensystemOccursInCohomology : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (l : GeneralLinearWeight F n)
  (S : Finset (Pl F)) (m : Pl F → ℕ) (y : ∀ w, (P.loc w).Y) (Λ : Type) [CommRing Λ] [Algebra Λ ℂ]
  (a : (sphericalLevelOverRing Λ n S).Act (MvPolynomial (IxG n S) Λ)) (W : cong n S m →* Matrix l.δ l.δ Λ), p.Prime → 0 < n → P.Wt l.a →
  UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w) → Vec S P m y → Module.Flat Λ ℂ → IntegralDuality.Coh Λ → IsSphericalActionOverRing a →
  (∀ γ i j, algebraMap Λ ℂ (W γ i j) = weightEntry l γ.1 i j) → ∃ j ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F),
    Module.Finite Λ (RestrictScalars Λ (MvPolynomial (IxG n S) Λ) (coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp (cong n S m).subtype) j)) ∧
    ∀ t : MvPolynomial (IxG n S) Λ, (∀ x : coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp (cong n S m).subtype) j, t • x = 0) →
      MvPolynomial.eval₂ (algebraMap Λ ℂ) (thC S P) t = 0
def EigensystemOccurrenceOfInputs : Prop := CharZeroLiftStatements.Bridge → A2i → IntegralDuality.FinTop → IntegralDuality.PartGL → IntegralDuality.GeneralLinearGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.CongruenceTorsionFree → EigensystemOccursInCohomology
def Devis : Prop := CohIso → ∀ (Λ T Γ 𝒢 δ : Type) [CommRing Λ] [IsDomain Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢]
  [Fintype δ] [DecidableEq δ] (K : Subgroup 𝒢) (a : (Level.triv Λ K).Act T) (ι : Γ →* 𝒢) (p : Λ) (W : Γ →* Matrix δ δ Λ)
  (e k q : ℕ) (t : T), p ≠ 0 → e ≤ k → (∀ γ i j, (W γ - 1) i j ∈ Ideal.span {p ^ e}) →
  (∀ j ≤ q, ∀ x : coefficientCohomology a (1 : Representation Λ Γ (Λ ⧸ Ideal.span {p ^ k})) ι j, t • x = 0) →
  ∀ j ≤ q, ∀ x : coefficientCohomology a (matRep W) ι j, ∃ x', t ^ (q + 1) • x = algebraMap Λ T (p ^ e) • x'
def AlgO : Prop := ∀ (p : ℕ) [Fact p.Prime] (T H : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup H] [Module T H]
  (θ : T →ₐ[Ol p] Ql p) (c : Ol p) (t : T), Module.Finite (Ol p) (RestrictScalars (Ol p) T H) →
  (∀ s : T, (∀ x : H, s • x = 0) → θ s = 0) → (∀ x : H, ∃ x' : H, t • x = algebraMap (Ol p) T c • x') →
  ∃ o : Ol p, θ t = (c : Ql p) * (o : Ql p)
def EigenvalueAlgebraicity : Prop := ∀ (p : ℕ) [Fact p.Prime] (E₀ : IntermediateField ℚ_[p] (Ql p)) (T H : Type) [CommRing T] [Algebra E₀ T]
  [AddCommGroup H] [Module T H] (θ : T →ₐ[E₀] Ql p), FiniteDimensional ℚ_[p] E₀ → Module.Finite E₀ (RestrictScalars E₀ T H) →
  (∀ s : T, (∀ x : H, s • x = 0) → θ s = 0) →
  ∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ t, θ t ∈ E'
def Final : Prop := IntegralWeightModelExists → LocalFixedVectorsExist → SphericalActionExists → EigensystemOccursInCohomology → Devis → AlgO → EigenvalueAlgebraicity → CohIso → IntegralDuality.ValuationNoetherianCoherent → WeightedShifting.EigPi
theorem asm (h0 : CharZeroLiftStatements.BridgeOf) (h1 : IntegralWeightModelExists) (h2 : LocalFixedVectorsExist) (h3 : SphericalActionExists) (h4 : EigensystemOccurrenceOfInputs) (h5 : Devis) (h6 : AlgO) (h7 : EigenvalueAlgebraicity)
    (h : Final) : EigPiOf :=
  fun a c b f s pg g pl nt cv _ _ => h h1 h2 h3 (h4 (h0 b s c) a f pg g pl nt) h5 h6 h7 c cv
end SphericalLevelStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FiniteCoefficientAlgebra
open Polynomial
theorem ann {Λ T H : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup H] [Module T H]
    (hf : Module.Finite Λ (RestrictScalars Λ T H)) (c : Λ) (t : T) (h : ∀ x : H, ∃ x' : H, t • x = algebraMap Λ T c • x') :
    ∃ Q : Λ[X], Q.Monic ∧ (∀ k, Q.coeff k ∈ Ideal.span {c} ^ (Q.natDegree - k)) ∧ ∀ x : H, aeval t Q • x = 0 := by
  letI : Module Λ H := Module.compHom H (algebraMap Λ T)
  haveI : IsScalarTower Λ T H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : Module.Finite Λ H := hf
  let φ : T →ₐ[Λ] Module.End Λ H := Algebra.lsmul Λ Λ H
  obtain ⟨Q, h1, -, h2, h3⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero Λ (φ t)
    (Ideal.span {c}) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx⟩ := h x
      have : φ t x = c • x' := hx
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c) trivial)
  refine ⟨Q, h1, h2, fun x => ?_⟩
  rw [aeval_algHom_apply] at h3
  exact LinearMap.congr_fun h3 x
theorem algO : SphericalLevelStatements.AlgO := by
  intro p _ T H _ _ _ _ θ c t hf hθ h
  obtain ⟨Q, h1, h2, h3⟩ := ann hf c t h
  have h4 : aeval (θ t) Q = 0 := by rw [aeval_algHom_apply]; exact hθ _ h3
  by_contra hn
  have hc : (c : Ql p) ≠ 0 → False := fun hc => by
    have hz : θ t / c ∉ Ol p := fun hz => hn ⟨⟨_, hz⟩, by simp [mul_div_cancel₀ _ hc]⟩
    have hi : IsIntegral (Ol p) (θ t / c) := by
      choose b hb using fun k => Ideal.mem_span_singleton'.1 (Ideal.span_singleton_pow c _ ▸ h2 k)
      refine ⟨X ^ Q.natDegree + ∑ k : Fin Q.natDegree, C (b k) * X ^ (k : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
      rw [h1.as_sum, map_add, map_sum] at h4
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
      apply mul_left_cancel₀ (pow_ne_zero Q.natDegree hc)
      rw [mul_zero, ← h4, mul_add, Finset.mul_sum, Finset.sum_range]
      congr 1
      · simp [div_pow, mul_div_cancel₀ _ (pow_ne_zero Q.natDegree hc)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have e : (c : Ql p) ^ Q.natDegree = (c : Ql p) ^ (Q.natDegree - k) * (c : Ql p) ^ (k : ℕ) := by
          rw [← pow_add]; congr 1; omega
        rw [← hb k]
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        rw [e, div_pow]
        have : algebraMap (Ol p) (Ql p) c = c := rfl
        rw [this]
        field_simp
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Ol p) (K := Ql p)).1 hi
    exact hz (hy ▸ y.2)
  have c0 : c = 0 := Subtype.ext (not_not.1 hc)
  refine hn ⟨0, ?_⟩
  rw [hθ t fun x => by obtain ⟨x', hx⟩ := h x; rw [hx, c0, map_zero, zero_smul]]
  simp
theorem exists_finite_intermediateField_range {K L T H : Type} [Field K] [Field L] [Algebra K L] [CommRing T] [Algebra K T] [AddCommGroup H] [Module T H]
    (hf : Module.Finite K (RestrictScalars K T H)) (θ : T →ₐ[K] L) (hθ : ∀ s : T, (∀ x : H, s • x = 0) → θ s = 0) :
    ∃ A : IntermediateField K L, Module.Finite K A ∧ ∀ t, θ t ∈ A := by
  letI : Module K H := Module.compHom H (algebraMap K T)
  haveI : IsScalarTower K T H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : Module.Finite K H := hf
  let φ : T →ₐ[K] Module.End K H := Algebra.lsmul K K H
  have hk : LinearMap.ker φ.toLinearMap ≤ LinearMap.ker θ.toLinearMap := fun s hs => hθ s fun x => LinearMap.congr_fun hs x
  have f1 : Module.Finite K (T ⧸ LinearMap.ker φ.toLinearMap) := Module.Finite.equiv φ.toLinearMap.quotKerEquivRange.symm
  have f2 : Module.Finite K θ.range := by
    have : Module.Finite K (LinearMap.range ((LinearMap.ker φ.toLinearMap).liftQ θ.toLinearMap hk)) := inferInstance
    rw [Submodule.range_liftQ] at this
    exact this
  have : Algebra.IsAlgebraic K θ.range := Algebra.IsAlgebraic.of_finite _ _
  let A : IntermediateField K L := θ.range.toIntermediateField fun x hx =>
    Subalgebra.inv_mem_of_algebraic _ (x := ⟨x, hx⟩)
      ((Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : θ.range)).algHom θ.range.val)
  exact ⟨A, f2, fun t => ⟨t, rfl⟩⟩
theorem algE : SphericalLevelStatements.EigenvalueAlgebraicity := by
  intro p _ E₀ T H _ _ _ _ θ h0 hf hθ
  obtain ⟨A, f3, h⟩ := exists_finite_intermediateField_range hf θ hθ
  have f4 : Module.Finite ℚ_[p] A := Module.Finite.trans E₀ A
  exact ⟨A.restrictScalars ℚ_[p], f4, h⟩
end FiniteCoefficientAlgebra
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ArithmeticGroupCohomology (localComponentGL)
namespace CongruenceLevelIdempotent
open SphericalLevelStatements WeightedShifting.LocalHeckeOperators
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem norm_p (w : Pl F) {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    (SymplecticTransfer.qv w)⁻¹ ^ Module.finrank ℚ F ≤ ‖(p : Fv F w)‖ := by
  have p0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h1 := NumberField.HeightOneSpectrum.embedding_mul_absNorm F w p0
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have h2 : Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) ≤ p ^ Module.finrank ℚ F := by
    refine Nat.le_of_dvd (pow_pos hp.pos _) ?_
    rw [← hN]
    refine map_dvd _ ?_
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization (I := Ideal.span {(p : 𝓞 F)}) (by simpa using hp.ne_zero)]
    exact finprod_mem_dvd _ (Ideal.hasFiniteMulSupport (by simpa using hp.ne_zero))
  have h3 : p ≤ Ideal.absNorm w.asIdeal := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
    rw [hN] at this
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 this
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hi] at h1 ⊢
    exact Nat.le_self_pow (by rintro rfl; simp at h1) p
  have e : NumberField.FinitePlace.embedding w (algebraMap (𝓞 F) F (p : 𝓞 F)) = (p : Fv F w) := by simp
  rw [e] at h1
  have h4 : ((Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ) ≤ SymplecticTransfer.qv w ^ Module.finrank ℚ F := by
    unfold SymplecticTransfer.qv
    exact_mod_cast h2.trans (Nat.pow_le_pow_left h3 _)
  have q0 : 0 < SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast hp.pos.trans_le h3
  rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos q0 _), ← h1]
  exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
def principalLevelAtPlaces (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) else SymplecticTransfer.IntegralGLSubgroup w (Fin n)
theorem isLev (S : Finset (Pl F)) (m : Pl F → ℕ) : IsLev (principalLevelAtPlaces n S m) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w hw => by_contra fun h => hw (if_neg h)⟩
  unfold principalLevelAtPlaces
  split_ifs
  · exact ⟨((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).1, fun g hg => ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 g).1 hg).1⟩
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem isGLLevel_prod_principalLevel (S : Finset (Pl F)) (m : Pl F → ℕ) : IntegralDuality.IsGeneralLinearLevel (prodGL (principalLevelAtPlaces n S m)) :=
  ⟨fun g hg => mem_prod.2 fun w => ((isLev S m).1 w).2 (mem_prod.1 hg w), _, isLev S m, le_rfl⟩
theorem exists_place_over_prime₂ {p : ℕ} (hp : p.Prime) : ∃ w : Pl F, w ∈ UnitaryTraceFormula.ovP F p := by
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := fun h => by
    rw [h, Ideal.absNorm_top] at hN
    exact absurd hN (Nat.one_lt_pow Module.finrank_pos.ne' hp.one_lt).ne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ this
  have hm := hle (Ideal.mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun h => by rw [h] at hm; exact hp.ne_zero (by simpa using hm)⟩, hm⟩
theorem neat_congruence_level (hC : IntegralDuality.CongruenceTorsionFree) {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} {m : Pl F → ℕ} (hS : UnitaryTraceFormula.ovP F p ⊆ S)
    (hm : ∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m)) := by
  intro g γ h hf
  obtain ⟨w, hw⟩ := exists_place_over_prime₂ (F := F) hp
  have h1 := mem_prod.1 h w
  rw [principalLevelAtPlaces, if_pos (show w ∈ S from hS hw)] at h1
  have h2 := ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  have h3 := hC F (Fin n) w p _ hp hw (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    refine le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) (hm w hw)) ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (norm_p w hp hw) 2)))
    ((localComponentGL w).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ F n).isOfFinOrder hf)
      simpa using this))
  have h4 : localComponentGL w (rationalToAdelicGL₅ F n γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  refine Units.ext (Matrix.ext fun i j => (algebraMap F (Fv F w)).injective ?_)
  have := congrArg (fun x : GL (Fin n) (Fv F w) => x.val i j) h4
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]
theorem spart {S : Finset (Pl F)} (m : Pl F → ℕ) (Λ : Type) [CommRing Λ] {e : GLa F n →* GLa F n}
    (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (hidem : ∀ g, e (e g) = e g)
    (hcomm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m)) (sphericalLevelOverRing Λ n S).K (cong n S m) e := by
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine mem_prod.2 fun w => ?_
    rw [he]; split_ifs
    · exact mem_prod.1 hk w
    · exact one_mem _
  · intro g
    show g ∈ prodGL _ ↔ _
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he, principalLevelAtPlaces]
    split_ifs with hw
    · simp
    · simp
  · intro γ
    rw [mem_prod]
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · rw [principalLevelAtPlaces, if_pos hw]; exact hγ w hw
      · exact one_mem _
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw, principalLevelAtPlaces, if_pos hw] at this
theorem e_loc {S : Finset (Pl F)} {e : GLa F n →* GLa F n}
    (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) {w : Pl F} (hw : w ∉ S) (g) : e (localToAdelicGL w g) = 1 :=
  gl_ext fun u => by
    rw [he, map_one]
    split_ifs with hu
    · exact cmp_loc_ne (fun h : u = w => hw (h ▸ hu)) g
    · rfl
end CongruenceLevelIdempotent
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ArithmeticGroupCohomology (localComponentGL)
namespace EigensystemOccurrenceProof
open SphericalLevelStatements WeightedShifting.LocalHeckeOperators CongruenceLevelIdempotent MvPolynomial
theorem ev_of {Λ σ H V : Type} [CommRing Λ] (f : Λ →+* ℂ) [AddCommGroup H] [Module (MvPolynomial σ Λ) H] [AddCommGroup V]
    [Module (MvPolynomial (MvPolynomial σ Λ) ℂ) V] (β : H →+ V)
    (act : ∀ (t : MvPolynomial σ Λ) y, β (t • y) = (X t : MvPolynomial (MvPolynomial σ Λ) ℂ) • β y)
    (sca : ∀ (c : Λ) y, β ((C c : MvPolynomial σ Λ) • y) = (C (f c) : MvPolynomial (MvPolynomial σ Λ) ℂ) • β y)
    (span : Submodule.span (MvPolynomial (MvPolynomial σ Λ) ℂ) (Set.range β) = ⊤) (θ : σ → ℂ) (x : V) (hx : x ≠ 0)
    (h : ∀ i, (X (X i) : MvPolynomial (MvPolynomial σ Λ) ℂ) • x = (C (θ i) : MvPolynomial (MvPolynomial σ Λ) ℂ) • x)
    (t : MvPolynomial σ Λ) (ht : ∀ y : H, t • y = 0) : eval₂ f θ t = 0 := by
  have key : ∀ r r' : MvPolynomial (MvPolynomial σ Λ) ℂ, (∀ y, r • β y = r' • β y) → r • x = r' • x := fun r r' hr => by
    have : x ∈ Submodule.span (MvPolynomial (MvPolynomial σ Λ) ℂ) (Set.range β) := span ▸ Submodule.mem_top
    clear hx h
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact hr y
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | smul a x _ hx => rw [smul_comm r, smul_comm r', hx]
  have all : ∀ s : MvPolynomial σ Λ, (X s : MvPolynomial (MvPolynomial σ Λ) ℂ) • x =
      (C (eval₂ f θ s) : MvPolynomial (MvPolynomial σ Λ) ℂ) • x := fun s => by
    induction s using MvPolynomial.induction_on with
    | C c => rw [eval₂_C]; exact key _ _ fun y => by rw [← act, sca]
    | add a b ha hb =>
      rw [eval₂_add, C_add, add_smul, ← ha, ← hb, ← add_smul]
      exact key _ _ fun y => by rw [← act, add_smul, add_smul, map_add, act, act]
    | mul_X a i ha =>
      rw [eval₂_mul, eval₂_X, C_mul, mul_smul, ← h, smul_comm, ← ha, ← mul_smul]
      exact key _ _ fun y => by rw [← act, mul_comm, mul_smul, mul_smul, act, act]
  have h0 := all t
  rw [key (X t) 0 fun y => by rw [← act, ht, map_zero, zero_smul], zero_smul] at h0
  by_contra hn
  apply hx
  have := congrArg ((C (eval₂ f θ t)⁻¹ : MvPolynomial (MvPolynomial σ Λ) ℂ) • ·) h0
  simp only [smul_zero, ← mul_smul, ← C_mul, inv_mul_cancel₀ hn, C_1, one_smul] at this
  exact this.symm
theorem map_dbl {Λ H G : Type} [CommRing Λ] (f : Λ →+* ℂ) [Group H] [Group G] (j : H →* G) (K : Subgroup H) (t : H)
    (hf : (MulAction.orbit K (t : H ⧸ K)).Finite) : MonoidAlgebra.mapRingHom G f (dbl Λ j K t) = dbl ℂ j K t := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp
theorem deg_le (F : Type) [Field F] [NumberField F] (n k : ℕ) (h : k ≤ cohomologyBottomDegree F n + lz F n) : k ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) := by
  unfold cohomologyBottomDegree lz at h
  generalize Fintype.card (AutomorphicRepresentationsGL.CP F) = d at *
  have h1 : n * (n - 1) / 2 + n ≤ n ^ 2 := by
    have : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at *; nlinarith
  have := Nat.mul_le_mul_left d h1
  rw [mul_add, mul_comm d (n ^ 2)] at this
  omega
theorem bc (Λ δ : Type) [CommRing Λ] [Algebra Λ ℂ] [Fintype δ] :
    IsBaseChange ℂ (LinearMap.pi fun _ : Unit => (Algebra.linearMap Λ ℂ).compLeft δ) :=
  (IsBaseChange.iff_of_equiv_comm (LinearEquiv.refl Λ (δ → Λ)) (LinearEquiv.funUnique Unit ℂ (δ → ℂ)).symm
    (LinearMap.ext fun _ => rfl)).1 (IsBaseChange.finitePow δ (IsBaseChange.linearMap Λ ℂ))
theorem eigBrOf : EigensystemOccurrenceOfInputs := by
  intro hB hA hF hP hG hS hC F _ _ p n P l S m y Λ _ _ a W hp hn hw hov hm hy hfl hcoh ha hW
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hP F n S
  obtain ⟨Wl, -, hWl⟩ := TensorEntries.first l
  have sp := spart (n := n) m Λ he hidem hcomm
  have g0 := hG F n _ hn (isGLLevel_prod_principalLevel S m) (neat_congruence_level hC hp hov hm)
  have g1 := hS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (rationalToAdelicGL₅ F n) _ _
    (cong n S m) e _ (((IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily).comap (cong n S m).subtype id fun _ _ => rfl) _ id
    sp Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) g0
  let L : Level ℂ (GLa F n) := Level.triv ℂ (prodGL (principalLevelAtPlaces n S m))
  obtain ⟨a', h1, h2⟩ := hB Λ (MvPolynomial (IxG n S) Λ) (GLq F n) (GLa F n) (l.δ → Λ) _ Unit (fun _ => l.δ → ℂ) (rationalToAdelicGL₅ F n) _ _
    (cong n S m) e _ _ a (matRep W) (fun _ => L) (fun _ => matRep Wl)
    (LinearMap.pi fun _ : Unit => (Algebra.linearMap Λ ℂ).compLeft l.δ) sp (hwa _ (isGLLevel_prod_principalLevel S m)) g1 hfl (bc Λ l.δ)
    inferInstance inferInstance (fun _ => rfl) (fun _ _ _ => rfl) (fun _ γ h v => by
      funext i
      show algebraMap Λ ℂ ((W γ *ᵥ v) i) = (((1 : ℂˣ)⁻¹ : ℂˣ) • (Wl γ.1 *ᵥ fun j => algebraMap Λ ℂ (v j))) i
      rw [inv_one, one_smul, hWl]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hW, Matrix.of_apply])
  have hJ : ∀ w ∉ S, principalLevelAtPlaces n S m w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w hw => if_neg hw
  obtain ⟨k, x, -, hk, hx, hev⟩ := hA F n l.a _ (matRep Wl) L S _ (a' ()) hn (SphericalHeckeSystem.isWt_of l Wl hWl)
    ⟨⟨_, isLev S m, rfl, hJ⟩, ⟨_, isLev S m, hJ, fun _ _ => rfl⟩⟩ P y hw fun w => ⟨hy.1 w, fun z h => by
      have h' := mem_prod.1 h w
      rw [cmp_loc, principalLevelAtPlaces] at h'
      show _ = (1 : ℂ) • _
      rw [one_smul]
      split_ifs at h' with hw
      · exact hy.2.1 w hw z h'
      · exact hy.2.2.1 w hw z h'⟩
  have hker : (sphericalLevelOverRing Λ n S).χ = 1 := rfl
  obtain ⟨β, hβ⟩ := h2 k
  refine ⟨k, deg_le F n k hk, ((hF Λ _ _ _ _ _ _ a (matRep W) _ _ _ g1 hker k).2.2 hcoh inferInstance inferInstance).1,
    ev_of (algebraMap Λ ℂ) (β ()) (hβ.act ()) (hβ.sca ()) (hβ.span ()) _ x hx fun i => ?_⟩
  have hf := orb_fin i.1.1 _ (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne (N := n) i.1.1 i.2.1 i.2.2)
  refine hev (X (X i)) i.1.1 _ _ ?_ (hy.2.2.2 i)
  have h3 := h1 () (X i) _ (ha i) fun g hg => by
    erw [dbl_map _ _ _ hf] at hg
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by simpa [MonoidAlgebra.mapDomain] using hg))
    exact e_loc he i.1.2.1 z
  erw [map_dbl _ _ _ _ hf, dbl_map _ _ _ hf] at h3
  exact h3
end EigensystemOccurrenceProof
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EigensystemFinalAssembly
open SphericalLevelStatements MvPolynomial
theorem ev_zero {Λ σ : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [Algebra Λ (Ql p)] (ι : Ql p ≃+* ℂ) (θ : σ → ℂ)
    (t : MvPolynomial σ Λ) (h : eval₂ (ι.toRingHom.comp (algebraMap Λ (Ql p))) θ t = 0) :
    aeval (fun x => ι.symm (θ x)) t = 0 := by
  apply ι.injective
  rw [map_zero, ← h, aeval_def]
  have := eval₂_comp_left ι.toRingHom (algebraMap Λ (Ql p)) (fun x => ι.symm (θ x)) t
  refine this.trans ?_
  congr 1
  funext x
  simp
theorem flat_complex_over_field (K : Type) [Field K] [Algebra K ℂ] : Module.Flat K ℂ := inferInstance
theorem final : Final := by
  intro hW hV hA hE hD hO hF hI hC F _ _ p _ ι n P wt S hn hw hS hov hs
  have hp : p.Prime := Fact.out
  obtain ⟨l, rfl, ⟨E₀, W₀, hE₀, hW₀⟩, c₀, hc₀⟩ := hW F p ι n wt hn fun τ => (hw τ).1
  obtain ⟨m₃, y, hy₃⟩ := hV F n P S hn hs
  obtain ⟨m₁, hm₁, hsym⟩ : ∃ m₁ : Pl F → ℕ, (∀ w, m₃ w ≤ m₁ w) ∧ ∀ w, m₁ (cP w) = m₁ w :=
    ⟨fun w => max (m₃ w) (m₃ (cP w)), fun w => le_max_left _ _, fun w => by
      show max (m₃ (cP w)) (m₃ (cP (cP w))) = max (m₃ w) (m₃ (cP w))
      rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]
      exact max_comm _ _⟩
  have hy : ∀ m : Pl F → ℕ, (∀ w, m₁ w ≤ m w) → Vec S P m y := fun m hm => hy₃ m fun w => (hm₁ w).trans (hm w)
  have d1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have vec : ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₁ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
      c₀ + 2 + S.sup m₁ ≤ k → Vec S P m y ∧ ∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w := fun k m h1 h2 hk =>
    ⟨hy m fun w => by
      by_cases h : w ∈ UnitaryTraceFormula.ovP F p
      · have a1 : m₁ w ≤ S.sup m₁ := Finset.le_sup (hov h)
        have a2 := h2 w h
        have a3 := Nat.mul_le_mul_left k d1
        omega
      · exact (h1 w h).ge, fun w h => le_trans (Nat.mul_le_mul_right _ (by omega)) (h2 w h)⟩
  let md : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then (c₀ + 2 + S.sup m₁) * Module.finrank ℚ F else m₁ w
  have md1 : ∀ w ∉ UnitaryTraceFormula.ovP F p, md w = m₁ w := fun w h => if_neg h
  have md2 : ∀ w ∈ UnitaryTraceFormula.ovP F p, (c₀ + 2 + S.sup m₁) * Module.finrank ℚ F ≤ md w := fun w h => (if_pos h).ge
  have core : ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₁ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
      c₀ + 2 + S.sup m₁ ≤ k → ∀ a : (sphericalLevelOverRing (Ol p) n S).Act (MvPolynomial (IxG n S) (Ol p)), IsSphericalActionOverRing a →
      ∃ W : cong n S m →* Matrix l.δ l.δ (Ol p), (∀ γ i j, (W γ - 1) i j ∈ Ideal.span {(p : Ol p) ^ (k - c₀)}) ∧
        ∃ j ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ (c : Ol p) (t : MvPolynomial (IxG n S) (Ol p)),
        (∀ x : coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp (cong n S m).subtype) j, ∃ x', t • x = algebraMap (Ol p) _ c • x') →
        ∃ o : Ol p, WeightedShifting.thP p ι n S P t = (c : Ql p) * (o : Ql p) := fun k m h1 h2 hk a ha => by
    obtain ⟨W, w1, w2⟩ := hc₀ k S m hov h2 (by omega)
    obtain ⟨v1, v2⟩ := vec k m h1 h2 hk
    let _ : Algebra (Ol p) ℂ := (toC ι).toAlgebra
    obtain ⟨j, hj, f1, f2⟩ := hE F p n P l S m y (Ol p) a W hp hn hw hov v2 v1 (ComplexBaseChangeFlat.flat_C ι) (hC.1 _) ha w1
    exact ⟨W, w2, j, hj, fun c t ht => hO p _ _ (WeightedShifting.thP p ι n S P) c t f1 (fun s hs => ev_zero ι (thC S P) s (f2 s hs)) ht⟩
  refine ⟨n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F), c₀ + 2 + S.sup m₁, m₁, le_rfl, hsym, fun k m h1 h2 a ha I hK t ht => ?_, ?_⟩
  · by_cases hk : c₀ + 2 + S.sup m₁ ≤ k
    · obtain ⟨W, w2, j, hj, h⟩ := core k m h1 h2 hk a ha
      obtain ⟨o, ho⟩ := h ((p : Ol p) ^ (k - c₀)) (t ^ (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1))
        (hD hI (Ol p) _ _ _ l.δ _ a _ (p : Ol p) W (k - c₀) k _ t (Nat.cast_ne_zero.2 hp.ne_zero) (Nat.sub_le _ _) w2
          (fun j hj => hK j hj t ht) j hj)
      refine ⟨(p : Ol p) ^ (2 + S.sup m₁) * o, ?_⟩
      rw [← map_pow, ho, show k - c₀ = k - (c₀ + 2 + S.sup m₁) + (2 + S.sup m₁) by omega, pow_add]
      push_cast
      ring
    · obtain ⟨W, -, j, -, h⟩ := core _ md md1 md2 le_rfl a ha
      obtain ⟨o, ho⟩ := h 1 (t ^ (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) fun x => ⟨_, by rw [map_one, one_smul]⟩
      refine ⟨o, ?_⟩
      rw [← map_pow, ho, show k - (c₀ + 2 + S.sup m₁) = 0 by omega]
      simp
  · obtain ⟨v1, v2⟩ := vec _ md md1 md2 le_rfl
    obtain ⟨a, ha⟩ := hA F E₀ n S
    let _ : Algebra E₀ ℂ := (ι.toRingHom.comp (algebraMap E₀ (Ql p))).toAlgebra
    obtain ⟨j, -, f1, f2⟩ := hE F p n P l S md y E₀ a (W₀.comp (cong n S md).subtype) hp hn hw hov v2 v1 (flat_complex_over_field _)
      (hC.2 _) ha fun γ i j => hW₀ γ.1 i j
    obtain ⟨E', e1, e2⟩ := hF p E₀ _ _ (aeval fun x => ι.symm (thC S P x)) hE₀ f1 fun s hs => ev_zero ι (thC S P) s (f2 s hs)
    refine ⟨E', e1, fun x => ?_⟩
    have := e2 (X x)
    rw [aeval_X] at this
    rw [WeightedShifting.thP, aeval_X]
    exact this
end EigensystemFinalAssembly
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalPolynomialWeightStatements
def EmbeddingPrincipalCongruence : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (t : F →+* Ql p) (n k : ℕ)
  (S : Finset (Pl F)) (m : Pl F → ℕ), UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∀ γ ∈ cong n S m, ∀ i j, ∃ x : Ol p, (x : Ql p) = t (γ.val i j) ∧
    x - (1 : Matrix (Fin n) (Fin n) (Ol p)) i j ∈ Ideal.span {(p : Ol p) ^ k}
def PolyP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n d : ℕ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ),
  DefiniteUnitaryGroup.IsHighestWeightRep a ξ → ∃ c : ℕ, ∀ k, c ≤ k → ∀ A : GL (Fin n) (Ql p),
    (∀ i j, ∃ x : Ol p, (x : Ql p) = A.val i j ∧ x - (1 : Matrix (Fin n) (Fin n) (Ol p)) i j ∈ Ideal.span {(p : Ol p) ^ k}) →
    ∀ a b, ∃ y : Ol p, (y : Ql p) = ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom A) a b) ∧
      y - (1 : Matrix (Fin d) (Fin d) (Ol p)) a b ∈ Ideal.span {(p : Ol p) ^ (k - c)}
def HighestWeightExistence : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (a : Fin n → ℤ), 0 < n → Antitone a → ∃ (d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ
end LocalPolynomialWeightStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HighestWeightExistenceProof
theorem highestWeightExistence_holds : LocalPolynomialWeightStatements.HighestWeightExistence := by
  intro F _ _ n a hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l', hl'⟩ := UnitaryTraceFormula.fR0.2 F (UnitaryTraceFormula.StandardMatrixAlgebra F (m + 1)) (m + 1) (UnitaryTraceFormula.A0 F m) (Nat.succ_pos m) (fun _ => a) (fun _ => ha)
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  let i : AutomorphicRepresentationsGL.CP F := ⟨w, IsTotallyComplex.isComplex w⟩
  refine ⟨l'.d i, l'.ξ i, ?_⟩
  have h := l'.hw i
  have e : l'.a (AutomorphicRepresentationsGL.coE i) = a := congrFun hl' i
  exact e ▸ h
end HighestWeightExistenceProof
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem embeddingPrincipalCongruence_holds : AutomorphicCohomology.LocalPolynomialWeightStatements.EmbeddingPrincipalCongruence := by
  intro F _ _ p _ t n k S m hS hm γ hγ i j
  obtain ⟨pl, ext, -, c2, c3, c4⟩ := (DefiniteUnitaryGroup.tEmb F).1 p
  have hw : pl t ∈ UnitaryTraceFormula.ovP F p := (c4 (pl t)).2 ⟨t, rfl⟩
  have hγw := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hγ (pl t)) (hS hw)
  rw [Subgroup.mem_comap, AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃] at hγw
  have key := AutomorphicCohomology.RamificationPadicEstimate.ext_le (pl t) p hw (ext t) (c3 t) k (m (pl t)) (hm _ hw) _ (hγw.2 i j)
  refine AutomorphicCohomology.RamificationPadicEstimate.exists_integral_congr_of_norm_sub_le p _ _ k ?_
  have key' : ‖ext t (algebraMap F (Fv F (pl t)) (γ.val i j) - (1 : Matrix (Fin n) (Fin n) (Fv F (pl t))) i j)‖
      ≤ ‖(p : Ql p)‖ ^ k := key
  rw [map_sub, c2] at key'
  by_cases h : i = j
  · subst h; simpa using key'
  · simpa [Matrix.one_apply_ne h] using key'

end AutomorphicCohomology

end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ClearingPadicDenominators

theorem mem_padicIntegers_iff_norm_le {p : ℕ} [Fact p.Prime] (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem norm_p (p : ℕ) [Fact p.Prime] : ‖(p : Ql p)‖ = 1 / (p : ℝ) := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  push_cast; rfl

theorem eval_sub_mem {R σ : Type} [CommRing R] (I : Ideal R) (Q : MvPolynomial σ R) (x y : σ → R)
    (h : ∀ s, x s - y s ∈ I) : MvPolynomial.eval x Q - MvPolynomial.eval y Q ∈ I := by
  rw [← Ideal.Quotient.eq]
  have hxy : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ y := by
    funext s; exact Ideal.Quotient.eq.mpr (h s)
  simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hxy]

theorem det_sub_mem {R : Type} [CommRing R] {n : ℕ} (I : Ideal R) (M M' : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, M i j - M' i j ∈ I) : M.det - M'.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.mpr (h i j)

theorem clear_one {p : ℕ} [Fact p.Prime] {σ : Type} (F : MvPolynomial σ (Ql p)) (c0 : ℕ)
    (h : ∀ s, ‖MvPolynomial.coeff s F‖ ≤ (p : ℝ) ^ c0) :
    ∃ Q : MvPolynomial σ (Ol p), MvPolynomial.map (Ol p).subtype Q = MvPolynomial.C ((p : Ql p) ^ c0) * F := by
  have hmem : MvPolynomial.C ((p : Ql p) ^ c0) * F ∈ Set.range (MvPolynomial.map (Ol p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨s, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    rw [MvPolynomial.coeff_C_mul]
    refine ⟨⟨_, (mem_padicIntegers_iff_norm_le _).mpr ?_⟩, rfl⟩
    show ‖(p : Ql p) ^ c0 * MvPolynomial.coeff s F‖ ≤ 1
    rw [norm_mul, norm_pow, norm_p]
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc (1 / (p : ℝ)) ^ c0 * ‖MvPolynomial.coeff s F‖ ≤ (1 / (p : ℝ)) ^ c0 * (p : ℝ) ^ c0 := by
          gcongr; exact h s
      _ = 1 := by rw [← mul_pow, one_div_mul_cancel hp.ne', one_pow]
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem clear_fam {p : ℕ} [Fact p.Prime] {σ κ : Type} [Fintype κ] (F : κ → MvPolynomial σ (Ql p)) :
    ∃ c0 : ℕ, ∃ Q : κ → MvPolynomial σ (Ol p),
      ∀ i, MvPolynomial.map (Ol p).subtype (Q i) = MvPolynomial.C ((p : Ql p) ^ c0) * F i := by
  set M : ℝ := ∑ i, ∑ s ∈ (F i).support, ‖MvPolynomial.coeff s (F i)‖ with hMdef
  have h0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hM : ∀ i s, ‖MvPolynomial.coeff s (F i)‖ ≤ M := by
    intro i s
    by_cases hs : s ∈ (F i).support
    · calc ‖MvPolynomial.coeff s (F i)‖ ≤ ∑ s ∈ (F i).support, ‖MvPolynomial.coeff s (F i)‖ :=
            Finset.single_le_sum (f := fun s => ‖MvPolynomial.coeff s (F i)‖) (fun _ _ => norm_nonneg _) hs
        _ ≤ M := Finset.single_le_sum (f := fun i => ∑ s ∈ (F i).support, ‖MvPolynomial.coeff s (F i)‖)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hs, norm_zero]; exact h0
  have hc : M ≤ (p : ℝ) ^ (⌈M⌉₊) := by
    calc M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      _ ≤ (p : ℝ) ^ ⌈M⌉₊ := by exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  choose Q hQ using fun i => clear_one (F i) ⌈M⌉₊ (fun s => (hM i s).trans hc)
  exact ⟨_, Q, hQ⟩

end ClearingPadicDenominators
end AutomorphicCohomology

end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalEigenvalueStatements
abbrev levelTopAtPlaces (Λ : Type) [CommRing Λ] {F : Fld} [NumberField F] (n : ℕ) (S : Finset (Pl F))
    (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) : Level Λ (GLa F n) :=
  Level.triv Λ (prodGL fun w => if w ∈ S then ⊤ else J w)
def LocalEigenvaluesOccurInCohomology : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p n : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (l : GeneralLinearWeight F n)
  (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (m : Pl F → ℕ) (y : ∀ w, (P.loc w).Y)
  (Λ T : Type) [CommRing Λ] [Algebra Λ ℂ] [CommRing T] [Algebra Λ T]
  (a : (levelTopAtPlaces Λ n S J).Act T) (W : cong n S m →* Matrix l.δ l.δ Λ), p.Prime → 0 < n → P.Wt l.a → IsLev J →
  UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w) → (∀ w, y w ≠ 0) →
  (∀ w ∈ S, ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w), (P.loc w).π z (y w) = y w) → (∀ w ∉ S, ∀ z ∈ J w, (P.loc w).π z (y w) = y w) →
  Module.Flat Λ ℂ → IntegralDuality.Coh Λ → (∀ γ i j, algebraMap Λ ℂ (W γ i j) = SphericalLevelStatements.weightEntry l γ.1 i j) →
  ∃ j ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F),
    Module.Finite Λ (RestrictScalars Λ T (coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp (cong n S m).subtype) j)) ∧
    ∀ (X : Type) (s : X → T) (pl : X → Pl F) (z : ∀ x, MonoidAlgebra ℤ (GL (Fin n) (Fv F (pl x)))) (θ : X → ℂ),
      (∀ x, pl x ∉ S ∧ a.op (s x) - MonoidAlgebra.mapDomain (localToAdelicGL (pl x))
          (MonoidAlgebra.mapRingHom _ (Int.castRingHom Λ) (z x)) ∈ (levelTopAtPlaces Λ n S J).ideal ∧
        (P.loc (pl x)).π.asAlgebraHom (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ) (z x)) (y (pl x)) = θ x • y (pl x)) →
      ∀ Q : MvPolynomial X Λ, (∀ h : coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp (cong n S m).subtype) j,
        MvPolynomial.aeval s Q • h = 0) → MvPolynomial.eval₂ (algebraMap Λ ℂ) θ Q = 0
def LocalEigenvalueOccurrenceOfInputs : Prop := CharZeroLiftStatements.Bridge → A2i → IntegralDuality.FinTop → IntegralDuality.PartGL → IntegralDuality.GeneralLinearGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.CongruenceTorsionFree → LocalEigenvaluesOccurInCohomology
def ActDesc : Prop := ∀ (Λ Λ' 𝒢 T X : Type) [CommRing Λ] [CommRing Λ'] [CharZero Λ'] [Group 𝒢] [CommRing T] [Algebra Λ' T]
  (K : Subgroup 𝒢) (a : (Level.triv Λ' K).Act T) (s : X → T) (z : X → MonoidAlgebra ℤ 𝒢),
  (∀ x, a.op (s x) - MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ') (z x) ∈ (Level.triv Λ' K).ideal) →
  ∃ b : (Level.triv Λ K).Act (MvPolynomial X Λ), ∀ x,
    b.op (MvPolynomial.X x) - MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z x) ∈ (Level.triv Λ K).ideal
def FinalJ : Prop := SphericalLevelStatements.IntegralWeightModelExists → LocalEigenvaluesOccurInCohomology → ActDesc → SphericalLevelStatements.Devis → SphericalLevelStatements.AlgO → SphericalLevelStatements.EigenvalueAlgebraicity → CohIso → IntegralDuality.ValuationNoetherianCoherent → EigPiJ
theorem asm (h0 : CharZeroLiftStatements.BridgeOf) (h1 : SphericalLevelStatements.IntegralWeightModelExists) (h4 : LocalEigenvalueOccurrenceOfInputs) (h3 : ActDesc) (h5 : SphericalLevelStatements.Devis)
    (h6 : SphericalLevelStatements.AlgO) (h7 : SphericalLevelStatements.EigenvalueAlgebraicity) (h : FinalJ) : EigPiJOf :=
  fun a c b f s pg g pl nt cv => h h1 (h4 (h0 b s c) a f pg g pl nt) h3 h5 h6 h7 c cv
end LocalEigenvalueStatements
end AutomorphicCohomology
end
end
