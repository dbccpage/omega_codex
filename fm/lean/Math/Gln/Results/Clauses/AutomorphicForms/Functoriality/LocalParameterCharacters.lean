import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.InfinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem characterAt_pt (x : Pt) (A : Isob x.k) (σ : GQ) (c : SU2) : characterAt A x.P σ c = character x (finiteParameter x A) σ c.val := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  subst e
  exact dif_pos m

theorem character_add (x : Pt) (φ ψ : WeilDeligneTheory.Par x) (σ : GQ) (c : LocalLanglandsTheory.Mat 2) : character x (φ + ψ) σ c = character x φ σ c + character x ψ σ c :=
  (congrArg _ (Multiset.map_add ..)).trans (Multiset.sum_add ..)

theorem character_shift (x : Pt) (φ : WeilDeligneTheory.Par x) (y : ℝ) (σ : GQ) (c : LocalLanglandsTheory.Mat 2) : character x (shift (l := locOf x) y φ) σ c = nrm x.k x.P y σ * character x φ σ c := by
  refine (congrArg _ ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))).trans Multiset.sum_map_mul_left
  show a.1.1.1 σ * nrm x.k x.P (a.2 + y : ℝ) σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c).trace = _
  rw [ofReal_add, nrm_add weil x, Pi.mul_apply]
  ring

theorem character_bounded (x : Pt) {φ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.2 = 0) (σ : GQ) (c : SU2) : character x φ σ c.val = boundedParameterCharacter x φ σ c :=
  congrArg _ (Multiset.map_congr rfl fun a ha => by simp [h a ha, nrm])

theorem recF_twist (x : Pt) (A : Isob x.k) (y : ℝ) : finiteParameter x (A.map (normTwist y)) = shift (l := locOf x) y (finiteParameter x A) :=
  (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ π.rk x π.f).2.2.1 y) (Multiset.map_bind ..).symm)

theorem character_eq (x : Pt) (φ : WeilDeligneTheory.Par x) {c : SU2} {t : ℂˣ} (n : ‖(t : ℂ)‖ = 1) (d : Diag c t) (g : GQ) : character x φ g c.val = WeilDeligneTheory.Z x φ t g := by
  rw [Z_apply, character]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  rw [GlobalCorrespondence₂.tr_sym _ d, ← inv_eq_conj n, TwistedIrreducibleInvariant, WeilDeligneTheory.sg, Units.val_inv_eq_inv_val]
  rfl

variable {k : Fld} [NumberField k] (A B : Isob k)

theorem characterAt_ptV (v : AutomorphicTensorProduct.Pl k) (σ : GQ) (c : SU2) : characterAt A (ptV k v).P σ c = character (ptV k v) (finiteParameter (ptV k v) A) σ c.val :=
  characterAt_pt (ptV k v) A σ c

section
variable (P : Ideal (𝓞 Qb)) (σ : GQ) (c : SU2) (τ : k →+* ℂ) (u : ℂˣ) (y : ℝ)

theorem characterAt_zero : characterAt (0 : Isob k) P σ c = 0 := by
  rw [characterAt]
  split_ifs <;> rfl
theorem characterAt_add : characterAt (A + B) P σ c = characterAt A P σ c + characterAt B P σ c := by
  simp only [characterAt]
  split_ifs
  · exact (congrArg (character _ · σ _) (Multiset.add_bind ..)).trans (character_add ..)
  · exact (add_zero _).symm
theorem characterAt_twist : characterAt (A.map (normTwist y)) P σ c = nrm k P y σ * characterAt A P σ c := by
  simp only [characterAt]
  split_ifs with h
  · exact (congrArg (character _ · σ _) (recF_twist (ptP k inferInstance P h) A y)).trans (character_shift ..)
  · exact (mul_zero _).symm
variable {A} in
theorem characterAt_tempered (h : TemperedFin A) : characterAt A P σ c = finiteParameterCharacter A P σ c := by
  rw [characterAt, finiteParameterCharacter]
  split_ifs with m
  · exact character_bounded _ (h P m) σ c
  · rfl

theorem trC_zero : characterOnComplexUnits (0 : Isob k) τ u = 0 := rfl
theorem trC_add : characterOnComplexUnits (A + B) τ u = characterOnComplexUnits A τ u + characterOnComplexUnits B τ u := by
  simp only [characterOnComplexUnits, BaseChangeAndInduction.pE, Multiset.add_bind, Multiset.map_add, Multiset.sum_add]
theorem norm_ne : ((‖(u : ℂ)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 u.ne_zero)
theorem trC_normTwist : characterOnComplexUnits (A.map (normTwist y)) τ u = (‖(u : ℂ)‖ : ℂ) ^ (2 * y : ℂ) * characterOnComplexUnits A τ u := by
  rw [characterOnComplexUnits, Transfer.pE_map_normTwist, Multiset.map_map, characterOnComplexUnits, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, chC, mul_add, cpow_add _ _ (norm_ne u)]
  ring

theorem trR_zero : characterOnNontrivialCoset (0 : Isob k) τ u = 0 := by
  rw [characterOnNontrivialCoset]
  split_ifs <;> rfl
theorem trR_add : characterOnNontrivialCoset (A + B) τ u = characterOnNontrivialCoset A τ u + characterOnNontrivialCoset B τ u := by
  simp only [characterOnNontrivialCoset, realParameter, Multiset.add_bind, Multiset.map_add, Multiset.sum_add]
  split_ifs
  · rfl
  · exact (add_zero _).symm
theorem trR_normTwist : characterOnNontrivialCoset (A.map (normTwist y)) τ u = (‖(u : ℂ)‖ : ℂ) ^ (2 * y : ℂ) * characterOnNontrivialCoset A τ u := by
  rw [characterOnNontrivialCoset, characterOnNontrivialCoset]
  split_ifs
  · rw [(Grand.shift_twist A y).2.1, Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    obtain ⟨a | a, b⟩ := a
    · simp only [Function.comp, Sum.elim_inl, ofReal_add, mul_add, cpow_add _ _ (norm_ne u)]
      ring
    · exact (mul_zero _).symm
  · exact (mul_zero _).symm

variable {ι : Type} (S : Finset ι) (Y : ι → Isob k)
theorem characterAt_sum : characterAt (∑ i ∈ S, Y i) P σ c = ∑ i ∈ S, characterAt (Y i) P σ c :=
  map_sum (⟨⟨fun A => characterAt A P σ c, characterAt_zero P σ c⟩, fun A B => characterAt_add A B P σ c⟩ : Isob k →+ ℂ) Y S
theorem trC_sum : characterOnComplexUnits (∑ i ∈ S, Y i) τ u = ∑ i ∈ S, characterOnComplexUnits (Y i) τ u :=
  map_sum (⟨⟨fun A => characterOnComplexUnits A τ u, trC_zero τ u⟩, fun A B => trC_add A B τ u⟩ : Isob k →+ ℂ) Y S
theorem trR_sum : characterOnNontrivialCoset (∑ i ∈ S, Y i) τ u = ∑ i ∈ S, characterOnNontrivialCoset (Y i) τ u :=
  map_sum (⟨⟨fun A => characterOnNontrivialCoset A τ u, trR_zero τ u⟩, fun A B => trR_add A B τ u⟩ : Isob k →+ ℂ) Y S
theorem rank_twist (z : ℂ) : AutomorphicTensorProduct.rank (A.map (normTwist z)) = AutomorphicTensorProduct.rank A := congrArg Multiset.sum (Multiset.map_map ..)
theorem rank_sum : AutomorphicTensorProduct.rank (∑ i ∈ S, Y i) = ∑ i ∈ S, AutomorphicTensorProduct.rank (Y i) := map_sum (Transfer.Inf.hom fun π : AutomorphicTensorProduct.CF k => π.rk) Y S
end

open LocalLanglandsTheory.Inf in
theorem characters : Characters := by
  refine ⟨fun x φ ψ h => Transfer.Finite.ext_circle fun t n g hg => ?_, fun k _ A B => ⟨fun w h => ?_, fun w h h' => Arch.parR_ext _ _ ?_ fun s => ?_⟩⟩
  · obtain ⟨c, d⟩ := exists_diag n
    rw [← character_eq x φ n d, ← character_eq x ψ n d, h g hg]
  · rw [← pE_complex_eq_recC₂, ← pE_complex_eq_recC₂]
    exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => congrFun h u
  · rw [← pE_real_eq_resRC_recR₂, ← pE_real_eq_resRC_recR₂]
    exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => congrFun h u
  · obtain ⟨f, -, hf, -⟩ := ray 1
    rw [← characterOnNontrivialCoset_eq _ w _ s (hf s), ← characterOnNontrivialCoset_eq _ w _ s (hf s), h']

theorem eq_of_recF {A B : Isob k} (h : ∀ᶠ v in cofinite, finiteParameter (ptV k v) A = finiteParameter (ptV k v) B) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B ?_
  filter_upwards [h, Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae B] with v e a b
  rw [← a.2, ← b.2, e]

theorem eq_of_characterAt {A B : Isob k} (h : ∀ v, ∀ σ ∈ (ptV k v).W, ∀ c, characterAt A (ptV k v).P σ c = characterAt B (ptV k v).P σ c) : A = B :=
  eq_of_recF (.of_forall fun v => characters.1 _ _ _ fun σ s c => (characterAt_ptV A v σ c).symm.trans ((h v σ s c).trans (characterAt_ptV B v σ c)))

end MainClauses.ArithmeticGeometry.FunctorialOperations
