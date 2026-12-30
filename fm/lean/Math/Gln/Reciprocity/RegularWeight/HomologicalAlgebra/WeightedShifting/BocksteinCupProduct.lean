import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BocksteinCupClass
open GeometricSumRoot ReductionKernelSection₂

variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

theorem kill (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {p k d : ℕ} (F : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) : (p ^ k) • F = 0 :=
  ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → quotientByPow S p k) fun g => funext fun i => by
    show (p ^ k) • (ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) F g i) = 0
    rw [nsmul_eq_mul, cast_zero, zero_mul]

theorem mod_smul (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {p k d : ℕ} (m : ℕ) (F : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) :
    (m : T) • F = ((m % p ^ k : ℕ) : T) • F := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  conv_lhs => rw [← Nat.div_add_mod m (p ^ k), add_nsmul, mul_nsmul', kill, zero_add]

def phi (T : Type) [CommRing T] (p k : ℕ) (c : ZMod (p ^ k)) : T := (c.val : T)

theorem via (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) {p k d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S) (hp : p.Prime) (hk : 0 < k) :
    Via (phi T p k) (coefficientModule a (wRep p k d W) ι).V := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  refine ⟨fun x => ?_, fun c c' x => ⟨?_, ?_⟩⟩
  · show ((ZMod.val (1 : ZMod (p ^ k)) : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) = x
    rw [ZMod.val_one, Nat.cast_one, one_smul]
  · show (((c + c').val : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) = ((c.val : ℕ) : T) • x + ((c'.val : ℕ) : T) • x
    rw [ZMod.val_add, ← mod_smul, Nat.cast_add, add_smul]
  · show (((c * c').val : ℕ) : T) • (x : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) = ((c.val : ℕ) : T) • ((c'.val : ℕ) : T) • x
    rw [ZMod.val_mul, ← mod_smul, Nat.cast_mul, mul_smul]

variable {p k d : ℕ}

theorem alpha_ex (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : p.Prime) (hk : 0 < k)
    (W : Γ →* Matrix (Fin d) (Fin d) S) (lam : Γ →* Multiplicative (ZMod (p ^ k))) (n : ℕ) :
    ∃ α : coefficientCohomology a (wRep p k d W) ι n →+ coefficientCohomology a (wRep p k d W) ι (1 + n),
      IsCupProductAlong (MonoidHom.id Γ) (coefficientModule a (wRep p k d W) ι) (coefficientModule a (wRep p k d W) ι)
        1 n (lamCupV _ p k lam) α := by
  set M := coefficientModule a (wRep p k d W) ι
  have hv := via a ι W hp hk
  let _ : Module (ZMod (p ^ k)) M.V := CoboundaryScalarChange.moduleViaScalars (phi T p k) hv
  have hs : ∀ (c : ZMod (p ^ k)) (x : M.V), c • x = phi T p k c • x := fun _ _ => rfl
  let s : MonomialExpansionRep.StrictMonoIndex 1 1 := ⟨fun _ => 0, fun i j h => (lt_irrefl j (by rwa [Subsingleton.elim i j] at h)).elim⟩
  let y : Γ → Fin 1 → ZMod (p ^ k) := fun γ _ => Multiplicative.toAdd (lam γ)
  have hy : ∀ g h, y (g * h) = y g + y h := fun g h => funext fun _ => by simp [y]
  let C : ((Fin n → Γ) → M.V) →ₗ[T] ((Fin (1 + n) → Γ) → M.V) :=
    { toFun := fun z => LerayCupMonomialCochain.cupWithMonomial₂ (Rep.of (CoboundaryScalarChange.repChangeScalars (phi T p k) M hs)) s (MonoidHom.id Γ) y z
      map_add' := fun z w => by
        funext γ
        show phi T p k _ • M.ρ _ (z _ + w _) = phi T p k _ • M.ρ _ (z _) + phi T p k _ • M.ρ _ (w _)
        rw [map_add, smul_add]
      map_smul' := fun t z => by
        funext γ
        show phi T p k _ • M.ρ _ (t • z _) = t • (phi T p k _ • M.ρ _ (z _))
        rw [map_smul, smul_comm] }
  obtain ⟨α, hα, -⟩ := CocycleClassDescent.exists_desc C
    (fun z hz => (CoboundaryScalarChange.isCocycle_res_iff_repChangeScalars (phi T p k) M hs (MonoidHom.id Γ) _ _).2
      (CupProductInjectivity.isCocycle_cupWithMonomial₂ (Rep.of (CoboundaryScalarChange.repChangeScalars (phi T p k) M hs)) s (MonoidHom.id Γ) y hy z
        ((CoboundaryScalarChange.isCocycle_iff_repChangeScalars (phi T p k) M hs n z).1 hz)))
    (fun z hz => (CoboundaryScalarChange.cob_res (phi T p k) M hs (MonoidHom.id Γ) _ _).2
      (CupProductInjectivity.cup_cob (Rep.of (CoboundaryScalarChange.repChangeScalars (phi T p k) M hs)) s (MonoidHom.id Γ) y hy z
        ((CoboundaryScalarChange.cob_q (phi T p k) M hs n z).1 hz)))
  refine ⟨α.toAddMonoidHom, fun z => ?_⟩
  obtain ⟨z', h1, h2⟩ := hα z
  refine ⟨z', fun γ => ?_, h2⟩
  rw [h1]
  show phi T p k (mono y s.1 (fun j => γ (Fin.castAdd n j))) • M.ρ (headProd γ 1)
      ((iCocycles M n z : (Fin n → Γ) → M.V) fun i => γ (Fin.natAdd 1 i)) = _
  simp only [lamCupV, mono, Fin.prod_univ_one, phi, y, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply,
    Nat.cast_smul_eq_nsmul]
  rfl

end BocksteinCupClass
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupProductIdealAction

theorem ideal_map {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (K : Subgroup 𝒢) (j : H →* 𝒢)
    (t : MonoidAlgebra S H) (ht : t ∈ (ArithmeticGroupCohomology.Level.triv S (K.comap j)).ideal) :
    MonoidAlgebra.mapDomain j t ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal := by
  have e : ∀ x : MonoidAlgebra S H, MonoidAlgebra.mapDomain j x = MonoidAlgebra.mapDomainRingHom S j x := fun _ => rfl
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [e, map_sub]
    apply Ideal.subset_span
    refine ⟨⟨j k.1, k.2⟩, ?_⟩
    simp [ArithmeticGroupCohomology.Level.triv, ← e, MonoidAlgebra.mapDomain_single]
    rfl
  | zero => rw [e, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [e, map_add, ← e, ← e]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, e, map_mul, ← e, ← e]; exact Ideal.mul_mem_left _ _ hx

theorem cup_smul {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) (p k : ℕ)
    (lam : Γ →* Multiplicative (ZMod (p ^ k))) (n : ℕ)
    (lc : groupCohomology M n →+ groupCohomology M (1 + n))
    (h : IsCupProductAlong (MonoidHom.id Γ) M M 1 n (lamCupV M p k lam) lc) (c : T) (w : groupCohomology M n) :
    lc (c • w) = c • lc w := by
  obtain ⟨z, rfl⟩ : ∃ z, groupCohomology.π _ n z = w :=
    groupCohomology_induction_on (C := fun x => ∃ z, groupCohomology.π _ n z = x) w fun z => ⟨z, rfl⟩
  obtain ⟨z', hz', hlz⟩ := h z
  obtain ⟨zc', hzc', hlzc⟩ := h (c • z)
  have hz : zc' = c • z' := by
    apply (ModuleCat.mono_iff_injective (iCocycles M (1 + n))).1 inferInstance
    funext γ
    have h1 := hzc' γ
    have h2 := hz' γ
    erw [map_smul] at h1
    erw [map_smul, Pi.smul_apply, h1, h2]
    simp only [lamCupV, MonoidHom.id_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, Pi.smul_apply, map_smul]
    rw [smul_comm]
  rw [← map_smul, hlzc, hlz, ← map_smul, hz]

end CupProductIdealAction
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FiltrationQuotientMaps
open SubrepresentationProjection
variable {T Γ Q : Type} [CommRing T] [Group Γ] [Group Q]

def stableSubmoduleCodRestrict (π : Γ →* Q) {W : Rep.{0} T Q} {V : Rep.{0} T Γ} (ι₀ : Rep.res π W ⟶ V) (S : Submodule T V.V)
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hr : ∀ v, ι₀.hom v ∈ S) : Rep.res π W ⟶ stableSubmoduleRep₃ V S hS :=
  Rep.ofHom (ρ := (Rep.res π W).ρ) (σ := (stableSubmoduleRep₃ V S hS).ρ)
    ⟨LinearMap.codRestrict S ι₀.hom.toLinearMap hr, fun γ => by
      apply LinearMap.ext; intro v; apply Subtype.ext; exact Rep.hom_comm_apply ι₀ γ v⟩

theorem jmap_comp_incl (π : Γ →* Q) {W : Rep.{0} T Q} {V : Rep.{0} T Γ} (ι₀ : Rep.res π W ⟶ V)
    {S S' : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hr : ∀ v, ι₀.hom v ∈ S) (hr' : ∀ v, ι₀.hom v ∈ S') (h : S ≤ S') :
    stableSubmoduleCodRestrict π ι₀ S hS hr ≫ incl V hS hS' h = stableSubmoduleCodRestrict π ι₀ S' hS' hr' := by
  ext v; rfl

theorem jmap_comp_inclTop (π : Γ →* Q) {W : Rep.{0} T Q} {V : Rep.{0} T Γ} (ι₀ : Rep.res π W ⟶ V)
    {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hr : ∀ v, ι₀.hom v ∈ S) :
    stableSubmoduleCodRestrict π ι₀ S hS hr ≫ inclTop V hS = ι₀ := by
  ext v; rfl

theorem map0Inj {A B : Rep.{0} T Γ} (f : A ⟶ B) (hf : Function.Injective f.hom) (x : groupCohomology A 0)
    (hx : map (MonoidHom.id Γ) f 0 x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj A 0 x
  obtain ⟨z', h1, h2⟩ := EigenvectorPolynomialAction.mapInd f 0 z
  have e : map (MonoidHom.id Γ) f 0 (π A 0 z) = π B 0 z' := h2
  rw [e, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff] at hx
  rw [ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff]
  change iCocycles B 0 z' = 0 at hx
  change iCocycles A 0 z = 0
  funext γ
  have h3 := congrFun hx γ
  rw [h1] at h3
  apply hf
  rw [Pi.zero_apply, map_zero]
  exact h3

theorem killDvd {M : Type} [AddCommGroup M] [Module T M] (β : M →ₗ[T] M) (P P' : Polynomial T) (h : P ∣ P')
    (hk : ∀ x, Polynomial.aeval β P x = 0) (x : M) : Polynomial.aeval β P' x = 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [mul_comm P R, map_mul, Module.End.mul_apply, hk, map_zero]

theorem via_subquotient {Λ : Type} [CommRing Λ] (c : Λ → T) (V : Rep.{0} T Γ) (S S' : Submodule T V.V) (h : Via c V.V) :
    Via c (S' ⧸ low V S S') := by
  refine ⟨fun x => ?_, fun a b x => ?_⟩
  · induction x using Submodule.Quotient.induction_on with
    | H x => rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (h.1 x)
  · induction x using Submodule.Quotient.induction_on with
    | H x =>
      refine ⟨?_, ?_⟩
      · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add]
        congr 1; exact Subtype.ext (h.2 a b x).1
      · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
        congr 1; exact Subtype.ext (h.2 a b x).2

theorem evalP {ι : Type} (s : Finset ι) (f : ι → T) (a : T) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).eval a = ∏ i ∈ s, (a - f i) := by
  rw [Polynomial.eval_prod]
  simp
end FiltrationQuotientMaps
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GradedPieceAnnihilation
open SubrepresentationProjection
variable {T Γ Q : Type} [CommRing T] [Group Γ] [Group Q]

theorem uMem {V : Rep.{0} T Γ} (u : V.V →ₗ[T] V.V) (F : ℕ → Submodule T V.V) (e : ℕ → T) (hmono : Monotone F)
    (h0 : ∀ v ∈ F 0, u v ∈ F 0) (hue : ∀ i, ∀ v ∈ F (i + 1), u v - e (i + 1) • v ∈ F i) :
    ∀ i, ∀ v ∈ F i, u v ∈ F i := by
  intro i
  cases i with
  | zero => exact h0
  | succ i =>
    intro v hv
    have h := Submodule.add_mem _ (hmono (Nat.le_succ i) (hue i v hv)) (Submodule.smul_mem _ (e (i + 1)) hv)
    rwa [sub_add_cancel] at h

theorem restrict_semiequivariant {V : Rep.{0} T Γ} (φ : Γ →* Γ) (u : V.V →ₗ[T] V.V) (hu : IsSemi V φ u) (S : Submodule T V.V)
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (huS : ∀ v ∈ S, u v ∈ S) :
    ∀ γ v, u.restrict huS ((stableSubmoduleRep₃ V S hS).ρ (φ γ) v) = (stableSubmoduleRep₃ V S hS).ρ γ (u.restrict huS v) :=
  fun γ v => Subtype.ext (hu γ v)

theorem smul_id_semiequivariant (π : Γ →* Q) (φ : Γ →* Γ) (hφ : ∀ γ, π (φ γ) = π γ) (M : Rep.{0} T Q) (e : T) :
    ∀ γ v, (e • LinearMap.id : M.V →ₗ[T] M.V) ((Rep.res π M).ρ (φ γ) v) =
      (Rep.res π M).ρ γ ((e • LinearMap.id : M.V →ₗ[T] M.V) v) := by
  intro γ v
  change e • M.ρ (π (φ γ)) v = M.ρ (π γ) (e • v)
  rw [hφ, map_smul]

theorem pieceKill (h2 : WtKill) {Λ : Type} [CommRing Λ] (π : Γ →* Q) (R m k : ℕ) (hmk : m ≤ k)
    (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (t : Fin R → Λ) (c : Λ → T)
    (M : Rep.{0} T Q) (e : T) (hπ : Function.Surjective π) (hφ : ∀ γ, π (φ γ) = π γ)
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) (ht : ∀ γ i, y (φ γ) i = t i * y γ i)
    (hM : HasMonomialCohomologyBasis Λ π.ker y) (hc : Via c M.V) (x : groupCohomology (Rep.res π M) m) :
    Polynomial.aeval (EigenvectorPolynomialAction.op (Rep.res π M) φ (e • LinearMap.id) (smul_id_semiequivariant π φ hφ M e) m)
      (∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ k),
        (Polynomial.X - Polynomial.C (e * c (∏ i ∈ I, t i)))) x = 0 := by
  apply FiltrationQuotientMaps.killDvd _ (∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
    (fun I : Finset (Fin R) => I.card ≤ m), (Polynomial.X - Polynomial.C (e * c (∏ i ∈ I, t i))))
  · apply Finset.prod_dvd_prod_of_subset
    intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    omega
  · have hind := EigenvectorPolynomialAction.opInd (Rep.res π M) φ (e • LinearMap.id) (smul_id_semiequivariant π φ hφ M e) m
    exact h2 T Λ Γ Q π R m y A φ t c M e _ hπ hφ hy ht hM hc hind
end GradedPieceAnnihilation
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CupClassInjectivity
open SubrepresentationProjection SubrepresentationShortExact FiltrationQuotientMaps GradedPieceAnnihilation

theorem alphaInjAux (h1 : SemilinearLongExactAnnihilation) (h2 : WtKill) : AlphaInj := by
  intro T Λ Γ Q _ _ _ _ π R s n p C y A φ t c W V ι₀ u F e d hπ hφ hy ht hM hcW hcV hu hinj hF0 hFs hmono
    hst hue hN hu0 hd x hx hmap
  have hSt : ∀ i, ∀ γ, ∀ v ∈ F i, V.ρ γ v ∈ F i := fun i γ v hv => hst i γ v hv
  have hr0 : ∀ v, ι₀.hom v ∈ F 0 := fun v => by rw [hF0]; exact ⟨v, rfl⟩
  have hr : ∀ i v, ι₀.hom v ∈ F i := fun i v => hmono (Nat.zero_le i) (hr0 v)
  have huF : ∀ i, ∀ v ∈ F i, u v ∈ F i := uMem u F e hmono (fun v hv => by
    rw [hF0] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    change u (ι₀.hom w) ∈ _
    rw [hu0]
    exact Submodule.smul_mem _ _ ⟨w, rfl⟩) hue
  have hxe := hx _ (EigenvectorPolynomialAction.opInd (Rep.res π W) φ (e 0 • LinearMap.id) (smul_id_semiequivariant π φ hφ W (e 0)) n)
  rcases n with _ | m
  · rw [map0Inj ι₀ hinj x hmap, smul_zero]
  have claim : ∀ i, ∀ x : groupCohomology (Rep.res π W) (m + 1),
      EigenvectorPolynomialAction.op (Rep.res π W) φ (e 0 • LinearMap.id) (smul_id_semiequivariant π φ hφ W (e 0)) (m + 1) x = e 0 • x →
      map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) (m + 1) x = 0 →
      (∏ k ∈ Finset.Icc 1 i, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
        (fun I : Finset (Fin R) => I.card ≤ m + 1), (e 0 - e k * c (∏ j ∈ I, t j))) • x = 0 := by
    intro i
    induction i with
    | zero =>
      intro x hx0 hj
      have hb : Function.Bijective (stableSubmoduleCodRestrict π ι₀ (F 0) (hSt 0) (hr 0)).hom := by
        refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun w => ?_⟩
        have hF0' : ∀ v, v ∈ F 0 → v ∈ LinearMap.range ι₀.hom.toLinearMap := fun v hv => by
          rw [hF0] at hv; exact hv
        obtain ⟨v, hv⟩ := hF0' _ w.2
        exact ⟨v, Subtype.ext hv⟩
      rw [mapInjOfBij _ hb (m + 1) (hj.trans (map_zero _).symm), smul_zero]
    | succ i ih =>
      intro x hx0 hj
      have hle : F i ≤ F (i + 1) := hmono (Nat.le_succ i)
      have sF := fun k => restrict_semiequivariant φ u hu (F k) (hSt k) (huF k)
      have sE := smul_id_semiequivariant π φ hφ (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)) (e (i + 1))
      have hsq : ∀ v, (incl V (hSt i) (hSt (i + 1)) hle).hom ((u.restrict (huF i)) v) =
          (u.restrict (huF (i + 1))) ((incl V (hSt i) (hSt (i + 1)) hle).hom v) := fun v => rfl
      have hg : ∀ v, (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom ((u.restrict (huF (i + 1))) v) =
          (e (i + 1) • LinearMap.id : (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)).V →ₗ[T] _)
            ((proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom v) := fun v => by
        show (low V (F i) (F (i + 1))).mkQ (u.restrict (huF (i + 1)) v) =
          e (i + 1) • (low V (F i) (F (i + 1))).mkQ v
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hue i v.1 v.2
      have hker : map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (m + 1)
          (map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) (m + 1) x) = 0 := by
        rw [← ConcreteCategory.comp_apply, ← map_id_comp, jmap_comp_incl]
        exact hj
      have key := (h1 T Γ (scP π hπ V (hSt i) (hSt (i + 1)) (hN i) hle)
        (subquotient_shortExact π hπ V (hSt i) (hSt (i + 1)) (hN i) hle)
        φ (u.restrict (huF i)) (u.restrict (huF (i + 1))) (e (i + 1) • LinearMap.id)
        (fun j => EigenvectorPolynomialAction.op _ φ _ (sF i) j) (fun j => EigenvectorPolynomialAction.op _ φ _ sE j)
        (∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ m + 1),
          (Polynomial.X - Polynomial.C (e (i + 1) * c (∏ j ∈ I, t j)))) m (sF i) (sF (i + 1)) sE hsq hg
        (fun j => EigenvectorPolynomialAction.opInd _ φ _ (sF i) j) (fun j => EigenvectorPolynomialAction.opInd _ φ _ sE j)).1
        (fun z => pieceKill h2 π R m (m + 1) (Nat.le_succ m) y A φ t c _ (e (i + 1)) hπ hφ hy ht hM
          (via_subquotient c V (F i) (F (i + 1)) hcV) z) _ hker
      have hnat := EigenvectorPolynomialAction.induced_operators_naturality (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) φ (e 0 • LinearMap.id) (u.restrict (huF i))
        (fun v => Subtype.ext (by change ι₀.hom (e 0 • v) = u (ι₀.hom v); rw [hu0, map_smul])) (m + 1) _ _
        (EigenvectorPolynomialAction.opInd (Rep.res π W) φ (e 0 • LinearMap.id) (smul_id_semiequivariant π φ hφ W (e 0)) (m + 1))
        (EigenvectorPolynomialAction.opInd _ φ _ (sF i) (m + 1)) x
      have heig : EigenvectorPolynomialAction.op _ φ _ (sF i) (m + 1)
          (map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) (m + 1) x) =
          e 0 • map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) (m + 1) x := by
        have h' := hnat
        simp only [LinearMap.toAddMonoidHom_coe] at h'
        rw [← h', hx0, map_smul]
      have key2 : map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F i) (hSt i) (hr i)) (m + 1)
          ((∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ m + 1),
            (e 0 - e (i + 1) * c (∏ j ∈ I, t j))) • x) = 0 := by
        rw [map_smul, ← evalP, ← EigenvectorPolynomialAction.aevalEig _ _ _ heig]; exact key
      have hpure : EigenvectorPolynomialAction.op (Rep.res π W) φ (e 0 • LinearMap.id) (smul_id_semiequivariant π φ hφ W (e 0)) (m + 1)
          ((∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ m + 1),
            (e 0 - e (i + 1) * c (∏ j ∈ I, t j))) • x) =
          e 0 • ((∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ m + 1),
            (e 0 - e (i + 1) * c (∏ j ∈ I, t j))) • x) := by
        rw [map_smul, hx0, smul_comm]
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 i), mul_smul]
      exact ih _ hpure key2
  have hjs : map (MonoidHom.id Γ) (stableSubmoduleCodRestrict π ι₀ (F s) (hSt s) (hr s)) (m + 1) x = 0 := by
    have hb : Function.Bijective (inclTop V (hSt s)).hom :=
      ⟨Subtype.val_injective, fun v => ⟨(⟨v, by rw [hFs]; exact Submodule.mem_top⟩ : F s), rfl⟩⟩
    apply mapInjOfBij (inclTop V (hSt s)) hb (m + 1)
    rw [← ConcreteCategory.comp_apply, ← map_id_comp, jmap_comp_inclTop, map_zero]
    exact hmap
  rw [← hd, mul_smul, claim s x hxe hjs, smul_zero]
end CupClassInjectivity
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DoubleProductPolynomial
open SubrepresentationProjection SubrepresentationShortExact FiltrationQuotientMaps GradedPieceAnnihilation

theorem natPoly {T M N : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (f : M →ₗ[T] N) (βA : M →ₗ[T] M) (βB : N →ₗ[T] N) (h : ∀ x, f (βA x) = βB (f x)) (P : Polynomial T)
    (x : M) : f (Polynomial.aeval βA P x) = Polynomial.aeval βB P (f x) := by
  have hk : ∀ k : ℕ, ∀ x, f ((βA ^ k) x) = (βB ^ k) (f x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, LinearMap.add_apply]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, hk]

theorem eval_prod_prod_X_sub_C {T ι κ : Type} [CommRing T] (s : Finset ι) (s' : Finset κ) (f : ι → κ → T) (a : T) :
    (∏ i ∈ s, ∏ I ∈ s', (Polynomial.X - Polynomial.C (f i I))).eval a = ∏ i ∈ s, ∏ I ∈ s', (a - f i I) := by
  simp [Polynomial.eval_prod]

theorem exact2 {T Γ : Type} [CommRing T] [Group Γ] {X : ShortComplex (Rep.{0} T Γ)} (hX : X.ShortExact) (j : ℕ)
    (w : groupCohomology X.X₂ j) (hw : map (MonoidHom.id Γ) X.g j w = 0) :
    ∃ a, map (MonoidHom.id Γ) X.f j a = w :=
  (ShortComplex.moduleCat_exact_iff _).1 (groupCohomology.mapShortComplex₂_exact hX j) w hw
def pP {T Λ : Type} [CommRing T] [CommRing Λ] (R : ℕ) (e : ℕ → T) (c : Λ → T) (t : Fin R → Λ) (k b : ℕ) :
    Polynomial T :=
  ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ b),
    (Polynomial.X - Polynomial.C (e k * c (∏ j ∈ I, t j)))

theorem alphaTopAux (h1 : SemilinearLongExactAnnihilation) (h2 : WtKill) : AlphaTop := by
  intro T Λ Γ Q _ _ _ _ π R s n p C y A φ t c W V κ u uW F e d hπ hφ hy ht hM hcV hu huW hκs hκu hF0 hFs hmono
    hst hue hN hd x hx
  have hSt : ∀ i, ∀ γ, ∀ v ∈ F i, V.ρ γ v ∈ F i := fun i γ v hv => hst i γ v hv
  have huF : ∀ i, ∀ v ∈ F i, u v ∈ F i := uMem u F e hmono (fun v hv => by
    rw [hF0] at hv ⊢
    rw [(Submodule.mem_bot T).1 hv, map_zero]
    exact Submodule.zero_mem _) hue
  have sF := fun k => restrict_semiequivariant φ u hu (F k) (hSt k) (huF k)
  have claim : ∀ i, ∀ z : groupCohomology (stableSubmoduleRep₃ V (F i) (hSt i)) (n + 1),
      Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1))
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) z = 0 := by
    intro i
    induction i with
    | zero =>
      intro z
      rw [cohBot V (hSt 0) hF0 (n + 1) z, map_zero]
    | succ i ih =>
      intro z
      have hle : F i ≤ F (i + 1) := hmono (Nat.le_succ i)
      have sE := smul_id_semiequivariant π φ hφ (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)) (e (i + 1))
      have hX := subquotient_shortExact π hπ V (hSt i) (hSt (i + 1)) (hN i) hle
      have hg : ∀ v, (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom ((u.restrict (huF (i + 1))) v) =
          (e (i + 1) • LinearMap.id : (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)).V →ₗ[T] _)
            ((proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom v) := fun v => by
        show (low V (F i) (F (i + 1))).mkQ (u.restrict (huF (i + 1)) v) =
          e (i + 1) • (low V (F i) (F (i + 1))).mkQ v
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hue i v.1 v.2
      have hnatg : ∀ q, map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)
          (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1) q) = EigenvectorPolynomialAction.op _ φ _ sE (n + 1)
          (map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1) q) := fun q => EigenvectorPolynomialAction.induced_operators_naturality (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) φ
        (u.restrict (huF (i + 1))) (e (i + 1) • LinearMap.id) hg (n + 1) _ _
        (EigenvectorPolynomialAction.opInd _ φ _ (sF (i + 1)) (n + 1)) (EigenvectorPolynomialAction.opInd _ φ _ sE (n + 1)) q
      have hw0 : map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)
          (Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) (pP R e c t (i + 1) (n + 1)) z) = 0 :=
        (natPoly (map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)).hom
          (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) (EigenvectorPolynomialAction.op _ φ _ sE (n + 1)) hnatg _ z).trans
          (pieceKill h2 π R (n + 1) (n + 1) le_rfl y A φ t c _ (e (i + 1)) hπ hφ hy ht hM
            (via_subquotient c V (F i) (F (i + 1)) hcV) _)
      obtain ⟨a, ha⟩ := exact2 hX (n + 1) _ hw0
      have hnati : ∀ q, map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1)
          (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1) q) = EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)
          (map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1) q) := fun q => EigenvectorPolynomialAction.induced_operators_naturality (incl V (hSt i) (hSt (i + 1)) hle) φ (u.restrict (huF i))
        (u.restrict (huF (i + 1))) (fun v => rfl) (n + 1) _ _
        (EigenvectorPolynomialAction.opInd _ φ _ (sF i) (n + 1)) (EigenvectorPolynomialAction.opInd _ φ _ (sF (i + 1)) (n + 1)) q
      have h3 := natPoly (map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1)).hom
        (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1)) (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) hnati
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) a
      rw [ih a, map_zero] at h3
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 i), map_mul, Module.End.mul_apply]
      exact (congrArg (fun q => Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1))
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) q) ha.symm).trans h3.symm
  have hxe : EigenvectorPolynomialAction.op W φ uW huW n x = e 0 • x := hx _ (EigenvectorPolynomialAction.opInd W φ uW huW n)
  obtain ⟨y', hy'⟩ := (h1 T Γ (scT κ (hSt s) hFs) (kernel_shortExact_of_surjective κ (hSt s) hFs hκs) φ (u.restrict (huF s)) u uW
    (fun j => EigenvectorPolynomialAction.op _ φ _ (sF s) j) (fun j => EigenvectorPolynomialAction.op W φ uW huW j)
    (∏ k ∈ Finset.Icc 1 s, pP R e c t k (n + 1)) n (sF s) hu huW (fun v => rfl) hκu
    (fun j => EigenvectorPolynomialAction.opInd _ φ _ (sF s) j) (fun j => EigenvectorPolynomialAction.opInd W φ uW huW j)).2 (claim s) x
  have e3 : Polynomial.aeval (EigenvectorPolynomialAction.op W φ uW huW n) (∏ k ∈ Finset.Icc 1 s, pP R e c t k (n + 1)) x =
      (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
        (fun I : Finset (Fin R) => I.card ≤ n + 1), (e 0 - e i * c (∏ j ∈ I, t j))) • x := by
    rw [EigenvectorPolynomialAction.aevalEig _ _ _ hxe]
    congr 1
    exact eval_prod_prod_X_sub_C _ _ _ _
  have key : ∀ w : groupCohomology V n, map (MonoidHom.id Γ) κ n w =
      Polynomial.aeval (EigenvectorPolynomialAction.op W φ uW huW n) (∏ k ∈ Finset.Icc 1 s, pP R e c t k (n + 1)) x →
      ∃ z : groupCohomology V n, map (MonoidHom.id Γ) κ n z = ((p : T) ^ C) • x :=
    fun w hw => ⟨d • w, by rw [map_smul, hw, e3, smul_smul, hd]⟩
  exact key y' hy'
end DoubleProductPolynomial
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem alphaInj_of (h1 : SemilinearLongExactAnnihilation) (h2 : WtKill) : AlphaInj := CupClassInjectivity.alphaInjAux h1 h2
theorem alphaTop_of (h1 : SemilinearLongExactAnnihilation) (h2 : WtKill) : AlphaTop := DoubleProductPolynomial.alphaTopAux h1 h2
end WeightedShifting
end
section
open CategoryTheory
open AutomorphicCohomology (coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MultiplicationShortExact
open GeometricSumRoot ReductionKernelSection₂

variable {S : Type} [CommRing S]

def piMulRootSubOne (p k d : ℕ) : (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) →ₗ[S] (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :=
  LinearMap.pi fun i => (LinearMap.mulLeft S (rt S (p ^ k) - 1)).comp (LinearMap.proj i)

theorem piMulRootSubOne_apply (p k d : ℕ) (x : Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (i : Fin d) :
    piMulRootSubOne p k d x i = (rt S (p ^ k) - 1) * x i := rfl

def piReductionModPrimePow (p k d : ℕ) : (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) →ₗ[S] (Fin d → quotientByPow S p k) where
  toFun x i := reductionModPrimePow₂ S p k (x i)
  map_add' x y := funext fun i => map_add _ _ _
  map_smul' s x := funext fun i => by
    show reductionModPrimePow₂ S p k (s • x i) = s • reductionModPrimePow₂ S p k (x i)
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    exact red_of p k s

theorem piReductionModPrimePow_apply (p k d : ℕ) (x : Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (i : Fin d) :
    piReductionModPrimePow p k d x i = reductionModPrimePow₂ S p k (x i) := rfl

theorem shortExact_of {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg

variable {T 𝒢 Γ : Type} [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  {p k d : ℕ} {W : Γ →* Matrix (Fin d) (Fin d) S} {lam : Γ →* Multiplicative (ZMod (p ^ k))}
  {ρA : Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem mul_eqv (hρ : IsTensorCoefficientRep p k d W lam ρA) (γ : Γ) (x : Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :
    piMulRootSubOne p k d (ρA γ x) = ρA γ (piMulRootSubOne p k d x) := by
  funext i
  rw [piMulRootSubOne_apply, hρ, hρ]
  simp only [piMulRootSubOne_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem wRep_apply (γ : Γ) (v : Fin d → quotientByPow S p k) (i : Fin d) :
    wRep p k d W γ v i = ∑ j, algebraMap S (quotientByPow S p k) (W γ i j) * v j := by
  simp [wRep, Matrix.mulVec, dotProduct]

theorem red_eqv (hρ : IsTensorCoefficientRep p k d W lam ρA) (γ : Γ) (x : Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) :
    piReductionModPrimePow p k d (ρA γ x) = wRep p k d W γ (piReductionModPrimePow p k d x) := by
  funext i
  rw [wRep_apply, piReductionModPrimePow_apply, hρ]
  simp only [map_mul, map_pow, reductionModPrimePow_root, one_pow, one_mul, map_sum, piReductionModPrimePow_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AdjoinRoot.algebraMap_eq, red_of]
  rfl

abbrev sc (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsTensorCoefficientRep p k d W lam ρA) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (fnHom a ι ρA ρA (piMulRootSubOne p k d) (mul_eqv hρ)) (fnHom a ι ρA (wRep p k d W) (piReductionModPrimePow p k d) (red_eqv hρ)) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    ext F; refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → quotientByPow S p k) fun g => funext fun i => ?_
    show reductionModPrimePow₂ S p k ((rt S (p ^ k) - 1) * ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) F g i) = 0
    rw [map_mul, red_sub_one, zero_mul])

theorem sc_f (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsTensorCoefficientRep p k d W lam ρA)
    (F : ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (g : 𝒢) (i : Fin d) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) ((sc a ι hρ).f.hom F) g i = (rt S (p ^ k) - 1) * F.val g i := rfl

theorem sc_g (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hρ : IsTensorCoefficientRep p k d W lam ρA)
    (F : ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (g : 𝒢) (i : Fin d) :
    ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) ((sc a ι hρ).g.hom F) g i = reductionModPrimePow₂ S p k (F.val g i) := rfl

theorem sc_exact [IsDomain S] (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0)
    (hρ : IsTensorCoefficientRep p k d W lam ρA) : (sc a ι hρ).ShortExact := by
  refine shortExact_of _ (fun F F' hFF => ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g => funext fun i => ?_)
    (fun (F : ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) hF => ?_) (fun (F : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) => ?_)
  · have h := congrArg (fun E : ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) => E.val g i) hFF
    simp only [sc_f a ι hρ] at h
    have hN : ((p ^ k : ℕ) : S) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hp
    exact sub_eq_zero.1 (inj hN _ (by rw [mul_sub, h, sub_self]))
  · have h : ∀ g i, ∃ b, ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) F g i = (rt S (p ^ k) - 1) * b :=
      fun g i => ker_red hp _ (by rw [← sc_g a ι hρ, hF]; rfl)
    refine ⟨fnC a (fun v i => divRootSubOne₂ p k (v i)) F,
      ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g => funext fun i => ?_⟩
    rw [sc_f a ι hρ]
    exact root_sub_one_mul_divRootSubOne (h g i)
  · refine ⟨fnC a (fun u i => liftModPrimePow p k (u i)) F, ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → quotientByPow S p k) fun g => funext fun i => ?_⟩
    rw [sc_g a ι hρ]
    exact reductionModPrimePow_liftModPrimePow p k _

end MultiplicationShortExact
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ConstantCochainBockstein
open GeometricSumRoot ReductionKernelSection₂ MultiplicationShortExact

variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

def cst (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d : ℕ) : AddSubgroup (ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) where
  carrier := {F | ∀ g i, ∃ c : S, ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) F g i = AdjoinRoot.of _ c}
  zero_mem' g i := ⟨0, by rw [map_zero]; rfl⟩
  add_mem' {F F'} hF hF' g i := by
    obtain ⟨c, hc⟩ := hF g i
    obtain ⟨c', hc'⟩ := hF' g i
    exact ⟨c + c', by rw [map_add, ← hc, ← hc']; rfl⟩
  neg_mem' {F} hF g i := by
    obtain ⟨c, hc⟩ := hF g i
    exact ⟨-c, by rw [map_neg, ← hc]; rfl⟩

theorem sign_cst (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d m : ℕ) (F : ArithmeticGroupCohomology.Fn a (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)))
    (hF : F ∈ cst a p k d) : ((-1 : T) ^ m) • F ∈ cst a p k d := by
  rcases neg_one_pow_eq_or T m with h | h <;> rw [h]
  · rw [one_smul]; exact hF
  · rw [neg_one_smul]; exact neg_mem hF

theorem liftModPrimePow_mem_constants (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d : ℕ) (F : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) :
    fnC a (fun u i => liftModPrimePow p k (u i)) F ∈ cst a p k d :=
  fun g i => exists_liftModPrimePow_eq_of p k _

variable [IsDomain S] {p k d : ℕ} {W : Γ →* Matrix (Fin d) (Fin d) S} {lam : Γ →* Multiplicative (ZMod (p ^ k))}
  {ρA : Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem core (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0) (hρ : IsTensorCoefficientRep p k d W lam ρA) (n : ℕ)
    (z : cocycles (sc a ι hρ).X₃ n) :
    ∃ w : cocycles (sc a ι hρ).X₃ (n + 1),
      map (MonoidHom.id Γ) (sc a ι hρ).g (n + 1) (δ (sc_exact a ι hp hρ) n (n + 1) rfl (π _ n z)) = π _ (n + 1) w ∧
      ∀ γ g, 2 • ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ (n + 1) w γ) g =
        2 • ((Multiplicative.toAdd (lam (γ 0))).val • wRep p k d W (γ 0)
          (ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ n z (fun i => γ i.succ)) ((ι (γ 0))⁻¹ * g))) := by
  have hX := sc_exact a ι hp hρ
  set zc := iCocycles (sc a ι hρ).X₃ n z
  have hz : (inhomogeneousCochains (sc a ι hρ).X₃).d n (n + 1) zc = 0 := by
    rw [inhomogeneousCochains.d_def]; exact ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle (sc a ι hρ).X₃ n z
  let ys : (Fin n → Γ) → (sc a ι hρ).X₂ := fun δ' => fnC a (fun u i => liftModPrimePow p k (u i)) (zc δ')
  have hy : (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f n ys = zc :=
    funext fun δ' => ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → quotientByPow S p k) fun g => funext fun i => reductionModPrimePow_liftModPrimePow p k _
  set dys := (inhomogeneousCochains (sc a ι hρ).X₂).d n (n + 1) ys
  have h0 : (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f (n + 1) dys = 0 := by
    have hc := congrArg (fun m => m ys) ((cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).comm n (n + 1))
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hc
    refine hc.symm.trans ?_
    show (ConcreteCategory.hom ((inhomogeneousCochains (sc a ι hρ).X₃).d n (n + 1)))
      ((ConcreteCategory.hom ((cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f n)) ys) = 0
    rw [hy, hz]
  have hred : ∀ γ g i, reductionModPrimePow₂ S p k (ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g i) = 0 :=
    fun γ g i => by
      have h1 := congrArg (fun E : ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k) => ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) E g i)
        (congrFun h0 γ)
      exact h1
  let xc : (Fin (n + 1) → Γ) → (sc a ι hρ).X₁ := fun γ => fnC a (fun v i => divRootSubOne₂ p k (v i)) (dys γ)
  have hx : (sc a ι hρ).f.hom ∘ xc = dys := funext fun γ =>
    ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) fun g => funext fun i =>
      root_sub_one_mul_divRootSubOne (ker_red hp _ (hred γ g i))
  have hd := δ_apply hX rfl zc hz ys hy xc hx
  have hzz : cocyclesMk zc (by simpa [CochainComplex.of.d] using! hz) = z :=
    CocycleClassDescent.i_inj _ _ (iCocycles_mk _ _)
  refine ⟨cocyclesMap (MonoidHom.id Γ) (sc a ι hρ).g (n + 1) (cocyclesMkOfCompEqD hX hx), ?_, fun γ g => ?_⟩
  · rw [← hzz, hd]
    exact π_map_apply _ _ _ _
  have hi : iCocycles (sc a ι hρ).X₃ (n + 1) (cocyclesMap (MonoidHom.id Γ) (sc a ι hρ).g (n + 1)
      (cocyclesMkOfCompEqD hX hx)) = (cochainsMap (MonoidHom.id Γ) (sc a ι hρ).g).f (n + 1)
      (iCocycles (sc a ι hρ).X₁ (n + 1) (cocyclesMkOfCompEqD hX hx)) := by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, HomologicalComplex.cyclesMap_i]
  rw [hi, iCocycles_mk]
  funext i
  show 2 • reductionModPrimePow₂ S p k (divRootSubOne₂ p k (ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g i)) = _
  have hv := root_sub_one_mul_divRootSubOne (ker_red hp _ (hred γ g i))
  set m := (Multiplicative.toAdd (lam (γ 0))).val
  set u := ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (zc (fun i => γ i.succ)) ((ι (γ 0))⁻¹ * g)
  have hS : (∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ)) ∈ cst a p k d :=
    AddSubgroup.sum_mem _ fun j _ => sign_cst a p k d _ _ (liftModPrimePow_mem_constants a p k d _)
  obtain ⟨c, hc⟩ := hS g i
  have e1 : dys γ = (sc a ι hρ).X₂.ρ (γ 0) (ys fun i => γ i.succ) +
      ∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ) := by
    show ConcreteCategory.hom ((inhomogeneousCochains (sc a ι hρ).X₂).d n (n + 1)) ys γ = _
    rw [inhomogeneousCochains.d_def]
    rfl
  set b := ∑ j, algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (W (γ 0) i j) * liftModPrimePow p k (u j)
  have hdys : ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g i = rt S (p ^ k) ^ m * b +
      ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))
        (∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ)) g i := by
    have e2 : ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (dys γ) g i =
        ρA (γ 0) (fun j => liftModPrimePow p k (u j)) i + ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))
        (∑ j : Fin (n + 1), ((-1 : T) ^ ((j : ℕ) + 1)) • ys (Fin.contractNth j (· * ·) γ)) g i := by
      rw [e1]; rfl
    rw [e2, hρ]
  have hb : b = AdjoinRoot.of _ (∑ j, W (γ 0) i j * Function.surjInv Ideal.Quotient.mk_surjective (u j)) := by
    simp only [b, map_sum, map_mul, AdjoinRoot.algebraMap_eq]; rfl
  have hk := key hp _ b (c + ∑ j, W (γ 0) i j * Function.surjInv Ideal.Quotient.mk_surjective (u j)) m (by
    rw [hv, hdys, hc, map_add, ← hb]; ring)
  have hrb : reductionModPrimePow₂ S p k b = wRep p k d W (γ 0) u i := by
    rw [wRep_apply]
    simp only [b, map_sum, map_mul, reductionModPrimePow_liftModPrimePow, AdjoinRoot.algebraMap_eq, red_of]
    rfl
  rw [hrb] at hk
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  exact hk

end ConstantCochainBockstein
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BocksteinCupFormula
open GeometricSumRoot ReductionKernelSection₂ MultiplicationShortExact ConstantCochainBockstein

variable {S T 𝒢 Γ : Type} [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  {p k d : ℕ} {W : Γ →* Matrix (Fin d) (Fin d) S} {lam : Γ →* Multiplicative (ZMod (p ^ k))}
  {ρA : Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))}

theorem coreJ (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) (hp : (p : S) ≠ 0) (hρ : IsTensorCoefficientRep p k d W lam ρA) (n j : ℕ)
    (hj : n + 1 = j) (z : cocycles (sc a ι hρ).X₃ n) :
    ∃ w : cocycles (sc a ι hρ).X₃ j,
      map (MonoidHom.id Γ) (sc a ι hρ).g j (δ (sc_exact a ι hp hρ) n j hj (π _ n z)) = π _ j w ∧
      ∀ (γ : Fin j → Γ) g, 2 • ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ j w γ) g =
        2 • ((Multiplicative.toAdd (lam (γ ⟨0, by omega⟩))).val • wRep p k d W (γ ⟨0, by omega⟩)
          (ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ n z (fun i => γ ⟨i.1 + 1, by omega⟩))
            ((ι (γ ⟨0, by omega⟩))⁻¹ * g))) := by
  subst hj
  obtain ⟨w, h1, h2⟩ := core a ι hp hρ n z
  exact ⟨w, h1, fun γ g => h2 γ g⟩

end BocksteinCupFormula

open GeometricSumRoot ReductionKernelSection₂ MultiplicationShortExact ConstantCochainBockstein BocksteinCupFormula in
theorem bocksteinFreeCoefficients_holds (hI : IntegralDuality.InteriorConnectingNaturality) : BocksteinFreeCoefficients := by
  intro S T 𝒢 Γ Y _ _ _ _ _ _ _ K a ι p k d W lam ρA 𝒜 n hp hk hp0 hρ
  have hX := sc_exact a ι hp0 hρ
  have hj : n + 1 = 1 + n := Nat.add_comm n 1
  obtain ⟨α, hα⟩ := BocksteinCupClass.alpha_ex a ι hp hk W lam n
  refine ⟨(δ hX n (1 + n) hj).hom, (map (MonoidHom.id Γ) (sc a ι hρ).g (1 + n)).hom, α, fun x hx => ?_, hα, fun x => ?_⟩
  · have h : ∀ j (h : n + 1 = j), (δ hX n j h).hom x ∈ IntegralDuality.InteriorCohomology 𝒜 (sc a ι hρ).X₁ j := by
      intro j h; subst h; exact hI Γ Y T 𝒜 (sc a ι hρ) hX n x hx
    exact h _ hj
  · obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj (sc a ι hρ).X₃ n x
    obtain ⟨w, hw1, hw2⟩ := coreJ a ι hp0 hρ n (1 + n) hj z
    obtain ⟨z', hz'1, hz'2⟩ := hα z
    simp only [lamCupV, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, MonoidHom.id_apply] at hz'1
    have hw : (map (MonoidHom.id Γ) (sc a ι hρ).g (1 + n)).hom ((δ hX n (1 + n) hj).hom (π _ n z)) = π _ (1 + n) w := hw1
    rw [hw, hz'2, two_smul, two_smul, ← map_add, ← map_add]
    congr 1
    apply CocycleClassDescent.i_inj
    rw [map_add, map_add]
    funext γ
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := Fin d → quotientByPow S p k) fun g => ?_
    show ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ (1 + n) w γ) g +
        ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ (1 + n) w γ) g =
      ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ (1 + n) z' γ) g +
        ArithmeticGroupCohomology.Fn.val (a := a) (N := Fin d → quotientByPow S p k) (iCocycles _ (1 + n) z' γ) g
    rw [← two_nsmul, ← two_nsmul, hw2 γ g, hz'1 γ]
    have e0 : γ (Fin.castAdd n 0) = γ ⟨0, by omega⟩ := congrArg γ (Fin.ext rfl)
    have eS : (fun i : Fin n => γ (Fin.natAdd 1 i)) = fun i => γ ⟨i.1 + 1, by omega⟩ :=
      funext fun i => congrArg γ (Fin.ext (by simp [Fin.natAdd]; omega))
    have eh : ArithmeticGroupCohomology.headProd γ 1 = γ ⟨0, by omega⟩ := by
      have h1 := ArithmeticGroupCohomology.CupProductInjectivity₂.headProd_succ γ (j := 0) (by omega)
      simp only [zero_add, ArithmeticGroupCohomology.CupProductInjectivity₂.headProd_zero, one_mul] at h1
      exact h1
    rw [e0, eS, eh]
    rfl

end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

open CupProductIdealAction in
theorem interiorDegreeShiftWeighted_of (hB : BocksteinFreeCoefficients) (hR : ResSec) (h1 : IntegralDuality.InteriorMapNaturality) : InteriorDegreeShiftWeighted := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i ιu ιP ιM j K KM au o a' aM p k d dM D q C Wu WM lam ρA
    𝒜P 𝒜M gS gL Q α lc hp hk hpS hD hi hj hιj hau ha' hA hlc hinj hαI hS hL x hx
  have hι : j.comp ιP = ιu.comp i := MonoidHom.ext hιj
  have hau' : ∀ t, au.op t - MonoidAlgebra.mapDomain j (a'.op t) ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal := fun t => by
    have h2 := ideal_map K j _ (ha' t)
    have hs : MonoidAlgebra.mapDomain j (a'.op t - o t) =
        MonoidAlgebra.mapDomain j (a'.op t) - MonoidAlgebra.mapDomain j (o t) :=
      map_sub (MonoidAlgebra.mapDomainRingHom S j) _ _
    rw [hs] at h2
    have h3 := sub_mem (hau t) h2
    convert h3 using 1
    abel
  obtain ⟨a'', ha''o, hRS⟩ := hR S T ΓP 𝔊 𝔓 K au j ιP (fun t => a'.op t) hj hau'
  have haa : a'' = a' := by
    cases a''
    cases a'
    simp only at ha''o
    subst ha''o
    rfl
  subst haa
  rw [hι] at hRS
  obtain ⟨r, e, -, hre, heq, -⟩ := hRS (Fin d → quotientByPow S p k) (wRep p k d (Wu.comp i))
  obtain ⟨β, red, αl, hβI, hαC, hβα⟩ := hB S T 𝔊 ΓP YP K au (ιu.comp i) p k d (Wu.comp i) (lam.comp i) (ρA.comp i) 𝒜P
    (D - 1) hp hk hpS (fun γ v => hA (i γ) v)
  obtain ⟨z, hz⟩ : ∃ z, groupCohomology.π _ (D - 1) z = α x :=
    groupCohomology_induction_on (C := fun y => ∃ z, groupCohomology.π _ (D - 1) z = y) (α x) fun z => ⟨z, rfl⟩
  have hI0 := hαI x hx
  rw [← hz] at hI0
  obtain ⟨βe, hβe, -, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP) (AutomorphicCohomology.coefficientModule a'' (wRep p k d (Wu.comp i)) ιP)
    (AutomorphicCohomology.coefficientModule au (wRep p k d (Wu.comp i)) (ιu.comp i)) e (D - 1) fun γ f => heq γ f
  obtain ⟨z3, hz3, hβez⟩ := hβe z
  have hI3 := h1 ΓP ΓP YP YP T T 𝒜P 𝒜P _ _
    (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
    e (D - 1) βe (fun γ f => heq γ f) (by exact hβe) _ hI0
  erw [hβez] at hI3
  have hZ := hβI _ hI3
  have hK : ∀ n, n = D → ∀ w ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res i (AutomorphicCohomology.coefficientModule au ρA ιu)) n, (gS * gL * Q) • w = 0 := by
    rintro n rfl w hw
    obtain ⟨Y, hY⟩ := hS 𝒜P w hw rfl
    rw [mul_assoc, mul_comm gS, mul_smul, hY, ← map_smul, hL, map_zero]
  have hc : (gS * gL * Q) • β (groupCohomology.π _ _ z3) = 0 := hK _ (by omega) _ hZ
  have hc2 : (gS * gL * Q) • ((2 : T) • αl (groupCohomology.π _ _ z3)) = 0 := by
    rw [← hβα, ← map_smul red, ← map_smul red, smul_comm (gS * gL * Q) (2 : T), hc, smul_zero, map_zero]
  obtain ⟨βr, hβr, hβrl, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP) (AutomorphicCohomology.coefficientModule au (wRep p k d (Wu.comp i)) (ιu.comp i))
    (AutomorphicCohomology.coefficientModule a'' (wRep p k d (Wu.comp i)) ιP) r.hom.toLinearMap.toAddMonoidHom (1 + (D - 1))
    fun γ f => Rep.hom_comm_apply r γ f
  obtain ⟨z4, hz4, hαz3⟩ := hαC z3
  obtain ⟨z5, hz5, hβrz4⟩ := hβr z4
  obtain ⟨z6, hz6, hlz⟩ := hlc z
  have h5 : (gS * gL * Q * 2) • groupCohomology.π _ _ z5 = 0 := by
    rw [← hβrz4, ← hαz3]
    have := hβrl (gS * gL * Q * 2) (gS * gL * Q * 2) (fun v => map_smul r.hom _ v) (αl (groupCohomology.π _ _ z3))
    erw [← this, mul_smul, hc2, map_zero]
  have hr : ∀ (g : ΓP) v, r.hom.toLinearMap ((AutomorphicCohomology.coefficientRepresentation au (wRep p k d (Wu.comp i)) (ιu.comp i)) g (e v)) =
      (AutomorphicCohomology.coefficientRepresentation a'' (wRep p k d (Wu.comp i)) ιP) g v := fun g v => by
    erw [Rep.hom_comm_apply r g (e v)]; exact congrArg _ (hre v)
  have h56 : z5 = z6 := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ (1 + (D - 1)))).1 inferInstance
    funext γ
    erw [hz5 γ, hz6 γ, hz4, hz3]
    simp only [lamCupV, MonoidHom.id_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe,
      map_nsmul]
    erw [hr]
  have h6 : lc (α ((gS * gL * Q * 2) • x)) = 0 := by
    rw [map_smul, cup_smul _ p k (lam.comp i) (D - 1) lc hlc, ← hz]
    erw [hlz, ← h56]
    exact h5
  have h7 := hinj _ h6
  rw [← mul_smul] at h7
  rw [show (2 : T) * gS * gL * Q * (p : T) ^ C = (p : T) ^ C * (gS * gL * Q * 2) by ring]
  exact h7

end WeightedShifting

end
end
