import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.Charts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Families.Classicality.DoubleCosetTorsion
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.UnitriangularMinors
import Gln.Reciprocity.RegularWeight.Families.Classicality.AnnihilatorChain
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMaps
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.Families.Classicality.ShortExactSequences
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace DeRhamCokernelTorsion

theorem smul_top_map {A : Type} [CommRing A] (I : Ideal A) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (g : M →ₗ[A] N) {x : M} (hx : x ∈ I • (⊤ : Submodule A M)) :
    g x ∈ I • (⊤ : Submodule A N) := by
  have : g x ∈ (I • (⊤ : Submodule A M)).map g := Submodule.mem_map_of_mem hx
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono (le_refl I) le_top this

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) {A : Type} [CommRing A]
  {B : Type} [CommRing B] [Algebra A B] (β : Type)

abbrev constZeroFormIndex : Type := {j : FIx L s S β 0 // j.1.2 = 0}

theorem finite_constZeroFormIndex [Finite (Cos L s)] [Finite β] [Fintype (PositiveRootVariables L S)] : Finite (constZeroFormIndex L s S β) := by
  refine Finite.of_injective (fun j : constZeroFormIndex L s S β => (j.1.1.1, j.1.2)) fun a b h => ?_
  simp only [Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Prod.ext h.1 (a.2.trans b.2.symm)) h.2)

variable {β}

def restrictToConstForms {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) : M0.X →ₗ[A] (constZeroFormIndex L s S β → B) :=
  LinearMap.funLeft A B (Subtype.val : constZeroFormIndex L s S β → FIx L s S β 0) ∘ₗ ε0.toLinearMap

open Classical in
def extendByZeroFromConstForms : (constZeroFormIndex L s S β → B) →ₗ[A] (FIx L s S β 0 → B) where
  toFun f j := if h : j.1.2 = 0 then f ⟨j, h⟩ else 0
  map_add' f g := by funext j; by_cases h : j.1.2 = 0 <;> simp [h]
  map_smul' c f := by funext j; by_cases h : j.1.2 = 0 <;> simp [h]

theorem ker_restrictToConstForms {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) :
    LinearMap.ker (restrictToConstForms L s S ε0) = kZero L s S ε0 := by
  ext x
  rw [LinearMap.mem_ker, mem_kZero, funext_iff]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩

theorem finite_quo [IsNoetherianRing A] [Module.Finite A B] [Finite (Cos L s)] [Finite β] [Fintype (PositiveRootVariables L S)]
    {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) (hstb : IsStableSubmodule₅ M0 (kZero L s S ε0)) :
    Module.Finite A (stableQuotientFiltered M0 (kZero L s S ε0) hstb).X := by
  have : Finite (constZeroFormIndex L s S β) := finite_constZeroFormIndex L s S β
  let e := (Submodule.quotEquivOfEq _ _ (ker_restrictToConstForms L s S ε0).symm).trans
    (LinearMap.quotKerEquivRange (restrictToConstForms L s S ε0))
  have : Module.Finite A (LinearMap.range (restrictToConstForms L s S ε0)) := Module.IsNoetherian.finite A _
  exact Module.Finite.equiv e.symm

theorem fdeg_zero_eq_zero (j : FIx L s S β 0) (hj : j.1.2 = 0) : formMonomialDegree L s S 0 j = 0 := by
  unfold formMonomialDegree monomialWeightedDegree₂
  rw [Finset.card_eq_zero.1 j.2.2.2, hj]
  simp [weightedDegree]

open Classical in
theorem fil_quo' [Finite (Cos L s)] [Finite β] [Fintype (PositiveRootVariables L S)] {ϖ : A} {𝔪 : Ideal A} (hmem : ϖ ∈ 𝔪)
    {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) (K : L.IwahoriTorusMonoid → FIx L s S β 0 → FIx L s S β 0 → B)
    (hM0 : IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S 0) K M0 ε0) (i : ℕ) :
    (M0.F i).map (kZero L s S ε0).mkQ = (𝔪 ^ i • ⊤ : Submodule A (M0.X ⧸ kZero L s S ε0)) := by
  have : Finite (constZeroFormIndex L s S β) := finite_constZeroFormIndex L s S β
  have : Fintype (constZeroFormIndex L s S β) := Fintype.ofFinite _
  apply le_antisymm
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hw
    have hv : ∀ j : constZeroFormIndex L s S β, ε0 x j.1 ∈ (𝔪 ^ i).map (algebraMap A B) := fun j => by
      have := (hM0.fil i x).1 hx j.1
      rw [fdeg_zero_eq_zero L s S j.1 j.2, Nat.sub_zero] at this
      have hle : Ideal.span {algebraMap A B ϖ ^ i} ⊔ (𝔪 ^ i).map (algebraMap A B) ≤ (𝔪 ^ i).map (algebraMap A B) := by
        refine sup_le ?_ le_rfl
        rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
        exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hmem i)
      exact hle this
    have hf : (fun j : constZeroFormIndex L s S β => ε0 x j.1) ∈ 𝔪 ^ i • (⊤ : Submodule A (constZeroFormIndex L s S β → B)) := by
      rw [← Finset.univ_sum_single (fun j : constZeroFormIndex L s S β => ε0 x j.1)]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : ε0 x j.1 ∈ 𝔪 ^ i • (⊤ : Submodule A B) := by rw [Ideal.smul_top_eq_map]; exact hv j
      exact smul_top_map (𝔪 ^ i) (LinearMap.single A (fun _ => B) j) this
    have key : (kZero L s S ε0).mkQ x =
        (kZero L s S ε0).mkQ (ε0.symm (extendByZeroFromConstForms L s S (A := A) (fun j : constZeroFormIndex L s S β => ε0 x j.1))) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro j hj
      simp [extendByZeroFromConstForms, hj]
    rw [key]
    exact smul_top_map _ ((kZero L s S ε0).mkQ ∘ₗ ε0.symm.toLinearMap ∘ₗ extendByZeroFromConstForms L s S) hf
  · rw [Submodule.smul_le]
    intro r hr w _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨ε0.symm fun j => if j.1.2 = 0 then algebraMap A B r * ε0 y j else 0,
      (hM0.fil i _).2 fun j => ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      split_ifs
      · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr))
      · exact zero_mem _
    · rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro j hj
      simp [hj, Algebra.smul_def]

theorem fil_quo [Finite (Cos L s)] [Finite β] [Fintype (PositiveRootVariables L S)] {ϖ : A} {𝔪 : Ideal A} (hmem : ϖ ∈ 𝔪)
    {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) (K : L.IwahoriTorusMonoid → FIx L s S β 0 → FIx L s S β 0 → B)
    (hM0 : IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S 0) K M0 ε0) (hstb : IsStableSubmodule₅ M0 (kZero L s S ε0)) (i : ℕ) :
    (stableQuotientFiltered M0 (kZero L s S ε0) hstb).F i = 𝔪 ^ i • ⊤ :=
  fil_quo' L s S hmem ε0 K hM0 i

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem gen_trans {S₁ S₂ : ProfiniteCoefficientModule A Δ → Prop} (h : ∀ M, S₁ M → Gen S₂ M) {P : ProfiniteCoefficientModule A Δ}
    (hP : Gen S₁ P) : Gen S₂ P := by
  induction hP with
  | base hM => exact h _ hM
  | mid hs _ _ ih1 ih2 => exact Gen.mid hs ih1 ih2
  | left hs _ _ ih1 ih2 => exact Gen.left hs ih1 ih2
  | right hs _ _ ih1 ih2 => exact Gen.right hs ih1 ih2

theorem gen_of_chainOf (S : ProfiniteCoefficientModule A Δ → Prop) (h0 : ∀ M : ProfiniteCoefficientModule A Δ, Subsingleton M.X → S M)
    {P : ProfiniteCoefficientModule A Δ → Prop} (hP : ∀ G, P G → Gen S G) {M : ProfiniteCoefficientModule A Δ} (hM : ChainOf M P) : Gen S M := by
  obtain ⟨n, Mc, G, h0', hn, hG, hs⟩ := hM
  subst h0'
  exact genChain A Δ S n Mc G hs (Gen.base (h0 _ hn)) fun k hk => hP _ (hG k hk)

theorem smallSl_subsing {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)
    (p : ℕ) (hu : IsUniformizerNormalization u p) (M : ProfiniteCoefficientModule A Δ) (hM : Subsingleton M.X) : SmallSl 𝔇 t u p M :=
  smallSl_of_tors 𝔇 t u p 0 M hu fun _ _ _ => Subsingleton.elim _ _

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (hh : Hyp L s)
  (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (S' : Finset L.Emb)
  (hU : ChangeOfWeight.LoFn.LowUp L s S') {β : Type} [Fintype β] [DecidableEq β]
  (bs : Module.Basis β O (ChangeOfWeight.LoCm.classicalSpace lam s S')) (B : Type) [CommRing B] [Algebra O B]

theorem clMat_eq (γ : L.IntegralMatrix₂) (h : γ ∈ L.IwahoriTorusMonoid) :
    clMat L s hh lam hlam S' hU bs B γ = (LinearMap.toMatrix bs bs
      (ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s S' hU ⟨γ, h⟩)).map (algebraMap O B) := by
  funext b' b
  simp [clMat, h, LinearMap.toMatrix_apply]

theorem clMat_one : clMat L s hh lam hlam S' hU bs B 1 = 1 := by
  rw [clMat_eq L s hh lam hlam S' hU bs B 1 L.IwahoriTorusMonoid.one_mem]
  have : ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s S' hU ⟨1, L.IwahoriTorusMonoid.one_mem⟩ = LinearMap.id := by
    refine LinearMap.ext fun f => ?_
    exact ChangeOfWeight.LoCm.clAct_one hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s S' hU f
  rw [this, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]

theorem clMat_mul (γ : L.IntegralMatrix₂) (hγ : γ ∈ L.IwahoriTorusMonoid) (γ' : L.IntegralMatrix₂) (hγ' : γ' ∈ L.IwahoriTorusMonoid) :
    clMat L s hh lam hlam S' hU bs B (γ * γ') =
      clMat L s hh lam hlam S' hU bs B γ' * clMat L s hh lam hlam S' hU bs B γ := by
  rw [clMat_eq L s hh lam hlam S' hU bs B _ (L.IwahoriTorusMonoid.mul_mem hγ hγ'), clMat_eq L s hh lam hlam S' hU bs B _ hγ,
    clMat_eq L s hh lam hlam S' hU bs B _ hγ', ← Matrix.map_mul, ← LinearMap.toMatrix_comp]
  congr 2
  refine LinearMap.ext fun f => ?_
  exact (ChangeOfWeight.LoCm.clAct_mul hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s S' hU ⟨γ, hγ⟩ ⟨γ', hγ'⟩ f :)

end

section
variable {Γ β₁ β B : Type} [CommRing B] [Fintype β₁] [DecidableEq β₁] [Fintype β] [DecidableEq β]

omit [Fintype β₁] [DecidableEq β₁] [Fintype β] [DecidableEq β] in
theorem kron_eq (R₁ : Γ → Matrix β₁ β₁ B) (R₂ : Γ → Matrix β β B) (γ : Γ) :
    kron R₁ R₂ γ = Matrix.kronecker (R₁ γ) (R₂ γ) := rfl

omit [Fintype β₁] [Fintype β] in
theorem kron_one [One Γ] {R₁ : Γ → Matrix β₁ β₁ B} {R₂ : Γ → Matrix β β B} (h₁ : R₁ 1 = 1)
    (h₂ : R₂ 1 = 1) : kron R₁ R₂ 1 = 1 := by
  rw [kron_eq, h₁, h₂]
  exact Matrix.one_kronecker_one

omit [DecidableEq β₁] [DecidableEq β] in
theorem kron_mul [Mul Γ] {R₁ : Γ → Matrix β₁ β₁ B} {R₂ : Γ → Matrix β β B} {γ γ' : Γ}
    (h₁ : R₁ (γ * γ') = R₁ γ' * R₁ γ) (h₂ : R₂ (γ * γ') = R₂ γ' * R₂ γ) :
    kron R₁ R₂ (γ * γ') = kron R₁ R₂ γ' * kron R₁ R₂ γ := by
  rw [kron_eq, kron_eq, kron_eq, h₁, h₂]
  exact Matrix.mul_kronecker_mul _ _ _ _

end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ)

theorem lowUp_sub (h : ChangeOfWeight.LoFn.LowUp L s Finset.univ) (S : Finset L.Emb) : ChangeOfWeight.LoFn.LowUp L s S := by
  classical
  intro γ hγ p e i
  let p' : Pt L s Finset.univ := (p.1, fun e' => if h : e'.1 ∈ S then p.2 ⟨e'.1, h⟩ else 0)
  have key : lowB γ p' ⟨e.1, Finset.mem_univ _⟩ = lowB γ p e := by
    simp only [lowB, PointMatrix, p', dif_pos e.2]
  have := h γ hγ p' ⟨e.1, Finset.mem_univ _⟩ i
  rw [key] at this
  exact this

theorem classicalSpace_basis [IsPrincipalIdealRing O] (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) O (ChangeOfWeight.LoCm.classicalSpace lam s S)) := by
  have : Module.Finite O (ChangeOfWeight.LoCm.classicalSpace lam s S) := Module.Finite.iff_fg.2 (ChangeOfWeight.LoCm.classicalSpace_fg lam s S)
  have : Module.Free O (ChangeOfWeight.LoCm.classicalSpace lam s S) := Module.free_of_finite_type_torsion_free'
  exact ⟨_, ⟨Module.finBasis O _⟩⟩

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace MonomialIdentityTheorem
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem ident_none {B : Type} [CommRing B] [Algebra O B] (hE : IsEmpty L.Emb)
    (cf : CosetMonomialIndex L s S → B) (h : ∀ p, IsLimSum (Ideal.span {(0 : B)}) (fun l => cf l * cosetMonomialValue L s S B l p) 0) :
    cf = 0 := by
  classical
  have : IsEmpty S := ⟨fun e => hE.false e.1⟩
  funext ⟨c, m⟩
  have hm : ∀ m' : PositiveRootVariables L S →₀ ℕ, m' = 0 := fun m' => Subsingleton.elim _ _
  let p : Pt L s S := (c, fun e => isEmptyElim e)
  have hev : ∀ l : CosetMonomialIndex L s S, cosetMonomialValue L s S B l p = if c = l.1 then 1 else 0 := by
    rintro ⟨c', m'⟩
    rw [hm m']
    simp [cosetMonomialValue, p]
  obtain ⟨T, hT1, hT2⟩ := h p 1
  rw [pow_one, Ideal.span_singleton_eq_bot.2 rfl] at hT1 hT2
  rw [hm m]
  show cf (c, 0) = 0
  have hg : ∀ l : CosetMonomialIndex L s S, cf l * cosetMonomialValue L s S B l p = if l = (c, 0) then cf (c, 0) else 0 := by
    rintro ⟨c', m'⟩
    rw [hev, hm m']
    by_cases hc : c = c'
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  by_cases hin : ((c, 0) : CosetMonomialIndex L s S) ∈ T
  · have := Ideal.mem_bot.1 hT2
    simp only [hg, sub_zero, Finset.sum_ite_eq', if_pos hin] at this
    exact this
  · have := Ideal.mem_bot.1 (hT1 (c, 0) hin)
    simpa [hg] using this

theorem ident {B : Type} [CommRing B] [IsDomain B] [Algebra O B] {π : B} (hh : Hyp L s)
    (hcpl : IsAdicComplete (Ideal.span {π}) B) (hinj : Function.Injective (algebraMap O B)) {ϖO : O}
    (hϖO : algebraMap O B ϖO = π) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp)
    (cf : CosetMonomialIndex L s S → B) (hcf : IsNull (Ideal.span {π}) cf)
    (h : ∀ p, IsLimSum (Ideal.span {π}) (fun l => cf l * cosetMonomialValue L s S B l p) 0) : cf = 0 := by
  by_cases hπ : π = 0
  · have h0 : ϖO = 0 := hinj (by rw [hϖO, hπ, map_zero])
    have hE : IsEmpty L.Emb := ⟨fun e => hh.hτ e (zero_dvd_iff.1 (h0 ▸ hdiv e))⟩
    subst hπ
    exact ident_none hE cf h
  · exact PositiveRootVariablesFinite.ident_c L s S hcpl hπ hϖO cf hcf h
end

section
variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] {J P β : Type}
  (ev : J → P → B)

theorem null_congr {I : Ideal B} {X : Type} {g g' : X → B} (h : IsNull I g) (he : ∀ j, g j = g' j) :
    IsNull I g' := (funext he) ▸ h

theorem lim_congr {I : Ideal B} {X : Type} {g g' : X → B} {a a' : B} (h : IsLimSum I g a)
    (he : ∀ j, g j = g' j) (ha : a = a') : IsLimSum I g' a' := (funext he) ▸ ha ▸ h

theorem null_sec {I : Ideal B} {X Y : Type} {g : X × Y → B} (hg : IsNull I g) (b : Y) :
    IsNull I (fun a => g (a, b)) :=
  fun k => (hg k).preimage (fun a _ a' _ e => (Prod.ext_iff.1 e).1)

theorem rows_add {f g : P → β → B} {T T' : J × β → B} (h : Rows ϖ ev f T) (h' : Rows ϖ ev g T') :
    Rows ϖ ev (f + g) (T + T') :=
  ⟨h.1.add h'.1, fun p b => lim_congr ((h.2 p b).add (h'.2 p b))
    (fun l => by simp only [Pi.add_apply]; ring) rfl⟩

theorem rows_smul (r : B) {f : P → β → B} {T : J × β → B} (h : Rows ϖ ev f T) :
    Rows ϖ ev (r • f) (r • T) :=
  ⟨null_congr (h.1.mul_left r) (fun j => by simp), fun p b => lim_congr ((h.2 p b).mul_left r)
    (fun l => by simp only [Pi.smul_apply, smul_eq_mul]; ring) (by simp)⟩

theorem rows_zero : Rows ϖ ev (0 : P → β → B) (0 : J × β → B) :=
  ⟨IsNull.of_support ∅ (fun _ _ => rfl), fun p b => lim_congr
    (isLimSum_of_support (I := Ideal.span {algebraMap A B ϖ}) (g := fun l : J => (0 : B)) ∅ (fun _ _ => rfl))
    (fun l => by simp) (by simp)⟩

theorem rows_span {𝒱 : Set (P → β → B)} (h : ∀ f ∈ 𝒱, ∃ T, Rows ϖ ev f T) :
    ∀ f ∈ Submodule.span B 𝒱, ∃ T, Rows ϖ ev f T := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, rows_zero ϖ ev⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    exact ⟨T + T', rows_add ϖ ev hT hT'⟩
  | smul r x _ hx =>
    obtain ⟨T, hT⟩ := hx
    exact ⟨r • T, rows_smul ϖ ev r hT⟩

theorem rows_unique (hid : ∀ cf : J → B, IsNull (Ideal.span {algebraMap A B ϖ}) cf →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => cf l * ev l p) 0) → cf = 0)
    {f : P → β → B} {T T' : J × β → B} (h : Rows ϖ ev f T) (h' : Rows ϖ ev f T') : T = T' := by
  funext ⟨l, b⟩
  have key := hid (fun l => T (l, b) - T' (l, b))
    (null_congr (null_sec (h.1.add (h'.1.mul_left (-1))) b) (fun j => by simp only [Pi.add_apply]; ring))
    (fun p => lim_congr ((h.2 p b).add ((h'.2 p b).mul_left (-1)))
      (fun j => by simp only [Pi.add_apply]; ring) (by ring))
  exact sub_eq_zero.1 (congrFun key l)
end

end MonomialIdentityTheorem
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) {A : Type} [CommRing A] {ϖ : A}
  {𝔪 : Ideal A} {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]

theorem bad_iso (hh : Hyp L s) (hinj : Function.Injective (algebraMap O B)) {ϖO : O}
    (hϖO : algebraMap O B ϖO = algebraMap A B ϖ) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp)
    {lam w : L.Emb → Fin L.m → ℤ} {M₁ M₂ : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (h₁ : IsBad L s A ϖ 𝔪 B lam w M₁)
    (h₂ : IsBad L s A ϖ 𝔪 B lam w M₂) :
    ∃ (f : ProfiniteCoefficientModule.Hom M₁ M₂) (g : ProfiniteCoefficientModule.Hom M₂ M₁), (∀ x, g.1 (f.1 x) = x) ∧ ∀ y, f.1 (g.1 y) = y := by
  obtain ⟨K₁, ε₁, hK₁, hM₁, hR₁⟩ := h₁
  obtain ⟨K₂, ε₂, hK₂, hM₂, hR₂⟩ := h₂
  have hid : ∀ cf : CosetMonomialIndex L s Finset.univ → B, IsNull (Ideal.span {algebraMap A B ϖ}) cf →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => cf l * cosetMonomialValue L s Finset.univ B l p) 0) →
      cf = 0 := fun cf hcf h => MonomialIdentityTheorem.ident hh hK₁.cpl hinj hϖO hdiv cf hcf h
  have hK : K₁ = K₂ := by
    funext γ jb
    exact MonomialIdentityTheorem.rows_unique ϖ (cosetMonomialValue L s Finset.univ B) hid
      (f := fun p b' => twW L s Finset.univ B lam w γ.1 p * cosetMonomialValue L s Finset.univ B jb.1 (ptAct γ.1 p))
      ⟨NullFamilyProducts.ker_row_null hK₁ γ jb, fun p b' => hR₁ γ p jb.1 jb.2 b'⟩
      ⟨NullFamilyProducts.ker_row_null hK₂ γ jb, fun p b' => hR₂ γ p jb.1 jb.2 b'⟩
  subst hK
  obtain ⟨f, g, hgf, hfg, -⟩ := distributionModuleReindexing_holds A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ K₁ K₁ (Equiv.refl _) M₁ M₂ ε₁ ε₂ hK₁
    (fun _ => rfl) (fun _ _ _ => rfl) hM₁ hM₂
  exact ⟨f, g, hgf, hfg⟩

variable {S : Finset L.Emb} {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp)
  (u : A) (p : ℕ)

theorem gen_of_partGen (hh : Hyp L s) (hinj : Function.Injective (algebraMap O B)) {ϖO : O}
    (hϖO : algebraMap O B ϖO = algebraMap A B ϖ) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (hu : IsUniformizerNormalization u p)
    {lam i : L.Emb → Fin L.m → ℤ} (Bad : (L.Emb → Fin L.m → ℤ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (hBad : ∀ i, BadWeights L S lam i → IsBad L s A ϖ 𝔪 B lam i (Bad i)) (hi : PieceW L S lam i)
    (hne : ∃ e ∈ S, i e ≠ lam e) (M' : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (hM : SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e ∈ S, w e = i e) ∧
      (∀ e, e ∉ S → DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) ∧ IsBad L s A ϖ 𝔪 B lam w M') :
    Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ i, BadWeights L S lam i ∧ M' = Bad i) M' := by
  rcases hM with hM | ⟨w, hwS, hwo, hwB⟩
  · exact Gen.base (Or.inl hM)
  have hw : BadWeights L S lam w := by
    refine ⟨?_, fun e => ?_⟩
    · obtain ⟨e, he, hne⟩ := hne
      exact ⟨e, he, by rw [hwS e he]; exact hne⟩
    · by_cases he : e ∈ S
      · rw [hwS e he]; exact hi.1 e
      · exact hwo e he
  obtain ⟨f, g, hgf, hfg⟩ := bad_iso L s hh hinj hϖO hdiv (hBad w hw) hwB
  exact genIso A L.IwahoriTorusMonoid _ (fun N hN => Or.inl (smallSl_subsing 𝔇 t u p hu N hN)) _ _ f g hgf hfg
    (Gen.base (Or.inr ⟨w, hw, rfl⟩))

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace MonomialIdentityTheorem
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

open Classical in
def polF (B : Type) [CommRing B] [Algebra O B] {β : Type} (Q : MvPolynomial (PositiveRootVariables L S) O) (c : Cos L s)
    (b : β) : Pt L s S → β → B :=
  fun p b' => if p.1 = c ∧ b' = b then
    algebraMap O B (MvPolynomial.eval (fun v : PositiveRootVariables L S => p.2 v.1 v.2) Q) else 0

open Classical in
def polynomialCoeffFamily (B : Type) [CommRing B] [Algebra O B] {β : Type} (Q : MvPolynomial (PositiveRootVariables L S) O) (c : Cos L s)
    (b : β) : CosetMonomialIndex L s S × β → B :=
  fun lb => if lb.1.1 = c ∧ lb.2 = b then algebraMap O B (Q.coeff lb.1.2) else 0

open Classical in
theorem polynomialCoeffFamily_eq_zero {B : Type} [CommRing B] [Algebra O B] {β : Type} (Q : MvPolynomial (PositiveRootVariables L S) O)
    (c : Cos L s) (b b' : β) (l : CosetMonomialIndex L s S) (hl : l ∉ Q.support.image fun m => (c, m)) :
    polynomialCoeffFamily B Q c b (l, b') = 0 := by
  obtain ⟨c', m⟩ := l
  simp only [polynomialCoeffFamily]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 (fun hm => hl (Finset.mem_image.2 ⟨m, hm, rfl⟩)), map_zero]
  · rfl

theorem rows_polynomialCoeffFamily {A : Type} [CommRing A] (ϖ : A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
    {β : Type} (Q : MvPolynomial (PositiveRootVariables L S) O) (c : Cos L s) (b : β) :
    Rows ϖ (cosetMonomialValue L s S B) (polF B Q c b) (polynomialCoeffFamily B Q c b) := by
  classical
  refine ⟨IsNull.of_support ((Q.support.image fun m => (c, m)).image fun l => (l, b)) ?_, fun p b' => ?_⟩
  · rintro ⟨l, b'⟩ hl
    by_cases hb : b' = b
    · subst hb
      exact polynomialCoeffFamily_eq_zero Q c b' b' l (fun h => hl (Finset.mem_image.2 ⟨l, h, rfl⟩))
    · simp only [polynomialCoeffFamily, hb, and_false, if_false]
  · have hS : ∀ l ∉ Q.support.image (fun m => (c, m)), polynomialCoeffFamily B Q c b (l, b') * cosetMonomialValue L s S B l p = 0 :=
      fun l hl => by rw [polynomialCoeffFamily_eq_zero Q c b b' l hl, zero_mul]
    refine lim_congr (isLimSum_of_support _ hS) (fun _ => rfl) ?_
    rw [Finset.sum_image (fun m _ m' _ h => congrArg Prod.snd h)]
    simp only [polynomialCoeffFamily, polF, true_and]
    by_cases hb : b' = b
    · by_cases hc : p.1 = c
      · simp only [hb, hc, and_self, if_true, MvPolynomial.eval_eq, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [cosetMonomialValue, hc, if_true, Finsupp.prod, map_mul, map_prod, map_pow]
      · simp only [hb, hc, and_true, if_false, if_true]
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [cosetMonomialValue, hc, if_false, mul_zero]
    · simp [hb]
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem classicalSpace_poly (lam : L.Emb → Fin L.m → ℤ) (f : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) (hf : f ∈ ChangeOfWeight.LoCm.classicalSpace lam s S) :
    ∃ Q : Cos L s → MvPolynomial (PositiveRootVariables L S) O, ∀ p : Pt L s S,
      MvPolynomial.eval (fun v : PositiveRootVariables L S => p.2 v.1 v.2) (Q p.1) = f p := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨fun c => a.sum fun ch o => MvPolynomial.C o * MonomialClassicalSubspace.cosetMinorPolynomial L s S (fun e : S => lam e) ch c,
    fun p => ?_⟩
  rw [← ha]
  simp only [Finsupp.sum]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ch _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MonomialClassicalSubspace.eval_cosetMinorPolynomial]
  simp only [Pi.smul_apply, smul_eq_mul]
  rfl

def classicalBasisPolynomial (lam : L.Emb → Fin L.m → ℤ) {β₁ : Type} (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S)) (b₁ : β₁) :
    Cos L s → MvPolynomial (PositiveRootVariables L S) O :=
  (classicalSpace_poly lam _ (bs b₁).2).choose

theorem eval_classicalBasisPolynomial (lam : L.Emb → Fin L.m → ℤ) {β₁ : Type} (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))
    (b₁ : β₁) (p : Pt L s S) :
    MvPolynomial.eval (fun v : PositiveRootVariables L S => p.2 v.1 v.2) (classicalBasisPolynomial lam bs b₁ p.1) = (bs b₁ : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p :=
  (classicalSpace_poly lam _ (bs b₁).2).choose_spec p

theorem dEv_eq (B : Type) [CommRing B] [Algebra O B] {β β₁ : Type} (lam : L.Emb → Fin L.m → ℤ)
    (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S)) (cb : Cos L s × β₁ × β) :
    cosetBasisFunction L s S B lam bs cb = polF B (classicalBasisPolynomial lam bs cb.2.1 cb.1) cb.1 cb.2.2 := by
  funext p b
  simp only [cosetBasisFunction, polF]
  by_cases h : p.1 = cb.1 ∧ b = cb.2.2
  · rw [if_pos h, if_pos h, ← h.1, eval_classicalBasisPolynomial]
  · rw [if_neg h, if_neg h]

theorem rows_dEv {A : Type} [CommRing A] (ϖ : A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
    {β β₁ : Type} (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))
    (cb : Cos L s × β₁ × β) :
    Rows ϖ (cosetMonomialValue L s S B) (cosetBasisFunction L s S B lam bs cb) (polynomialCoeffFamily B (classicalBasisPolynomial lam bs cb.2.1 cb.1) cb.1 cb.2.2) := by
  rw [dEv_eq]
  exact rows_polynomialCoeffFamily ϖ B _ _ _
end

end MonomialIdentityTheorem
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) {A : Type} [CommRing A]
  (ϖ : A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B] {β β₁ : Type} [DecidableEq β]
  (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S))

open Classical in
theorem rowFunction_eq_cosetBasisFunction (j : FIx L s S (β₁ × β) 0) (hj : j.1.2 = 0) :
    (fun (p : Pt L s S) (b : β) => if p.1 = j.1.1 ∧ b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
        algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0) =
      cosetBasisFunction L s S B lam bs (j.1.1, j.2.1) := by
  funext p b
  unfold cosetBasisFunction
  split_ifs with h1
  · have : cosetMonomialValue L s S B j.1 p = 1 := by
      unfold cosetMonomialValue
      rw [if_pos h1.1, hj]
      simp
    rw [this, one_mul]
  · rfl

variable {P M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B))
  (ε0 : M0.X ≃ₗ[A] (FIx L s S (β₁ × β) 0 → B)) (ι : P.X →ₗ[A] M0.X)

open Classical in
theorem iota_mem_kZero
    (hrow : ∀ x (j : FIx L s S (β₁ × β) 0) T, Rows ϖ (cosetMonomialValue L s S B)
      (fun p b => if p.1 = j.1.1 ∧ b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
        algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0) T →
      ε0 (ι x) j = pair ϖ T (εP x)) (x : P.X) :
    ι x ∈ kZero L s S ε0 ↔ x ∈ AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (Set.range (cosetBasisFunction L s S B lam bs)) := by
  constructor
  · rintro h f ⟨cb, rfl⟩ T hT
    let j : FIx L s S (β₁ × β) 0 := ((cb.1, 0), ((cb.2.1, cb.2.2), ⟨∅, Finset.card_empty⟩))
    have e := hrow x j T (by rw [rowFunction_eq_cosetBasisFunction L s S lam bs j rfl]; exact hT)
    rw [← e]
    exact h j rfl
  · intro h j hj
    have hT := MonomialIdentityTheorem.rows_dEv ϖ B lam bs (j.1.1, j.2.1)
    rw [hrow x j _ (by rw [rowFunction_eq_cosetBasisFunction L s S lam bs j hj]; exact hT)]
    exact h _ ⟨_, rfl⟩ _ hT

open Classical in
theorem coker_tors
    (hrow : ∀ x (j : FIx L s S (β₁ × β) 0) T, Rows ϖ (cosetMonomialValue L s S B)
      (fun p b => if p.1 = j.1.1 ∧ b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
        algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0) T →
      ε0 (ι x) j = pair ϖ T (εP x)) (p c : ℕ)
    (hsat : ∀ w : Cos L s × β₁ × β → B, ∃ x : P.X, ∀ cb T, Rows ϖ (cosetMonomialValue L s S B) (cosetBasisFunction L s S B lam bs cb) T →
      pair ϖ T (εP x) = (p : B) ^ c * w cb) (y : M0.X) :
    ∃ x : P.X, (kZero L s S ε0).mkQ (ι x) = ((p : ℕ) : A) ^ c • (kZero L s S ε0).mkQ y := by
  obtain ⟨x, hx⟩ := hsat fun cb => ε0 y ((cb.1, 0), ((cb.2.1, cb.2.2), ⟨∅, Finset.card_empty⟩))
  refine ⟨x, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  intro j hj
  have hT := MonomialIdentityTheorem.rows_dEv ϖ B lam bs (j.1.1, j.2.1)
  rw [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply,
    hrow x j _ (by rw [rowFunction_eq_cosetBasisFunction L s S lam bs j hj]; exact hT), hx _ _ hT]
  have hj' : (((j.1.1, 0), ((j.2.1.1, j.2.1.2), ⟨∅, Finset.card_empty⟩)) : FIx L s S (β₁ × β) 0) = j :=
    Prod.ext (Prod.ext rfl hj.symm) (Prod.ext rfl (Subtype.ext (Finset.card_eq_zero.1 j.2.2.2).symm))
  simp only at hj' ⊢
  rw [hj', Algebra.smul_def, map_pow, map_natCast, sub_self]

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem clEndOf (h1 : PassOne) (h2 : PartGen) (hF : FormKer) (hT : TorsT0) (hC : FHypEx) (hS : SatLev) :
    ClEnd := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β _ _ lam R K M ε Tp _ U 𝔇 t u p Bad hh hlam hU bs ϖO hCl hinj
    hA hB hAB hPID hUniv hpd hϖO hdiv hR hK hM hRep hD hcls htf hu hc hBad
  classical
  let _ : Fintype (UnipotentCoordinates.PositiveRoot L.m) := by unfold UnipotentCoordinates.PositiveRoot; infer_instance
  let _ : LinearOrder (PositiveRootVariables L S) := LinearOrder.lift' (Fintype.equivFin (PositiveRootVariables L S)) (Equiv.injective _)
  have : Finite (Cos L s) := hh.fin
  have : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B := hK.cpl
  have hπ : algebraMap A B ϖ ≠ 0 := fun h => one_ne_zero (htf 1 (by rw [h, zero_mul]))
  let 𝒮 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid → Prop := fun M' => SmallSl 𝔇 t u p M' ∨ ∃ i, BadWeights L S lam i ∧ M' = Bad i
  have h0 : ∀ N : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, Subsingleton N.X → 𝒮 N := fun N hN => Or.inl (DeRhamCokernelTorsion.smallSl_subsing 𝔇 t u p hu N hN)
  obtain ⟨n, ⟨bs₁⟩⟩ := DeRhamCokernelTorsion.classicalSpace_basis L s lam S
  have hU₁ := DeRhamCokernelTorsion.lowUp_sub L s hUniv S
  let RA := clMat L s hh lam hlam Sᶜ hU bs B
  let R₁ := clMat L s hh lam hlam S hU₁ bs₁ B
  have hRA1 : RA 1 = 1 := DeRhamCokernelTorsion.clMat_one L s hh lam hlam Sᶜ hU bs B
  have hRAm : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, RA (γ * γ') = RA γ' * RA γ := fun γ hγ γ' hγ' =>
    DeRhamCokernelTorsion.clMat_mul L s hh lam hlam Sᶜ hU bs B γ hγ γ' hγ'
  have hk1 : kron R₁ RA 1 = 1 := DeRhamCokernelTorsion.kron_one (DeRhamCokernelTorsion.clMat_one L s hh lam hlam S hU₁ bs₁ B) hRA1
  have hkm : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, kron R₁ RA (γ * γ') = kron R₁ RA γ' * kron R₁ RA γ :=
    fun γ hγ γ' hγ' => DeRhamCokernelTorsion.kron_mul (DeRhamCokernelTorsion.clMat_mul L s hh lam hlam S hU₁ bs₁ B γ hγ γ' hγ')
      (hRAm γ hγ γ' hγ')
  have hRAR : ∀ γ : L.IwahoriTorusMonoid, RA γ.1 = R γ.1 := fun γ => by
    funext b' b
    rw [hR γ b' b]
    simp [RA, clMat, γ.2]
  have hRepA : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1)
      (clW B β (fun e : S => lam e) RA γ.1) (K γ) := fun γ => by
    have e : clW (s := s) B β (fun e : S => lam e) RA γ.1 = clW (s := s) B β (fun e : S => lam e) R γ.1 := by
      funext p'
      simp only [clW, hRAR γ]
    rw [e]
    exact hRep γ
  obtain ⟨ch, hFH, hch0⟩ := hC F O L s S A ϖ 𝔪 B (Fin n × β) (kron R₁ RA) ϖO hh hCl hinj hϖO hdiv hK.mem
    hK.fin hπ hk1 hkm
  have hKf := hF F O L s S A ϖ 𝔪 B (Fin n × β) (kron R₁ RA) ch hFH
  choose Mf εf hMf using fun k => exists_distributionModule A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ (hKf k)
  obtain ⟨bd, hbd⟩ := DeRhamCokernelTorsion.bd_ex L s S ϖ (kron R₁ RA) ch hFH Mf εf hKf hMf
  obtain ⟨hchain, Q, ι, q, hses, hrow, hQ⟩ := h1 F O L s S A ϖ 𝔪 B β (Fin n) lam RA hh hlam hU₁ bs₁ ch Mf εf
    M K ε hCl hinj hB hPID ⟨ϖO, hϖO, hdiv⟩ hFH hRA1 hRAm hMf hK hM hRepA
  have exists_opens_agree_mem : ∀ G, (∃ i, PieceW L S lam i ∧ (∃ e ∈ S, i e ≠ lam e) ∧ IsPart L s S A ϖ 𝔪 B β lam i RA G) →
      Gen 𝒮 G := by
    rintro G ⟨i, hi, hne, hG⟩
    exact DeRhamCokernelTorsion.gen_trans (DeRhamCokernelTorsion.gen_of_partGen L s 𝔇 t u p hh hinj hϖO hdiv hu Bad hBad hi hne)
      (h2 F O L s S A ϖ 𝔪 B β lam lam i hh hlam hU bs Tp U 𝔇 t u p ϖO G hCl hinj hA hB hϖO hdiv hK.mem
        hK.cpl hK.fin hUniv hD hcls htf hu hc hPID (fun _ _ => rfl) hi hG)
  have hGk : ∀ k, 1 ≤ k → Gen 𝒮 (Mf k) := fun k hk => DeRhamCokernelTorsion.gen_of_chainOf 𝒮 h0 exists_opens_agree_mem (hchain k hk)
  have hGQ : Gen 𝒮 Q := DeRhamCokernelTorsion.gen_of_chainOf 𝒮 h0 exists_opens_agree_mem hQ
  have hK0 := DeRhamCokernelTorsion.kZero_stable L s S ϖ (kron R₁ RA) ch (εf 0) (hMf 0)
  obtain ⟨c₁, hc₁⟩ := hc
  have hTT := hT F O L s S A ϖ 𝔪 B (Fin n × β) (kron R₁ RA) ch p c₁ Mf εf bd hFH hMf hbd hch0 hc₁
  have hdr := deRham_hom F O L s S A ϖ 𝔪 B (Fin n × β) (kron R₁ RA) ch hFH
  have hG0 : Gen 𝒮 (stableSubmoduleFiltered (Mf 0) (DeRhamCokernelTorsion.kZero L s S (εf 0)) hK0) :=
    resolution_splicing_holds A L.IwahoriTorusMonoid Tp U 𝔇 t u p c₁ (Fintype.card (PositiveRootVariables L S)) 𝒮 Mf bd _ hK0 hu (fun P hP => Or.inl hP)
      (DeRhamCokernelTorsion.bd_bd L s S ϖ Mf εf bd hbd)
      (fun k hk => DeRhamCokernelTorsion.subsingleton_forms_of_card_lt L s S k hk (Mf k) (εf k))
      (DeRhamCokernelTorsion.range_le_kZero L s S ϖ (εf 0) (εf 1) (bd 0) (hbd 0))
      (fun k hk hr => degreePreservingMapStrict₂ A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ _ _ (Mf (k + 1)) (Mf k) (εf (k + 1)) (εf k)
        (dMat L s S ϖ k) (bd k) (hKf (k + 1)) (hKf k) (hMf (k + 1)) (hMf k) hB
        (fun j' j h => (hdr k).2.1 j' j h) (hbd k) hk hr)
      (torsDc A L.IwahoriTorusMonoid Tp U 𝔇 t ⟨L.t0, L.t0_mem⟩ p c₁ (Mf 0) _ _ hD.2.1 hK0 (SmallSlopeDevissage.stable_range₂ (bd 0))
        fun x hx => hTT.1 x fun j hj => hx j hj)
      (fun k => torsDc A L.IwahoriTorusMonoid Tp U 𝔇 t ⟨L.t0, L.t0_mem⟩ p c₁ (Mf (k + 1)) _ _ hD.2.1
        (SmallSlopeDevissage.stable_ker₂ (bd k)) (SmallSlopeDevissage.stable_range₂ (bd (k + 1))) fun x hx => hTT.2 k x hx)
      hGk
  let φ := ClassicalExactSequences.stableQuotientProjection (Mf 0) _ hK0
  have hφk : LinearMap.ker φ.1 = DeRhamCokernelTorsion.kZero L s S (εf 0) := Submodule.ker_mkQ _
  have hφ : IsStableSubmodule₅ (Mf 0) (LinearMap.ker φ.1) := by rw [hφk]; exact hK0
  have hGφ : Gen 𝒮 (stableSubmoduleFiltered (Mf 0) (LinearMap.ker φ.1) hφ) := StableChainSuccessiveQuotient.generated_submodule_congr 𝒮 (Mf 0) hK0 hφ hφk.symm hG0
  obtain ⟨N, hN, hNeq, hNle, hNmv⟩ := classicalAnnihilatorChain_holds F O L s S A ϖ 𝔪 B β lam R M K ε Tp U 𝔇 t ϖO hh hCl hinj hϖO hdiv
    hlam hK hM hRep hD hcls
  obtain ⟨⟨c₂, hsat⟩, hAnn⟩ := hS F O L s S A ϖ 𝔪 B β (Fin n) lam RA bs₁ M K ε p ϖO hh hinj hpd hϖO hdiv hlam
    hK hM
  have hker : N s = LinearMap.ker (φ.1.comp ι.1) := by
    ext x
    rw [← SetLike.mem_coe, hNeq s, ← hAnn, LinearMap.mem_ker, LinearMap.comp_apply,
      ← DeRhamCokernelTorsion.iota_mem_kZero L s S ϖ lam bs₁ ε (εf 0) ι.1 hrow x]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  have hDl : ∀ i, 𝔪 ^ i • (⊤ : Submodule A M.X) ≤ M.F i := fun i =>
    Submodule.smul_le.2 fun r hr x _ => (hM.fil i _).2 fun j => by
      rw [map_smul, Pi.smul_apply, Algebra.smul_def]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr))
  have hcok : ∀ w : (stableQuotientFiltered (Mf 0) _ hK0).X, ((p : ℕ) : A) ^ c₂ • w ∈ LinearMap.range (φ.1.comp ι.1) := by
    intro w
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨x, hx⟩ := DeRhamCokernelTorsion.coker_tors L s S ϖ lam bs₁ ε (εf 0) ι.1 hrow p c₂ hsat y
    exact ⟨x, hx⟩
  have hGN := clAsmC A L.IwahoriTorusMonoid Tp U 𝔇 t u p c₂ s 𝔪 𝒮 M (Mf 0) Q (stableQuotientFiltered (Mf 0) _ hK0) ι q φ N hN hφ hA
    (DeRhamCokernelTorsion.finite_quo L s S (εf 0) hK0) (DeRhamCokernelTorsion.fil_quo L s S hK.mem (εf 0) _ (hMf 0) hK0) hDl hu
    (fun P hP => Or.inl hP) hses hGQ hGφ hcok hNle hker hNmv
  exact ⟨N 0, hN 0, hNeq 0, hGN, subQ A L.IwahoriTorusMonoid M (N 0) (hN 0)⟩

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace MonomialIdentityTheorem
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem cosetRep_self (p : Pt L s S) : levelCoset s p = p.1 := p.1.mk_rep

theorem clV_span (B : Type) [CommRing B] [Algebra O B] {β β₁ : Type} [DecidableEq β] [Fintype β₁]
    (hfin : Finite (Cos L s)) (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S)) :
    clV (s := s) (S := S) B β (fun e : S => lam e) s ⊆
      (Submodule.span B (Set.range (cosetBasisFunction L s S B (β := β) lam bs)) : Set (Pt L s S → β → B)) := by
  classical
  have := Fintype.ofFinite (Cos L s)
  rintro f ⟨φ, ch, b₀, rfl⟩
  refine SetLike.mem_coe.2 ?_
  let x : ChangeOfWeight.LoCm.classicalSpace lam s S := ⟨ChangeOfWeight.LoCm.clFn lam s S ch, Submodule.subset_span ⟨ch, rfl⟩⟩
  have hrep : ∀ p : Pt L s S, ChangeOfWeight.LoCm.clFn lam s S ch p =
      ∑ b₁, bs.repr x b₁ * (bs b₁ : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p := by
    intro p
    have := congrArg (fun y : ChangeOfWeight.LoCm.classicalSpace lam s S => (y : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) (bs.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  convert (Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun b₁ _ =>
    Submodule.smul_mem _ (φ c * algebraMap O B (bs.repr x b₁)) (Submodule.subset_span ⟨(c, b₁, b₀), rfl⟩) :
    (∑ c : Cos L s, ∑ b₁ : β₁, (φ c * algebraMap O B (bs.repr x b₁)) • cosetBasisFunction L s S B lam bs (c, b₁, b₀)) ∈
      Submodule.span B (Set.range (cosetBasisFunction L s S B lam bs))) using 1
  funext p b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cosetBasisFunction]
  rw [Finset.sum_eq_single p.1 ?_ (by simp)]
  · by_cases hb : b = b₀
    · simp only [hb, and_self, if_true, cosetRep_self]
      rw [← map_prod, show ∏ e : S, minorMonomial (wMult (lam e)) (ch e) (pointMatrixIntegral₂ p e) = ChangeOfWeight.LoCm.clFn lam s S ch p from rfl,
        hrep, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [map_mul, mul_assoc]
    · simp [hb]
  · intro c _ hc
    simp [Ne.symm hc]
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem dEv_span (B : Type) [CommRing B] [Algebra O B] {β β₁ : Type} [DecidableEq β]
    (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S)) (cb : Cos L s × β₁ × β) :
    cosetBasisFunction L s S B lam bs cb ∈ Submodule.span B (clV (s := s) (S := S) B β (fun e : S => lam e) s) := by
  classical
  obtain ⟨c, b₁, b⟩ := cb
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (bs b₁).2
  let g : (∀ e : S, Mono (wMult (lam e))) → Pt L s S → β → B := fun ch p b' =>
    if b' = b then (fun c' => if c' = c then (1 : B) else 0) (levelCoset s p) *
      ∏ e : S, algebraMap O B (minorMonomial (wMult (lam e)) (ch e) (pointMatrixIntegral₂ p e)) else 0
  have hg : ∀ ch, g ch ∈ clV (s := s) (S := S) B β (fun e : S => lam e) s := fun ch =>
    ⟨fun c' => if c' = c then (1 : B) else 0, ch, b, rfl⟩
  convert (Submodule.sum_mem _ fun ch _ => Submodule.smul_mem _ (algebraMap O B (a ch))
    (Submodule.subset_span (hg ch)) : (∑ ch ∈ a.support, algebraMap O B (a ch) • g ch) ∈ _) using 1
  funext p b'
  simp only [cosetBasisFunction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, cosetRep_self]
  rw [← ha]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  by_cases h : p.1 = c ∧ b' = b
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun ch _ => ?_
    rw [if_pos h.2, if_pos h.1, one_mul, ← map_prod]
    rfl
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun ch _ => ?_).symm
    by_cases hb : b' = b
    · rw [if_pos hb, if_neg (fun hc => h ⟨hc, hb⟩), zero_mul, mul_zero]
    · rw [if_neg hb, mul_zero]

theorem ann_eq {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra O B] (β β₁ : Type) [Fintype β] [DecidableEq β] [Fintype β₁]
    (lam : L.Emb → Fin L.m → ℤ) (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s S)) (P : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (KP : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (εP : P.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)) (ϖO : O)
    (hh : Hyp L s) (hinj : Function.Injective (algebraMap O B)) (hϖO : algebraMap O B ϖO = algebraMap A B ϖ)
    (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp)
    (hK : Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) KP)
    (hD : IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) KP P εP) :
    AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (Set.range (cosetBasisFunction L s S B lam bs)) =
      AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (clV (s := s) (S := S) B β (fun e : S => lam e) s) := by
  have hA := (annK A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S) (Pt L s S) β (fun jb => monomialWeightedDegree₂ L s S jb.1) (cosetMonomialValue L s S B) KP P εP
    hK hD (ident hh hK.cpl hinj hϖO hdiv)).2.1
  ext x
  constructor
  · intro hx f hf T hT
    exact hA _ (by rintro _ ⟨cb, rfl⟩; exact ⟨_, rows_dEv ϖ B lam bs cb⟩) x hx f 1 one_ne_zero
      (by rw [one_smul]; exact clV_span B hh.fin lam bs hf) T hT
  · intro hx f hf T hT
    obtain ⟨cb, rfl⟩ := hf
    exact hA _ (MonomialClassicalSubspace.rows_clV L s S ϖ B β _ s hh.fin) x hx _ 1 one_ne_zero
      (by rw [one_smul]; exact dEv_span B lam bs cb) T hT
end

end MonomialIdentityTheorem
end PhiModuleTheory.O

end
end
