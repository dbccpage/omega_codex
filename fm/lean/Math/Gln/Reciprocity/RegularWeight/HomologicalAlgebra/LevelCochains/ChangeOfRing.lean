import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.Patching.ExtendingPoints
section

open DerivedPatching DerivedPatching.PrimaryPartComplex

noncomputable section
namespace NormFunctor.CochainChangeOfRing
section gen
variable {T T' : Type} [CommRing T] [CommRing T'] {C : Cx T} {C' : Cx T'} {𝔟 : Ideal T}
  {p : ∀ j, C.X j →+ C'.X j}

def pZ (p : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v))
    (hk : ∀ j v, v ∈ (𝔟 • ⊤ : Submodule T (C.X j)) → p j v = 0) (j : ℕ) :
    C.Z 𝔟 j →+ C'.H ⊥ j where
  toFun z := Submodule.Quotient.mk ⟨p j z.1, (mem_Z_bot _ _ _).2 (by rw [← hd]; exact hk _ _ z.2)⟩
  map_zero' := by
    rw [← Submodule.Quotient.mk_zero]; congr 1; exact Subtype.ext (map_zero _)
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ _ _)

theorem hEqv (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v))
    (hu : ∀ j, Function.Surjective (p j)) (hk : ∀ j v, p j v = 0 ↔ v ∈ (𝔟 • ⊤ : Submodule T (C.X j))) (j : ℕ) :
    Nonempty (C.H 𝔟 j ≃ C'.H ⊥ j) := by
  have hk' := fun j v => (hk j v).2
  let S := (C.B j ⊔ 𝔟 • ⊤).submoduleOf (C.Z 𝔟 j)
  have hW : S.toAddSubgroup ≤ (pZ p hd hk' j).ker := by
    rintro ⟨z, hz⟩ hw
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 (show z ∈ C.B j ⊔ 𝔟 • ⊤ from hw)
    refine (AddMonoidHom.mem_ker).2 ((mk_eq_zero_bot C' j _).2 ?_)
    show p j (b + t) ∈ _
    rw [map_add, hk' _ _ ht, add_zero]
    exact p_B hd hb
  let g : C.H 𝔟 j →+ C'.H ⊥ j := QuotientAddGroup.lift S.toAddSubgroup (pZ p hd hk' j) hW
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, e⟩ := p_B' hd ((mk_eq_zero_bot C' j _).1 hx) hu
    refine (Submodule.Quotient.mk_eq_zero _).2 (show z ∈ C.B j ⊔ 𝔟 • ⊤ from ?_)
    have : z - b ∈ (𝔟 • ⊤ : Submodule T (C.X j)) := (hk _ _).1 (by rw [map_sub, e, sub_self])
    rw [show z = b + (z - b) by abel]
    exact Submodule.add_mem_sup hb this
  · intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := hu j z
    have hy : y ∈ C.Z 𝔟 j := (hk _ _).1 (by rw [hd]; exact (mem_Z_bot _ _ _).1 hz)
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩

theorem smul_top_sum {N : Type} [AddCommGroup N] [Module T N] {n : ℕ} (b : Fin n → T)
    {x : N} (hx : x ∈ (Ideal.span (Set.range b) • ⊤ : Submodule T N)) : ∃ c : Fin n → N, x = ∑ i, b i • c i := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun x y ⟨c, hc⟩ ⟨c', hc'⟩ => ?_)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 hr
    refine ⟨fun i => a i • y, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, mul_smul]
  · exact ⟨c + c', by simp [hc, hc', smul_add, Finset.sum_add_distrib]⟩

theorem pi_mem {𝔟 : Ideal T} (h𝔟 : 𝔟.FG) {κ N : Type} [AddCommGroup N] [Module T N] (v : κ → N)
    (hv : ∀ g, v g ∈ (𝔟 • ⊤ : Submodule T N)) : v ∈ (𝔟 • ⊤ : Submodule T (κ → N)) := by
  obtain ⟨n, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h𝔟
  choose c hc using fun g => smul_top_sum b (hv g)
  have : v = ∑ i, b i • (fun g => c g i) := by
    ext g; simp [hc g]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial

theorem pi_val {𝔟 : Ideal T} {κ N : Type} [AddCommGroup N] [Module T N] {v : κ → N}
    (hv : v ∈ (𝔟 • ⊤ : Submodule T (κ → N))) (g : κ) : v g ∈ (𝔟 • ⊤ : Submodule T N) := by
  refine Submodule.smul_induction_on hv (fun r hr y _ => ?_) (fun x y hx hy => Submodule.add_mem _ hx hy)
  exact Submodule.smul_mem_smul hr trivial
end gen

section co
variable {T T' Γ N N' : Type} [CommRing T] [CommRing T'] [Group Γ] [AddCommGroup N] [Module T N]
  [AddCommGroup N'] [Module T' N'] (ρ : Representation T Γ N) (ρ' : Representation T' Γ N')

theorem co_d (j : ℕ) (v : (inhomogeneousCochainComplex ρ).X j) (g : Fin (j + 1) → Γ) :
    ((inhomogeneousCochainComplex ρ).d j v : (Fin (j + 1) → Γ) → N) g =
      ρ (g 0) ((v : (Fin j → Γ) → N) fun i => g i.succ) + Finset.univ.sum fun k : Fin (j + 1) =>
        (-1 : T) ^ ((k : ℕ) + 1) • (v : (Fin j → Γ) → N) (Fin.contractNth k (· * ·) g) := by
  show (((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d j (j + 1)).hom v) g = _
  rw [groupCohomology.inhomogeneousCochains.d_def]
  rfl

theorem neg_pow_u (u : N →+ N') (m : ℕ) (x : N) : u ((-1 : T) ^ m • x) = (-1 : T') ^ m • u x := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

variable {ρ ρ'}
def pX (u : N →+ N') (j : ℕ) : (inhomogeneousCochainComplex ρ).X j →+ (inhomogeneousCochainComplex ρ').X j where
  toFun v := fun g => u ((v : (Fin j → Γ) → N) g)
  map_zero' := funext fun _ => map_zero u
  map_add' x y := funext fun _ => map_add u _ _

theorem pX_comm_differential (u : N →+ N') (hu : ∀ γ x, u (ρ γ x) = ρ' γ (u x)) (j : ℕ) (v : (inhomogeneousCochainComplex ρ).X j) :
    pX (ρ := ρ) (ρ' := ρ') u (j + 1) ((inhomogeneousCochainComplex ρ).d j v) = (inhomogeneousCochainComplex ρ').d j (pX u j v) := by
  refine funext fun g => ?_
  rw [co_d ρ' j]
  show u (((inhomogeneousCochainComplex ρ).d j v : (Fin (j + 1) → Γ) → N) g) = _
  rw [co_d ρ j, map_add, map_sum, hu]
  congr 1
  exact Finset.sum_congr rfl fun k _ => neg_pow_u u _ _
end co
end NormFunctor.CochainChangeOfRing
end
end
section

open DerivedPatching DerivedPatching.PrimaryPartComplex

noncomputable section
namespace NormFunctor.ChangeOfRingAnnihilation
section gen
variable {T : Type} [CommRing T]

theorem smul_kill (C : Cx T) (j : ℕ) (t : T) :
    (∀ y : C.H ⊥ j, t • y = 0) ↔ ∀ z ∈ C.Z ⊥ j, t • z ∈ C.B j := by
  constructor
  · intro h z hz
    have := h (Submodule.Quotient.mk ⟨z, hz⟩)
    rw [← Submodule.Quotient.mk_smul] at this
    exact (mk_eq_zero_bot C j _).1 this
  · intro h y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul]
    exact (mk_eq_zero_bot C j _).2 (h z hz)
end gen

section co
variable {T' Γ N' : Type} [CommRing T'] [Group Γ] [AddCommGroup N'] [Module T' N']
  (ρ' : Representation T' Γ N')

theorem gcEquiv (j : ℕ) : Nonempty (groupCohomology (Rep.of ρ') j ≃ₗ[T'] (inhomogeneousCochainComplex ρ').H ⊥ j) :=
  homEquiv (groupCohomology.inhomogeneousCochains (Rep.of ρ')) j

theorem gc_kill (j : ℕ) (t : T') :
    (∀ y : groupCohomology (Rep.of ρ') j, t • y = 0) ↔ ∀ z ∈ (inhomogeneousCochainComplex ρ').Z ⊥ j, t • z ∈ (inhomogeneousCochainComplex ρ').B j := by
  obtain ⟨e⟩ := gcEquiv ρ' j
  rw [← smul_kill]
  constructor
  · intro h y
    have := h (e.symm y)
    rw [← map_smul, LinearEquiv.map_eq_zero_iff] at this
    exact this
  · intro h y
    have := h (e y)
    rw [← map_smul, LinearEquiv.map_eq_zero_iff] at this
    exact this
end co
end NormFunctor.ChangeOfRingAnnihilation

open NormFunctor.CochainChangeOfRing NormFunctor.ChangeOfRingAnnihilation

theorem NormFunctor.C.coRedM : NormFunctor.C.CoRed := by
  intro T T' Γ N N' _ _ _ _ _ _ _ ρ ρ' 𝔟 u h𝔟 hs hk he j
  have hd := pX_comm_differential (ρ := ρ) (ρ' := ρ') u he
  have hu : ∀ j, Function.Surjective (pX (ρ := ρ) (ρ' := ρ') u j) := fun j w => by
    choose c hc using fun y => hs y
    exact ⟨fun g => c ((w : (Fin j → Γ) → N') g), funext fun g => hc _⟩
  have hK : ∀ j (v : (inhomogeneousCochainComplex ρ).X j), pX (ρ := ρ) (ρ' := ρ') u j v = 0 ↔ v ∈ (𝔟 • ⊤ : Submodule T ((inhomogeneousCochainComplex ρ).X j)) :=
    fun j v => ⟨fun h => pi_mem h𝔟 (N := N) v fun g => (hk _).1 (congrFun h g),
      fun h => funext fun g => (hk _).2 (pi_val (N := N) h g)⟩
  refine ⟨?_, fun f f' hf => ?_⟩
  · obtain ⟨e⟩ := hEqv hd hu hK j
    obtain ⟨e'⟩ := gcEquiv ρ' j
    exact ⟨e.trans e'.symm.toEquiv⟩
  have hp : ∀ v : (inhomogeneousCochainComplex ρ).X j, pX (ρ := ρ) (ρ' := ρ') u j (f • v) = f' • pX (ρ := ρ) (ρ' := ρ') u j v :=
    fun v => funext fun g => hf _
  rw [gc_kill]
  constructor
  · intro h z hz
    obtain ⟨v, rfl⟩ := hu j z
    have hv : v ∈ (inhomogeneousCochainComplex ρ).Z 𝔟 j := (hK _ _).1 (by rw [hd]; exact (mem_Z_bot _ _ _).1 hz)
    obtain ⟨b, hb, t, ht, e⟩ := Submodule.mem_sup.1 (h v hv)
    rw [← hp, ← e, map_add, (hK _ _).2 ht, add_zero]
    exact p_B hd hb
  · intro h v hv
    have hz : pX (ρ := ρ) (ρ' := ρ') u j v ∈ (inhomogeneousCochainComplex ρ').Z ⊥ j :=
      (mem_Z_bot _ _ _).2 (by rw [← hd]; exact (hK _ _).2 hv)
    have h1 := h _ hz
    rw [← hp] at h1
    obtain ⟨b, hb, e⟩ := p_B' hd h1 hu
    have : f • v - b ∈ (𝔟 • ⊤ : Submodule T ((inhomogeneousCochainComplex ρ).X j)) := (hK _ _).1 (by rw [map_sub, e, sub_self])
    rw [show f • v = b + (f • v - b) by abel]
    exact Submodule.add_mem_sup hb this

theorem NormFunctor.C.coSumM : NormFunctor.C.CoSum := by
  intro T T' Γ N N' _ _ _ _ _ _ _ ρ ρ' r u f f' he hf j hy v hv
  rw [Submodule.bot_smul, sup_bot_eq]
  rw [gc_kill] at hy
  let q : Fin r → (N →+ N') := fun i => (Pi.evalAddMonoidHom _ i).comp u.toAddMonoidHom
  have hq : ∀ i x, q i x = u x i := fun _ _ => rfl
  have hd : ∀ i, _ := fun i => pX_comm_differential (ρ := ρ) (ρ' := ρ') (q i) (fun γ x => he γ x i)
  have hz : ∀ i, pX (ρ := ρ) (ρ' := ρ') (q i) j v ∈ (inhomogeneousCochainComplex ρ').Z ⊥ j := fun i =>
    (mem_Z_bot _ _ _).2 (by rw [← hd, (mem_Z_bot _ _ _).1 hv, map_zero])
  have hB := fun i => hy _ (hz i)
  have hval : ∀ i g, (f' • pX (ρ := ρ) (ρ' := ρ') (q i) j v : (Fin j → Γ) → N') g = u (f • (v : (Fin j → Γ) → N) g) i :=
    fun i g => (hf _ i).symm
  cases j with
  | zero =>
    refine (show f • v = 0 from funext fun g => u.injective (funext fun i => ?_))
    have h0 : f' • pX (ρ := ρ) (ρ' := ρ') (q i) 0 v = 0 := hB i
    have := hval i g
    rw [h0] at this
    have e0 : u (0 : N) i = 0 := by simp
    exact this.symm.trans e0.symm
  | succ j =>
    choose w hw using hB
    let x : (inhomogeneousCochainComplex ρ).X j := fun g => u.symm fun i => (w i : (Fin j → Γ) → N') g
    have hx : ∀ i, pX (ρ := ρ) (ρ' := ρ') (q i) j x = w i := fun i => funext fun g => by
      show u (u.symm _) i = _
      rw [AddEquiv.apply_symm_apply]
    refine ⟨x, funext fun g => u.injective (funext fun i => ?_)⟩
    have h1 := hd i j x
    rw [hx, hw] at h1
    exact (congrFun h1 g).trans (hval i g)
end
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv firstS)
open ArithmeticGroupCohomology (Level Fn transl)
open DerivedPatching (Cx cc)
open NormFunctor.InvariantVectorLiftKernel NormFunctor.FunctionReductionMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.C

set_option maxHeartbeats 1000000 in
theorem oneLevM (h1 : NormFunctor.C.LevelDiamondHeckeModule) (h2 : NormFunctor.C.FnQ) (h3 : NormFunctor.C.HCoind) (h4 : NormFunctor.C.HExact) : NormFunctor.C.OneLev := by
  intro l _ E m q D _ fd hm
  obtain ⟨ϖ, hϖ, e, he, hle⟩ := UniformizerQuotient.exists_uniformizer_span_prime_eq_span_pow fd
  obtain ⟨G, hG⟩ := PatchingLevelMaps.levA h1 l E m q D fd hm ϖ hϖ e he hle
  refine ⟨G, fun k hk => ?_⟩
  obtain ⟨b₀, hb₀⟩ := hG k hk
  refine ⟨b₀ + k + 1, fun b hb => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hb₀ b (by omega)
  refine ⟨n₀, fun n hn F _ _ 𝒢 Γ _ _ K I₀ X₀ Y a₀ ι d W hsys hfinK hfinI => ?_⟩
  have heb : 0 < e * b := Nat.mul_pos he (by omega)
  have hkeb : k ≤ e * b := le_trans (by omega) (Nat.le_mul_of_pos_left b he)
  have hϖmax : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 hϖ.1
  obtain ⟨v, hv⟩ := NormFunctor.C.filtExM l E ϖ fd hϖ
  obtain ⟨r₀, hr₀⟩ := hv (q * 1) k
  obtain ⟨hfinQ, -, -, Nn, ν₀, hν₀⟩ := hr₀ (e * b) heb hk
  obtain ⟨ν₁, hν₁⟩ := CohomologyAnnihilatorReduction.nuEx hle ν₀ hν₀
  obtain ⟨A, iA, σA, hσs, hσk⟩ : ∃ (A : Type) (_ : CommRing A) (σA : PS E (q * 1) →+* A),
      Function.Surjective σA ∧ RingHom.ker σA = uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k :=
    ⟨_, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let _ : Algebra (OE E) A := (σA.comp MvPowerSeries.C).toAlgebra
  have halg : ∀ o, algebraMap (OE E) A o = σA (MvPowerSeries.C o) := fun _ => rfl
  have : Finite A := Finite.of_equiv _ (CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).toEquiv
  have : IsNoetherianRing A := inferInstance
  obtain ⟨ν, hν⟩ : ∃ ν : A ≃+ (Fin Nn → IntegersModPrimePow E b), ∀ (o : OE E) x, ν (algebraMap (OE E) A o * x) = o • ν x :=
    ⟨(CohomologyAnnihilatorReduction.powerSeriesQuotEquiv _ σA hσs hσk).symm.toAddEquiv.trans ν₁, fun o x => by
      simp only [AddEquiv.trans_apply, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, map_mul, halg,
        CohomologyAnnihilatorReduction.powerSeriesQuotEquiv_symm_apply]
      rw [← CohomologyAnnihilatorReduction.alg_eq, hν₁]⟩
  have hφ : ∀ r (hr : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ augmentationSupMaximalPow E (q * 1) r) o,
      CohomologyAnnihilatorReduction.quotientAlgebraReduction hr σA hσs hσk (algebraMap (OE E) A o) = algebraMap (OE E) (IntegersModMaximalPow E r) o := fun r hr o => by
    rw [halg, CohomologyAnnihilatorReduction.quotientAlgebraReduction_apply]; simp [cc]
  obtain ⟨aA, hsysA⟩ := Y.sys A
  obtain ⟨ρ, hρval, hcoind, hfixQ, hhkQ⟩ := h2 F q Y.w m 𝒢 K Y.D A Y.I (X₀ ∘ Y.inj) aA d hsysA Y.away
  have hcomm : ∀ γ g x, AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι γ (ρ g x) =
      ρ g (AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι γ x) := fun γ g x => ArithmeticGroupCohomology.Fn.ext fun x' => by
    show latticeRepBaseChange (wMat (OE E) A W) A γ ((ρ g x).val _) = (ρ g _).val x'
    rw [hρval, hρval]
    show _ = latticeRepBaseChange (wMat (OE E) A W) A γ (x.val _)
    rw [mul_assoc]
  obtain ⟨hJJ, -, -⟩ := h4 F q Y.w m (l ^ n) Y.ϖ Y.u (MvPolynomial Y.I A) (Fn aA (Fin d → A)) ρ Y.tw hm
  obtain ⟨-, -, htrI, -, htrker, -, -⟩ :=
    h3 F q Y.w m (l ^ n) Y.ϖ Y.u (MvPolynomial Y.I A) (Fn aA (Fin d → A)) ρ Y.tw hm A C hcoind
  have hiwahoriPowerLe : IwahoriPowerSubgroupPi Y.w m (l ^ n) ≤ MaximalCompactAtQ Y.w m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
  have hfinKK := (hJJ (MaximalCompactAtQ Y.w m) (by simp) (MaximalCompactAtQ Y.w m) (by simp))
  have hfin11 := (hJJ (IwahoriPowerSubgroupPi Y.w m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi Y.w m (l ^ n)) (by simp))
  have hfinI1 := (hJJ (IwQ Y.w m) (by simp) (IwahoriPowerSubgroupPi Y.w m (l ^ n)) (by simp))
  refine hn₀ n hn A σA hσs hσk F Y.w Y.ϖ Y.u Y.I (Fn aA (Fin d → A)) ρ Γ (AutomorphicCohomology.coefficientRepresentation aA (latticeRepBaseChange (wMat (OE E) A W) A) ι)
    (fun j => AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j) (fun r j f => AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (Y.β f))
    (fun f => ∀ j, AnnihilatesLatticeCohomology Y.a₁ ι W (IntegersModPrimePow E b) j f) Y.tw hcoind hcomm ?_ ?_
  · intro M₀ _ _ ρ₀ e₀ he₀C he₀X he₀ρ
    have hle1 : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ augmentationSupMaximalPow E (q * 1) 1 := UniformizerQuotient.levelIdeal_le_augmentationIdeal hϖmax (by omega) hk
    refine ⟨fun j => ?_, fun r hr j f => ?_⟩
    · have := InvariantsLevelComparison.kLev ι W ρ₀ e₀ (CohomologyAnnihilatorReduction.quotientAlgebraReduction hle1 σA hσs hσk) NormFunctor.C.coRedM (hfixQ _ le_rfl) he₀C he₀ρ
        (CohomologyAnnihilatorReduction.quotientAlgebraReduction_surjective hle1 σA hσs hσk) (hφ 1 hle1) j
      rw [CohomologyAnnihilatorReduction.ker_quotientAlgebraReduction, Ideal.map_map] at this
      exact this
    · have hler : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ augmentationSupMaximalPow E (q * 1) r := UniformizerQuotient.levelIdeal_le_augmentationIdeal hϖmax (by omega) hk
      have := InvariantsLevelComparison.level_invariants_annihilator ι W ρ₀ e₀ (CohomologyAnnihilatorReduction.quotientAlgebraReduction hler σA hσs hσk) NormFunctor.C.coRedM (hfixQ _ le_rfl) hsysA
        (fun f hf z => hhkQ _ _ _ le_rfl (Y.hsph z) (hfinKK _).1 f hf) he₀C he₀X he₀ρ
        (CohomologyAnnihilatorReduction.quotientAlgebraReduction_surjective hler σA hσs hσk) (hφ r hler) a₀ hsys σA (fun c => by rw [CohomologyAnnihilatorReduction.quotientAlgebraReduction_apply]; rfl) j f
      rw [CohomologyAnnihilatorReduction.ker_quotientAlgebraReduction, Ideal.map_map] at this
      exact this
  · intro R _ M₁ _ _ ρ₁ e₁ α δ t he₁C he₁δ he₁t he₁ρ
    refine ⟨?_, fun f hf j => ?_⟩
    · have hle1 : uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k ≤ augmentationSupMaximalPow E (q * 1) 1 := UniformizerQuotient.levelIdeal_le_augmentationIdeal hϖmax (by omega) hk
      have hH := fun j => IwahoriLevelTrace.iwahori_level_invariants ι W ρ₁ e₁ α δ NormFunctor.C.coRedM (hfixQ _ NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ) (fun x hx => (hfinI1 1).2 x hx)
        (hfinI1 1).1 (htrI) (fun 𝔠 x hx => htrker 𝔠 x hx) hcomm he₁C he₁δ he₁ρ
        (CohomologyAnnihilatorReduction.quotientAlgebraReduction hle1 σA hσs hσk) (CohomologyAnnihilatorReduction.quotientAlgebraReduction_surjective hle1 σA hσs hσk) (hφ 1 hle1) j
      simp only [CohomologyAnnihilatorReduction.ker_quotientAlgebraReduction] at hH
      refine ⟨fun j => Nat.card ((inhomogeneousCochainComplex ρ₁).H (diamondAugmentationIdeal δ ⊔ ((augmentationSupMaximalPow E (q * 1) 1).map σA).map
        (α.comp ((C : MvPolynomial Y.I A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial Y.I A)).comp C))) j),
        fun j => ⟨?_, rfl⟩, fun j hj => ?_⟩
      · obtain ⟨ε⟩ := hH j
        have := (hfinI j).1
        exact Finite.of_equiv _ ε.symm
      · obtain ⟨ε⟩ := hH j
        have := (hfinI j).2 hj
        dsimp only
        rw [Nat.card_congr ε]
        exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0⟩⟩
    · refine IwahoriLevelTrace.k1Kill ι W ρ₁ e₁ NormFunctor.C.coSumM (hfixQ _ hiwahoriPowerLe) ν hν he₁ρ _ (fun o x g => ?_) (fun v x => ?_) f hf j
      · have e1 : PatchingLevelMaps.diamondHeckeVariablesRingHom E q m Y.I σA α δ t (C o) = α (C (C (σA (MvPowerSeries.C o)))) := by simp [PatchingLevelMaps.diamondHeckeVariablesRingHom]
        rw [e1, he₁C]
        exact smul_alg aA (σA (MvPowerSeries.C o)) (e₁ x : Fn aA (Fin d → A)) g
      · rcases v with i | s | s
        · have e1 : PatchingLevelMaps.diamondHeckeVariablesRingHom E q m Y.I σA α δ t (X (Sum.inl i)) = α (C (X i)) := by simp [PatchingLevelMaps.diamondHeckeVariablesRingHom]
          rw [e1, he₁C, Submodule.coe_smul, ArithmeticGroupCohomology.Fn.smul_val]
          exact Level.Act.congr _ (hsysA i) (e₁ x : Fn aA (Fin d → A)).2
        · have e1 : PatchingLevelMaps.diamondHeckeVariablesRingHom E q m Y.I σA α δ t (X (Sum.inr (Sum.inl s))) = (δ s : R) := by simp [PatchingLevelMaps.diamondHeckeVariablesRingHom]
          rw [e1, he₁δ]
          funext x'
          rw [hρval]
          exact congrFun (CochainReductionKernel.right_translate_eq_transl_opS_singleton (A := A) (Y.D.j (diamondElementPi Y.u s)) (e₁ x : Fn aA (Fin d → A)).val) x'
        · have e1 : PatchingLevelMaps.diamondHeckeVariablesRingHom E q m Y.I σA α δ t (X (Sum.inr (Sum.inr s))) =
              ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R) := by simp [PatchingLevelMaps.diamondHeckeVariablesRingHom]
          rw [e1, he₁t]
          exact hhkQ _ _ _ hiwahoriPowerLe (Y.hU s) (hfin11 _).1 _ (e₁ x).2

end NormFunctor.C

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace NormFunctor.OccurrenceScalarAnnihilation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem lam_eq : DerivedPatching.maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E) := by
  rw [DerivedPatching.At.extended_maximalIdeal_eq_map, Algebra.algebraMap_self, Ideal.map_id]

theorem small_mem (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) :
    ∃ ε > (0 : ℝ), ∀ o : OE E, ‖(o : Ql l)‖ < ε → o ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have hp : 0 < ‖(ϖ : Ql l)‖ := norm_pos_iff.2 h0
  have hm : ϖ ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) := by rw [lam_eq]; exact mem_lam.2 h1
  refine ⟨‖(ϖ : Ql l)‖ ^ r, pow_pos hp r, ?_⟩
  induction r with
  | zero => intro o _; simp
  | succ r ih =>
    intro o ho
    have hlt : ‖(o : Ql l)‖ < 1 := ho.trans_le (pow_le_one₀ (norm_nonneg _) h1.le)
    obtain ⟨o', rfl⟩ := h2 o hlt
    have e : ‖((ϖ * o' : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ * ‖(o' : Ql l)‖ := by
      rw [Subring.coe_mul, norm_mul]
    rw [e, pow_succ'] at ho
    rw [pow_succ']
    exact Ideal.mul_mem_mul hm (ih o' (lt_of_mul_lt_mul_left ho hp.le))

section kill
variable {S 𝒢 Γ T : Type} [CommRing S] [Group 𝒢] [Group Γ] [CommRing T] [Algebra S T] {L : ArithmeticGroupCohomology.Level S 𝒢}
  (a : L.Act T) (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S) (A : Type) [CommRing A] [Algebra S A]
  (j : ℕ)

def kI : Ideal T := Module.annihilator T (AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W A) ι j)

theorem mem_kI_iff_killH {f : T} : f ∈ kI a ι W A j ↔ AnnihilatesLatticeCohomology a ι W A j f := by
  rw [kI, Module.mem_annihilator]; rfl

theorem kill_of (f : T) (h : ∀ v : ArithmeticGroupCohomology.Fn a (Fin d → A), f • v = 0) : AnnihilatesLatticeCohomology a ι W A j f := by
  show ∀ y : groupCohomology (Rep.of (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W A) ι)) j, f • y = 0
  rw [NormFunctor.ChangeOfRingAnnihilation.gc_kill]
  intro z _
  have : f • z = 0 := funext fun g => h (z g)
  rw [this]; exact zero_mem _

theorem mvPolynomial_C_smul_fn {I : Type} (b : L.Act (MvPolynomial I S)) {N : Type} [AddCommGroup N] [Module S N] (x : S)
    (v : ArithmeticGroupCohomology.Fn b N) : (MvPolynomial.C (σ := I) x • v).val = x • v.val := by
  have := b.alg x
  rw [MvPolynomial.algebraMap_eq] at this
  rw [ArithmeticGroupCohomology.Fn.smul_val]
  exact (ArithmeticGroupCohomology.Level.Act.congr N this v.2).trans (by rw [AlgHom.commutes]; rfl)
end kill

theorem kill_C {𝒢 Γ I : Type} [Group 𝒢] [Group Γ] {L : ArithmeticGroupCohomology.Level (OE E) 𝒢} (a : L.Act (MvPolynomial I (OE E)))
    (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (r j : ℕ) {o : OE E}
    (ho : o ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r) : AnnihilatesLatticeCohomology a ι W (IntegersModMaximalPow E r) j (MvPolynomial.C o) := by
  refine kill_of a ι W _ j _ fun v => ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show (MvPolynomial.C (σ := I) o • v).val g = 0
  rw [mvPolynomial_C_smul_fn]
  have h0 : (algebraMap (OE E) (IntegersModMaximalPow E r) o) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ho
  funext i
  show o • v.val g i = 0
  rw [Algebra.smul_def, h0, zero_mul]

end NormFunctor.OccurrenceScalarAnnihilation
end
end
section

open IsLocalRing Matrix

noncomputable section
namespace NormFunctor.OccurrenceReductionKernel
section red
variable {S 𝒢 Γ T : Type} [CommRing S] [Group 𝒢] [Group Γ] [CommRing T] [Algebra S T] {L : ArithmeticGroupCohomology.Level S 𝒢}
  {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A'] {d : ℕ}

theorem transl_map' {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (u : N →ₗ[S] N')
    (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def uF {T' : Type} [CommRing T'] [Algebra S T'] (a : L.Act T) (b : L.Act T') (φ : A →ₐ[S] A') :
    ArithmeticGroupCohomology.Fn a (Fin d → A) →+ ArithmeticGroupCohomology.Fn b (Fin d → A') where
  toFun f := ⟨fun g i => φ (f.val g i), fun k g => by
    have h := f.2 k g
    funext i
    have h' := congrFun h i
    simp only [Pi.smul_apply] at h' ⊢
    show φ (f.val (g * k) i) = _
    rw [show f.val (g * k) i = _ from h', map_smul]
    rfl⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => (map_zero φ : φ 0 = 0)
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => map_add φ _ _

theorem uF_val_apply {T' : Type} [CommRing T'] [Algebra S T'] (a : L.Act T) (b : L.Act T') (φ : A →ₐ[S] A')
    (f : ArithmeticGroupCohomology.Fn a (Fin d → A)) (g : 𝒢) (i : Fin d) : (uF a b φ f).val g i = φ (f.val g i) := rfl

theorem uF_map_smul (a : L.Act T) (φ : A →ₐ[S] A') (t : T) (f : ArithmeticGroupCohomology.Fn a (Fin d → A)) :
    uF a a φ (t • f) = t • uF a a φ f := ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => by
  show φ ((t • f).val g i) = (t • uF a a φ f).val g i
  rw [ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val]
  let φ' : (Fin d → A) →ₗ[S] (Fin d → A') := φ.toLinearMap.compLeft (Fin d)
  exact congrFun (transl_map' φ' (a.op t) f.val g).symm i

theorem uF_rhoW {T' : Type} [CommRing T'] [Algebra S T'] (a : L.Act T) (b : L.Act T') (φ : A →ₐ[S] A')
    (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) S) (γ : Γ) (f : ArithmeticGroupCohomology.Fn a (Fin d → A)) :
    uF a b φ (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W A) ι γ f) = AutomorphicCohomology.coefficientRepresentation b (latticeRepBaseChange W A') ι γ (uF a b φ f) := ArithmeticGroupCohomology.Fn.ext fun g => by
  funext i
  show φ ((((W γ).map (algebraMap S A)) *ᵥ f.val ((ι γ)⁻¹ * g)) i) =
    (((W γ).map (algebraMap S A')) *ᵥ fun i => φ (f.val ((ι γ)⁻¹ * g) i)) i
  have h := RingHom.map_mulVec (φ : A →+* A') ((W γ).map (algebraMap S A)) (f.val ((ι γ)⁻¹ * g)) i
  refine h.trans ?_
  rw [Matrix.map_map]
  congr 2
  ext x
  exact φ.commutes x

theorem uF_surjective {T' : Type} [CommRing T'] [Algebra S T'] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv S K).Act T)
    (b : (ArithmeticGroupCohomology.Level.triv S K).Act T') (φ : A →ₐ[S] A') (hφ : Function.Surjective φ) :
    Function.Surjective (uF a b φ (d := d)) := fun y => by
  choose c hc using hφ
  refine ⟨⟨fun g i => c (y.val g i), fun k g => ?_⟩, ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => hc _⟩
  have h := y.2 k g
  funext i
  have h' := congrFun h i
  simp only [Pi.smul_apply] at h' ⊢
  show c (y.val (g * k) i) = _
  rw [show y.val (g * k) i = _ from h']
  show c ((1 : Sˣ).val • y.val g i) = (1 : Sˣ).val • c (y.val g i)
  simp

section triv
variable {K : Subgroup 𝒢} {N : Type} [AddCommGroup N] [Module S N]

theorem triv_eq (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (f : ArithmeticGroupCohomology.Fn a N) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) :
    f.val (g * k) = f.val g := by
  have := f.2 ⟨k, hk⟩ g
  rwa [show (ArithmeticGroupCohomology.Level.triv S K).χ ⟨k, hk⟩ = 1 from rfl, Units.val_one, one_smul] at this

def mkF (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (v : 𝒢 → N) (hv : ∀ k ∈ K, ∀ g, v (g * k) = v g) : ArithmeticGroupCohomology.Fn a N :=
  ⟨v, fun k g => by
    rw [show (ArithmeticGroupCohomology.Level.triv S K).χ k = 1 from rfl, Units.val_one, one_smul]
    exact hv k.1 k.2 g⟩

theorem mkF_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (v : 𝒢 → N) (hv) : (mkF a v hv).val = v := rfl

def eF (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (N : Type) [AddCommGroup N] [Module S N] : ArithmeticGroupCohomology.Fn a N ≃+ (𝒢 ⧸ K → N) where
  toFun v q := v.val q.out
  invFun Φ := mkF a (fun g => Φ (QuotientGroup.mk g)) fun k hk g => by
    rw [QuotientGroup.mk_mul_of_mem g hk]
  left_inv v := ArithmeticGroupCohomology.Fn.ext fun g => by
    show v.val (QuotientGroup.mk g : 𝒢 ⧸ K).out = v.val g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    rw [hh, triv_eq a v h.2]
  right_inv Φ := funext fun q => by
    show Φ (QuotientGroup.mk q.out) = Φ q
    rw [QuotientGroup.out_eq']
  map_add' _ _ := rfl

theorem eF_apply_eq_val_out (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (v : ArithmeticGroupCohomology.Fn a N) (q : 𝒢 ⧸ K) : eF a N v q = v.val q.out := rfl

theorem uF_eq_zero_iff_mem_smul_top {I : Type} (a : (ArithmeticGroupCohomology.Level.triv S K).Act (MvPolynomial I S)) (φ : A →ₐ[S] A') (π : S)
    (𝔟 : Ideal (MvPolynomial I S)) (hk : ∀ x : A, φ x = 0 ↔ ∃ y, x = algebraMap S A π * y)
    (hπ : MvPolynomial.C π ∈ 𝔟) (h𝔟 : ∀ t ∈ 𝔟, ∀ v : ArithmeticGroupCohomology.Fn a (Fin d → A'), t • v = 0)
    (f : ArithmeticGroupCohomology.Fn a (Fin d → A)) :
    uF a a φ f = 0 ↔ f ∈ (𝔟 • ⊤ : Submodule (MvPolynomial I S) (ArithmeticGroupCohomology.Fn a (Fin d → A))) := by
  classical
  constructor
  · intro h
    have hz : ∀ g i, φ (f.val g i) = 0 := fun g i => congrFun (congrArg (fun v => ArithmeticGroupCohomology.Fn.val v g) h) i
    let c : A → A := fun x => if hx : φ x = 0 then ((hk x).1 hx).choose else 0
    have hc : ∀ x, φ x = 0 → x = algebraMap S A π * c x := fun x hx => by
      simp only [c, dif_pos hx]; exact ((hk x).1 hx).choose_spec
    let f' : ArithmeticGroupCohomology.Fn a (Fin d → A) := mkF a (fun g i => c (f.val g i)) fun k hk g => by
      simp only [triv_eq a f hk g]
    have e : f = MvPolynomial.C π • f' := ArithmeticGroupCohomology.Fn.ext fun g => by
      rw [NormFunctor.OccurrenceScalarAnnihilation.mvPolynomial_C_smul_fn]
      funext i
      show f.val g i = π • c (f.val g i)
      rw [Algebra.smul_def]
      exact hc _ (hz g i)
    rw [e]
    exact Submodule.smul_mem_smul hπ Submodule.mem_top
  · intro h
    refine Submodule.smul_induction_on h (fun t ht v _ => ?_) (fun x y hx hy => ?_)
    · rw [uF_map_smul]; exact h𝔟 t ht _
    · rw [map_add, hx, hy, add_zero]
end triv
end red

theorem fq {A T X κ : Type} [CommRing A] [CommRing T] [AddCommGroup X] [Module T X] (σ : A →+* T) (𝔞 : Ideal A)
    [IsLocalRing (A ⧸ 𝔞)] [Finite (A ⧸ 𝔞)] (Y : Type) (u : X ≃+ (κ → A ⧸ 𝔞))
    (hu : ∀ a v, u (σ a • v) = Ideal.Quotient.mk 𝔞 a • u v) :
    ∃ (ι : Type) (u' : (Y → X) ≃+ (ι →₀ A ⧸ 𝔞)), ∀ a v, u' (σ a • v) = a • u' v := by
  have := NormFunctor.IdealFunctionSpaces.pi_free (B := A ⧸ 𝔞) (Y × κ)
  let e : (Y → X) ≃+ (Y × κ → A ⧸ 𝔞) :=
    (AddEquiv.piCongrRight fun _ => u).trans (LinearEquiv.curry (A ⧸ 𝔞) (A ⧸ 𝔞) Y κ).symm.toAddEquiv
  have he : ∀ a v, e (σ a • v) = Ideal.Quotient.mk 𝔞 a • e v := fun a v => by
    ext ⟨y, k⟩
    exact congr_fun (hu a (v y)) k
  refine ⟨_, e.trans (Module.Free.chooseBasis (A ⧸ 𝔞) (Y × κ → A ⧸ 𝔞)).repr.toAddEquiv, fun a v => ?_⟩
  simp only [AddEquiv.trans_apply, he]
  rw [← algebraMap_smul (A ⧸ 𝔞) a]
  exact (Module.Free.chooseBasis (A ⧸ 𝔞) (Y × κ → A ⧸ 𝔞)).repr.map_smul _ (e v)
end NormFunctor.OccurrenceReductionKernel
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation
open DerivedPatching (cc)

noncomputable section
namespace NormFunctor.CoefficientReductionSurjective
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def ccE (E : Cf l) : PS E 0 ≃+* OE E where
  toFun := cc E 0
  invFun := (MvPowerSeries.C : OE E →+* PS E 0)
  left_inv p := by
    refine MvPowerSeries.ext fun n => ?_
    rw [Subsingleton.elim n 0]
    simp [cc, MvPowerSeries.coeff_zero_eq_constantCoeff]
  right_inv o := by simp [cc]
  map_mul' := map_mul _
  map_add' := map_add _

theorem ccE_apply_eq_cc (p : PS E 0) : ccE E p = cc E 0 p := rfl
theorem ccE_symm_apply_eq_C (o : OE E) : (ccE E).symm o = MvPowerSeries.C o := rfl

theorem map_maximalIdeal_pow_ringEquiv {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (r : ℕ) :
    (maximalIdeal R ^ r).map e = maximalIdeal S ^ r := by
  rw [Ideal.map_pow]
  congr 1
  ext y
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun h => hx ((MulEquiv.isUnit_map e.toMulEquiv).1 h)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    exact fun h => hy (by simpa using h.map e)

theorem lam_pow (r : ℕ) : (maximalIdeal (PS E 0) ^ r).map (ccE E) = DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r := by
  rw [map_maximalIdeal_pow_ringEquiv, NormFunctor.OccurrenceScalarAnnihilation.lam_eq]

theorem cc_mem {r : ℕ} {p : PS E 0} (hp : p ∈ maximalIdeal (PS E 0) ^ r) : cc E 0 p ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r := by
  rw [← lam_pow]; exact Ideal.mem_map_of_mem _ hp

theorem C_mem {r : ℕ} {o : OE E} (ho : o ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r) :
    (MvPowerSeries.C o : PS E 0) ∈ maximalIdeal (PS E 0) ^ r := by
  rw [NormFunctor.OccurrenceScalarAnnihilation.lam_eq] at ho
  have h := Ideal.mem_map_of_mem (ccE E).symm ho
  rwa [map_maximalIdeal_pow_ringEquiv] at h

theorem lam_span (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E, ∀ r, DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r = Ideal.span {ϖ ^ r} := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  refine ⟨ϖ, fun r => ?_⟩
  rw [← Ideal.span_singleton_pow]
  congr 1
  rw [NormFunctor.OccurrenceScalarAnnihilation.lam_eq]
  refine le_antisymm (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho))) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact mem_lam.2 h1

def red (E : Cf l) {r n : ℕ} (h : r ≤ n) : IntegersModMaximalPow E n →ₐ[OE E] IntegersModMaximalPow E r :=
  Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)

theorem red_mk {r n : ℕ} (h : r ≤ n) (o : OE E) :
    red E h (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk _ o := rfl

theorem red_surj {r n : ℕ} (h : r ≤ n) : Function.Surjective (red E h) := fun y => by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ o, rfl⟩

theorem red_ker (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E, ϖ ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ∧ ∀ {r n : ℕ} (h : r ≤ n)
    (x : IntegersModMaximalPow E n), red E h x = 0 ↔ ∃ y, x = algebraMap (OE E) (IntegersModMaximalPow E n) (ϖ ^ r) * y := by
  obtain ⟨ϖ, hϖ⟩ := lam_span fd
  have h1 : ϖ ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) := by
    have := hϖ 1
    rw [pow_one, pow_one] at this
    rw [this]; exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, h1, fun {r n} h x => ?_⟩
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [red_mk, Ideal.Quotient.eq_zero_iff_mem, hϖ, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨Ideal.Quotient.mk _ c, by rw [map_mul]; rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : Ideal.Quotient.mk (DerivedPatching.maximalIdealExtension₂ E (OE E) ^ n) (o - ϖ ^ r * c) = 0 := by
      rw [map_sub, hy, map_mul]; exact sub_self _
    rw [Ideal.Quotient.eq_zero_iff_mem] at this
    have h2 : o - ϖ ^ r * c ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r := Ideal.pow_le_pow_right h this
    rw [hϖ, Ideal.mem_span_singleton] at h2
    rw [show o = (o - ϖ ^ r * c) + ϖ ^ r * c by ring]
    exact dvd_add h2 (dvd_mul_right _ _)
end NormFunctor.CoefficientReductionSurjective
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (cc)
open NormFunctor.OccurrenceReductionKernel NormFunctor.CoefficientReductionSurjective

noncomputable section
namespace NormFunctor.OccurrenceCohomologyCardinality
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E))

variable (E I₀) in
def sT : PS E 0 →+* MvPolynomial I₀ (OE E) := MvPolynomial.C.comp (cc E 0)

abbrev cxN (n : ℕ) : DerivedPatching.Cx (MvPolynomial I₀ (OE E)) := inhomogeneousCochainComplex (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModMaximalPow E n)) ι)

theorem uF_eq_zero_iff_apply {T T' : Type} [CommRing T] [Algebra (OE E) T] [CommRing T'] [Algebra (OE E) T']
    (b : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act T) (b' : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act T') {A A' : Type} [CommRing A]
    [Algebra (OE E) A] [CommRing A'] [Algebra (OE E) A'] (φ : A →ₐ[OE E] A') (f : ArithmeticGroupCohomology.Fn b (Fin d → A)) :
    uF b b' φ f = 0 ↔ ∀ g i, φ (f.val g i) = 0 :=
  ⟨fun h g i => congrFun (congrArg (fun v => ArithmeticGroupCohomology.Fn.val v g) h) i,
    fun h => ArithmeticGroupCohomology.Fn.ext fun g => funext fun i => h g i⟩

theorem ann_b (r : ℕ) : ∀ t ∈ (maximalIdeal (PS E 0) ^ r).map (sT E I₀), ∀ v : ArithmeticGroupCohomology.Fn a (Fin d → IntegersModMaximalPow E r),
    t • v = 0 := by
  intro t ht
  have h : (maximalIdeal (PS E 0) ^ r).map (sT E I₀) ≤
      Module.annihilator (MvPolynomial I₀ (OE E)) (ArithmeticGroupCohomology.Fn a (Fin d → IntegersModMaximalPow E r)) := by
    refine Ideal.map_le_iff_le_comap.2 fun p hp => ?_
    refine Ideal.mem_comap.2 (Module.mem_annihilator.2 fun v => ArithmeticGroupCohomology.Fn.ext fun g => ?_)
    show (MvPolynomial.C (σ := I₀) (cc E 0 p) • v).val g = 0
    rw [NormFunctor.OccurrenceScalarAnnihilation.mvPolynomial_C_smul_fn]
    have h0 : algebraMap (OE E) (IntegersModMaximalPow E r) (cc E 0 p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (cc_mem hp)
    funext i
    show cc E 0 p • v.val g i = 0
    rw [Algebra.smul_def, h0, zero_mul]
  exact Module.mem_annihilator.1 (h ht)

theorem piC {ϖ : OE E} (hϖ : ϖ ∈ DerivedPatching.maximalIdealExtension₂ E (OE E)) (r : ℕ) :
    MvPolynomial.C (ϖ ^ r) ∈ (maximalIdeal (PS E 0) ^ r).map (sT E I₀) := by
  have := Ideal.mem_map_of_mem (sT E I₀) (C_mem (Ideal.pow_mem_pow hϖ r))
  simpa [sT, cc] using this

theorem fg_b (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : ((maximalIdeal (PS E 0) ^ r).map (sT E I₀)).FG := by
  have : IsNoetherianRing (PS E 0) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).noeth
  exact Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal (PS E 0) ^ r)) _

theorem aug0 (r : ℕ) : augmentationSupMaximalPow E 0 r = maximalIdeal (PS E 0) ^ r := by
  simp [augmentationSupMaximalPow, Set.range_eq_empty]

theorem mem_An0_cxN_iff_killH (hC : NormFunctor.C.CoRed) (fd : FiniteDimensional ℚ_[l] E) {r n : ℕ} (h : r ≤ n) (j : ℕ)
    (f : MvPolynomial I₀ (OE E)) :
    f ∈ (cxN a ι W n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E 0 r).map (sT E I₀)) j ↔ AnnihilatesLatticeCohomology a ι W (IntegersModMaximalPow E r) j f := by
  obtain ⟨ϖ, hϖ, hk⟩ := red_ker fd
  rw [aug0]
  exact (hC _ _ Γ _ _ (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModMaximalPow E n)) ι) (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModMaximalPow E r)) ι) _
    (uF a a (red E h)) (fg_b fd r) (uF_surjective a a _ (red_surj h))
    (fun x => uF_eq_zero_iff_mem_smul_top a (red E h) (ϖ ^ r) _ (hk h) (piC hϖ r) (ann_b a r) x)
    (fun γ x => uF_rhoW a a _ ι W γ x) j).2 f f (fun x => uF_map_smul a _ f x)

theorem card_H (hC : NormFunctor.C.CoRed) (fd : FiniteDimensional ℚ_[l] E) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    Nonempty ((cxN a ι W n).H ((maximalIdeal (PS E 0)).map (sT E I₀)) j ≃
      AutomorphicCohomology.coefficientCohomology (ArithmeticGroupCohomology.Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j) := by
  obtain ⟨ϖ, hϖ, hk⟩ := red_ker fd
  have hz : ∀ x : ArithmeticGroupCohomology.Fn a (Fin d → IntegersModMaximalPow E n), uF a (ArithmeticGroupCohomology.Level.triv (OE E) K).scalarHeckeAction (red E hn) x = 0 ↔ uF a a (red E hn) x = 0 := fun x => by
    rw [uF_eq_zero_iff_apply, uF_eq_zero_iff_apply]
  have h := (hC _ _ Γ _ _ (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModMaximalPow E n)) ι)
    (AutomorphicCohomology.coefficientRepresentation (ArithmeticGroupCohomology.Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι) _
    (uF a (ArithmeticGroupCohomology.Level.triv (OE E) K).scalarHeckeAction (red E hn)) (fg_b fd 1) (uF_surjective a _ _ (red_surj hn))
    (fun x => (hz x).trans (uF_eq_zero_iff_mem_smul_top a (red E hn) (ϖ ^ 1) _ (hk hn) (piC hϖ 1) (ann_b a 1) x))
    (fun γ x => uF_rhoW a _ _ ι W γ x) j).1
  rwa [pow_one] at h
end NormFunctor.OccurrenceCohomologyCardinality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (cc)
open NormFunctor.OccurrenceReductionKernel NormFunctor.CoefficientReductionSurjective NormFunctor.OccurrenceCohomologyCardinality

noncomputable section
namespace NormFunctor.OccurrenceConstantTower
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E))

theorem loc_q {n : ℕ} (hn : 1 ≤ n) : IsLocalRing (PS E 0 ⧸ maximalIdeal (PS E 0) ^ n) := by
  have h : maximalIdeal (PS E 0) ^ n ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal (PS E 0)).ne_top (top_le_iff.1 (h ▸ Ideal.pow_le_self (by omega)))
  have : Nontrivial (PS E 0 ⧸ maximalIdeal (PS E 0) ^ n) := Ideal.Quotient.nontrivial_iff.2 h
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable (E) in
def eQ (n : ℕ) : PS E 0 ⧸ maximalIdeal (PS E 0) ^ n ≃+* IntegersModMaximalPow E n :=
  Ideal.quotientEquiv _ _ (ccE E) (lam_pow n).symm

theorem eQ_mk (n : ℕ) (p : PS E 0) : eQ E n (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (cc E 0 p) := rfl

theorem fin_q (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) : Finite (PS E 0 ⧸ maximalIdeal (PS E 0) ^ n) := by
  have := DerivedPatching.LiftingTheoremHelpers.fin_lam fd n
  exact Finite.of_equiv _ (eQ E n).symm.toEquiv

theorem freeQ_cxN_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) {n : ℕ} (hn : 1 ≤ n) :
    TermsFreeOverQuotient (cxN a ι W n) (sT E I₀) (maximalIdeal (PS E 0) ^ n) := fun j => by
  have := loc_q (E := E) hn
  have := fin_q fd n
  let e := eQ E n
  let u : ArithmeticGroupCohomology.Fn a (Fin d → IntegersModMaximalPow E n) ≃+ ((𝒢 ⧸ K) × Fin d → PS E 0 ⧸ maximalIdeal (PS E 0) ^ n) :=
    ((eF a (Fin d → IntegersModMaximalPow E n)).trans (LinearEquiv.curry ℤ (IntegersModMaximalPow E n) (𝒢 ⧸ K) (Fin d)).symm.toAddEquiv).trans
      (AddEquiv.piCongrRight fun _ => e.symm.toAddEquiv)
  have hu : ∀ p v, u (sT E I₀ p • v) = Ideal.Quotient.mk (maximalIdeal (PS E 0) ^ n) p • u v := fun p v => by
    funext ⟨q, i⟩
    show e.symm ((sT E I₀ p • v).val q.out i) = Ideal.Quotient.mk _ p * e.symm (v.val q.out i)
    have h1 : (sT E I₀ p • v).val = cc E 0 p • v.val := NormFunctor.OccurrenceScalarAnnihilation.mvPolynomial_C_smul_fn a _ v
    rw [h1]
    show e.symm (cc E 0 p • v.val q.out i) = _
    rw [Algebra.smul_def, map_mul]
    congr 1
    rw [RingEquiv.symm_apply_eq]
    rfl
  exact fq (sT E I₀) _ (Fin j → Γ) u hu

theorem le_top_hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
  hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop

def tw (hC : NormFunctor.C.CoRed) (fd : FiniteDimensional ℚ_[l] E) (D : ℕ) (hF : FinAt E ι W K D) :
    Tower E 0 D (hyperfilter ℕ) (fun _ => MvPolynomial I₀ (OE E)) (fun _ => sT E I₀) where
  κ n := n
  c j := Nat.card (AutomorphicCohomology.coefficientCohomology (ArithmeticGroupCohomology.Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j)
  C n := cxN a ι W n
  lim := tendsto_id.mono_left le_top_hyp
  good := ((eventually_ge_atTop 1).filter_mono le_top_hyp).mono fun n hn => by
    refine ⟨freeQ_cxN_maximalIdeal_pow a ι W fd hn, fun j => ?_, fun j hj => ?_⟩
    · obtain ⟨e⟩ := card_H a ι W hC fd hn j
      have := (hF j).1
      exact ⟨Finite.of_equiv _ e.symm, Nat.card_congr e⟩
    · have := (hF j).2 hj
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0⟩⟩

theorem tw_C (hC : NormFunctor.C.CoRed) (fd : FiniteDimensional ℚ_[l] E) (D : ℕ) (hF : FinAt E ι W K D) (n : ℕ) :
    (tw a ι W hC fd D hF).C n = cxN a ι W n := rfl
end NormFunctor.OccurrenceConstantTower
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (cc IsMatrixNullHomotopic KillsCohomology₃)
open NormFunctor.OccurrenceCohomologyCardinality NormFunctor.OccurrenceConstantTower

noncomputable section
namespace NormFunctor.OccurrenceFiniteGeneration
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E))

theorem fin_gen (hP : NormFunctor.C.Pat) (hN : NormFunctor.C.OperatorsModHomotopyFiniteArtinRees) (hC : NormFunctor.C.CoRed) (fd : FiniteDimensional ℚ_[l] E) (D : ℕ)
    (hF : FinAt E ι W K D) (j : ℕ) : ∃ (m : ℕ) (g : Fin m → MvPolynomial I₀ (OE E)),
      ∀ t, ∃ c : Fin m → OE E, ∀ r, AnnihilatesLatticeCohomology a ι W (IntegersModMaximalPow E r) j (t - ∑ i, MvPolynomial.C (c i) * g i) := by
  obtain ⟨N, dg, dm, τ, act, -, -, hKil, -⟩ :=
    hP l E 0 D _ (fun _ => MvPolynomial I₀ (OE E)) (fun _ => sT E I₀) (tw a ι W hC fd D hF) fd
  let Δ : MvPolynomial I₀ (OE E) →+* (ℕ → MvPolynomial I₀ (OE E)) := RingHom.pi fun _ => RingHom.id _
  have act' := NormFunctor.NullHomotopicActionBasics.act_comp (σ := sT E I₀) (α := Δ) act (RingHom.ext fun _ => rfl)
  have : IsNoetherianRing (PS E 0) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 0)).noeth
  obtain ⟨𝔄, hA, hfin, -⟩ := hN (PS E 0) _ (sT E I₀) N dg dm _ act'
  have hK : ∀ f ∈ 𝔄, ∀ r, AnnihilatesLatticeCohomology a ι W (IntegersModMaximalPow E r) j f := by
    intro f hf r
    have hn : IsMatrixNullHomotopic dg dm (τ (Δ f)) := by
      have : f ∈ (𝔄 : Set _) := hf
      rw [hA] at this; exact this
    have h0 : KillsCohomology₃ dg (dm.map (Ideal.Quotient.mk (augmentationSupMaximalPow E 0 r))) 0 j := fun v _ _ => ⟨0, by simp⟩
    have h1 := NormFunctor.NullHomotopicActionBasics.zero_on_cohomology_of_nullHomotopic_sub (by simpa using NormFunctor.NullHomotopicActionBasics.nullHomotopic_map (Ideal.Quotient.mk (augmentationSupMaximalPow E 0 r)) hn) h0
    have h2 := (hKil (Δ f) j r).1 h1
    obtain ⟨n, hn1, hn2⟩ := (h2.and ((eventually_ge_atTop r).filter_mono le_top_hyp)).exists
    exact (mem_An0_cxN_iff_killH a ι W hC fd hn2 j f).1 hn1
  letI := ((Ideal.Quotient.mk 𝔄).comp (sT E I₀)).toAlgebra
  have : Module.Finite (PS E 0) (MvPolynomial I₀ (OE E) ⧸ 𝔄) := hfin
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := PS E 0) (M := MvPolynomial I₀ (OE E) ⧸ 𝔄)
  choose g hg using fun i => Ideal.Quotient.mk_surjective (I := 𝔄) (v i)
  refine ⟨m, g, fun t => ?_⟩
  have ht : Ideal.Quotient.mk 𝔄 t ∈ Submodule.span (PS E 0) (Set.range v) := by rw [hv]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (PS E 0)).1 ht
  refine ⟨fun i => cc E 0 (c i), fun r => hK _ ?_ r⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hc, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← hg i, map_mul]
  rfl
end NormFunctor.OccurrenceFiniteGeneration
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter MvPolynomial
open DerivedPatching (cc)

noncomputable section
namespace NormFunctor.OccurrenceKernelIdeal
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀)
  (a₀ : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (U : Ultrafilter ℕ) (j : ℕ)

def kA : Ideal (MvPolynomial I₀ (OE E)) := ⨅ r, NormFunctor.OccurrenceScalarAnnihilation.kI a₀ ι W (IntegersModMaximalPow E r) j

theorem mem_kA_iff_forall_killH {f : MvPolynomial I₀ (OE E)} : f ∈ kA a₀ ι W j ↔ ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f := by
  simp only [kA, Submodule.mem_iInf, NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH]

def rS : Subring (∀ n, (Y n).PP) where
  carrier := {f | ∃ t, ∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t}
  mul_mem' := fun ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t * t', (ht.and ht').mono fun n h => by
    simp only [Pi.mul_apply, map_mul, h.1, h.2]⟩
  one_mem' := ⟨1, Eventually.of_forall fun n => by simp⟩
  add_mem' := fun ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t + t', (ht.and ht').mono fun n h => by
    simp only [Pi.add_apply, map_add, h.1, h.2]⟩
  zero_mem' := ⟨0, Eventually.of_forall fun n => by simp⟩
  neg_mem' := fun ⟨t, ht⟩ => ⟨-t, ht.mono fun n h => by simp only [Pi.neg_apply, map_neg, h]⟩

theorem uniq {f : ∀ n, (Y n).PP} {t t' : MvPolynomial I₀ (OE E)} (h : ∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t)
    (h' : ∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t') : t = t' := by
  obtain ⟨n, h1, h2⟩ := (h.and h').exists
  rw [← h1, h2]

def ev : rS Y U →+* MvPolynomial I₀ (OE E) where
  toFun f := f.2.choose
  map_one' := uniq Y U (rS Y U).one_mem.choose_spec (Eventually.of_forall fun n => by simp)
  map_mul' f g := uniq Y U (f * g).2.choose_spec ((f.2.choose_spec.and g.2.choose_spec).mono fun n h => by
    show (Y n).β (f.1 n * g.1 n) = _
    rw [map_mul, h.1, h.2])
  map_zero' := uniq Y U (rS Y U).zero_mem.choose_spec (Eventually.of_forall fun n => by simp)
  map_add' f g := uniq Y U (f + g).2.choose_spec ((f.2.choose_spec.and g.2.choose_spec).mono fun n h => by
    show (Y n).β (f.1 n + g.1 n) = _
    rw [map_add, h.1, h.2])

theorem ev_spec (f : rS Y U) : ∀ᶠ n in (U : Filter ℕ), (Y n).β (f.1 n) = ev Y U f := f.2.choose_spec

def cst : OE E →+* rS Y U where
  toFun o := ⟨constantLevelPolyPiHom Y (MvPowerSeries.C o), ⟨MvPolynomial.C o, Eventually.of_forall fun n => by
    simp [constantLevelPolyPiHom, TaylorWilesLevelData.β, cc]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

theorem ev_cst (o : OE E) : ev Y U (cst Y U o) = MvPolynomial.C o :=
  uniq Y U (ev_spec Y U _) (Eventually.of_forall fun n => by simp [cst, constantLevelPolyPiHom, TaylorWilesLevelData.β, cc])

theorem ext_gen {P T K O : Type} [CommRing P] [CommRing T] [Field K] [IsAlgClosed K] [CommRing O] [Algebra O T]
    (R : Subring P) (ev : R →+* T) (𝔞 : Ideal T) [Module.Finite O (T ⧸ 𝔞)] (c : O →+* R)
    (hc : ∀ o, ev (c o) = algebraMap O T o) (y : P →+* K) (hI : ∀ f : R, ev f ∈ 𝔞 → y f = 0) :
    ∃ θ : T →+* K, (∀ t ∈ 𝔞, θ t = 0) ∧ ∀ f : R, θ (ev f) = y f := by
  have hcomp : ((Ideal.Quotient.mk 𝔞).comp ev).comp c = algebraMap O (T ⧸ 𝔞) :=
    RingHom.ext fun o => by simp [hc]
  have hφ : ((Ideal.Quotient.mk 𝔞).comp ev).IsIntegral :=
    RingHom.IsIntegral.tower_top c _ (by rw [hcomp]; exact fun x => Algebra.IsIntegral.isIntegral x)
  have hI' : (⊥ : Ideal (T ⧸ 𝔞)).comap ((Ideal.Quotient.mk 𝔞).comp ev) ≤ RingHom.ker (y.comp R.subtype) := by
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hf
    exact hI f hf
  obtain ⟨z, hz, -⟩ := NormFunctor.IntegralPointExtension.ext_pt _ hφ (y.comp R.subtype) ⊥ hI'
  refine ⟨z.comp (Ideal.Quotient.mk 𝔞), fun t ht => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
  · exact RingHom.congr_fun hz f

theorem part1 (hfg : ∃ (m : ℕ) (g : Fin m → MvPolynomial I₀ (OE E)),
      ∀ t, ∃ c : Fin m → OE E, ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (t - ∑ i, MvPolynomial.C (c i) * g i))
    (y : (∀ n, (Y n).PP) →+* Ql l) (hy : AugPt (constantLevelPolyPiHom Y) y) (ho : OccursInLevelCohomology Y a₀ ι W U y j) :
    ∃ θ : MvPolynomial I₀ (OE E) →+* Ql l, (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) ∧
      ∀ f t, (∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t) → θ t = y f := by
  obtain ⟨m, g, hg⟩ := hfg
  have hψ : Module.Finite (OE E) (MvPolynomial I₀ (OE E) ⧸ kA a₀ ι W j) := by
    refine ⟨(Submodule.fg_def).2 ⟨Set.range fun i => Ideal.Quotient.mk (kA a₀ ι W j) (g i), Set.finite_range _, ?_⟩⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hg t
    refine (Submodule.mem_span_range_iff_exists_fun (OE E)).2 ⟨c, ?_⟩
    have h1 : t - ∑ i, MvPolynomial.C (c i) * g i ∈ kA a₀ ι W j := (mem_kA_iff_forall_killH a₀ ι W j).2 hc
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    rfl
  obtain ⟨θ, h1, h2⟩ := ext_gen (rS Y U) (ev Y U) (kA a₀ ι W j) (cst Y U)
    (fun o => by rw [ev_cst]; rfl) y (fun f hf => ho f.1 fun r => (ev_spec Y U f).mono fun n h => by
      rw [h]; exact (mem_kA_iff_forall_killH a₀ ι W j).1 hf r)
  refine ⟨θ, fun o => ?_, fun f hf => h1 f ((mem_kA_iff_forall_killH a₀ ι W j).2 hf), fun f t ht => ?_⟩
  · rw [← ev_cst Y U o, h2]
    have := hy (MvPowerSeries.C o)
    simp only [cc, MvPowerSeries.constantCoeff_C] at this
    exact this
  · have hf : f ∈ rS Y U := ⟨t, ht⟩
    rw [show t = ev Y U ⟨f, hf⟩ from uniq Y U ht (ev_spec Y U ⟨f, hf⟩), h2]
end NormFunctor.OccurrenceKernelIdeal
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter MvPolynomial Topology
open DerivedPatching (cc)

noncomputable section
namespace NormFunctor.OccurrenceLimitExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ex_lim (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (x : ℕ → OE E) :
    ∃ a : OE E, Tendsto (fun n => (x n : Ql l)) (U : Filter ℕ) (𝓝 (a : Ql l)) := by
  obtain ⟨a, ha, h⟩ := (isCompact_coefficientRing fd).ultrafilter_le_nhds (U.map fun n => (x n : Ql l))
    (by rw [Ultrafilter.coe_map]; exact le_principal_iff.2 (mem_map.2 (univ_mem' fun n => (x n).2)))
  exact ⟨⟨a, ha⟩, by rw [Ultrafilter.coe_map] at h; exact h⟩

theorem lim_uniq (U : Ultrafilter ℕ) {x : ℕ → Ql l} {a b : Ql l} (ha : Tendsto x (U : Filter ℕ) (𝓝 a))
    (hb : Tendsto x (U : Filter ℕ) (𝓝 b)) : a = b := tendsto_nhds_unique ha hb

def ultrafilterLimitRingHom (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) : (ℕ → OE E) →+* OE E where
  toFun x := (ex_lim fd U x).choose
  map_one' := Subtype.ext (lim_uniq U (ex_lim fd U 1).choose_spec (by simp))
  map_mul' x y := Subtype.ext (lim_uniq U (ex_lim fd U (x * y)).choose_spec (by
    simpa using ((ex_lim fd U x).choose_spec.mul (ex_lim fd U y).choose_spec)))
  map_zero' := Subtype.ext (lim_uniq U (ex_lim fd U 0).choose_spec (by simp))
  map_add' x y := Subtype.ext (lim_uniq U (ex_lim fd U (x + y)).choose_spec (by
    simpa using ((ex_lim fd U x).choose_spec.add (ex_lim fd U y).choose_spec)))

theorem tendsto_ultrafilterLimitRingHom (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (x : ℕ → OE E) :
    Tendsto (fun n => (x n : Ql l)) (U : Filter ℕ) (𝓝 (ultrafilterLimitRingHom fd U x : Ql l)) := (ex_lim fd U x).choose_spec

theorem ev_mem (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (x : ℕ → OE E) (r : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), x n - ultrafilterLimitRingHom fd U x ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r := by
  obtain ⟨ε, hε, h⟩ := NormFunctor.OccurrenceScalarAnnihilation.small_mem fd r
  refine (Metric.tendsto_nhds.1 (tendsto_ultrafilterLimitRingHom fd U x) ε hε).mono fun n hn => h _ ?_
  rw [dist_eq_norm] at hn
  simpa using hn

section
variable {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀)
  (a₀ : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (U : Ultrafilter ℕ) (j : ℕ)

theorem part2 (fd : FiniteDimensional ℚ_[l] E) (hfg : ∃ (m : ℕ) (g : Fin m → MvPolynomial I₀ (OE E)),
      ∀ t, ∃ c : Fin m → OE E, ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (t - ∑ i, MvPolynomial.C (c i) * g i))
    (θ : MvPolynomial I₀ (OE E) →+* OE E) (hθC : ∀ o, θ (C o) = o)
    (hθ : ∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) : ∃ y : (∀ n, (Y n).PP) →+* OE E,
      (∀ f, Tendsto (fun n => (θ ((Y n).β (f n)) : Ql l)) (U : Filter ℕ) (𝓝 (y f : Ql l))) ∧
      OccursInLevelCohomology Y a₀ ι W U ((OE E).subtype.comp y) j := by
  obtain ⟨m, g, hg⟩ := hfg
  let Fm : (∀ n, (Y n).PP) →+* (ℕ → OE E) :=
    RingHom.pi fun n => θ.comp ((Y n).β.comp (Pi.evalRingHom (fun n => (Y n).PP) n))
  refine ⟨(ultrafilterLimitRingHom fd U).comp Fm, fun f => tendsto_ultrafilterLimitRingHom fd U (Fm f), fun f hf => ?_⟩
  choose c hc using fun n => hg ((Y n).β (f n))
  let cl : Fin m → OE E := fun i => ultrafilterLimitRingHom fd U (fun n => c n i)
  have hθt : ∀ n, θ ((Y n).β (f n)) = ∑ i, c n i * θ (g i) := by
    intro n
    have h := hθ _ (hc n)
    rw [map_sub, sub_eq_zero, map_sum] at h
    rw [h]
    simp only [map_mul, hθC]
  have hkill : ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (∑ i, C (cl i) * g i) := by
    intro r
    obtain ⟨n, h1, h2⟩ := ((hf r).and (eventually_all.2 fun i => ev_mem fd U (fun n => c n i) r)).exists
    have e : ∑ i, C (cl i) * g i = (Y n).β (f n) - ((Y n).β (f n) - ∑ i, C (c n i) * g i) -
        ∑ i, C (c n i - cl i) * g i := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e, ← NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH]
    refine sub_mem (sub_mem ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 h1) ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 (hc n r)))
      (sum_mem fun i _ => Ideal.mul_mem_right _ _ ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 (NormFunctor.OccurrenceScalarAnnihilation.kill_C a₀ ι W r j (h2 i))))
  have h0 : ∑ i, cl i * θ (g i) = 0 := by
    have h := hθ _ hkill
    simpa only [map_sum, map_mul, hθC] using h
  have ht : Tendsto (fun n => (θ ((Y n).β (f n)) : Ql l)) (U : Filter ℕ)
      (𝓝 ((∑ i, cl i * θ (g i) : OE E) : Ql l)) := by
    simp_rw [hθt]
    push_cast
    exact tendsto_finsetSum _ fun i _ => (tendsto_ultrafilterLimitRingHom fd U _).mul tendsto_const_nhds
  have h3 := lim_uniq U (tendsto_ultrafilterLimitRingHom fd U (Fm f)) ht
  rw [h0] at h3
  simpa using h3
end
end NormFunctor.OccurrenceLimitExistence
end
end
section

theorem NormFunctor.C.occurrence_limit_holds : NormFunctor.C.LimitHeckeSystemsComparison := by
  intro l _ E F _ _ m q D 𝒢 Γ _ _ K I₀ X₀ Y a₀ ι d W U j fd hF
  have hfg := NormFunctor.OccurrenceFiniteGeneration.fin_gen a₀ ι W (NormFunctor.C.patched_limit_complex NormFunctor.C.minimal_model_over_finite_local_quotient) NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds NormFunctor.C.coRedM fd D hF j
  exact ⟨fun y hy ho => NormFunctor.OccurrenceKernelIdeal.part1 Y a₀ ι W U j hfg y hy ho,
    fun θ hθC hθ => NormFunctor.OccurrenceLimitExistence.part2 Y a₀ ι W U j fd hfg θ hθC hθ⟩
end
