import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.OccurrenceTransport
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TwistedLatticeFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TorsionArgument
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.CompatibilityFromGenerators
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.LaurentFamily
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace PatchedCohomologyAction

theorem cohomology_smul_eq_of_smul_eq {R : Type} [CommRing R] (C : NonnegCochainComplex R) (j : ℕ) (c c' : R) (h : ∀ w : C.X j, c • w = c' • w)
    (x : C.H j) : c • x = c' • x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (h z.1)

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

theorem ind_C (t : R) (f : IndS P F M) : indA P F M (MvPolynomial.C t) f = t • f := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

theorem cochain_C_smul_congr {Y : Type} [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (y y' : R)
    (hy : ∀ v : (F.obj (ModuleCat.of A M.X)).V, y • v = y' • v) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F M)).X j) :
    (MvPolynomial.C y : MvPolynomial σ R) • v = (MvPolynomial.C y' : MvPolynomial σ R) • v := by
  apply Subtype.ext
  funext z
  show (MvPolynomial.C y : MvPolynomial σ R) • v.1 z = (MvPolynomial.C y' : MvPolynomial σ R) • v.1 z
  show indA P F M (MvPolynomial.C y) (v.1 z) = indA P F M (MvPolynomial.C y') (v.1 z)
  exact (ind_C P F M y _).trans ((Subtype.ext (_root_.funext fun g => hy _)).trans (ind_C P F M y' _).symm)
end

theorem patched_cohomology_C_smul_congr {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp}
    {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n} {ε}
    (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (n : ℕ) (y y' : R n)
    (a : FiniteCoefficientModule A Δ) (hy : ∀ v : ((𝒳.F n).obj (ModuleCat.of A a.X)).V, y • v = y' • v) (j : ℕ) (x : (𝔇.D n a).H j) :
    φ n (MvPolynomial.C y) • x = φ n (MvPolynomial.C y') • x := by
  refine cohomology_smul_eq_of_smul_eq _ j _ _ (fun w => ?_) x
  obtain ⟨v, rfl⟩ := (ε n a j).surjective w
  rw [← hP.lin, ← hP.lin, cochain_C_smul_congr P (𝒳.F n) _ 𝒜 ℬ y y' hy j v]

def actsThroughImage {R H R' : Type} (M : Type) [CommRing R] [CommRing H] [AddCommGroup M] [Module H M] [CommRing R']
    (ρ : R →+* H) (β : R' →+* R) : Subring R :=
  ((((Module.toAddMonoidEnd H M).comp ρ).comp β).range.comap ((Module.toAddMonoidEnd H M).comp ρ))

theorem mem_actsThroughImage {R H R' : Type} (M : Type) [CommRing R] [CommRing H] [AddCommGroup M] [Module H M] [CommRing R']
    (ρ : R →+* H) (β : R' →+* R) (y : R) :
    y ∈ actsThroughImage M ρ β ↔ ∃ b, (Module.toAddMonoidEnd H M) (ρ (β b)) = (Module.toAddMonoidEnd H M) (ρ y) := Iff.rfl

theorem inv_mem {R H M R' : Type} [CommRing R] [CommRing H] [AddCommGroup M] [Module H M] [Finite M] [CommRing R']
    (ρ : R →+* H) (β : R' →+* R) (x y : R) (hx : x ∈ actsThroughImage M ρ β) (hxy : x * y = 1) : y ∈ actsThroughImage M ρ β := by
  set σ := (Module.toAddMonoidEnd H M).comp ρ with hσ
  obtain ⟨b, hb⟩ := hx
  have : Finite (AddMonoid.End M) :=
    Finite.of_injective (fun g : AddMonoid.End M => (g : M → M)) (fun g g' h => AddMonoidHom.ext (congrFun h))
  let u : (AddMonoid.End M)ˣ := ⟨σ x, σ y, by rw [← map_mul, hxy, map_one], by rw [← map_mul, mul_comm, hxy, map_one]⟩
  have hN := (isOfFinOrder_of_finite u).orderOf_pos
  have hinv : u ^ (orderOf u - 1) = u⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul hN.ne', pow_orderOf_eq_one])
  have h2 : σ x ^ (orderOf u - 1) = σ y := by
    have := congrArg Units.val hinv
    rw [Units.val_pow_eq_pow_val] at this
    exact this
  refine ⟨b ^ (orderOf u - 1), ?_⟩
  show σ (β (b ^ (orderOf u - 1))) = σ y
  rw [map_pow, map_pow, ← RingHom.comp_apply σ β, hb, h2]


section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
def FiniteCohomologyIndex (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (n : ℕ) : Type :=
  {t : ℕ × ℕ // t.1 ≤ n ∧ t.2 ≤ n ∧ Finite ((𝔇.D n (V.q t.1)).H t.2)}
abbrev ModP (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (n : ℕ) : Type := ∀ t : FiniteCohomologyIndex 𝔇 V n, (𝔇.D n (V.q t.1.1)).H t.1.2

theorem finite_finiteCohomologyIndex (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (n : ℕ) : Finite (FiniteCohomologyIndex 𝔇 V n) :=
  Finite.of_injective (fun t : FiniteCohomologyIndex 𝔇 V n => ((⟨t.1.1, Nat.lt_succ_of_le t.2.1⟩ : Fin (n + 1)),
    (⟨t.1.2, Nat.lt_succ_of_le t.2.2.1⟩ : Fin (n + 1)))) fun t t' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)

theorem finite_modP (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ) (n : ℕ) : Finite (ModP 𝔇 V n) := by
  have := finite_finiteCohomologyIndex 𝔇 V n
  have : ∀ t : FiniteCohomologyIndex 𝔇 V n, Finite ((𝔇.D n (V.q t.1.1)).H t.1.2) := fun t => t.2.2.2
  exact Pi.finite
end

end PatchedCohomologyAction

set_option maxHeartbeats 800000 in
theorem invariantsActOnLimit_holds : PatchedLimitStatements.InvariantsActOnLimit := by
  intro _ _ hG l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn hE hm hU hJ hGL
    hAt hP hSy hFA hfη heV hVF hWa hβ up r
  classical
  have hinj : ∀ n, Function.Injective (InvariantRing.val (𝒬.R (maximalIdeal (PS E hA)) n) (NormFunctor.WQ q m)) :=
    fun n => Subtype.val_injective
  have hDs : ∀ n c, 𝒬.tW _ n (C (Ideal.Quotient.mk (maximalIdeal (PS E hA) ^ Λ.κ n) c)) = Pk.𝒟.s n c := by
    intro n c
    apply hinj n
    rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
    rfl
  have hβC : ∀ n o, β n (C o) = Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o) := by
    intro n o
    apply hinj n
    rw [(hβ n).1 o, Pk.hD.hs, Pk.hE.s, Pk.hC.s]
  have hid : ∀ (k : ℕ) (a : PS E hA), ((algebraMap (OE E) (PS E hA) (f a)) • LinearMap.id :
      (V.q k).X →ₗ[PS E hA] (V.q k).X) = a • LinearMap.id := by
    intro k a
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (V.F k) x
    show Submodule.Quotient.mk (p := V.F k) ((algebraMap (OE E) (PS E hA) (f a)) • v) = Submodule.Quotient.mk (a • v)
    congr 1
    apply eV.injective
    rw [heV, heV, AlgHom.commutes]
    rfl
  have key : ∀ n, ∃ b, ((Module.toAddMonoidEnd (𝔇.H n) (PatchedCohomologyAction.ModP 𝔇 V n)).comp ((φ n).toRingHom.comp C)) (β n b) =
      ((Module.toAddMonoidEnd (𝔇.H n) (PatchedCohomologyAction.ModP 𝔇 V n)).comp ((φ n).toRingHom.comp C)) (r n) := by
    intro n
    have := PatchedCohomologyAction.finite_modP 𝔇 V n
    obtain ⟨x', hx', hxv⟩ := hG Λ m 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m) Pk n (r n)
      (DiagonalFamilyEquivariance.eqv_cStd _ q m)
    set σ := (Module.toAddMonoidEnd (𝔇.H n) (PatchedCohomologyAction.ModP 𝔇 V n)).comp ((φ n).toRingHom.comp C) with hσ
    have tr : ∀ y y', (∀ k (v : ((Pk.𝒟.F n).obj (ModuleCat.of _ (V.q k).X)).V), y • v = y' • v) → σ y = σ y' :=
      fun y y' h => AddMonoidHom.ext fun w => funext fun t => PatchedCohomologyAction.patched_cohomology_C_smul_congr hP n y y' (V.q t.1.1) (h t.1.1) t.1.2 (w t)
    have hr : σ (r n) = σ x' := tr _ _ fun k v => hxv _ v
    have hS : ∀ y ∈ (Set.range (𝒬.tW _ n ∘ C ∘ Ideal.Quotient.mk (maximalIdeal (PS E hA) ^ Λ.κ n)) ∪
        Set.range (fun i => 𝒬.tW _ n (MvPolynomial.X i)) ∪ {y | ∃ i k, k ≤ m ∧ 𝒬.IsElementarySymmetricInvariant _ n i k y}),
        y ∈ PatchedCohomologyAction.actsThroughImage (PatchedCohomologyAction.ModP 𝔇 V n) ((φ n).toRingHom.comp C) (β n) := by
      rintro y ((⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, k, hk, hy⟩)
      · refine (PatchedCohomologyAction.mem_actsThroughImage _ _ _ _).2 ⟨C (f a), ?_⟩
        show σ (β n (C (f a))) = σ (𝒬.tW _ n (C (Ideal.Quotient.mk _ a)))
        refine tr _ _ fun k v => ?_
        rw [hβC, hDs, ← Pk.𝒟.smul, ← Pk.𝒟.smul, hid]
      · refine (PatchedCohomologyAction.mem_actsThroughImage _ _ _ _).2 ⟨X (Sum.inl i), ?_⟩
        show σ (β n (X (Sum.inl i))) = σ (𝒬.tW _ n (X i))
        rw [((hβ n).2.1 i).1]
      · cases k with
        | zero =>
          refine (PatchedCohomologyAction.mem_actsThroughImage _ _ _ _).2 ⟨1, ?_⟩
          have : y = 1 := by
            apply hinj n
            rw [hy, map_one]
            simp [NormFunctor.elementarySymmetricValue]
          show σ (β n 1) = σ y
          rw [this, map_one]
        | succ k =>
          refine (PatchedCohomologyAction.mem_actsThroughImage _ _ _ _).2 ⟨X (Sum.inr (i, ⟨k, hk⟩)), ?_⟩
          have : β n (X (Sum.inr (i, ⟨k, hk⟩))) = y := by
            apply hinj n
            rw [hy]
            exact ((hβ n).2.2 (i, ⟨k, hk⟩)).1
          show σ (β n (X (Sum.inr (i, ⟨k, hk⟩)))) = σ y
          rw [this]
    have hcl : x' ∈ PatchedCohomologyAction.actsThroughImage (PatchedCohomologyAction.ModP 𝔇 V n) ((φ n).toRingHom.comp C) (β n) := by
      refine Subring.closure_le.mpr (Set.union_subset hS ?_) hx'
      rintro y ⟨x, hx, hxy⟩
      exact PatchedCohomologyAction.inv_mem ((φ n).toRingHom.comp C) (β n) x y (hS x hx) hxy
    obtain ⟨b, hb⟩ := (PatchedCohomologyAction.mem_actsThroughImage _ _ _ _).1 hcl
    exact ⟨b, hb.trans hr.symm⟩
  choose b hb using key
  refine ⟨b, fun j => ?_⟩
  rw [Submodule.mem_annihilator]
  intro x _
  funext k
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (x k)
  rw [Pi.smul_apply, Pi.zero_apply, ← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show ∀ᶠ n in (U : Filter ℕ), (up (fun n => r n - β n (b n)) • z) n = 0
  obtain ⟨c, hc⟩ := 𝔇.bnd (V.q k)
  filter_upwards [hc, hU (eventually_ge_atTop (max k j))] with n h1 h2
  let t₀ : PatchedCohomologyAction.FiniteCohomologyIndex 𝔇 V n := ⟨(k, j), le_of_max_le_left h2, le_of_max_le_right h2, (h1 j).1⟩
  have h3 := congrArg (fun g : AddMonoid.End (PatchedCohomologyAction.ModP 𝔇 V n) => g (Pi.single t₀ (z n)) t₀) (hb n)
  change φ n (C (β n (b n))) • (Pi.single t₀ (z n) : PatchedCohomologyAction.ModP 𝔇 V n) t₀ =
    φ n (C (r n)) • (Pi.single t₀ (z n) : PatchedCohomologyAction.ModP 𝔇 V n) t₀ at h3
  rw [Pi.single_eq_same] at h3
  show φ n (C (r n - β n (b n))) • z n = 0
  rw [map_sub, map_sub, sub_smul, sub_eq_zero]
  exact h3.symm

end IntegralDuality

end
end
section
noncomputable section
namespace IntegralDuality
theorem limit_occurrence_holds : TwistedLatticeFiltration.OcL := PatchedLimitAssembly.limit_occurrence_of_invariantsActOnLimit PatchedLimitAssembly.olI limitAnnihilatorsKillBase_holds invariantsActOnLimit_holds
end IntegralDuality
end
end
section
namespace IntegralDuality
theorem ocTor : IntegralDuality.TwistedLatticeFiltration.LatticeTorsionUniformBound := LatticeTorsionArgument.ocTor_of generalLinear_geometricData partGL pullS finTop_holds cohV
end IntegralDuality
end
section
noncomputable section
namespace IntegralDuality
theorem occ0_of_opGen (h : ChangeOfWeight.T.OpGen) : ChangeOfWeight.T.PatchedFibreOccurrence := limit_occurrence_holds (ocS_of CohomologyClassOccurrence.ocE) ocTor ocF h
end IntegralDuality
end
end
section
noncomputable section
namespace IntegralDuality
theorem occurrence_zero_holds : ChangeOfWeight.T.PatchedFibreOccurrence := occ0_of_opGen ChangeOfWeight.T.opGen_holds
end IntegralDuality
end
end
