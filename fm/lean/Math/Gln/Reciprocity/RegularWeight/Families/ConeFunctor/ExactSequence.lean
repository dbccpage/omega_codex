import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
section

noncomputable section
namespace ChangeOfWeight
namespace ConeExactSequence

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

def cst : ∀ n, 𝔇.H n := fun n => 𝔇.ut n t - 𝔇.s n u

def coneProjectionLevel (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) : 𝔇.FiniteSlopeCohomology n t u a j →ₗ[𝔇.H n] (𝔇.D n a).H j :=
  (CochainCone.proj (𝔇.D n a) (𝔇.phi n t u a)).hmap j

def coneConnectingLevel (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) : (𝔇.D n a).H j →ₗ[𝔇.H n] 𝔇.FiniteSlopeCohomology n t u a (j + 1) :=
  CochainCone.gam (𝔇.D n a) (𝔇.phi n t u a) j

theorem phi_hmap_eq_smul (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) (x : (𝔇.D n a).H j) :
    (𝔇.phi n t u a).hmap j x = cst 𝔇 t u n • x := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  rw [CochainCone.hmap_cocycleClass]
  unfold CochainCone.cocycleClass
  rw [← Submodule.Quotient.mk_smul]
  rfl

theorem range_coneProjectionLevel_eq_ker (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (coneProjectionLevel 𝔇 t u n a j) = LinearMap.ker (cst 𝔇 t u n • LinearMap.id) := by
  have h : (cst 𝔇 t u n • LinearMap.id : (𝔇.D n a).H j →ₗ[𝔇.H n] (𝔇.D n a).H j) =
      (𝔇.phi n t u a).hmap j := LinearMap.ext fun x => (phi_hmap_eq_smul 𝔇 t u n a j x).symm
  rw [h]
  exact CochainCone.ex1 _ _ j

theorem range_smul_eq_ker_coneConnectingLevel (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (cst 𝔇 t u n • LinearMap.id : (𝔇.D n a).H j →ₗ[𝔇.H n] (𝔇.D n a).H j) =
      LinearMap.ker (coneConnectingLevel 𝔇 t u n a j) := by
  have h : (cst 𝔇 t u n • LinearMap.id : (𝔇.D n a).H j →ₗ[𝔇.H n] (𝔇.D n a).H j) =
      (𝔇.phi n t u a).hmap j := LinearMap.ext fun x => (phi_hmap_eq_smul 𝔇 t u n a j x).symm
  rw [h]
  exact CochainCone.ex2 _ _ j

theorem range_coneConnectingLevel_eq_ker (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (coneConnectingLevel 𝔇 t u n a j) = LinearMap.ker (coneProjectionLevel 𝔇 t u n a (j + 1)) :=
  CochainCone.ex3 _ _ j

theorem coneProjectionLevel_zero_injective (n : ℕ) (a : FiniteCoefficientModule A Δ) : Function.Injective (coneProjectionLevel 𝔇 t u n a 0) :=
  CochainCone.inj0 _ _

theorem coneProjectionLevel_naturality (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (x : 𝔇.FiniteSlopeCohomology n t u a j) :
    (𝔇.map n f).hmap j (coneProjectionLevel 𝔇 t u n a j x) = coneProjectionLevel 𝔇 t u n b j (Pk.finiteSlopeLevelMap 𝔇 n t u f j x) := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  rfl

theorem coneConnectingLevel_naturality (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (x : (𝔇.D n a).H j) :
    Pk.finiteSlopeLevelMap 𝔇 n t u f (j + 1) (coneConnectingLevel 𝔇 t u n a j x) = coneConnectingLevel 𝔇 t u n b j ((𝔇.map n f).hmap j x) := by
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls _ j x
  unfold coneConnectingLevel Pk.finiteSlopeLevelMap
  rw [CochainCone.gam_cls, CochainCone.hmap_cocycleClass, CochainCone.hmap_cocycleClass, CochainCone.gam_cls]
  apply Pk.cohomologyClass_congr₃
  refine Prod.ext ?_ rfl
  show (𝔇.map n f).f (j + 1) 0 = 0
  exact map_zero _

def coneProjectionUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : 𝔇.FiniteSlopeUltraproduct t u a j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyUltraproduct 𝔇 a j :=
  Pk.upMap U fun n => coneProjectionLevel 𝔇 t u n a j

def coneConnectingUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) : Pk.PlainCohomologyUltraproduct 𝔇 a j →ₗ[∀ n, 𝔇.H n] 𝔇.FiniteSlopeUltraproduct t u a (j + 1) :=
  Pk.upMap U fun n => coneConnectingLevel 𝔇 t u n a j

def phU (a : FiniteCoefficientModule A Δ) (j : ℕ) : Pk.PlainCohomologyUltraproduct 𝔇 a j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyUltraproduct 𝔇 a j :=
  Pk.upMap U fun n => cst 𝔇 t u n • LinearMap.id

theorem coneEndUltraproduct_eq_smul_id (a : FiniteCoefficientModule A Δ) (j : ℕ) : phU 𝔇 t u a j = cst 𝔇 t u • LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H x => rfl

theorem range_coneProjectionUltraproduct_eq_ker (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (coneProjectionUltraproduct 𝔇 t u a j) = LinearMap.ker (phU 𝔇 t u a j) :=
  Pk.up_exact _ _ (Filter.Eventually.of_forall fun n => range_coneProjectionLevel_eq_ker 𝔇 t u n a j)

theorem range_eq_ker_coneConnectingUltraproduct (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (phU 𝔇 t u a j) = LinearMap.ker (coneConnectingUltraproduct 𝔇 t u a j) :=
  Pk.up_exact _ _ (Filter.Eventually.of_forall fun n => range_smul_eq_ker_coneConnectingLevel 𝔇 t u n a j)

theorem range_coneConnectingUltraproduct_eq_ker (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (coneConnectingUltraproduct 𝔇 t u a j) = LinearMap.ker (coneProjectionUltraproduct 𝔇 t u a (j + 1)) :=
  Pk.up_exact _ _ (Filter.Eventually.of_forall fun n => range_coneConnectingLevel_eq_ker 𝔇 t u n a j)

theorem coneProjectionUltraproduct_zero_injective (a : FiniteCoefficientModule A Δ) : Function.Injective (coneProjectionUltraproduct 𝔇 t u a 0) :=
  Pk.up_inj _ (Filter.Eventually.of_forall fun n => coneProjectionLevel_zero_injective 𝔇 t u n a)

theorem coneProjectionUltraproduct_naturality {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (x : 𝔇.FiniteSlopeUltraproduct t u a j) :
    coneProjectionUltraproduct 𝔇 t u b j (Pk.finiteSlopeUltraproductMap 𝔇 t u f j x) = Pk.plainUltraproductMap 𝔇 f j (coneProjectionUltraproduct 𝔇 t u a j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    funext n
    exact (coneProjectionLevel_naturality 𝔇 t u n f j (x n)).symm

theorem coneConnectingUltraproduct_naturality {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (x : Pk.PlainCohomologyUltraproduct 𝔇 a j) :
    coneConnectingUltraproduct 𝔇 t u b j (Pk.plainUltraproductMap 𝔇 f j x) = Pk.finiteSlopeUltraproductMap 𝔇 t u f (j + 1) (coneConnectingUltraproduct 𝔇 t u a j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    funext n
    exact (coneConnectingLevel_naturality 𝔇 t u n f j (x n)).symm

theorem coneEndUltraproduct_naturality {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (j : ℕ) (x : Pk.PlainCohomologyUltraproduct 𝔇 a j) :
    phU 𝔇 t u b j (Pk.plainUltraproductMap 𝔇 f j x) = Pk.plainUltraproductMap 𝔇 f j (phU 𝔇 t u a j x) := by
  rw [coneEndUltraproduct_eq_smul_id, coneEndUltraproduct_eq_smul_id, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply, map_smul]
end

end ConeExactSequence
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ConeExactSequence

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
variable (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)

def alS (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : (Pk.finiteSlopeSystem 𝔇 t u M j).Hom (Pk.plainCohomologySystem 𝔇 M j) where
  f W := coneProjectionUltraproduct 𝔇 t u (Pk.finiteQuotientModule M W) j
  comm _ _ h v := coneProjectionUltraproduct_naturality 𝔇 t u (Pk.qHom M h) j v

def coneConnectingSystemHom (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : (Pk.plainCohomologySystem 𝔇 M j).Hom (Pk.finiteSlopeSystem 𝔇 t u M (j + 1)) where
  f W := coneConnectingUltraproduct 𝔇 t u (Pk.finiteQuotientModule M W) j
  comm _ _ h v := coneConnectingUltraproduct_naturality 𝔇 t u (Pk.qHom M h) j v

def phS (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : (Pk.plainCohomologySystem 𝔇 M j).Hom (Pk.plainCohomologySystem 𝔇 M j) where
  f W := phU 𝔇 t u (Pk.finiteQuotientModule M W) j
  comm _ _ h v := coneEndUltraproduct_naturality 𝔇 t u (Pk.qHom M h) j v

theorem coneEndSystem_lmap_eq_smul_id (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    (phS 𝔇 t u M j).lmap = (cst 𝔇 t u • LinearMap.id : (Pk.plainCohomologySystem 𝔇 M j).lim →ₗ[∀ n, 𝔇.H n] _) := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun W => ?_)
  show phU 𝔇 t u (Pk.finiteQuotientModule M W) j (x.1 W) = cst 𝔇 t u • x.1 W
  rw [coneEndUltraproduct_eq_smul_id]
  rfl

theorem range_coneProjectionSystem_lmap_eq_ker (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (alS 𝔇 t u M j).lmap = LinearMap.ker (phS 𝔇 t u M j).lmap :=
  limit_exact_holds _ _ (Pk.nonempty_openStableSubmodule M) (Pk.openStableSubmodule_exists_le_le M) _ _ _ (alS 𝔇 t u M j) (phS 𝔇 t u M j)
    (fun W => Pk.finite_finiteSlopeUltraproduct 𝔇 t u (Pk.finiteQuotientModule M W) j) (fun W => range_coneProjectionUltraproduct_eq_ker 𝔇 t u (Pk.finiteQuotientModule M W) j)

theorem range_eq_ker_coneConnectingSystemHom_lmap (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (phS 𝔇 t u M j).lmap = LinearMap.ker (coneConnectingSystemHom 𝔇 t u M j).lmap :=
  limit_exact_holds _ _ (Pk.nonempty_openStableSubmodule M) (Pk.openStableSubmodule_exists_le_le M) _ _ _ (phS 𝔇 t u M j) (coneConnectingSystemHom 𝔇 t u M j)
    (fun W => Pk.finite_plainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule M W) j) (fun W => range_eq_ker_coneConnectingUltraproduct 𝔇 t u (Pk.finiteQuotientModule M W) j)

theorem range_coneConnectingSystemHom_lmap_eq_ker (M : ProfiniteCoefficientModule A Δ) (j : ℕ) :
    LinearMap.range (coneConnectingSystemHom 𝔇 t u M j).lmap = LinearMap.ker (alS 𝔇 t u M (j + 1)).lmap :=
  limit_exact_holds _ _ (Pk.nonempty_openStableSubmodule M) (Pk.openStableSubmodule_exists_le_le M) _ _ _ (coneConnectingSystemHom 𝔇 t u M j) (alS 𝔇 t u M (j + 1))
    (fun W => Pk.finite_plainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule M W) j) (fun W => range_coneConnectingUltraproduct_eq_ker 𝔇 t u (Pk.finiteQuotientModule M W) j)

theorem coneProjectionSystem_lmap_zero_injective (M : ProfiniteCoefficientModule A Δ) : Function.Injective (alS 𝔇 t u M 0).lmap :=
  Pk.lim_inj _ fun W => coneProjectionUltraproduct_zero_injective 𝔇 t u (Pk.finiteQuotientModule M W)

theorem coneEx (M : ProfiniteCoefficientModule A Δ) :
  ∃ (α : ∀ j, Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j)
    (β : ∀ j, Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.FiniteSlopeCohomologyLimit 𝔇 t u M (j + 1)),
    Function.Injective (α 0) ∧ ∀ j,
      LinearMap.range (α j) = LinearMap.ker ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j) ∧
      LinearMap.range ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j) = LinearMap.ker (β j) ∧
      LinearMap.range (β j) = LinearMap.ker (α (j + 1)) := by
  refine ⟨fun j => (alS 𝔇 t u M j).lmap, fun j => (coneConnectingSystemHom 𝔇 t u M j).lmap, coneProjectionSystem_lmap_zero_injective 𝔇 t u M,
    fun j => ⟨?_, ?_, range_coneConnectingSystemHom_lmap_eq_ker 𝔇 t u M j⟩⟩
  · have h := range_coneProjectionSystem_lmap_eq_ker 𝔇 t u M j
    rw [coneEndSystem_lmap_eq_smul_id] at h
    exact h
  · have h := range_eq_ker_coneConnectingSystemHom_lmap 𝔇 t u M j
    rw [coneEndSystem_lmap_eq_smul_id] at h
    exact h
end

end ConeExactSequence
end ChangeOfWeight
end
end
