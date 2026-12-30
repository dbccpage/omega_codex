import Gln.GaussianModel.Ramanujan.Cycles.Devissage
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

noncomputable section
namespace RamanujanBound.Variety
open Function RegularLocal
open scoped CategoryTheory
variable {k : Type} [CommRing k] {X : Variety k} {B : Type*} [AddCommGroup B] {l : X.Mod → B}

namespace Blow
variable {ι : Type} [Fintype ι] {V : X.Mod} {d : ι → X.G} {v : ι → V}

def combine (h : ∀ i, v i ∈ V.deg (d i)) : Mod.pi (fun i => X.O.twist (-d i)) ⟶ V :=
  ⟨Fintype.linearCombination X.A v, fun m => sum_mem fun i _ => V.smul_mem' (m i trivial) (h i)⟩

theorem of_basis {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (S : Submonoid A) {v : ι → N}
    (b : Module.Basis ι (Localization S) (LocalizedModule S N)) (e : ∀ i, b i = LocalizedModule.mkLinearMap S N (v i)) :
    (∀ c, Fintype.linearCombination A v c = 0 → ∃ s : S, s • c = 0) ∧ ∀ m, ∃ s : S, s • m ∈ (Fintype.linearCombination A v).range := by
  let u : (ι → A) →ₗ[A] ι → Localization S := .pi fun i => Algebra.linearMap A _ ∘ₗ .proj i
  have key (c) : b.equivFun.symm (u c) = LocalizedModule.mkLinearMap S N (Fintype.linearCombination A v c) := by
    simp only [Module.Basis.equivFun_symm_apply, Fintype.linearCombination_apply, map_sum, map_smul, e]
    exact Finset.sum_congr rfl fun i _ => algebraMap_smul (Localization S) (c i) _
  refine ⟨fun c h => (IsLocalizedModule.eq_zero_iff S u).1 (b.equivFun.symm.map_eq_zero_iff.1 (by rw [key, h, map_zero])), fun m => ?_⟩
  obtain ⟨⟨c, s⟩, h⟩ := IsLocalizedModule.surj S u (b.equivFun (LocalizedModule.mkLinearMap S N m))
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := LocalizedModule.mkLinearMap S N) (x₂ := s • m) <| (key c).symm.trans <| by
    rw [← h, ← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact ⟨t * s, t • c, by rw [mul_smul, ← ht, LinearMap.map_smul_of_tower]⟩

end Blow

theorem IsAdditive.mem_of_regular [IsNoetherianRing X.A] (h : IsAdditive .univ l) (o : Ideal X.A) [o.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime o)] (H : AddSubgroup B) (line : ∀ g, l (X.O.twist g) ∈ H)
    (far : ∀ x : X.Point, ¬ x.ideal ≤ o → ∀ g, l (x.sheaf.twist g) ∈ H) (V : X.Mod) [fin : Module.Finite X.A V] : l V ∈ H := by
  have all (N : X.Mod) [Module.Finite X.A N] : N.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)
  have small (N : X.Mod) [Module.Finite X.A N] (s : ∀ m : N, ∃ s : o.primeCompl, s.1 • m = 0) : l N ∈ H :=
    h.mem (all N) H fun x m => far x fun le => notMem_supp.2 (fun n => let ⟨a, e⟩ := s n; ⟨a, fun i => a.2 (le i), e⟩) m
  have step {ι : Type} [Fintype ι] {N : X.Mod} [Module.Finite X.A N] {d : ι → X.G} (φ : Mod.pi (fun i => X.O.twist (d i)) ⟶ N)
      (a : l (Mod.ker φ) ∈ H) (b : ∀ m : N, ∃ s : o.primeCompl, s • m ∈ φ.hom.range) : l N ∈ H := by
    have := sub_mem a (small (Mod.coker φ) ((Submodule.mkQ_surjective _).forall.2 fun m =>
      (b m).imp fun _ => (Submodule.Quotient.mk_eq_zero _).2))
    rw [h.ker_sub_coker (all _) (all _), h.pi fun _ => all _] at this
    simpa using sub_mem (sum_mem (t := .univ) fun i _ => line (d i)) this
  obtain ⟨n, pd⟩ : ∃ n, ProjectiveDimensionAtMost (Localization.AtPrime o) (LocalizedModule o.primeCompl V) n :=
    ⟨_, hasProjectiveDimensionLE IsRegularLocalRing.spanFinrank_maximalIdeal.ge _⟩
  induction n generalizing V with obtain ⟨r, d, v, hv, top⟩ := V.exists_generators fin.1
  | zero =>
    have := projectiveDimensionAtMost_zero_iff.1 pd
    have := Module.finitePresentation_of_finite (Localization.AtPrime o) (LocalizedModule o.primeCompl V)
    obtain ⟨ι, a, b, e⟩ := Module.exists_basis_of_span_of_flat (R := Localization.AtPrime o) (LocalizedModule.mkLinearMap o.primeCompl V ∘ v)
      (Set.range_comp .. ▸ span_eq_top_of_isLocalizedModule _ o.primeCompl _ top)
    have := Module.Finite.finite_basis b
    have := Fintype.ofFinite ι
    obtain ⟨i, s⟩ := Blow.of_basis _ (v := fun i => v (a i)) b e
    exact step (Blow.combine fun i => hv (a i)) (small _ fun c => (i c.1 c.2).imp fun _ e => Subtype.ext e) s
  | succ n ih =>
    let φ := Blow.combine hv
    have s : Surjective φ.hom := LinearMap.range_eq_top.1 ((Fintype.range_linearCombination ..).trans top)
    refine step φ (ih _ ?_) fun m => ⟨1, s _⟩
    exact (projectiveDimensionAtMost_succ_iff (g := LocalizedModule.map o.primeCompl φ.hom) (LocalizedModule.map_injective o.primeCompl _ φ.hom.ker.injective_subtype)
      (LocalizedModule.map_exact o.primeCompl _ _ φ.hom.exact_subtype_ker_map) (LocalizedModule.map_surjective o.primeCompl _ s)).1 pd

end RamanujanBound.Variety
