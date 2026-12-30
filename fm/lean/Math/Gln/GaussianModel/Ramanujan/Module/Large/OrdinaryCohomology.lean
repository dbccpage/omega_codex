import Gln.GaussianModel.Ramanujan.Module.Large.DimensionShifting
import Gln.GaussianModel.Ramanujan.Module.Large.CohomologyLength
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Function

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {k : Type} [CommRing k] {X : Variety k} {φ : 𝔸.Affine X} {R : Type} [Ring R] {d : X.G → G}
  {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {M M' : X.Mod}

theorem Variety.SaturatedOn.bijective_toH_of_saturatedOn {M : Type} [AddCommGroup M] [Module X.A M] (h : X.SaturatedOn .univ M) : Bijective (X.toH M) := by
  obtain ⟨n, s, e⟩ := exists_forms X.irr_fg
  have m j : (s j).val ∈ X.irr := e.le (Ideal.subset_span ⟨j, rfl⟩)
  have a : X.Avoids .univ s := avoids_univ.2 (e.ge.trans Ideal.le_radical)
  have i : Injective (X.toH M) := (injective_iff_map_eq_zero _).2 fun x z => by
    choose l w using fun j => toH_eq_zero.1 z _ (m j)
    exact h.cancel (a.pow l) (by simpa)
  refine ⟨i, fun c => ?_⟩
  choose l x w using fun j => exists_toH_eq_pow_smul (Ideal.le_radical (m j)) c
  obtain ⟨y, v⟩ := h.glue _ x (a.pow l) fun p q => i (by simpa [w] using smul_comm ..)
  exact ⟨y, (saturated_H M).cancel (a.pow l) fun j => by rw [← map_smul, v, w]; rfl⟩

namespace Axes.Affine.Elements
variable (E : φ.Elements d N M) (E' : φ.Elements d N' M') (g : X.G) (i : ℕ)

variable (φ R d) in
def comparison : ∀ i : ℕ, Compare φ R d g i i
  | 0 => (exists_compare φ R d g).choose
  | i + 1 => (nonempty_compare (i + 1)).some

def compare : (𝔸.ModuleCohomology R (d g) i).obj N →+ X.H i M := (comparison φ R d g i).map E

theorem compare_injective : Injective (E.compare g i) := Compare.injective ..

theorem mem_deg_H {c} : c ∈ (M.H i).deg g ↔ ∃ b, E.compare g i b = c := Compare.mem_deg ..

theorem compare_toH (n : N.obj (d g)) : E.compare g 0 ((𝔸.toH₀ R _).app N n) = X.toH M (E.of g n) := (exists_compare φ R d g).choose_spec E n

theorem compare_map (f : N ⟶ N') {u : M →ₗ[X.A] M'} (h : ∀ g n, u (E.of g n) = E'.of g (f.app _ n)) (b) :
    X.mapH i u (E.compare g i b) = E'.compare g i ((𝔸.ModuleCohomology R (d g) i).map f b) :=
  (Compare.natural _ (E' := E') (c := 1) (f := f) (by simpa [Over]) b).trans (congrArg _ (one_smul ..))

theorem compare_smul (c : R) {u : M →ₗ[X.A] M} (h : ∀ g n, u (E.of g n) = E.of g (c • n)) (b) : X.mapH i u (E.compare g i b) = E.compare g i (c • b) :=
  (Compare.natural _ (E' := E) (f := 𝟙 N) h b).trans (by rw [CategoryTheory.Functor.map_id]; rfl)

attribute [irreducible] compare

def equivH : (𝔸.ModuleCohomology R (d g) i).obj N ≃+ (M.H i).deg g := .ofBijective ((E.compare g i).codRestrict _ fun b => (E.mem_deg_H g i).2 ⟨b, rfl⟩)
  ⟨fun _ _ h => E.compare_injective g i congr($h.1), fun c => ((E.mem_deg_H g i).1 c.2).imp fun _ => Subtype.ext⟩

@[simp] theorem equivH_apply (b) : (E.equivH g i b).1 = E.compare g i b := rfl

theorem toH₀_eq_zero (n : N.obj (d g)) : (𝔸.toH₀ R _).app N n = 0 ↔ E.of g n ∈ X.torsion M :=
  ((Classical.arbitrary (Hulls φ R)).toH₀_eq_zero E n).trans Variety.toH_eq_zero

include E

theorem isZero_iff : IsZero ((𝔸.ModuleCohomology R (d g) i).obj N) ↔ (M.H i).deg g = ⊥ :=
  ModuleCat.isZero_iff_subsingleton.trans ((E.equivH g i).subsingleton_congr.trans Submodule.subsingleton_iff_eq_bot)

theorem mono_iff : Mono ((𝔸.toH₀ R (d g)).app N) ↔ ∀ m ∈ M.deg g, m ∈ X.torsion M → m = 0 := by
  simp only [E.mem_deg, forall_exists_index, forall_apply_eq_imp_iff, E.of_eq_zero, ← E.toH₀_eq_zero]
  exact (ModuleCat.mono_iff_injective _).trans (injective_iff_map_eq_zero _)

theorem epi_iff : Epi ((𝔸.toH₀ R (d g)).app N) ↔ ∀ c ∈ (M.H 0).deg g, ∃ m, X.toH M m = c := by
  refine (ModuleCat.epi_iff_surjective _).trans ⟨fun h c m => ?_, fun h b => ?_⟩
  · obtain ⟨b, rfl⟩ := (E.mem_deg_H g 0).1 m
    obtain ⟨n, rfl⟩ := h b
    exact ⟨_, (E.compare_toH g n).symm⟩
  · have m := (E.mem_deg_H g 0).2 ⟨b, rfl⟩
    obtain ⟨_, m, e⟩ := Variety.Mod.exists_preimage M.toH m (h _ m)
    obtain ⟨n, rfl⟩ := E.mem_deg.1 m
    exact ⟨n, E.compare_injective g 0 ((E.compare_toH g n).trans e)⟩

theorem isIso_iff : IsIso ((𝔸.toH₀ R (d g)).app N) ↔ Set.BijOn (X.toH M) (M.deg g) ((M.H 0).deg g) := by
  rw [isIso_iff_mono_and_epi, E.mono_iff, E.epi_iff]
  exact ⟨fun h => ⟨fun _ => M.toH.map_mem, fun _ a _ b e => sub_eq_zero.1 (h.1 _ (sub_mem a b) (Variety.toH_eq_zero.1 (by simp [e]))),
    fun c m => Variety.Mod.exists_preimage M.toH m (h.2 c m)⟩,
    fun h => ⟨fun _ m t => h.injOn m (zero_mem _) (by simpa [Variety.toH_eq_zero]), fun _ m => (h.surjOn m).imp fun _ => And.right⟩⟩

theorem isIso_of_saturated (h : X.SaturatedOn .univ M) : IsIso ((𝔸.toH₀ R (d g)).app N) :=
  (isIso_iff_mono_and_epi _).2 ⟨(E.mono_iff g).2 fun _ _ t => h.bijective_toH_of_saturatedOn.1 (by simpa [Variety.toH_eq_zero]), (E.epi_iff g).2 fun c _ => h.bijective_toH_of_saturatedOn.2 c⟩

theorem saturated_iff : (∀ g, IsIso ((𝔸.toH₀ R (d g)).app N)) ↔ X.SaturatedOn .univ M :=
  ⟨fun h => (Variety.saturated_H M).of_equiv <| .ofBijective (X.toH M)
    ⟨(injective_iff_map_eq_zero _).2 (E.ker_le M.toH (S := ⊥) fun g n z => (E.mono_iff g).1 inferInstance _ (E.of_mem g n) (Variety.toH_eq_zero.1 z)),
    (M.H 0).induction (P := (· ∈ (X.toH M).range)) (fun g => (E.epi_iff g).1 inferInstance) fun _ _ => add_mem⟩, fun h g => E.isIso_of_saturated g h⟩

theorem good_iff : 𝔸.Good N (d g) ↔ M.Good g := by
  rw [Axes.good_iff, E.isIso_iff]
  refine ⟨fun h => ⟨h.1, fun i => (E.isZero_iff g _).1 (h.2 _ (by omega))⟩, fun h => ⟨h.1, fun j l => ?_⟩⟩
  obtain ⟨i, rfl⟩ := Int.eq_succ_of_zero_lt l
  exact (E.isZero_iff g (i + 1)).2 (h.2 i)

variable [BigLength R]

theorem cohomologyLength_eq_zero_of_deg_eq_bot (h : (M.H i).deg g = ⊥) : ((𝔸.of R).obj N).hl (d g) i = 0 := (Large.cohomologyLength_Qh_obj ..).trans (elength_zero ((E.isZero_iff g i).2 h))

theorem cohomologyLength_of_saturated (h : X.SaturatedOn .univ M) : ((𝔸.of R).obj N).hl (d g) 0 = elen (N.obj (d g)) :=
  have := E.isIso_of_saturated g h
  Large.cohomologyLength_of_zero_eq_elen ..

theorem cohomologyLength_of_good_degree (h : M.Good g) (j) : ((𝔸.of R).obj N).hl (d g) j = if j = 0 then elen (N.obj (d g)) else 0 := Large.cohomologyLength_of_good₂ ((E.good_iff g).2 h) j

end Axes.Affine.Elements
end RamanujanBound
