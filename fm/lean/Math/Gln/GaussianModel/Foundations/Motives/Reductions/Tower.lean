import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main
import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set Function Galois
open Integers (Acts)
open Rules (IsOpenProfile mass comass)
variable {Z Z' Z'' : Flow} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Local

theorem noSmall_discrete [DiscreteTopology G] : NoSmallSubgroups G := ⟨{1}, by simp, fun S h => S.eq_bot_iff_forall.2 h⟩

open scoped Matrix.Norms.Frobenius in
theorem noSmall_unitary {ι : Type} [Fintype ι] [DecidableEq ι] : NoSmallSubgroups (Matrix.unitaryGroup ι ℂ) :=
  Galois.noSmallSubgroups_of_injective (A := Matrix ι ι ℂ) (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective

theorem noSmall_prod : NoSmallSubgroups G → NoSmallSubgroups H → NoSmallSubgroups (G × H) := fun ⟨_, u, h⟩ ⟨_, v, k⟩ =>
  ⟨_, prod_mem_nhds u v, fun S l => S.eq_bot_iff_forall.2 fun _ m => Prod.ext
    ((S.map_eq_bot_iff (f := .fst G H)).1 (h _ (image_subset_iff.2 fun _ m => (l m).1)) m)
    ((S.map_eq_bot_iff (f := .snd G H)).1 (k _ (image_subset_iff.2 fun _ m => (l m).2)) m)⟩

end Local

namespace Onto
variable (q : Onto Z Z') {ψ : Z' → ℝ}

attribute [simp] pos_hom

@[simp] theorem exp_hom (z) : Z'.exp (q z) = Z.exp z := by simp [Flow.exp]

def ofHom (f : Z.Hom Z') : Onto Z Z' := ⟨f.1, f.surjective, f.pos_map⟩

def comp (r : Onto Z' Z'') (q : Onto Z Z') : Onto Z Z'' := ⟨r.hom.comp q.hom, r.surjective.comp q.surjective, fun z => (r.pos_hom _).trans (q.pos_hom z)⟩

@[simp] theorem ofHom_apply (f : Z.Hom Z') (z) : ofHom f z = f z := rfl
@[simp] theorem comp_apply (r : Onto Z' Z'') (z) : r.comp q z = r (q z) := rfl

theorem isProperMap : IsProperMap q :=
  isProperMap_of_comp_of_t2 (map_continuous q.hom) Z'.continuous_pos (by simpa [comp_def] using Z.isProperMap_pos)

theorem isOpenQuotientMap : IsOpenQuotientMap q :=
  ⟨q.surjective, map_continuous q.hom, MonoidHom.isOpenMap_of_sigmaCompact q.hom.toMonoidHom q.surjective (map_continuous q.hom)⟩

theorem uniformContinuous : UniformContinuous q := uniformContinuous_of_continuousAt_one q.hom (map_continuous q.hom).continuousAt

theorem measurePreserving : MeasurePreserving q := by
  have m := (map_continuous q.hom).measurable
  have : (volume.map q).IsMulLeftInvariant := isMulLeftInvariant_map ⟨q, map_mul q.hom⟩ m q.surjective
  exact ⟨m, Z'.eq_volume _ ⟨Z'.measurable_pos, by simpa [Measure.map_map Z'.measurable_pos m, comp_def] using Z.measurePreserving_pos.map_eq⟩⟩

theorem isOpenProfile (o : IsOpenProfile ψ) : IsOpenProfile (ψ ∘ q) where
  nonneg _ := o.nonneg _
  lsc := o.lsc.comp (map_continuous q.hom)
  bdd := o.bdd.mono (range_comp_subset_range ..)
  compact := .intro (q.isProperMap.isCompact_preimage o.compact) fun _ n => image_eq_zero_of_notMem_tsupport (f := ψ) n

theorem mass_comp (m : Measurable ψ) : mass (ψ ∘ q) = mass ψ := by
  rw [mass, mass, ← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable m.aestronglyMeasurable]; rfl

theorem comass_comp (m : Measurable ψ) : comass (ψ ∘ q) = comass ψ := by
  simpa [mass, comass] using q.mass_comp (Z'.measurable_exp.mul m)

theorem exists_factor (π : Z →ₜ* G) (h : ∀ u, q u = 1 → π u = 1) : ∃ π' : Z' →ₜ* G, ∀ z, π' (q z) = π z :=
  let f := q.hom.toMonoidHom.liftOfSurjective q.surjective ⟨π.toMonoidHom, h⟩
  have e z : f (q z) = π z := MonoidHom.liftOfRightInverse_comp_apply ..
  ⟨⟨f, q.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous π).congr fun z => (e z).symm)⟩, e⟩

theorem exists_comp (q' : Onto Z Z'') (h : ∀ u, q u = 1 → q' u = 1) : ∃ r : Onto Z' Z'', ∀ z, r (q z) = q' z :=
  let ⟨r, e⟩ := q.exists_factor q'.hom h
  ⟨⟨r, q'.surjective.forall.2 fun z => ⟨_, e z⟩, q.surjective.forall.2 (by simp [e])⟩, e⟩

theorem exists_lie [T1Space G] (π : Z →ₜ* G) (n : NoSmallSubgroups G) : ∃ (Z' : Flow) (q : Onto Z Z') (π' : Z' →ₜ* G), Z'.Lie ∧
    (∀ z, π' (q z) = π z) ∧ (∀ u, q u = 1 ↔ Z.pos u = 0 ∧ π u = 1) ∧ ∀ t, q (Z.real t) = Z'.real t := by
  let q := ofHom (Z.toQuotient (Z.ker ⊓ π.toMonoidHom.ker) (Z.isCompact_ker.isClosed.inter (isClosed_singleton.preimage (map_continuous π))) inf_le_left)
  have k u : q u = 1 ↔ Z.pos u = 0 ∧ π u = 1 := Flow.toQuotient_eq_one
  obtain ⟨π', e⟩ := q.exists_factor π fun u h => ((k u).1 h).2
  refine ⟨_, q, π', Integers.lie_iff.2 (Integers.noSmallSubgroups_of_injective (π'.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩) ?_ n), e, k,
    fun _ => rfl⟩
  refine (injective_iff_map_eq_one _).2 fun ⟨z, m⟩ h => ?_
  obtain ⟨u, rfl⟩ := q.surjective z
  exact Subtype.ext ((k u).2 ⟨q.pos_hom u ▸ m, e u ▸ h⟩)

theorem exists_compositum (q' : Onto Z Z'') (l : Z'.Lie) (l' : Z''.Lie) : ∃ (Y : Flow) (r : Onto Z Y), Y.Lie ∧ ∀ u, r u = 1 ↔ q u = 1 ∧ q' u = 1 := by
  obtain ⟨Y, r, -, lie, -, k, -⟩ := exists_lie (q.hom.prod q'.hom) (Local.noSmall_prod l l')
  exact ⟨Y, r, lie, fun u => (k u).trans ⟨fun h => Prod.ext_iff.1 h.2, fun h => ⟨by rw [← q.pos_hom, h.1, Z'.pos_one], Prod.ext h.1 h.2⟩⟩⟩

end Onto

namespace Tower
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} (T : Tower F ρ)

theorem eventually_inertia_le_ker : ∀ᶠ p in cofinite, T.inertia p ≤ Z.ker := by
  obtain ⟨Y, q, -, lie, -, k, -⟩ := Onto.exists_lie (1 : Z →ₜ* Unit) Local.noSmall_discrete
  exact (T.curve q lie).eventually_good.mono fun p h u m => ((k u).1 ((T.good_iff q lie p).1 h u m)).1

theorem good_subset {q : Onto Z Z'} {q' : Onto Z Z''} (l l') (h : ∀ u, q u = 1 → q' u = 1) : (T.curve q l).good ⊆ (T.curve q' l').good :=
  fun p m => (T.good_iff ..).2 fun u i => h u ((T.good_iff ..).1 m u i)

theorem energy_comp {q : Onto Z Z'} {q' : Onto Z Z''} (l l') {r : Onto Z' Z''} (e : ∀ z, r (q z) = q' z) {ψ} (o : IsOpenProfile ψ) :
    (T.curve q l).energy (ψ ∘ r) = (T.curve q' l').energy ψ := by
  rw [T.energy_curve q l (r.isOpenProfile o), T.energy_curve q' l' o]; simp [comp_def, e]

@[simp] theorem galois_real (t : ℝ) : T.galois (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => T.galois (Z.real t)) (by fun_prop) t 0

theorem exists_galois_eq (σ : GalQ) (t : ℝ) : ∃ z, Z.pos z = t ∧ T.galois z = σ :=
  let ⟨z, e⟩ := T.surjective σ
  ⟨Z.real (t - Z.pos z) * z, by simp, by simp [e]⟩

theorem exists_finite_curve [DiscreteTopology G] (f : GalQ →ₜ* G) : ∃ (Z' : Flow) (q : Onto Z Z') (c : Z' →ₜ* G) (lie : Z'.Lie),
    (∀ z, c (q z) = f (T.galois z)) ∧ (∀ z z', Z'.pos z = Z'.pos z' → c z = c z' → z = z') ∧ (∀ t, q (Z.real t) = Z'.real t) ∧
      ∀ p : Nat.Primes, T.inertia p ≤ Z.ker → (∀ σ ∈ Motives.inertia p, f σ = 1) → p ∈ (T.curve q lie).good := by
  obtain ⟨Y, q, c, lie, e, k, r⟩ := Onto.exists_lie (f.comp T.galois) Local.noSmall_discrete
  refine ⟨Y, q, c, lie, e, q.surjective.forall₂.2 fun z z' a b => ?_, r,
    fun p a b => (T.good_iff ..).2 fun u m => (k u).2 ⟨a m, b _ (T.galois_inertia p u m)⟩⟩
  rw [e, e] at b; rw [q.pos_hom, q.pos_hom] at a
  rw [← div_eq_one, ← map_div, k, map_div, b]; simp [a]

end Tower
end GaussianFoundations.Motives
