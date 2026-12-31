import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Function

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

theorem exists_reducedNorm_eq_central_real (r : Away S) : ∃ x : Alg B (Away S), reducedNorm₂ x = r ∧ ∃ z : Away S, Adelic.realUnit S • x = Adelic.realUnit S • algebraMap _ _ z := by
  have q (v : Place F) (h : v ∉ S) : ∃ x : Alg B _, reducedNorm₂ x = Away.fin v h r ∧ ((∃ y : Alg B _, reducedNorm₂ y = Away.fin v h r ∧ ‖Alg.coords y‖ ≤ 1) → ‖Alg.coords x‖ ≤ 1) := by
    by_cases k : ∃ y : Alg B _, reducedNorm₂ y = Away.fin v h r ∧ ‖Alg.coords y‖ ≤ 1
    exacts [k.imp fun _ e => ⟨e.1, fun _ => e.2⟩, (reducedNorm_surjective_place₂ v _).imp fun _ e => ⟨e, (k · |>.elim)⟩]
  choose a e l using q
  choose u c using fun t : ℂ => IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero n_ne_zero)
  obtain ⟨x, i, f⟩ := Addr.exists_fin_eq (algebraMap (Away S) _ (Away.proj S (withArch (0, u ∘ (Away.inf r).2) 0))) a <| by
    filter_upwards [eventually_algEquiv B, eventually_norm_le (Away.adele r)] with v ⟨ρ, k⟩ b h
    refine l v h ⟨ρ.symm (.diagonal (Pi.mulSingle 0 (Away.fin v h r))), by simp [← det_algEquiv ρ], (k ..).2 fun i j => ?_⟩
    rw [ρ.apply_symm_apply, Matrix.diagonal_apply, Pi.mulSingle_apply]; split_ifs
    exacts [b, norm_one.le, by simp]
  refine ⟨x, Scal.ext (inf_ext fun w => ?_) fun v h => by rw [← Addr.reducedNorm_finiteComponent, f, e], _, i⟩
  simpa [reducedNorm_smul₂, c] using congrArg (fun x => (Away.inf (reducedNorm₂ x)).2 ⟨w, IsTotallyComplex.isComplex w⟩) i

theorem reducedNorm_surjective_adelic : Surjective (reducedNorm₂ (B := B) (R := Away S)) := fun r => (exists_reducedNorm_eq_central_real r).imp fun _ => And.left

theorem unitNrd_surjective : Surjective (unitReducedNorm (B := B) (R := Away S)) := fun r =>
  (reducedNorm_surjective_adelic (B := B) r.1).elim fun _ e => ⟨(isUnit_reducedNorm₂.1 (e ▸ r.isUnit)).unit, Units.ext e⟩

theorem isOpenMap_unitNrd : IsOpenMap (unitReducedNorm (B := B) (R := Away S)) := unitReducedNorm.isOpenMap_of_sigmaCompact unitNrd_surjective continuous_unitNrd

end SteinbergForms
