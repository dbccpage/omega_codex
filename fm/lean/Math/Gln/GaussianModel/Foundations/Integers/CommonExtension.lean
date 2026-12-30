import Gln.GaussianModel.Foundations.LargeExtensions.Chains
import Gln.GaussianModel.Foundations.CodesAndCurves.CodesGiveCurves
import Gln.GaussianModel.Foundations.CodesAndCurves.SymmetricFamilies
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.Sheaves
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace GaussianFoundations
open Probe Large
variable {L K : Lin} [World L] [World K]

theorem Sections.exists_map {I : Type} {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) (φ : Ext L K) (k : φ.KeepsSlopes) :
    ∃ C' : Constants K, C.toClass ≤ C'.preimage φ.toHom ∧ Nonempty (Sections C' fun i => φ (A i)) := by
  have S : Rigid.Scales (φ.toPartialRankEmbedding (C.regular A)) 1 := ⟨zero_le_one, Constants.ample_regular.1, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k 0 h t⟩
  let C' : Constants K := ⟨C.image φ.toHom, ⟨⟨C.closed.image φ.toEmb, fun g _ ⟨X, x, e⟩ => ⟨_, C.perm g x, e ▸ φ.map_perm g X⟩⟩,
    fun ι _ _ => (C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom φ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨_, x, e⟩ => e ▸ φ.neutral_iff.2 (C.neutral x)⟩
  have reg : C'.regular (fun i => φ (A i)) ≤ (C.regular A).image φ.toHom := by
    refine Constants.regular_le (Constants.closed_regular.image φ.toEmb) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, Constants.regular_const x, e⟩)
      fun g i => ⟨perm g (A i), by simp, φ.map_perm ..⟩
    rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
    have q' : IsSubbundlePair Y' Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.3⟩
    exact ⟨_, Constants.regular_step q' y' y a, by simpa using (S.step_eq y' y q' (Class.hasSteps_stepClosure _) one_pos a).symm⟩
  exact ⟨C', fun _ _ X x => ⟨X, x, rfl⟩, (S.sections (C' := C') σ φ.toEmb (fun _ _ _ => Constants.regular_const) le_rfl (fun _ => rfl) (fun _ => .rfl)
    fun r b => let ⟨X, x, e⟩ := reg r; ⟨X, x, φ.bdl_iff.1 (e ▸ b), e⟩).nonempty⟩

theorem Probe.exists_fixed [RichFamilyGivesCurve] (s : (Neutral : Class L).HasSwaps) : ∃ m : Extension L,
    ∀ {Z : Flow} {b : Bounds Z} {A : Z → L.Sub Unit}, Rich b Neutral A → A.Injective → Probe.Symmetric Neutral A →
      ∃ c : Curve m.N Z, c.A = (fun z => m.base (A z)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → c.C (m.base X) := by
  have : Nonempty (Extension L) := ⟨.self s⟩
  obtain ⟨m, h⟩ := Extension.exists_forall (fun (S : Set (L.Sub Unit)) (m : Extension L) => ∃ C : Constants m.N,
      Neutral ≤ C.preimage m.base.toHom ∧ Nonempty (Sections C fun X : S => m.base X.1)) fun S m m' ⟨φ, k, e⟩ ⟨C, l, ⟨σ⟩⟩ =>
    let ⟨C', l', h⟩ := σ.exists_map φ k.slopes
    ⟨C', fun _ _ _ n => by simpa [e] using l' (l n), by simpa only [e] using h⟩
  refine ⟨m, fun {Z b A} rich inj sym => ?_⟩
  obtain ⟨C, l, ⟨σ⟩⟩ := h (.range A) fun m => by
    obtain ⟨_, _, φ, k, s, h⟩ := RichFamilyGivesCurve.out (rich.map m.base (Q := Neutral) fun _ => m.base.neutral_iff.2)
      (m.base.isometry.injective.comp inj) (sym.map rich _)
    obtain ⟨c, e, const, -⟩ := h
    exact ⟨m.further φ k (s m.swaps), ⟨φ, k, fun _ _ _ => rfl⟩, c.C, fun _ _ _ n => const (m.base.neutral_iff.2 n),
      ⟨c.σ.restrict fun ⟨_, z, rfl⟩ => (congrArg (c.Reg ·) (congrFun e z)).mp (Constants.regular_self z)⟩⟩
  obtain ⟨c, rfl, e, -⟩ := (rich.map m.base (Q := C.toClass) fun _ n => l n).exists_curve (m.base.isometry.injective.comp inj)
    (σ.restrict fun z => Constants.regular_self (A := fun X : Set.range A => m.base X.1) ⟨_, z, rfl⟩) fun u n g z K k => sym.map rich _ u n g z K (C.neutral k)
  exact ⟨c, e, fun n => l n⟩

end GaussianFoundations
