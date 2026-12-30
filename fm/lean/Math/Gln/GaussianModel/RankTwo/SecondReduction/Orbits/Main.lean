import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.GenericLeaves
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ExtensionOfValuations
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences

namespace RankTwoForms.Integers

instance : HasLeaves := ⟨fun h w => h.exists_galois.mono fun c e u E l jets =>
  have ⟨N, g, p, v⟩ := e u E l jets
  have j i m x := g.le (jets i m x)
  ⟨N, g, p, h.steps.mono (l.trans g.le), j, v, w c u N (l.trans g.le) j v⟩⟩

end RankTwoForms.Integers

namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] (Y : Rules W)

theorem continuous_in_member (z : F.Pt) : Continuous (F.value Y z) := by
  refine Metric.continuous_iff'.2 fun m ε p => ?_
  filter_upwards [eventually_near_member m (div_pos (pow_pos (half_pos p) 2) Y.C_pos)] with u h
  rw [value, dist_comm]
  exact (F.dist_member_le Y (half_pos p).le (.of_forall fun i => h _)).trans_lt (half_lt_self p)

theorem Chart.Leaves.has_member [Countable F.I] {P : F.Chart} {J : Type} {A : J → _} {E} (N : P.Leaves A E) {D : Set Member} (d : Dense D)
    (h : ∀ m ∈ D, N.Has (F.value Y · m)) {m : Member} (j : ∀ n g, E (P.jets (F.value Y · m) n g)) : N.Has (F.value Y · m) :=
  ⟨fun n g => N.galois.le (j n g), fun g α n => d.induction (fun m i => (h m i).values g α n)
    ((N.field.closed _).preimage (ValuedField.red.continuous.comp (continuous_in_member Y _))) m⟩

theorem Polys.Ground.exists_leaves [Countable F.I] {P : F.Polys} {J : Type} [Countable J] {A : J → _} {k} (h : P.Ground A k) {Θ : RankTwoForms.Integers.Theta L}
    {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {Y : Coordinate W} [Q.HasMembers Y] {Ω : Lin} [Tensor Ω] {S : Members Ω} {t}
    (unit : F.HasUnit Q t) (R : S.Realises Y) (lim : Y.HasLimits) (moves : Y.Faithful) (d : Disjoint P.low.sites Y.sites) (f : Y.sites.Finite)
    (o : ∀ z m, Maass.old k (ValuedField.red (F.value Y.toRules z m))) :
    ∀ᶠ c in F.general, ∀ (u) (E : SubField F.K.Res), k ≤ E → (∀ j n g, E ((Chart.mk P c u).jets (A j) n g)) →
      (∀ m n g, E ((Chart.mk P c u).jets (F.value Y.toRules · m) n g)) → ∃ N : (Chart.mk P c u).Leaves A E, ∀ m, N.Has (F.value Y.toRules · m) := by
  obtain ⟨T, cT, w⟩ := Chart.exists_moves unit R lim moves
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  obtain ⟨D, cD, dense⟩ := TopologicalSpace.exists_countable_dense Member
  have := (cD.union (cT.image Prod.fst)).to_subtype
  have g : P.Ground (Sum.elim A fun (m : ↥(D ∪ Prod.fst '' T)) z => F.value Y.toRules z m) k :=
    ⟨Sum.rec h.system fun m => by simpa using P.exists_system Y.toRules (p := fun _ : Unit => 1) (fun _ => m.1) Subsingleton.pairwise (by simpa using d),
      Sum.rec h.finite fun _ => ⟨_, f, fun _ => F.limit.on_lim (.of_forall fun _ => Y.on _)⟩, h.part, h.rich, h.steps, Sum.rec h.old fun m z => o z m⟩
  refine g.exists_galois.mono fun c e u E l a b => ?_
  obtain ⟨N, g, p, v⟩ := e u E l (Sum.rec a (b ·))
  replace l := l.trans g.le
  refine ⟨⟨N, g, p, h.steps.mono l, fun j n x => g.le (a j n x), fun j => v (.inl j), w ⟨P, c, u⟩ N d ⟨h.rich.packings.mono l, fun _ _ => l (h.kernel _ _ _ _)⟩
    fun x m => ⟨fun _ _ => v (.inr ⟨_, .inr ⟨x, m, rfl⟩⟩) _ _, fun n _ => g.le (b x.1 n _)⟩⟩, fun m => ?_⟩
  exact Chart.Leaves.has_member _ _ dense (fun m i => ⟨fun n x => g.le (b m n x), v (.inr ⟨m, .inl i⟩)⟩) (b m)

end RankTwoForms.Points.Far
