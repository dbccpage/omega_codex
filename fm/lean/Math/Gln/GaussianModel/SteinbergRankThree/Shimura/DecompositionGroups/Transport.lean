import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass.Legs Maass.Congruence

variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {W : Weil Z}

variable [HasCopies L] {N' : Cover Θ Z'} {f : Z' →ₜ* Z}

theorem restricts_of_contains (h : Contains N' N f) : Restricts N' N f := by
  obtain ⟨g, r⟩ := exists_restricts N' N h.le
  convert r; ext u
  exact eq_of_act_eq N ((h.pos u).trans (r.pos_eq u).symm) fun _ _ _ m => (h.act u m).symm.trans (r.act_eq u m).symm

theorem map_periods (r : Restricts N' N f) (x : CoverPoint N' Ω) :
    x.periods.map f.1 = CoverPoint.periods (N := N) (x.restrict N.act.constants_le le_rfl r.le) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun z m ι _ X a => (congrArg (x ·) (r.act_eq z a)).trans (m ι X (r.le a))) (r.surjective.forall.2 fun u h => ?_)
  obtain ⟨q, s⟩ := Motives.GaloisCurveConstruction.exists_restricts N' N r.le
  have same u : q u = f u := eq_of_act_eq N (by rw [r.pos_eq]; simp) fun _ _ _ m => (s.act m u).trans (r.act_eq u m).symm
  have zero (g : f.1.ker) : Z'.pos g = 0 := by rw [← r.pos_eq, show f g = 1 from g.2, Z.pos_one]
  have : CompactSpace f.1.ker := isCompact_iff_compactSpace.1 (Z'.isCompact_ker.of_isClosed_subset (isClosed_singleton.preimage f.2) fun g m => zero ⟨g, m⟩)
  let E : GalExt N.field N'.field f.1.ker := ⟨fun g => N'.act g, fun _ _ => N'.act.mem _, N'.act.one_apply, fun _ _ _ => N'.act.mul_apply _ _,
    fun h => (N'.act.continuous h).comp continuous_subtype_val, fun g h => Subtype.ext (N'.faithful g (zero g) h), s.mem.trans (by simp [same])⟩
  have m {ι : Type} [Finite ι] (X : N'.field.lin.Sub ι) := N'.field.incl_mem X
  let p : Galois.Point N'.field.lin Ω := ⟨⟨⟨fun X => x (N'.field.incl X), by simp, by simp, fun l => x.le_comap (m _) (m _) (N'.field.incl.le_comap l)⟩,
    fun X => by simp [x.rk_eq (m X)]⟩, fun g X => by simp [x.map_perm g (m X)]⟩
  obtain ⟨g, e⟩ := E.conjugate_point N'.field.toLin (N'.field.toLin.comp (N'.act u) fun _ _ _ => N'.act.mem _) p p fun ι _ X a => by
    simpa [p, r.le a, N'.act.mem, r.act_eq u a] using! h ι X a
  refine ⟨g.1⁻¹ * u, fun ι _ X a => ?_, by simp [show f g = 1 from g.2]⟩
  simpa [p, E, a, N'.act.mem, N'.act.one_apply] using e (N'.act.mem g.1⁻¹ a)

theorem Weil.IsLocal.comap (h : W.IsLocal N) (r : Restricts N' N f) : (W.comap f r.surjective r.pos_eq).IsLocal N' := fun _ _ x p _ l =>
  (h _ p (map_periods r x ▸ ⟨l.pos, l.mem.elim fun u k => ⟨f u, ⟨u, k.1, rfl⟩, (r.pos_eq u).trans k.2⟩,
    fun _ ⟨u, m, e⟩ => (l.dvd u m).imp fun _ => (e ▸ r.pos_eq u).trans⟩)).map (·.comap f _ _ (map_periods r x))

end SteinbergRankThree
