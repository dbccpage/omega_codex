import Gln.GaussianModel.SteinbergRankThree.Congruence.BaseFields
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Congruence
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.ReadingsChangeOfConstants
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.LiftToCover
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PartialPointExtension
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.SurfaceMultiplicities
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.FibredModels

namespace SteinbergRankThree.Join
open GaussianFoundations GaussianFoundations.Galois Frobenius Gauss.Primes

theorem Start.congruence [Datum] {O} (X : Start O) {𝓜 : Model X.r.W X.𝔽.action} (fibred : 𝓜.Fibred) {f} (d : 𝓜.Descended f) : Full.Congruence f.α := by
  replace fibred := d.change.fibred d.act_base fibred
  have neutral {ι : Type} [Finite ι] {Y : X.𝔽.field.lin.Sub ι} (m : X.𝔽.marks Y) : Neutral (d.emb (d.base Y)) :=
    Full.neutral_of_act (d.mem _) fun z => by rw [d.act_emb, d.act_base, X.𝔽.action_of_marks _ m]
  let j := Constants.push X.𝔽.field.toLin (d.emb.comp d.base)
  have readings := X.readings j fun m n => neutral (SubField.preimage_apply.2 ((SubField.incl_toLin m).symm ▸ ⟨m, n⟩))
  have := (charZero_iff_part j).1 (charZero_of_wide O.W.rat)
  have all := Gauss.exhausts d.emb (fun _ _ => d.mem) (fun ι _ _ => have ⟨_, p, m⟩ := X.𝔽.marks_rich.packings ι; ⟨_, p.hom d.base.toHom, neutral m⟩)
    (fun z Y => (d.act_emb z Y).symm) d.euler.isLocal (d.arithmetic.isTrue (index_artin ..))
  refine ⟨d.L, _, _, _, d.large, readings, d.Θ, d.div, d.arithmetic.hasNumberFields, d.arithmetic.nonempty_code,
    congruenceIn d.arithmetic all d.algebraic.pos d.algebraic.τ fun _ p => ?_⟩
  exact (d.algebraic.eventually_near (Gauss.hasReductions fibred.ideals fibred.separated fibred.modelHasUniformTests₂ fun _ 𝓢 => ⟨(𝓢.v.whole 𝓢.field_eq).multiplicity⟩)
    all.large (Prime.tendsto_v all.large) p).mono fun x k z e => (Subtype.ext e : z = x.frob) ▸ k

end SteinbergRankThree.Join
