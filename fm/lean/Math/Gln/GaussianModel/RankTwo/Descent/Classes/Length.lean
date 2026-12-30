import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Descent.Classes.OppositeVolume

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B : Coeff S} {x : A.Spec B} {η : A.surf.SystemClass₂} {ν : B.surf.SystemClass₂} {a : Fin 2 → ℝ}

theorem Coeff.Spec.Takes.length_le (h : x.Takes η ν) (h' : x.Takes ((a, 0) - η) ((a, 0) - ν)) : ‖ν.2‖ ≤ ‖η.2‖ := by
  have c := S.surf.isChange A.f
  have c' := S.surf.isChange B.f
  have key {η ν} (h : x.Takes η ν) : Nef η ∧ Nef ν ∧ ν.1 ≤ η.1 :=
    closure_minimal (t := {p : A.surf.SystemClass₂ × B.surf.SystemClass₂ | Nef p.1 ∧ Nef p.2 ∧ p.2.1 ≤ p.1.1})
      (Set.image_subset_iff.2 fun _ h => ⟨nef_cls _, nef_cls _, (isPoint_of_comp c c' x.comm).degrees_le h.1 (rank_sysAt _ h.2)⟩)
      ((isClosed_nef.preimage continuous_fst).and ((isClosed_nef.preimage continuous_snd).and (isClosed_le (by fun_prop) (by fun_prop)))) h
  obtain ⟨u, m, t⟩ := mem_closure_iff_seq_limit.1 h
  choose X p e using m
  obtain rfl := funext e
  exact length_le_of_tendsto c c' x.comm (fun n => (p n).1) (fun n => (p n).2) t.fst_nhds t.snd_nhds (key h').1 (key h').2.1
    (le_antisymm ((sub_le_sub_iff_left a).1 (key h').2.2) (key h).2.2)

end RankTwoForms.Descent
