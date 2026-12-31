import Gln.Motives.AbelianVarieties.HilbertIrreducibility.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.RepresentationOrder
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Polynomial Filter Topology OneParameter

theorem emptyFibre : EmptyFibre := by
  classical
  intro g mon irr two N o bad
  obtain ⟨s, τ, m, moves⟩ := exists_moves mon irr two o
  let T := (g.map (evalRingHom (s : Qbar))).roots.toFinset
  obtain ⟨b, hb⟩ := large_iff.1 (bad.and (T.eventually_all.2 fun r h =>
    large_abs_eq (sub_ne_zero.2 (moves r (Multiset.mem_toFinset.1 h)))))
  have near (r : Qbar) : ∀ᶠ σ : GalQ in 𝓝 τ, σ r = τ r := by
    filter_upwards [((stabilizer_isOpen_of_isIntegral (K := ℚ) r).preimage (continuous_const_mul τ⁻¹)).mem_nhds (by simp)] with σ h
    exact τ.symm_apply_eq.1 h
  obtain ⟨v, σ, le, F, n, same⟩ := exists_frob (inter_mem (o.mem_nhds m) (T.eventually_all.2 fun r _ => near r)) b
  refine (hb v le).1 ⟨s, fun a fix _ => not_lt.1 fun lt => ?_⟩
  rw [← eval₂_evalRingHom, ← eval_map] at lt
  obtain ⟨r, h, lt⟩ := exists_root_near v.abs (mon.map _) lt
  rw [← Multiset.mem_toFinset] at h
  refine (AlgebraicPrime.abs_sub_lt_trans F.1 ?_ lt).ne ((hb v le).2 r h)
  rwa [← same r h, ← fix σ n, ← map_sub, F.abs_apply, v.abs.map_sub]

end ShtukaTheory.Abelian.Reference.Approx
