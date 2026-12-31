import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.QuotientSystems
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Growth.Main

namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Probe

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow}

theorem slow_of_height (N : Cover Θ Z) {A : L.Sub Unit} (a : N.field A) (fin : FiniteHeight (N.act · A)) (l : rk A < 1) : Slow (constants L) A := by
  obtain ⟨L', _, φ, keeps, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨_, m, -, inj, -⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes m inj
  obtain ⟨b, rich, -⟩ := all θ (code a fin) fin <| Set.eq_univ_of_forall fun u =>
    ⟨(N.act u).restrict (fieldOf_le.2 ⟨N.act.constants_le, (N.act.mem · a)⟩), fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩
  have rank (z) : rk (N.act z A) = b.rank := by simpa using rich.rk_eq z
  have lt : b.rank < 1 := by rwa [← rank 1, N.act.one_apply a]
  suffices ∀ z, Slow (constants L) (N.act z A) from N.act.one_apply a ▸ this 1
  refine fun z => ⟨b.sites, b.countable, φ.on_iff.1 (rich.on z), rank z ▸ lt, fun {r} l => ?_⟩
  have d := lt_min (Real.log_pos l) one_pos
  obtain ⟨C, p, h⟩ := rich.congruences.exists_neutral rich.on rich.bdl rich.ht_le rich.rk_eq lt d
  refine ⟨C + 1, fun g sp j => ?_⟩
  obtain ⟨R, n, o, x, y⟩ := h (.range j) g (fun _ => z) (Z.exp z) 1 sp (Real.exp_pos _) le_rfl (by simp)
  have := φ.neBot_copies keeps.keeps (s HasCopies.swaps)
  obtain ⟨c, u, v, e⟩ := ((φ.eventually_dom R).and ((φ.eventually_dom (φ (power g (N.act z A) j))).and (φ.eventually_fix (power g (N.act z A) j)))).exists
  have pos := sub_pos.2 lt
  rw [Finset.card_range] at x y
  refine ⟨c R, c.neutral u n, o.imp fun _ ⟨a, b, f⟩ => ⟨a, b, fun g h => by rw [← c.map_perm g u, f g h]⟩, ?_, ?_⟩
  · grw [show rk (c R) = _ from c.emb.rk_eq u, x, rank, min_le_left, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log (by linarith)]
    gcongr; simp
  rw [← e, show exc (c R) (c _) = _ from c.emb.exc_apply_apply u v, rank]
  simp only [power, Hom.map_finsetSup, Ext.map_perm]
  grw [y, ← mul_assoc, ← le_div_self j.cast_nonneg d (min_le_right ..)]; gcongr
  rw [Real.exp_neg, ← Real.exp_one_pow]
  exact (mul_inv_le_one_of_le₀ (by gcongr; linarith [Real.add_one_le_exp 1]) (by positivity)).trans (by linarith)

theorem slowField_point {K : Lin} [Tensor K] [Complete K] {k : SubField K} {N : Cover Θ Z} {x : Maass.PPoint N.field K} {σ : PartialFieldEmb (constants L) K}
    (e : x.Extends σ) (l : σ.range ≤ k) {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : slowField k (x X) := by
  have unit {B : L.Sub Unit} (b : N.field B) : slowField k (x B) := ((slowField k).closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨A, a, d, fin⟩ := LowTwists.heights N b p
    refine ⟨x A, ?_, (x.dist_le b a).trans_lt d⟩
    obtain lt | le := lt_or_ge (rk A) 1
    · obtain ⟨S, s⟩ := slow_of_height N a fin lt
      exact Slow.mem ⟨S, s.point x N.act.constants_le a fun R r => e.eq r ▸ l (σ.range_self r)⟩
    · exact (eq_of_le_of_rk_le le_top (by simpa [x.rk_eq a]) : x A = ⊤) ▸ (slowField k).top
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact (eq_of_le_of_rk_le le_top (by simp) : x X = ⊤) ▸ (slowField k).top
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨Φ, p, b, z, off⟩ := exists_fresh_packing L ι c
  have n : Neutral Φ := ⟨b, z⟩
  have u := unit (N.field.pack (N.act.constants_le n) m)
  rw [e.map_pack n p m ⟨S, o, off⟩] at u
  have q : IsPacking (σ Φ) := by
    obtain ⟨Φ, rfl⟩ := (constants L).exists_incl n
    exact (SubField.isPacking_of_emb (constants L).incl p).hom σ.toSitedFieldEmbedding.toHom
  have := (slowField k).unpack (le_slowField (l (σ.range_self n))) u
  rw [q.packs.unpack_pack] at this
  exact mem_of_inf_pow this ⟨S, x.on m o, (On _).packBase (σ.on n off)⟩ (by rw [q.rk_base]; simp)

end SteinbergForms.Absolute.Flat
