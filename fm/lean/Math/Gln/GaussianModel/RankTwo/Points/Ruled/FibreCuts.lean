import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Finset Samp
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {s : Multiset Member}

omit [Complete Ω] in
theorem Ruled.fill_prod : (S.prod s).fill S.const = S.prod s := by
  have t : (S.prod s).source = ⊤ := eq_of_le_of_rk_le le_top (by simpa [Sys.size] using (S.size_prod (s := s)).ge)
  have e := (Classical.epsilon_spec (p := fun Z : Ω.Sub Unit => S.const Z ∧ IsCompl ⊤ Z) ⟨⊥, Class.bot _, isCompl_top_bot⟩).2
  rw [Sys.fill, t, eq_bot_of_top_isCompl e, top_inf_eq, sup_bot_eq, ← t, Sys.sys_source]

namespace Sample.IsGeneric
variable {Q : Sample S f} {w : Weight Q.P} (h : Q.IsGeneric w) {C C' A A' J : Ω.Sub Unit} {a c : Q.P → K.Sub Unit} {T : Set Site}

def fibreMeanExcess (C A : Ω.Sub Unit) : ℝ :=
  w fun z => exc (red ((h.exists_values (fnOver_mem S f C)).choose z)) (red ((h.exists_values (fnOver_mem S f A)).choose z))

include h

theorem exists_vals (A : Ω.Sub Unit) : ∃ a, Q.Values w (fnOver S f A) a := (h.exists_values (fnOver_mem S f A)).imp fun _ h => h.2.1

private theorem mean_le {a' c'} (x : Q.Values w (fnOver S f C) c) (y : Q.Values w (fnOver S f A) a) (x' : Q.Values w (fnOver S f C') c')
    (y' : Q.Values w (fnOver S f A') a') :
    (w fun z => exc (red (c z)) (red (a z))) ≤ (w fun z => exc (red (c' z)) (red (a' z))) + (exc C C' + exc A' A) := by
  rw [← (fnEmb S f).excess_hom_eq C, ← (fnEmb S f).excess_hom_eq A']
  simp only [fnEmb_apply, ← h.mean_excess₂ x x', ← h.mean_excess₂ y' y, ← w.map_add]
  exact w.mono fun z => by
    linarith [red.excess_spec_le (X := c z) (Y := c' z), red.excess_spec_le (X := a' z) (Y := a z), excess_triangle₄ (red (c z)) (red (c' z)) (red (a z)),
      excess_triangle₄ (red (c' z)) (red (a' z)) (red (a z))]

theorem fibreMeanExcess_eq (x : Q.Values w (fnOver S f C) c) (y : Q.Values w (fnOver S f A) a) : h.fibreMeanExcess C A = w fun z => exc (red (c z)) (red (a z)) := by
  have v (A : Ω.Sub Unit) := (h.exists_values (fnOver_mem S f A)).choose_spec.2.1
  exact le_antisymm ((h.mean_le (v C) (v A) x y).trans (by simp)) ((h.mean_le x y (v C) (v A)).trans (by simp [fibreMeanExcess]))

theorem fibreMeanExcess_le (C A C' A' : Ω.Sub Unit) : h.fibreMeanExcess C A ≤ h.fibreMeanExcess C' A' + (dist C C' + dist A A') := by
  choose _ v using h.exists_vals
  grw [h.fibreMeanExcess_eq (v C) (v A), h.fibreMeanExcess_eq (v C') (v A'), h.mean_le (v C) (v A) (v C') (v A'), excess_le_dist₂ C, excess_le_dist₂ A', dist_comm A']

theorem continuous_fibreMeanExcess {α : Type*} [TopologicalSpace α] {C A : α → Ω.Sub Unit} (c : Continuous C) (a : Continuous A) :
    Continuous fun x => h.fibreMeanExcess (C x) (A x) := by
  have l := h.fibreMeanExcess_le
  generalize h.fibreMeanExcess = φ at l
  exact (LipschitzWith.of_le_add_mul (f := fun p : _ × _ => φ p.1 p.2) 2 fun p q => by
    grw [l p.1 p.2 q.1 q.2, Prod.dist_eq]; simp [two_mul, add_le_add]).continuous.comp (c.prodMk a)

theorem exists_blade (e : sys ⊤ J = S.prod s) (c : T.Countable) (o : On Tᶜ J) :
    ∃ (b : _) (_ : HasLim b), Q.Values w (fnOver S f J) b ∧ (∀ z, On Tᶜ (b z)) ∧ sampledSystem₂ ⊤ b = Q.plain s := by
  have v := Q.evaluates_plain w s
  rw [← e, sysOver_sys, ← fnEmb_apply, (fnEmb S f).map_top, ← (Fun.const K).map_top] at v
  obtain ⟨b, l, v, e⟩ := evaluates_iff.1 v
  obtain ⟨U, u, n⟩ := l.out
  obtain ⟨U', i, u', j⟩ := On.exists_countable o
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint u' u c (Set.subset_compl_iff_disjoint_left.1 i)
  refine ⟨fun z => perm g (b z), inferInstance, ?_, fun z => On.compl (On.image (n z) g) d, by simpa using (sampled_perm g ⊤ b).trans e⟩
  exact fnEmb_apply S f J ▸ On.fixed ((fnEmb S f).on j) fix ▸ (fnEmb_apply S f J ▸ v).copy g

theorem step_fibre (e : sys ⊤ J = S.prod s) (k : S.const C) (k' : S.const C') (l : C' ≤ C) [HasLim a] (v : Q.Values w (fnOver S f A) a)
    (c : T.Countable) (o : On Tᶜ J) (n : ∀ z, On T (a z)) (i : Indep C J) : ∃ e, w e ≤ exc C' (A ⊔ J) ∧
      Step ((Q.plain s).map red) e (sampledSystem₂ (red (f (S.const.toLin C))) (red <| a ·)) (sampledSystem₂ (red (f (S.const.toLin C'))) (red <| a ·)) := by
  obtain ⟨U, _, u, -, d, x, y⟩ := i.exists_countable
  obtain ⟨b, _, v', o, e⟩ := h.exists_blade e (c.union u) (Set.compl_union .. ▸ On.inter o (On.compl y d))
  rw [← e, map_sampled_of_le _ fun _ => le_top]
  refine ⟨_, ?_, step_sampled_excess_sup (S := T ∪ U) (On.inr (red.on (f.on (S.const.toLin.on k x)))) (fun z => On.inl (red.on (n z))) (red.on (Class.top _))
    (fun z => red.on (o z)) (by simpa using red.mono (f.mono (S.const.toLin.mono k' k l)))⟩
  rw [← (fnEmb S f).excess_hom_eq, Hom.map_sup]
  simp only [fnEmb_apply, ← h.mean_excess₂ (Q.values_of_const w k') (v.sup v')]
  exact w.mono fun z => red.map_sup_of_indep (On.indep_compl (On.inl (n z)) (o z)) ▸ red.excess_spec_le _ _

theorem hasCut_fibre {j : ℕ} {J : Fin j → Ω.Sub Unit} {N} {η ε : ℝ} (e : ∀ l, sys ⊤ (J l) = S.prod s) (k : IsCut S.const J η C N A) (n : S.const N)
    (p : 0 < exc N A) (small : η ≤ j * (1 / 2) ^ s.card * ε * exc N A) (share : (1 - ε) * exc N A ≤ h.fibreMeanExcess C (N ⊓ A)) (e0 : 0 ≤ ε) :
    ∃ M, Q.IsLattice w (sysOver S f (sys N A)) M ∧ (M.map red).HasCut w ((Q.plain s).map red) j (exc N A) ε := by
  have := h.isMean
  obtain ⟨T, x, y⟩ := Indep.exists_common (X := ![N, A]) (Y := J) (Fin.forall_fin_two.2 ⟨k.source, k.kernel⟩)
  obtain ⟨U, i, u, o⟩ := On.exists_countable_family x
  obtain ⟨a, _, v, on⟩ := h.exists_values_on (fnOver_mem S f A) (fnEmb_apply S f A ▸ (fnEmb S f).on (o 1))
  have v' : Q.Values w (fnOver S f (N ⊓ A)) fun z => f (S.const.toLin N) ⊓ a z := by
    rw [← fnEmb_apply, Hom.map_inf, fnEmb_apply, fnEmb_apply]; exact (Q.values_of_const w n).inf v
  have lat : Q.IsLattice w (sysOver S f (sys N A)) (sampledSystem₂ (f (S.const.toLin N)) a) := by
    rw [sysOver_sys, fnOver_const S f n]; exact (evaluates_sys v _).isLattice
  have rank := ((lat.hasRank h).map red).le
  rw [rank_sysOver, Sys.rank_sys] at rank
  refine ⟨_, lat, rank, ?_⟩
  rw [map_sampled] at rank ⊢
  let X (C : Ω.Sub Unit) := sampledSystem₂ (red (f (S.const.toLin C))) fun z => red (f (S.const.toLin N) ⊓ a z)
  obtain ⟨D, d, le, ind, sum⟩ := k.rel
  have const (t : Finset (Fin j)) : S.const (N ⊓ t.inf D) := Class.inf _ n (Finset.inf_induction (Class.top _) (fun _ a _ => Class.inf _ a) fun l _ => d l)
  have (t : Finset (Fin j)) : ∃ e, w e ≤ ∑ l ∈ t, exc (D l) (A ⊔ J l) ∧ Cuts ((Q.plain s).map red) #t e (X N) (X (N ⊓ t.inf D)) := by
    induction t using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp, by simpa using Cuts.refl _ _⟩
    | insert l t m ih =>
      obtain ⟨e₁, b₁, c⟩ := ih
      obtain ⟨e₂, b₂, c'⟩ := h.step_fibre (e l) (const t) (const (insert l t)) (inf_le_inf_left _ (inf_mono (subset_insert ..))) v' u
        (On.mono (y l) (Set.compl_subset_compl.2 i)) (fun z => Class.inf _ (f.on (S.const.toLin.on n (o 0))) (on z))
        ((k.source l).inf_left (Cut.indep_inf fun l' m' => (ind l' l (ne_of_mem_of_not_mem m' m)).symm).symm)
      refine ⟨_, ?_, card_insert_of_notMem m ▸ c.step c'⟩
      have eq := inf_inf_sup (N := N) (A := A) (x 0) (x 1) (Class.top _) (y l)
      rw [inf_top_eq, top_inf_eq] at eq
      rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, eq, inf_right_comm, ← excess_eq_rank_sub_rank_inf₂] at b₂
      simp only [w.map_add, size_map, size_plain, one_mul, sum_insert m]
      grw [b₁, b₂, inf_le_right (a := N), Finset.inf_le (mem_insert_self l t), add_comm]
  obtain ⟨e, b, c⟩ := this univ
  replace c := (c.isSub (.refl _) (isSub_sampled_of_le (red.mono (f.mono (S.const.toLin.mono k.const (const _) (le_inf k.le (Finset.le_inf fun l _ => le l))))))).cutsTo
    (w := w) (t := j) (η := ε * exc N A * w ((Q.plain s).map red).rank) (by simp)
    (by simp [show (Q.plain s).rank = _ from funext fun _ => Q.rank_plain] at small ⊢; linarith) (by simp) (mul_nonneg (by positivity) (mean_rank_nonneg ..))
  rw [size_map, size_plain, one_pow] at c
  refine ⟨_, _, c, (c.isPart.rankLE rank).generates ?_⟩
  simpa [h.fibreMeanExcess_eq (Q.values_of_const w k.const) v', Weight.share] using share

end Sample.IsGeneric
end RankTwoForms.Points
