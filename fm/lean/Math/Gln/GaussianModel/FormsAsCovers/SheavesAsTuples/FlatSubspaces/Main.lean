import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.SingleEigenvalue
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.FlatFlags
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.CompactPairing
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Defs
import Gln.GaussianModel.MaassForms.RichFields.Stack

namespace FormsAsCovers.Tuples
open GaussianFoundations Lin.Sub Flatten
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (Rich SeparablyClosed FlatExt Extension IsWeight RankOneConstantFlag)
open Pairs (Split parts_le)

variable {k L : Lin} [Tensor k] [Tensor L] {j : SitedFieldEmbedding k L} {S S' W W' : Set Site} {X X' Y : L.Sub Unit}

namespace Flatten
variable {I K : L.Sub Unit}

theorem split_of_le (h : X ≤ X ⊓ I ⊔ X ⊓ K) : Split I K X := (rk_mono h).trans (rk_sup_le ..)

theorem meanOn_add_le {y : RankOneConstantFlag L} (w : IsWeight y) (d : I ⊓ K = ⊥) : y.meanOn I + y.meanOn K ≤ y.mean := by
  refine ((y.integrates_meanOn I).add (y.integrates_meanOn K)).le y.integrates_mean fun t => ?_
  by_cases l : t ≤ 0
  exacts [by simp [l, w.eq_top l], by simpa [l] using parts_le d (y t)]

theorem exists_into (c : S.Countable) (c' : S'.Countable) (i : W.Infinite) (d : Disjoint S S') (d' : Disjoint S W) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ g '' S' ⊆ W := by
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 c'
  obtain ⟨h, e⟩ := Site.exists_extend c' ((Subtype.val_injective.comp i.natEmbedding.injective).comp_injOn inj)
  have m : h '' S' ⊆ W := Set.image_subset_iff.2 fun s m => by simp [e s m]
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c c' 1 h d (by simpa using d'.mono_right m)
  exact ⟨g, a, (Set.image_congr b).trans_le m⟩

end Flatten

variable [Complete k] [Complete L]

theorem exists_flat_pair (rich : Rich k) (j : SitedFieldEmbedding k L) (o : On S X) (o' : On S' X') (c : (S ∪ S' ∪ W ∪ W').Countable) (i : W.Infinite)
    (i' : W'.Infinite) (d : Disjoint S S') (d' : Disjoint W W') (e : Disjoint (S ∪ S') (W ∪ W')) :
    ∃ (E : Extension k) (Y Y' : E.Ω.Sub Unit), FlatExt E.j ∧ On (S ∪ W) Y ∧ On (S' ∪ W') Y' ∧ rk Y = rk X' * rk X ∧ rk Y' = rk X * rk X' ∧
      (∀ C, On Wᶜ C → rk X' * rk (X ⊓ j C) ≤ rk (Y ⊓ E.j C)) ∧ (∀ C, On W'ᶜ C → rk X * rk (X' ⊓ j C) ≤ rk (Y' ⊓ E.j C)) ∧
      ∀ I K, On (W ∪ W')ᶜ I → On (W ∪ W')ᶜ K → Disjoint I K → X ≤ X ⊓ j I ⊔ X ⊓ j K → X' ≤ X' ⊓ j I ⊔ X' ⊓ j K →
        rk X * rk X' * rk (X ⊓ X' ⊓ j I) ≤ rk (Y ⊓ Y' ⊓ E.j I) := by
  have mul {L : Lin} [Tensor L] {S} {A B : L.Sub Unit} (a : On S A) (b : On Sᶜ B) : rk (A ⊓ B) = rk A * rk B := Indep.rk_inf ⟨S, a, b⟩
  have r := mul o (On.compl o' d)
  obtain z | pos := (rk_nonneg (X ⊓ X')).eq_or_lt'
  · refine ⟨⟨k, .id k⟩, ⊥, ⊥, .refl k, Class.bot _, Class.bot _, ?_⟩
    obtain rfl | rfl : X = ⊥ ∨ X' = ⊥ := by simpa only [r, mul_eq_zero, rk_eq_zero] using z
    all_goals simp [rk_bot]
  simp only [Set.countable_union] at c
  obtain ⟨⟨⟨cS, cS'⟩, -⟩, -⟩ := c
  obtain ⟨E, y, flat, oy, b, mean, one, two⟩ := exists_flag rich j (Class.inf _ (On.inl o) (On.inr o')) (cS.union cS') pos
  obtain ⟨u, T, un, -, cT, dT, oT⟩ := rich.packings.exists_isUniform (cS.union cS')
  have oT' : (u.image E.j.toEmb).In (On T) := fun V => E.j.on (oT V)
  have int := Galois.Label.hasIntegral_flag fun t => oT'.off (On.compl (oy t) dT.symm)
  have st : IsStack T y _ := fun C c => (un.image _).rk_inf_eq_meanOn int b (oT'.off c)
  have oY : On (S ∪ S' ∪ T) ((u.image E.j.toEmb).integral y) := int.mem (On.closed _) (fun V => On.inr (oT' V)) fun t => On.inl (oy t)
  generalize (u.image E.j.toEmb).integral y = Y at st oY
  simp only [Set.disjoint_union_left, Set.disjoint_union_right] at e dT
  obtain ⟨g, fg, mg⟩ := exists_into cS (cS'.union cT) i (d.union_right dT.1) e.1.1
  obtain ⟨h, fh, mh⟩ := exists_into cS' (cS.union cT) i' (d.symm.union_right dT.2) e.2.2
  rw [Set.image_union, Set.union_subset_iff] at mg mh
  have sg : g '' (S ∪ S' ∪ T) ⊆ S ∪ W := by
    rw [Set.union_assoc, Set.image_union, Set.image_union, Site.image_of_fix fg]; gcongr; exact Set.union_subset mg.1 mg.2
  have sh : h '' (S ∪ S' ∪ T) ⊆ S' ∪ W' := by
    rw [S.union_comm, Set.union_assoc, Set.image_union, Set.image_union, Site.image_of_fix fh]; gcongr; exact Set.union_subset mh.1 mh.2
  have dis : Disjoint (S ∪ W) (S' ∪ W') := (d.union_right e.2.1).union_left (e.1.2.symm.union_right d')
  have og := On.mono (On.image oY g) sg
  have oh := On.mono (On.image oY h) sh
  have xg := On.mono (On.image o' g) mg.1
  have xh := On.mono (On.image o h) mh.1
  have ry : rk Y = rk X * rk X' := by rw [st.rk_eq, mean, r]
  have lg C (c : On Wᶜ C) : rk X' * rk (X ⊓ j C) ≤ rk (perm g Y ⊓ E.j C) := by
    rw [st.copy g _ (On.mono (E.j.on c) (compl_le_compl mg.2)), ← (perm g).rk_eq X', ← mul xg (Class.inf _ (On.compl o e.1.1.symm) (j.on c))]
    convert one g C using 2; rw [Hom.map_inf, On.fixed o fg]; ac_rfl
  have lh C (c : On W'ᶜ C) : rk X * rk (X' ⊓ j C) ≤ rk (perm h Y ⊓ E.j C) := by
    rw [st.copy h _ (On.mono (E.j.on c) (compl_le_compl mh.2)), ← (perm h).rk_eq X, ← mul xh (Class.inf _ (On.compl o' e.2.2.symm) (j.on c))]
    convert one h C using 2; rw [Hom.map_inf, On.fixed o' fh]; ac_rfl
  refine ⟨E, _, _, flat, og, oh, by simp [ry, mul_comm], by simp [ry], lg, lh, fun I K oI oK n x x' => ?_⟩
  have w : IsWeight y := ⟨1, b⟩
  have cl {C : k.Sub Unit} (c : On (W ∪ W')ᶜ C) : On Wᶜ C ∧ On W'ᶜ C := ⟨On.mono c (by simp), On.mono c (by simp)⟩
  replace n : E.j I ⊓ E.j K = ⊥ := by rw [← Hom.map_inf, n.eq_bot]; simp
  have s : Split (E.j I) (E.j K) (perm g Y ⊓ perm h Y) := by
    refine .inf n ?_ ?_ <;> rw [Split, Emb.rk_eq, ry]
    · linarith [lg I (cl oI).1, lg K (cl oK).1, mul_le_mul_of_nonneg_left (split_of_le x) (rk_nonneg X')]
    · linarith [lh I (cl oI).2, lh K (cl oK).2, mul_le_mul_of_nonneg_left (split_of_le x') (rk_nonneg X)]
  rw [Split, mul og (On.compl oh dis), Emb.rk_eq, Emb.rk_eq] at s
  replace sg := (Set.image_mono Set.subset_union_left).trans sg
  replace sh := (Set.image_mono Set.subset_union_left).trans sh
  have yg t := On.mono (On.image (oy t) g) sg
  have le := (st.copy g).rk_inf_le (st.copy h) (w.map _) (w.map _) (On.compl oh (dis.mono_left (mg.2.trans Set.subset_union_right)))
    (fun t => On.compl (yg t) (dis.symm.mono_left (mh.2.trans Set.subset_union_right)))
    (On.mono (E.j.on (cl oK).1) (compl_le_compl mg.2)) (On.mono (E.j.on (cl oK).2) (compl_le_compl mh.2))
  have sum := meanOn_add_le ((w.map (.ofEmb (perm g))).times (w.map (.ofEmb (perm h)))) n
  rw [Nullstellensatz.mean_times_indep (w.map _) (w.map _) fun s t => ⟨_, yg s, On.compl (On.mono (On.image (oy t) h) sh) dis⟩,
    ← (st.copy g).rk_eq, ← (st.copy h).rk_eq, Emb.rk_eq, Emb.rk_eq] at sum
  have q : rk X * rk X' * rk (X ⊓ X' ⊓ j I) = rk (perm g (X ⊓ X') ⊓ perm h (X ⊓ X') ⊓ j I) := by
    rw [← (perm h).rk_eq X, ← (perm g).rk_eq X', ← mul xh (On.compl xg d'.symm), ← mul (Class.inf _ (On.inr xh) (On.inl xg))
      (Class.inf _ (Class.inf _ (On.compl o (e.1.1.union_right e.2.1).symm)
        (On.compl o' (e.1.2.union_right e.2.2).symm)) (j.on oI)), Hom.map_inf, Hom.map_inf, On.fixed o fg, On.fixed o' fh]
    congr 1; ac_rfl
  linarith [two g h (dis.mono sg sh) I]

theorem HasPrecompactConjugates.rk_le (h : HasPrecompactConjugates j Y) (rich : Rich k) (closed : SeparablyClosed k) (flat : FlatExt j) (o : On S Y) (o' : On Sᶜ X)
    {Z I K : k.Sub Unit} (dom : Dominates j W X Z) (c : W.Countable) (d : Disjoint S W) (i : On Wᶜ I) (e : Disjoint I K)
    (x : X ≤ X ⊓ j I ⊔ X ⊓ j K) (y : Y ≤ Y ⊓ j I ⊔ Y ⊓ j K) : rk (X ⊓ Y ⊓ j I) ≤ rk (j Z ⊓ Y ⊓ j I) := by
  classical
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨T, t, cT, oT⟩ := On.exists_countable o'
  obtain ⟨V, v, le, ge⟩ := h.exists_near rich closed flat o (c.union cT) {⊤, X ⊓ j K, j Z ⊓ j I, j I, j K} (ε := ε / 6) (by positivity)
  replace v : On (W ∪ T)ᶜ V := On.mono v (Set.union_subset (fun s m n => n.elim (d.notMem_of_mem_left m) (t · m)) le_rfl)
  replace e : j I ⊓ j K = ⊥ := by rw [← Hom.map_inf, e.eq_bot]; simp
  replace ge C (m : C = ⊤ ∨ C = I ∨ C = K) : rk (Y ⊓ j C) ≤ rk (j V ⊓ j C) + ε / 6 := by
    rw [← Hom.map_inf, j.rk_eq, inf_comm Y, inf_comm V]; exact ge C (by rcases m with rfl | rfl | rfl <;> simp)
  let U := j V ⊓ j I ⊔ j V ⊓ j K
  have u : U ≤ j V := sup_le inf_le_left inf_le_left
  have ru : rk U = rk (j V ⊓ j I) + rk (j V ⊓ j K) := by rw [← rk_sup_add_inf, ← inf_inf_distrib_left, e]; simp [U, rk_bot]
  have s : rk (X ⊓ U) ≤ _ := (split_of_le x).inf e
    (split_of_le (sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right)))
  have a := excess_inf_right_le (j V) U X
  rw [excess_of_ge₂ u, excess_of_ge₂ (inf_le_inf_right X u), inf_comm, inf_comm U, Indep.rk_inf ⟨T, oT, j.on (On.mono v (by simp))⟩] at a
  have b : rk (X ⊓ U ⊓ j I) ≤ rk (j Z ⊓ Y ⊓ j I) + ε / 6 := calc
    _ ≤ rk (X ⊓ j (V ⊓ I)) := by rw [Hom.map_inf, inf_assoc]; gcongr
    _ ≤ _ := dom.le (Class.inf _ (On.mono v (by simp)) i)
    _ ≤ _ := by rw [← j.rk_eq, inf_comm V, ← inf_assoc, Hom.map_inf, Hom.map_inf, inf_right_comm _ Y]; exact le _ (by simp)
  have b' : rk (X ⊓ U ⊓ j K) ≤ rk (X ⊓ Y ⊓ j K) + ε / 6 := by
    rw [inf_right_comm, inf_right_comm X Y]; exact le_trans (by gcongr) (le _ (by simp))
  have p := parts_le e (X ⊓ Y)
  rw [Indep.rk_inf (Indep.symm ⟨S, o, o'⟩)] at p
  have l : rk (j V) ≤ rk Y + ε / 6 := by simpa using le ⊤ (by simp)
  have g : rk Y ≤ rk (j V) + ε / 6 := by simpa using ge ⊤ (by simp)
  linarith [(rk_mono y).trans (rk_sup_le ..), ge I (by simp), ge K (by simp), mul_le_mul_of_nonneg_left g (rk_nonneg X), mul_le_of_le_one_left pos.le (rk_le_one X)]

end FormsAsCovers.Tuples
