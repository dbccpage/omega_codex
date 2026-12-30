import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OperatorCopies
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj)
open Maass.Reduction.ValuationRanks.Valuations (hasMap_diag)
variable [SteinbergRankThree.Datum] {I ι J : Type} [Finite ι] [Fintype J] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {R S T : Set Site}

theorem row_within {k : ℕ} {z : J → K.Map ι (Fin k)} {b : J → ℝ} (l : ∀ j, (z j).act (ball 0) ≤ ball (b j)) (x : J → Bop K) :
    (∑ j, (rep _ (x j)).comp (z j)).act (ball 0) ≲ ball 0 :=
  Finset.sum_induction _ (Lin.Map.act · (ball 0) ≲ ball 0) (fun _ _ a b => (act_add_le ..).trans_within (sup_within_iff.2 ⟨a, b⟩)) (by simp)
    fun j _ => by rw [act_comp]; exact FilledFibreForms.diag_within _ (within_ball (l j) 0)

theorem exists_pack_row {k : ℕ} {z : J → K.Map ι (Fin k)} {b : J → ℝ} (t : T.Infinite) (c : Nat.card ι < k) (d : S ⊆ Tᶜ) (o : ∀ j, On S (z j).graph)
    (l : ∀ j, (z j).act (ball 0) ≤ ball (b j)) : ∃ y : J → Bop K, (∀ j, (y j).On (S ∪ T) ∧ Deep (b j) (y j)) ∧
      ∀ {A : Type} (s : Finset A) (x : A → J → Bop K) (t), (∀ a j, (x a j).On Tᶜ) →
        k * len (s.sup fun a => (∑ j, x a j * y j).lattice) (ball t) = len (s.sup fun a => (∑ j, (rep _ (x a j)).comp (z j)).act (ball 0)) (ball t) := by
  obtain ⟨P, p, q, r, h⟩ := exists_pack (K := K) ι t c
  refine ⟨fun j => .mk (P (z j)) ⟨_, p _ _ (l j)⟩, fun j => ⟨q _ _ (o j), Bop.deep_iff.2 (p _ _ (l j))⟩, fun s x t O => ?_⟩
  refine .trans ?_ (h s _ t (fun a => on_sum fun j => Class.HasMap.comp (hasMap_diag (O a j)) (On.mono (o j) d)) fun a => row_within l _)
  congr! 4 with a
  rw [Bop.lattice, map_sum, map_sum]; congr! 2 with j; exact (r _ _ (O a j)).symm

theorem exists_unfold (V : ValuedPow 𝒰 1 K) [IsScaled V] {k : I → ℕ} {d : J → ℕ} {e : J → I → Bop K} (α : ∀ j, Blow 𝒰 k S (d j) (e j))
    (X : ∀ j, V.K.Map ι (Fin (d j))) (w : ∀ j, (X j).act (ball 0) ≲ ball 0) (hk : Tendsto k 𝒰 atTop) (cR : R.Countable) (sub : S ⊆ R) :
    ∃ (y : J → I → Bop K) (Q : Set Site), Q.Countable ∧ R ⊆ Qᶜ ∧ (∀ j, Limited 𝒰 (y j) ∧ e j * y j = y j) ∧
      ∀ {d' e'} (β : Blow 𝒰 k S d' e') {A : Type} (s : Finset A) (x : A → J → I → Bop K), (∀ a j, Limited 𝒰 (x a j) ∧ ∀ i, (x a j i).On Qᶜ) → ∀ t,
        Tendsto (fun i => k i * len (s.sup fun a => (e' i * ∑ j, x a j i * y j i).lattice) (ball t)) 𝒰
          (𝓝 (len (s.sup fun a => (∑ j, ((α j).magnusAuxiliaryRingMap V β (x a j)).comp (X j)).act (ball 0)) (ball t))) := by
  choose a h using fun j => exists_tends V (X j) (w j)
  choose T c o using fun j => (h j).sites.exists_on
  choose b l using fun j => (h j).le
  have C := cR.union (Set.countable_iUnion c)
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ C
  have D : R ∪ ⋃ j, T j ⊆ (Set.range u)ᶜ := Set.subset_compl_comm.1 (Set.range_subset_iff.2 new)
  obtain ⟨G, m, g⟩ := ((hk.eventually_gt_atTop (Nat.card ι)).and (eventually_all.2 fun j => (l j).and (α j).retract)).exists_mem
  have B (i) (m : i ∈ G) (j) : (((α j).down i).comp (a j i)).act (ball 0) ≤ ball (b j) := by
    simpa using act_le_ball_add ((g i m).2 j).2.down_le ((g i m).2 j).1
  choose! y Y H using fun i m => exists_pack_row (Set.infinite_range_of_injective inj) (g i m).1 D (fun j =>
    Class.HasMap.comp (On.inl (On.mono ((α j).on_down i) sub)) (On.inr (On.mono (o j i) (Set.subset_iUnion T j)))) (B i m)
  refine ⟨fun j => e j * G.indicator (y · j), _, Set.countable_range u, Set.subset_union_left.trans D, fun j => ⟨(α j).limited.mul
    ⟨⟨_, C.union (Set.countable_range u), fun i => by by_cases m : i ∈ G <;> simp [m, Y]⟩, _, eventually_of_mem m fun i m =>
      (Set.indicator_of_mem m (y · j)).symm ▸ (Y i m j).2⟩, funext fun i => by simp [← mul_assoc, ((α j).isProj i).idem]⟩, fun {_ e'} β _ s x L t => ?_⟩
  refine (β.tendsto_len_up V (M := fun i => s.sup fun l => (∑ j, (rep _ (x l j i)).comp (((α j).down i).comp (a j i))).act (ball 0))
    ((Spans.finsetSup s fun l => (Tends.sum .univ fun j _ => ((α j).magnus_tends_limitOperator V β (L l j).1).comp (h j)).spans).congr (.of_forall fun i => ?_))
    (eventually_of_mem m fun i m => finsetSup_within_iff.2 fun _ _ => row_within (B i m) _) t).congr' (eventually_of_mem m fun i m => ?_)
  · simp only [act_finsetSup, ← act_comp]; congr! 3; ext1; simp
  · have := H i m s (fun l j => e' i * x l j i * e j i) t fun l j =>
      (((β.on_proj i).mono fun _ m => D (.inl (sub m))).mul ((L l j).2 i)).mul (((α j).on_proj i).mono fun _ m => D (.inl (sub m)))
    simp only [Finset.mul_sum, Pi.mul_apply, Set.indicator_of_mem m, ← mul_assoc, this, act_finsetSup, ← act_comp]
    congr! 4; ext1 u
    have this (j u) : rep _ (e j i) ((α j).down i u) = (α j).down i u := congr($(((g i m).2 j).2.left_down) u)
    simp [-RingHom.coe_comp, this]

end SteinbergForms.Filling.Limit
