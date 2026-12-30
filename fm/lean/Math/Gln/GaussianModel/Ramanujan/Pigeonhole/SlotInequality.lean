import Gln.GaussianModel.Ramanujan.Pigeonhole.IndependentIndicators
import Gln.GaussianModel.Ramanujan.Pigeonhole.RandomBijectionVariance
import Gln.GaussianModel.Ramanujan.Pigeonhole.ControlledFlags

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations Lin.Sub Finset
open scoped BigOperators

theorem exists_shares {σ Ω : Type} [Fintype σ] [Nonempty Ω] (f : σ → Ω → ℝ) {B : ℝ} (h : ∀ x : σ → Ω, ∑ i, f i (x i) ≤ B) :
    ∃ ε : σ → ℝ, ∑ i, ε i ≤ B ∧ ∀ i x, f i x ≤ ε i := by
  classical
  inhabit Ω
  have b (i) : BddAbove (Set.range (f i)) := ⟨B - ∑ j ∈ univ.erase i, f j default, Set.forall_mem_range.2 fun x => by
    have := h (Function.update (fun _ => default) i x)
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr (g := (f · default)) rfl (by grind), Function.update_self] at this
    linarith⟩
  choose u _ t m using fun i => exists_seq_tendsto_sSup (Set.range_nonempty _) (b i)
  choose x e using m
  exact ⟨fun i => ⨆ x, f i x, le_of_tendsto' (tendsto_finsetSum _ fun i _ => t i) fun n => by simpa only [e] using h (x · n), fun i => le_ciSup (b i)⟩

variable {L : Lin} [Tensor L] [Complete L] {K : ℝ} {n : ℕ} {H : HardFlag L K n} (U : H.IsUniform) {c : Type} [Fintype c] [Nonempty c]
  {y z : GaussianFoundations.Flag (L.Sub ((H.σ → c) × H.α))} {T V : Set Site} {S : H.σ → Set Site} (cV : V.Countable) (TV : T ⊆ V) (SV : ∀ j, S j ⊆ V)
  (dS : Pairwise fun i j => Disjoint (S i) (S j)) (dT : ∀ j, Disjoint T (S j)) (oy : ∀ t, On T (y t)) (oz : ∀ t, On V (z t)) (e : z.mean = y.mean)
include U cV TV SV dS dT oy oz e

theorem sum_slots_le (X : H.σ → H.σ → c → L.Sub Unit) (o : ∀ i j v, On (S j ∪ Vᶜ) (X i j v)) :
    ∑ i, z.meanOn (RamanujanBound.diag fun p => X i (H.π p.2 i) (p.1 (H.π p.2 i))) ≤ y.pair (obs fun p => ∑ i, rk (X i (H.π p.2 i) (p.1 (H.π p.2 i)))) +
      z.d2 y * √(Fintype.card ((H.σ → c) × H.α) * Fintype.card H.σ) := by
  obtain ⟨R, cR, oR⟩ := exists_on_family fun p : H.σ × H.σ × c => X p.1 p.2.1 p.2.2
  obtain ⟨g, cg, -⟩ := exists_copies H.σ cV (cR.mono (Set.sdiff_subset (t := V))) Set.countable_empty Set.disjoint_sdiff_right
  have o' (i j v) : On (S j ∪ g i '' (R \ V)) (perm (g i) (X i j v)) :=
    On.copy (On.mono (On.inter (o i j v) (oR (i, j, v))) (by grind)) fun s m => cg.fix i s (SV j m)
  obtain ⟨m, var⟩ := variance_slots (fun i j v => rk (X i j v)) (by simp) fun _ _ _ => rk_le_one _
  have := sum_meanOn_le e oy (fun p i => S (H.π p.2 i) ∪ g i '' (R \ V)) (fun p i k n => by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨dS ((H.π _).injective.ne n), (cg.shared i).symm.mono_right (SV _)⟩, (cg.shared k).mono_left (SV _), cg.pairwise n⟩)
    (fun p i => (dT _).union_right ((cg.shared i).mono_left TV)) (fun i p => o' i (H.π p.2 i) (p.1 (H.π p.2 i))) m
  simp only [Emb.rk_eq] at this
  refine le_trans (sum_congr rfl fun i _ => ?_).le (this.trans ?_)
  · rw [← (Flag.Map.isEmb_ofEmb (perm (g i))).meanOn]; congr 1
    · ext1 t; exact (On.fixed (oz t) (cg.fix i))
    · simp [RamanujanBound.diag]
  · rw [← Fintype.card_mul_expect (ι := _ × _)]; gcongr; simp
    rw [← U, expect_comm] at var; rwa [← univ_product_univ, expect_product]

theorem slots (sym : ∀ ρ : Equiv.Perm c, move (.prodCongr (.piCongrRight fun _ => ρ) (.refl _)) y = y) (G : Grading L ((H.σ → c) × H.α)) :
    ∃ ε : H.σ → ℝ, (∀ i, 0 ≤ ε i) ∧ ∑ i, ε i ≤ z.d2 y * √(Fintype.card ((H.σ → c) × H.α) * Fintype.card H.σ) ∧
      ∀ i (X : H.σ → c → L.Sub Unit), (∀ j v, On (S j ∪ Vᶜ) (X j v)) →
        z.meanOn (RamanujanBound.diag fun p => X (H.π p.2 i) (p.1 (H.π p.2 i))) ≤ ∑ p, (𝔼 v, rk (X (H.π p.2 i) v)) * G.level y p + ε i := by
  classical
  let X₀ : {X : H.σ → c → L.Sub Unit // ∀ j v, On (S j ∪ Vᶜ) (X j v)} := ⟨fun _ _ => ⊥, by simp⟩
  have := Nonempty.intro X₀
  obtain ⟨ε, s, l⟩ := exists_shares (B := z.d2 y * √(Fintype.card ((H.σ → c) × H.α) * Fintype.card H.σ)) (Ω := type_of% X₀)
    (fun i X => z.meanOn (RamanujanBound.diag fun p => X.1 (H.π p.2 i) (p.1 (H.π p.2 i))) - ∑ p, (𝔼 v, rk (X.1 (H.π p.2 i) v)) * G.level y p) fun X => by
      rw [sum_sub_distrib, sub_le_iff_le_add']
      refine (sum_slots_le U cV TV SV dS dT oy oz e (X · |>.1) (X · |>.2)).trans (add_le_add ?_ le_rfl)
      refine (le_expect univ_nonempty fun (ρ : Equiv.Perm c) _ => le_trans (le_of_eq ?_)
        (G.pair_obs_le_sum_level y fun p => ∑ i, rk ((X i).1 (H.π p.2 i) (ρ (p.1 (H.π p.2 i)))))).trans_eq ?_
      · conv_lhs => rw [← sym ρ, ← move_observable (.prodCongr (.piCongrRight fun _ => ρ) (.refl _)), pair_move]
        rfl
      · simp only [expect_sum_comm, ← expect_mul, fun i j => expect_perm fun v => rk ((X i).1 j v), sum_mul]
        exact sum_comm
  refine ⟨ε, fun i => ?_, s, fun i X o => sub_le_iff_le_add'.1 (l i ⟨X, o⟩)⟩
  simpa [X₀, show (RamanujanBound.diag fun _ => ⊥ : L.Sub ((H.σ → c) × H.α)) = ⊥ from rk_eq_zero.1 (by simp [-rk_eq_zero])] using l i X₀

end RamanujanBound.Pigeon
