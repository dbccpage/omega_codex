import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.RankConstants

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open CategoryTheory RamanujanBound Filter Topology Transport Values Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open Finset (Icc)
variable {P : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self} {p : Deg H} {B η : ℝ} {D : Set (P → ℝ)}
  {M : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (k p B D M) in
structure IsKilled : Prop where
  bed : Values.HasFreeCover k p B M
  kills ⦃g : Deg H⦄ : g.1 ∈ D → ∀ n ∈ Icc 1 k, M.act (n • p) (n • p + g) (X.self.all.of g 1) = 0

theorem IsKilled.covers (h : IsKilled k p B D M) (am : IsAmple (X.self.all.rich H) p) (small : AreSmall X.self D ((k : ℝ)⁻¹ • p)) (reg : ∀ n ∈ Icc 1 k, Ranks.koszulHomologyLength₃ am.axes M (n • p) ≤ η)
    {m : Compare.Mover X} (sound : m.IsSound) (fix : ∀ z ∈ Subring.center X.self.Ring, m.ring z = z) :
    ∃ Γ : Bed H 𝕋, Γ.IsFree ∧ (∀ x ∈ Set.Icc (1 : ℝ) k, Γ.R.dim (x • p) ≤ B) ∧ Values.Covers Γ D p k η (m.moved.obj M) := by
  obtain ⟨Γ, F, j, π, free, of, dim, onto⟩ := h.bed
  obtain ⟨⟨q, dense⟩, j, of⟩ := And.intro (exists_moved (m := m) π onto) (m.of_rows of)
  refine ⟨sound.bed Γ, fun _ _ x y => (sound ⟨Γ.smul, Γ.const⟩).2 (free x y), fun x i => (m.rows_dim _).trans_le (dim x i), ⟨_, j, q, of, fun _ _ => (dense _).trans_le bot_le⟩,
    ⟨am.axes, am.axes_h, fun n i => (defect_moved_of_fix_center fix _ _).trans (reg n (Finset.mem_Icc.2 i))⟩, small, fun g i n l => kills_spaces ?_⟩
  have := m.act_obj (M := (Transport.Frame.rowModuleFunctor _ _).obj M) (a := n • p) (b := n • p + g) (s := 1) (X.self.all.one (by rw [add_sub_cancel_left]; exact (small _ i).1))
  rw [add_sub_cancel_left, map_one] at this
  exact this.trans ((congrArg (ObjectProperty.ι _ ⋙ Transport.Frame.points _ ⋙ m.reindexSites).map (h.kills i n (Finset.mem_Icc.2 l))).trans (Functor.map_zero ..))

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_cancel : ∃ k > (0 : ℕ), ∀ N > k + d, ∃ C : ℝ, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U} {𝒰 : Ultrafilter ι}
    {L : ι → Compare.Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {t σ} {M : Ground (L · |>.H) 𝕋} {B η : ℝ}, Reads 𝒰 L 𝕋 t σ → letI S i := stage (𝕋 i) (L i).ample (kind _ _ ∅)
    (∀ b, Ranks.IsRank 𝒰 (L := S) N (σ b)) → Ranks.IsFit 𝒰 (L := S) N M → 0 < η → (∀ᶠ i : ι in 𝒰, (L i).IsProper ∧ AreSmall X.self (L i).D ((k : ℝ)⁻¹ • (L i).p)) →
    (∀ᶠ i : ι in 𝒰, ∃ (M' : _) (f : M i ⟶ M'), IsKilled k (L i).p B (L i).D M' ∧
      ∀ n ∈ Icc 1 N, isoError (f.app (n • (L i).p)) ≤ η ∧ Ranks.koszulHomologyLength₃ (L i).ample.axes (M i) (n • (L i).p) ≤ η) → |σ true M + σ false M| ≤ C * η := by
  obtain ⟨k, main, k0⟩ := ((exists_true (dial d).one (dial d).sum (dial d).all (dial d).w (dial d).K 0).and (eventually_gt_atTop 0)).exists
  refine ⟨k, k0, fun N late => ⟨2 * (k * (1 + Ranks.weight d) + N * N), ?_⟩⟩
  rintro P P₀ ι _ _ X pull U 𝒰 L 𝕋 t σ M B η ⟨μ, eq⟩ rank ⟨m, fit⟩ pos small all
  have _ (i) : Fact (X.IsBig (L i).H) := ⟨(L i).big⟩
  have _ (i) : Nonempty _ := ⟨M i⟩
  have even := (Compare.Twister.even X).isSound
  obtain ⟨M', all⟩ := skolem.1 all
  obtain ⟨f, all⟩ := skolem.1 all
  obtain ⟨Γ, h⟩ := skolem.1 <| (all.and small).mono fun i h => h.1.1.covers (L i).ample h.2.2 (η := η + Ranks.weight d * η)
    (fun n l => (Ranks.defect_le_add_of_isoError_le (f i) fun j o => by rw [IsAmple.axes_h, ← add_smul]; exact (h.1.2 _ (by clear * - l late o; grind)).1).2.trans
      (add_le_add (h.1.2 n (Finset.Icc_subset_Icc_right (by omega) l)).2 le_rfl)) (m := (evenly X).turn) ((even.trans even).trans even)
    fun z c => by simp only [RingHom.comp_apply, show (Compare.Twister.even X).ring z = z from evenly_central c]
  have short : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M' i).obj (n • (L i).p)) ≤ m + η := (all.and fit).mono fun i h n l =>
    (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 ((abs_len_sub_le ((f i).app _)).trans (h.1.2 n l).1)).2).trans (add_le_add (h.2 n l).1 le_rfl)
  have same (b) := (rank b).near f ⟨m, fit⟩ ⟨_, short.mono fun _ l n i => ⟨l n i, nofun⟩⟩ (all.mono fun _ l => Finset.sum_le_card_nsmul _ _ η (l.2 · · |>.1))
  have : 0 ≤ Ranks.weight d := by unfold Ranks.weight; positivity
  obtain ⟨Q, -, value, -⟩ := main (𝕋 := 𝕋) (fun i => (dial d).sharp (𝕋 i).base.flat (Exact.ample_level (L i) _)) (Γ := Γ) (η := η + Ranks.weight d * η) (small.mono fun _ h => h.1.large)
    (by positivity) ⟨B, fun ω z => eventually_mem_nhdsWithin.mono fun θ o => h.mono fun i h x m => ⟨h.2.1 x m,
      (h.1 (v := θ • (L i).p) ((L i).ample.smul (one_pos.trans_le m.1)) (Divisors.smul_mem (le_of_lt o) (L i).ample.nef)).weaken z.le⟩⟩
    ((short.and h).mono fun _ l => ⟨l.2.2.2, fun n i => add_le_add ((Compare.Mover.len_moved ..).trans_le (l.1 n (Finset.mem_Icc.2 ⟨i.1, i.2.trans (by omega)⟩))) le_rfl⟩)
  obtain ⟨i, read⟩ := (eventually_all.2 fun b => value (μ.rank b) (.of_forall fun _ => le_rfl) (μ.reads b)).exists
  have plus : |σ true M' - Transport.value (t i) (Q i)| ≤ k * (η + Ranks.weight d * η) := eq ▸ read true
  have minus : |σ false M' - -Transport.value (t i) (Q i)| ≤ k * (η + Ranks.weight d * η) := eq ▸ read false
  simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, abs_le] at same plus minus ⊢
  constructor <;> linarith only [plus.1, plus.2, minus.1, minus.2, (same true).1, (same true).2, (same false).1, (same false).2]

end FormsAsCovers.Summit.Robustness.Join
