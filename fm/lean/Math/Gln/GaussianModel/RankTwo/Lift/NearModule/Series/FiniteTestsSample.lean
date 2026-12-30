import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralSubspaces
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NetLaw

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub ValuedField Heights Descent

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {s : Finset (SubspacePairCondition Ω)} (F : Frame 𝓛 s) (t : Finset (Pad S)) {α : Type} [Fintype α] {θ ε η : ℝ}

variable (𝓛) in
def HasShifts : Prop := ∀ u ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι), ∃ X', 𝓛.emb 0 X' = 𝓛.emb u X

theorem Net.values_const (𝒩 : Net) (X : E.Sub Unit) : 𝒩.Values S j (Fun.const E X) fun _ => X := by
  simpa [Values] using (.const (by simp) : 𝒩.Values S j (Fun.const E X) _)

structure Frame.Sample (g : α → Lattices.G) (a : Ω.Sub Unit → α → E.Sub Unit) (M : SubspacePairCondition Ω → E.Sub α) (_ : Frame 𝓛 s) where
  K : α → E.Sub Unit
  R : Pad S → E.Sub Unit
  off (k) : On reservedᶜ (K k)

namespace Frame.Sample
variable {F} {g : α → Lattices.G} {a M} (σ : F.Sample g a M)

open Classical in
def target (q : SubspacePairCondition Ω) : E.Sub (Unit × α) := kernels fun k => σ.K k ⊔ if ↑(g k) ∈ q.U then a (q.A ⊔ q.A') k else ⊤

structure Passes (ε θ Θ : ℝ) (X : 𝓛.K.Sub Unit) : Prop where
  rank (k) : 1 - rk (σ.K k) ≤ F.r * (1 + ε)
  share : ∀ Z ∈ t, ∑ k, exc (σ.R Z) (σ.K k ⊔ a Z.A k) ≤ Fintype.card α * F.r * (Z.err + ε)
  size : |rk X - 2 * (F.κ * F.r)| ≤ ε * (F.κ * F.r)
  few : ∀ Z ∈ t, excMod Θ (X ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb 0 (σ.R Z)) ≤ F.κ * F.r * (Z.rank * Z.v + ε)
  fills : ∀ q ∈ s, Fintype.card α * F.r / q.Λ * (q.rank * q.m - ε) ≤ excMod θ (X.pow _ ⊓ 𝓛.emb 0 ((F.Γ q ⊓ F.Γ' q).tens (M q))) (𝓛.emb 0 (σ.target q))

end Frame.Sample

theorem Frame.exists_near (h : HasShifts 𝓛) (v : MainLog) (p : 0 < η) : ∃ A B, (surface S j).field A ∧ On reservedᶜ A ∧ A ≤ Fun.const E F.N ∧ 𝓛.Values 0 A B ∧
    ∀ᶠ u in 𝓝 v, (𝓛.Q.w fun z => dist (F.B u z) (B z)) ≤ η := by
  obtain ⟨e, d⟩ := exists_formula F.field p
  obtain ⟨R, r⟩ := h v e.R
  let e' : Formula E Unit Member := ⟨e.p, (e.m · * ratio v), R⟩
  obtain ⟨⟨T, l, c, o⟩, T', c', o'⟩ := And.intro (On.exists_countable F.off) (exists_on (e'.generic S j))
  obtain ⟨g, f, off⟩ := Site.exists_move_off c c' countable_reserved (Set.subset_compl_iff_disjoint_right.1 l)
  have b := ((Huge.Values.formula (ℋ := 𝓛.toHuge) (u := v) e).perm g).inf (.const F.N)
  refine ⟨perm g (e'.generic S j) ⊓ Fun.const E F.N, fun z => perm g (e.eval (𝓛.emb v) ((𝓛.sample v).value z)) ⊓ 𝓛.emb v F.N,
    Class.inf _ ((surface S j).field.perm_mem g (e'.generic_mem S j)) (by simp), Class.inf _ (On.compl (On.image o' g) off) ((Fun.const E).on_iff.2 F.off_source), inf_le_right, ?_, ?_⟩
  · simpa [e', Formula.eval, r, ratio_zero, 𝓛.emb_neutral v F.neutral, blockOf] using
      ((Huge.Values.formula (ℋ := 𝓛.toHuge) (u := 0) e').perm g).inf (.const F.N)
  have m := (𝓛.generic_points v).mean_dist (F.values v).points b.points
  have n := dist_inf_inf (perm g F.A) (Fun.const E F.N) (perm g (e.generic S j)) (Fun.const E F.N)
  rw [Emb.dist_eq, dist_self, On.fixed o f, inf_of_le_left F.le] at n; rw [Emb.dist_eq] at m
  filter_upwards [(𝓛.tendsto_dist F.field F.values v).eventually_le_const (sub_pos.2 d)] with u k
  refine (𝓛.Q.w.mono fun z => dist_triangle _ (F.B v z) _).trans ?_
  rw [Weight.map_add]; linarith

theorem excess_le_sup_compl {N N' K b : E.Sub Unit} {J} (n : 𝓛.neutral N) (n' : 𝓛.neutral N') (c : IsCompl N N') (l : K ≤ N) (i : Indep b N) (i' : Indep b N')
    (p : 0 < θ) (le : J ≤ redMod θ (𝓛.emb 0 N)) : exc J (redMod θ (𝓛.emb 0 (K ⊔ b))) ≤ exc J (redMod θ (𝓛.emb 0 (K ⊔ N' ⊔ b))) := by
  let x := (redMod θ).comp (𝓛.emb 0).toPoint
  have d : Disjoint (x N) (x N') := disjoint_iff.2 <| rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| by
    have := red_le_excMod (𝓛.emb 0 N) (𝓛.emb 0 N') p
    have r := rk_sup_add_inf N N'
    rw [excMod_eq_excess _ _ p, exc, ← 𝓛.red_sup n n', excess_eq_rank_sub_rank_inf₂] at this; simp only [Spec.rk_eq, Emb.rk_eq, c.inf_eq_bot, rk_bot] at this r
    exact (by linarith : rk (redMod θ (𝓛.emb 0 N) ⊓ redMod θ (𝓛.emb 0 N')) ≤ 0)
  have u : x (K ⊔ b ⊓ N) ≤ x N := x.mono (sup_le l inf_le_right)
  have e : x (K ⊔ N' ⊔ b) = x (K ⊔ b ⊓ N) ⊔ x N' := by
    rw [← x.map_inf_iff.1 ((Lax.inf_le ..).antisymm ((d.mono_left u).le_bot.trans bot_le))]
    have := i.inf_sup i'; rw [c.sup_eq_top, inf_top_eq] at this; congr 1; order
  change exc J (x _) ≤ exc J (x _)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e]; gcongr 2; refine le_inf inf_le_left ((inf_le_inf_right _ (show J ≤ x N from le)).trans ?_)
  rw [inf_comm, sup_inf_assoc_of_le _ u, d.symm.eq_bot, sup_bot_eq]; exact x.mono (by gcongr; simp)

def Frame.Tests (θ ε : ℝ) (M : SubspacePairCondition Ω → E.Sub α) : Prop := ∀ q, On (zone 5) (M q) ∧ ∀ (X : 𝓛.K.Sub Unit) (A : α → _) (c), On (zone 5)ᶜ X → (∀ k, On (zone 5)ᶜ (A k)) →
  (∀ J, c ≤ Fintype.card α / (q.Λ * F.κ) * exc (redMod θ X) J + ∑ k, exc J (redMod θ (A k))) →
    c ≤ excMod θ (X.tens (𝓛.emb 0 (M q))) (kernels A) + Fintype.card α * F.r / q.Λ * ε

theorem Frame.exists_sample (h : HasShifts 𝓛) {𝒩 : Net} (fair : 𝒩.IsGenericEquidistributed 𝓛 s) {a : Ω.Sub Unit → 𝒩.P → E.Sub Unit}
    (val : ∀ A, On (zone 1 ∪ zone 3) A → 𝒩.Values S j (fn S j A) (a A) ∧ ∀ x, On (reserved \ zone 5) (a A x)) (v : MainLog) (p : 0 < θ) (e0 : 0 < ε) :
    ∃ U ∈ 𝓝 v, ∀ᶠ c in 𝒩.l, ∀ M, F.Tests θ ε M → ∃ σ : F.Sample (𝒩.point c) (fun A k => a A ⟨c, k⟩) M, ∀ u ∈ U, ∀ Θ > 0, ∀ Y ≤ F.N, On reservedᶜ Y →
      |rk Y - 2 * (F.κ * F.r)| ≤ ε * (F.κ * F.r) → F.Good t ε θ Θ Y u → σ.Passes t (4 * ε) θ Θ (𝓛.emb u Y) := by
  have := F.pos; have := F.r_pos; have := Unbounded.of_le_atTop fair.le
  obtain ⟨η, η0, η1, η2, η3⟩ := ((eventually_le_nhds (mul_pos F.r_pos e0)).and <| (eventually_le_nhds (show 0 < F.κ * F.r * ε by positivity)).and <|
    s.eventually_all.2 fun q _ => eventually_le_nhds (div_pos (mul_pos F.r_pos e0) q.pos)).exists_gt
  obtain ⟨A, B, f, off, le, b, near⟩ := F.exists_near h v η0
  obtain ⟨N', n', o', compl⟩ := 𝓛.neutral_isRich.exists_isCompl_off (𝓛.const_compatibility F.N) countable_reserved F.off_source
  choose R r using fun Z => h v (F.R Z)
  have gen := 𝓛.generic_points 0
  obtain ⟨K, k, good⟩ : ∃ K, 𝒩.Values S j A K ∧ ∀ x, On reservedᶜ (K x) ∧ K x ≤ F.N ∧ exc F.N (K x) ≤ F.r * (1 + 4 * ε) := by
    have : ∀ m, HasLim (𝒩.value S j · m) := fun m => .of_on S.countable fun _ => j.toPoint.on (S.const.toLin.toPPoint.on (S.const_value ..) (S.on_value ..))
    obtain ⟨T, l, c, o⟩ := On.exists_countable off
    obtain ⟨K, k⟩ := fair.generic.exists_values (surface_field S j ▸ f)
    obtain ⟨K, k, o⟩ := fair.generic.exists_values_on k c o
    have n : 𝒩.Values S j (Fun.const E F.N) fun _ => F.N := 𝒩.values_const _
    replace k := k.inf n; rw [inf_of_le_left le] at k
    have lt : exc (Fun.const E F.N) A < F.r * (1 + 4 * ε) := by
      have := (abs_le.1 ((𝓛.Q.w.abs_share_sub_le_kernel _ _ (𝓛.emb v F.N)).trans near.self_of_nhds)).1
      rw [(𝓛.generic_points v).share_eq (F.values v).points, ← Heights.map_const, Emb.excess_hom_eq, F.rank, 𝓛.emb_neutral v F.neutral, gen.share_eq b.points,
        ← Heights.map_const, Emb.excess_hom_eq] at this
      linarith
    refine ⟨fun x => if exc F.N (K x ⊓ F.N) ≤ F.r * (1 + 4 * ε) then K x ⊓ F.N else F.N, k.of_dist <| tendsto_const_nhds.congr' <|
      ((fair.generic.tendsto_excess n k).eventually_le_const lt).mono fun x l => by simp only [l, ite_true, dist_self], fun x => ?_⟩
    dsimp only; split_ifs with i
    exacts [⟨Class.inf _ (On.mono (o x) l) F.off_source, inf_le_right, i⟩, ⟨F.off_source, le_rfl, by rw [excess_self₃]; positivity⟩]
  have dem (q : SubspacePairCondition Ω) := val (q.A ⊔ q.A') (Class.sup _ (On.inl q.on_A) (On.inr q.on_A'))
  refine ⟨_, near.and (t.eventually_all.2 fun Z _ => ((𝓛.continuous_emb (F.R Z)).tendsto v).eventually (Metric.closedBall_mem_nhds _ η0)), ?_⟩
  filter_upwards [s.eventually_all.2 fun q m => fair.share_le m (Class.sup _ f (fn_mem S j _)) (b.sup (F.values' _)) (k.sup (dem q).1) p η0,
    t.eventually_all.2 fun Z _ => (tendsto_mean (fair.generic.tendsto_excess (𝒩.values_const (S := S) (j := j) (R Z))
      (k.sup (val Z.A (On.inl Z.on_A)).1))).eventually_le_const (lt_add_of_pos_right _ η0)] with c law share M m
  have o (k) : On reservedᶜ (K ⟨c, k⟩ ⊔ N') := Class.sup _ (good _).1 o'
  refine ⟨⟨_, R, o⟩, fun u ⟨near, close⟩ Θ Θ0 Y y oY size g => ?_⟩
  have near A : (𝓛.Q.w fun z => dist (F.B u z ⊔ F.b A z) (B z ⊔ F.b A z)) ≤ η :=
    near.trans' (𝓛.Q.w.mono fun z => (dist_sup_sup ..).trans (by simp))
  have card : (0 : ℝ) < Fintype.card (Fin (𝒩.size c + 1)) := by positivity
  refine ⟨fun k => (good ⟨c, k⟩).2.2.trans' ?_, fun Z z => ?_, by rw [Emb.rk_eq]; exact size.trans (by gcongr; linarith), fun Z z => ?_, fun q z => ?_⟩
  · simpa [compl.sup_eq_top, exc] using excess_sup_sup F.N N' (K ⟨c, k⟩) N'
  · have := (abs_le.1 ((𝓛.Q.w.abs_share_sub_le_kernel _ _ (𝓛.emb u (F.R Z))).trans (near Z.A))).1
    have i := (abs_le.1 (𝓛.Q.w.abs_share_sub_le (fun z => B z ⊔ F.b Z.A z) (𝓛.emb u (F.R Z)) (𝓛.emb 0 (R Z)))).1
    rw [gen.share_eq (b.sup (F.values' _)).points (𝓛.emb 0 _), ← Heights.map_const, Emb.excess_hom_eq, r, Weight.IsMean.mass_eq] at i
    have x := share Z z; rw [Weight.uniform_apply, div_le_iff₀' card] at x
    refine le_trans (by gcongr; simp) (x.trans ?_)
    rw [mul_assoc]; gcongr; linarith [g.share Z z, show dist _ _ ≤ η from close Z z]
  · have := g.excessModLe Z z
    have i := excMod_le_add (𝓛.emb u Y ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb v (F.R Z)) (𝓛.emb u Y ⊓ 𝓛.emb 0 (j Z.N)) (𝓛.emb u (F.R Z)) Θ0
    rw [excess_self₃] at i; dsimp only; rw [r]
    linarith [(excess_le_dist₂ _ _).trans (close Z z)]
  have := q.pos; have ⟨n₁, n₂, o₁, o₂, _, _⟩ := F.fits q z; have oM := (m q).1
  have := disjoint_zone 5 1; have := disjoint_zone 5 2; have := disjoint_zone 5 3; have := disjoint_zone 5 4
  classical
  have key := (m q).2 (𝓛.emb u (Y ⊓ (F.Γ q ⊓ F.Γ' q)))
    (fun k => 𝓛.emb 0 (K ⟨c, k⟩ ⊔ N' ⊔ if ↑(𝒩.point c k) ∈ q.U then a (q.A ⊔ q.A') ⟨c, k⟩ else ⊤))
    (Fintype.card (Fin (𝒩.size c + 1)) * F.r / q.Λ * (q.rank * q.m - 3 * ε)) ((𝓛.emb u).toPoint.on (by unfold reserved at *; sites))
    (fun k => (𝓛.emb 0).toPoint.on (Class.sup _ (On.mono (o k) (by simp)) (by split_ifs; exacts [On.mono ((dem q).2 _) (by simp), Class.top _]))) fun J => ?_
  · rw [show (𝓛.emb u Y).pow _ ⊓ _ = (𝓛.emb u (Y ⊓ (F.Γ q ⊓ F.Γ' q))).tens (𝓛.emb 0 (M q)) by
      ext; simp [tens, 𝓛.emb_neutral u n₁, 𝓛.emb_neutral u n₂, Unique.forall_iff, forall_and, and_assoc], Sample.target, map_kernels (𝓛.emb 0).toLax]
    linarith
  have l : redMod θ (𝓛.emb u (Y ⊓ (F.Γ q ⊓ F.Γ' q))) ≤ redMod θ (𝓛.emb 0 F.N) := by rw [← 𝓛.emb_neutral u F.neutral]; gcongr; exact inf_le_of_left_le y
  have x := g.fills q z
  generalize 𝓛.emb u (Y ⊓ _) = X at *
  have hull := (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)).lenHull_eq_hull θ (q.Λ * F.κ) (Y := lat X) inf_le_right fun z => F.B u z ⊔ F.b (q.A ⊔ q.A') z
  unfold vanish at hull; simp only [twist_ball, add_zero, sup_comm (ball θ), fibMod_lat] at hull
  rw [hull, mul_comm θ, mul_le_mul_iff_left₀ p] at x
  have i := (abs_sub_le_iff.1 (((𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)).abs_share_sub_le_kernel _ _ (redMod θ X ⊓ J)).trans <|
    (restrict_le _ _ fun _ => dist_nonneg).trans <| (𝓛.Q.w.mono fun z => (redMod θ).dist_le (F.B u z ⊔ F.b (q.A ⊔ q.A') z) (B z ⊔ F.b (q.A ⊔ q.A') z)).trans (near _))).1
  grw [Weight.hull_le _ _ _ _ (redMod θ X ⊓ J), sub_le_iff_le_add.1 i, law q z, η3 q z, Weight.share, Weight.restrict_apply, Weight.uniform_apply] at x
  have sum := Finset.sum_le_sum (s := .univ) fun k _ => show Set.indicator {k | ↑(𝒩.point c k) ∈ q.U}
      (fun k => exc (redMod θ X ⊓ J) (redMod θ (𝓛.emb 0 (K ⟨c, k⟩ ⊔ a (q.A ⊔ q.A') ⟨c, k⟩)))) k ≤
        exc J (redMod θ (𝓛.emb 0 (K ⟨c, k⟩ ⊔ N' ⊔ if ↑(𝒩.point c k) ∈ q.U then a (q.A ⊔ q.A') ⟨c, k⟩ else ⊤))) by
    have o := On.mono ((dem q).2 ⟨c, k⟩) Set.sdiff_subset
    refine Set.indicator_apply_le' (fun (m : _ ∈ q.U) => ?_) fun _ => exc_nonneg ..
    grw [ite_eq_left m, excess_le_sup_compl F.neutral n' compl (good _).2.1 (On.indep_compl o F.off_source) (On.indep_compl o o') p (inf_le_of_left_le l), inf_le_right]
  grw [sum, show exc (redMod θ X) (redMod θ X ⊓ J) = exc (redMod θ X) J by simp [excess_eq_rank_sub_rank_inf₂]] at x
  generalize Finset.sum (M := ℝ) _ _ = y at x ⊢
  field_simp at x ⊢; linarith

end RankTwoForms.Lift.Near
