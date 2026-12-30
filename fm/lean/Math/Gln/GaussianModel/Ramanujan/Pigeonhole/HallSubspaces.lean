import Gln.GaussianModel.Ramanujan.Pigeonhole.SlotChoice
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations Lin.Sub Finset Function MeasureTheory
open GaussianFoundations.Laurent
open scoped BigOperators

variable {L : Lin} [Tensor L] [Complete L] [Products L]

theorem exists_stack {ι : Type} [Finite ι] {z : GaussianFoundations.Flag (L.Sub ι)} {lo hi : ℝ} (lt : lo < hi) (l0 : .const lo ≤ z) (l1 : z ≤ .const hi)
    {S : Set Site} (cS : S.Countable) (o : ∀ t, On S (z t)) : ∃ (T : Set Site) (Z : L.Sub ι), T.Countable ∧ Disjoint S T ∧
      (∀ {β : Type} (f : ι → β), z.In (Splits f) → Splits f Z) ∧ (∀ X, On Tᶜ X → (hi - lo) * rk (Z ⊓ X) = z.meanOn X - lo * rk X) ∧
      ∀ u e (z' : GaussianFoundations.Flag (L.Sub ι)), (∀ k, Lies S (u k)) → (∀ t, z' t = opPre u e (z t)) → (hi - lo) * dist Z (opPre u e Z) ≤ dist z z' := by
  obtain ⟨l, T, w, -, cT, d, on'⟩ := (Products.out (L := L)).packings.exists_isUniform cS
  have h := l.hasIntegral_of_antitone (A := fun t => z ((hi - lo) * t + lo)) (fun _ _ _ => z.antitone (by gcongr)) fun _ => on'.off_of_disjoint d (o _)
  have change (f : ℝ → ℝ) : (hi - lo) * ∫ t in 0..1, f ((hi - lo) * t + lo) = ∫ t in .Ioc lo hi, f t := by
    rw [intervalIntegral.mul_integral_comp_mul_add, ← intervalIntegral.integral_of_le lt.le]; simp
  refine ⟨T, _, cT, d, fun f s => splits_iff_le.2 fun B => h.le (h.comap _) fun _ => splits_iff_le.1 (s _) B, fun X x => ?_, fun u e z' lies eq => ?_⟩
  · rw [h.rk_inf (on'.off x), w.integral_eq, change fun t => rk (z t ⊓ X), ← Flag.meanOn_const]
    refine (((z.integrates_meanOn X).sub (Flag.integrates_meanOn _ X)).on measurableSet_Ioc fun t => ?_).2
    have a := l0 t; have b := l1 t
    by_cases p : t ≤ lo <;> by_cases q : t ≤ hi <;> simp only [Flag.const_apply, p, q, ite_true, ite_false, top_le_iff, le_bot_iff] at a b ⊢
    · simp [a, p.not_gt]
    · linarith
    · simp [q, not_le.1 p]
    · simp [b, q]
  · have g (k) := Op.lies_iff.1 (lies k)
    have k : l.HasIntegral (fun t => z' ((hi - lo) * t + lo)) (opPre u e (l.integral fun t => z ((hi - lo) * t + lo))) := by
      simp only [eq, opPre_eq g]
      exact (Galois.Label.hasIntegral_const (on'.off_of_disjoint d (Lawful.ops g e).choose_spec.1)).relPreimage h
    rw [w.dist_eq h k, change fun t => dist (z t) (z' t), ← (z.integrates_dist z').eq]
    exact setIntegral_le_integral (z.integrates_dist z').integrable (.of_forall fun _ => dist_nonneg)

theorem exists_exchange {I : Type} [Countable I] {S V : Set Site} (cS : S.Countable) (cV : V.Countable) (d : Disjoint S V) (g : Laurent.Sym)
    {x : I → Op L} (o : ∀ i, Lies S (x i)) : ∃ θ : Op L, IsUnit θ ∧ Lies (g '' S ∪ Vᶜ) θ ∧ ∀ i, θ * x i = g • x i * θ := by
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ cS (cV.mono (Set.sdiff_subset (t := g '' S))) g 1 (d.mono_right Set.sdiff_subset)
    (by simpa using Set.disjoint_sdiff_right)
  obtain ⟨f, i⟩ := exists_injective_nat I
  obtain ⟨θ, u, l, e⟩ := OpField.swaps k _ (Function.extend f x 0) (cV.mono Set.sdiff_subset) b
  exact ⟨θ, u, Set.compl_sdiff ▸ l, fun j => by simpa [i.extend_apply, (o j).congr a] using e (f j)⟩

variable {J A c : Type} [Fintype J] [Fintype A] [DecidableEq A] [Fintype c]

structure HallData (S₀ : Set Site) (G : Letters (Op L) J A c) (C : ℝ) where
  β : Type
  [fintype : Fintype β]
  pt : β → A
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S₀ S
  Y : L.Sub (c × β)
  w : Bool → A → ℝ
  ε : ℝ
  nonneg : 0 ≤ ε
  small : ε < C * ∑ a, |w true a - w false a|
  w_nonneg (s a) : 0 ≤ w s a
  w_le (s a) : w s a ≤ #{p : c × β | pt p.2 = a}
  splits : Splits Prod.fst Y
  rank (s) : rk Y = ∑ a, w s a
  hall (s) (X : A → c → L.Sub Unit) : (∀ a v, On Sᶜ (X a v)) → rk (Y ⊓ RamanujanBound.diag fun p => X (pt p.2) p.1) ≤ ∑ a, (𝔼 v, rk (X a v)) * w s a + ε
  move (l) : exc Y (opPre (fun p => G.u l (pt p.2) p.1) (Prod.map (G.τ l) id) Y) ≤ ε

attribute [instance] HallData.fintype

variable [Nonempty J] [Nonempty c] {K : ℝ} {n b : ℕ} {S₀ : Set Site} (c0 : S₀.Countable) (G : Letters (Op L) J A c)
  (oG : ∀ l a v, Lies S₀ (G.u l a v)) (b0 : 0 < b) (big : 2 ^ b ≤ Fintype.card A)
include c0 oG b0 big

theorem hallData_of_flag {H : HardFlag L K n} (U : H.IsUniform) {T : Set Site} (cT : T.Countable) (dT : Disjoint S₀ T) (oν : ∀ t, On T (H.ν t))
    (k0 : 0 < K) (bn : 4 * b ≤ n) (near : normalisedDist (rep _ H.ν) (nearestSplitFlagRep c H) ≤ 1 / (8 * K)) :
    Nonempty (HallData S₀ G (200 * Fintype.card J ^ 2 * K ^ 3 / √b)) := by
  classical
  obtain ⟨g, cg, fresh⟩ := exists_copies H.σ Set.countable_empty c0 (c0.union cT) (by simp)
  simp only [Set.disjoint_union_left, forall_and] at fresh
  obtain ⟨V, cV, dV, TV, SV⟩ : ∃ V : Set Site, V.Countable ∧ Disjoint S₀ V ∧ T ⊆ V ∧ ∀ j, g j '' S₀ ⊆ V :=
    ⟨T ∪ ⋃ j, g j '' S₀, cT.union (Set.countable_iUnion fun _ => c0.image _), dT.union_right (Set.disjoint_iUnion_right.2 fresh.1),
      Set.subset_union_left, fun j => (Set.subset_iUnion (g · '' S₀) j).trans Set.subset_union_right⟩
  obtain ⟨lo, hi, lt, l0, l1⟩ : ∃ lo hi, lo < hi ∧ .const lo ≤ nearestSplitFlagRep c H ∧ nearestSplitFlagRep c H ≤ .const hi := by
    obtain ⟨lo, hi, l0, l1⟩ := (isBdd_iff (y := nearestSplitFlagRep c H)).1 ((H.bdd.map _).nearestSplitFlag _)
    exact ⟨lo, hi + (|lo - hi| + 1), by linarith [le_abs_self (lo - hi)], l0, l1.trans (by rw [← Flag.shift_const]; exact Flag.le_shift _ (by positivity))⟩
  obtain ⟨pt, i, z, ω, ε, like, ε0, small, hall, mv⟩ := exists_slot TV SV cg.pairwise fresh.2 oν l0 l1 U cV k0 b0 bn big near G g fun l a v j => (oG ..).image _
  obtain ⟨R, Z, cR, dR, sp, mean, dist⟩ := exists_stack lt like.lo like.hi (c0.union cV) fun t => On.inr (like.lies t)
  rw [Set.disjoint_union_left] at dR
  choose θ unit oθ ex using fun j => exists_exchange c0 (cV.union cR) (dV.union_right dR.1) (g j) fun p : J × A × c => oG p.1 p.2.1 p.2.2
  obtain ⟨β, _, e, tag, e1, e2, e3⟩ : ∃ (β : Type) (_ : Fintype β) (e : (H.σ → c) × H.α ≃ c × β) (tag : β → H.σ),
      (∀ p, (e p).1 = p.1 (H.π p.2 i)) ∧ (∀ p, tag (e p).2 = H.π p.2 i) ∧ ∀ τ p, e (turnSlot H τ i p) = Prod.map τ id (e p) := by
    inhabit c
    refine ⟨{p : (H.σ → c) × H.α // p.1 (H.π p.2 i) = default}, inferInstance, ⟨fun p => (p.1 (H.π p.2 i), ⟨turnSlot H (fun _ => default) i p, ?_⟩),
      fun p => turnSlot H (fun _ => p.1) i p.2, fun _ => ?_, fun ⟨v, p, h⟩ => ?_⟩, fun p => H.π p.1.2 i, ?_⟩ <;> simp [turnSlot]
    simp [← h]
  have pos := sub_pos.2 lt
  have rank (X Y) := rk_opPre (fun p : (H.σ → c) × H.α => unit (H.π p.2 i)) e.bijective (X ⊓ Y)
  simp only [opPre_inf] at rank
  have total (s) (f : A → ℝ) : (hi - lo) * ∑ a, f a * ∑ p with pt (H.π p.2 i) = a, (ω s p - lo) / (hi - lo) =
      ∑ p, f (pt (H.π p.2 i)) * ω s p - lo * ∑ p : (H.σ → c) × H.α, f (pt (H.π p.2 i)) := by
    simp only [mul_sum, ← sum_sub_distrib]; rw [← sum_fiberwise univ fun p : (H.σ → c) × H.α => pt (H.π p.2 i)]
    congr! 2 with a _ p m; rw [(mem_filter.1 m).2]; field_simp
  refine ⟨β, fun b => pt (tag b), V ∪ R, cV.union cR, dV.union_right dR.1, opPre (fun p => θ (H.π p.2 i)) e Z,
    fun s a => ∑ p with pt (H.π p.2 i) = a, (ω s p - lo) / (hi - lo), ε / (hi - lo), by positivity, ?_,
    fun s a => sum_nonneg fun p _ => div_nonneg (sub_nonneg.2 ((hall s).1 p).1) pos.le, fun s a => ?_,
    ((sp _ like.splits).mono fun p q h => by rw [e1, e1]; exact congrFun h i).opPre _, fun s => ?_, fun s X o => ?_, fun l => ?_⟩
  · simp only [← sum_div, ← sub_div, ← sum_sub_distrib, sub_sub_sub_cancel_right, abs_div, abs_of_pos pos, ← mul_div_assoc]
    exact div_lt_div_of_pos_right small pos
  · rw [← card_equiv (s := {p | pt (H.π p.2 i) = a}) e (by simp [e2]), cast_card]
    exact sum_le_sum fun p _ => (div_le_one pos).2 (by linarith [((hall s).1 p).2])
  · have a := rank Z ⊤
    rw [← opPre_inf] at a
    have b := mean ⊤ (On _).top
    have c := total s 1
    simp only [inf_top_eq, Pi.one_apply, one_mul] at a b c
    exact mul_left_cancel₀ pos.ne' (by rw [a, b, c, (hall s).2.1]; simp)
  · let X' (j v) := Galois.turn (θ j).graph (X (pt j) v)
    have o' (j v) : On (g j '' S₀ ∪ (V ∪ R)ᶜ) (X' j v) := (On _).pack ((On _).packAlong (Op.lies_iff.1 (oθ j))) ((On _).left (On.inr (o ..)))
    have r (j v) : rk (X' j v) = rk (X (pt j) v) := (Op.turnEmb (unit j)).rk_eq _
    rw [show (RamanujanBound.diag fun p : c × β => X (pt (tag p.2)) p.1) = opPre (fun p => θ (H.π p.2 i)) e (RamanujanBound.diag fun p => X' (H.π p.2 i) (p.1 (H.π p.2 i))) by
      ext; simp only [mem_opPre, mem_diag, e.surjective.forall, e1, e2, X', Op.apply_mem_turn (unit _)], rank]
    refine le_of_mul_le_mul_left ?_ pos
    rw [mean _ (diag_mem _ fun p => On.mono (o' ..) (Set.union_subset ((SV _).trans dR.2.subset_compl_right) (by simp))), mul_add, total,
      mul_div_cancel₀ _ pos.ne', rk_diag, Fintype.sum_equiv e (fun p => rk (X' ..)) (fun p => rk (X (pt (tag p.2)) p.1)) (by simp [r, e1, e2]),
      Fintype.sum_equiv e (fun p => 𝔼 v, rk (X (pt (H.π p.2 i)) v)) (fun p => 𝔼 v, rk (X (pt (tag p.2)) v)) (by simp [e2])]
    have := (hall s).2.2 X' fun j v => On.mono (o' j v) (by gcongr; simp)
    simp only [r] at this
    simp only [Fintype.sum_prod_type_right (α₂ := β), sum_const, card_smul_expect]; linarith
  · obtain ⟨z', d, eq⟩ := mv l
    refine le_trans (le_of_eq ?_) ((excess_le_dist₂ ..).trans ((le_div_iff₀' pos).2
      ((dist _ _ z' (fun _ => ((oG ..).image _).mono ((SV _).trans Set.subset_union_right)) eq).trans d)))
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← rank, rk_opPre (fun _ => unit _) e.bijective]; congr 3
    ext x; simp only [mem_opPre, e3, e1, e2, ← Op.mul_apply]; congr! 3 with p
    exact ex _ (l, _, _)

theorem hallData (h : HardWith L K) : Nonempty (HallData S₀ G (200 * Fintype.card J ^ 2 * K ^ 3 / √b)) := by
  have k0 : 0 < K := one_pos.trans_le h.1
  obtain ⟨n, ⟨H⟩, bn, near⟩ := (h.2.and_eventually ((Filter.eventually_ge_atTop (4 * b)).and
    (((tendsto_const_div_atTop_nhds_zero_nat (Nat.card c : ℝ)).sqrt.const_mul (4 * K)).eventually_le_const (u := 1 / (8 * K)) (by simpa)))).exists
  obtain ⟨T, cT, o⟩ := Maass.exists_on_of_stronglyMeasurable H.ν.antitone.stronglyMeasurable
  obtain ⟨g, d⟩ := Site.exists_disjoint cT c0
  exact hallData_of_flag c0 G oG b0 big (H.map (perm g)).isUniform_uniform (cT.image g) d (fun t => (On _).right (On.image (o t) g)) k0 bn
    ((HardFlag.phase_reading_le_sqrt _ Nat.lt_two_pow_self.le id).trans near)

end RamanujanBound.Pigeon
