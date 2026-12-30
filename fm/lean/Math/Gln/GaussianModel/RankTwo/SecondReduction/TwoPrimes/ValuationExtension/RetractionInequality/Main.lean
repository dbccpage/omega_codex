import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.QuotientClass
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.OppositeClasses.Sections
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.OppositeClasses.ExactSequences
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.OppositeClasses.NefClassTest

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Surf
open Maass.Varieties.Sheaf (Twisted)

variable {C A : Ground} {e : C.Hom A} {R S : Set Site} (s : Retraction e.emb R) {Y J : (Fun A.k).Sub Unit} {N B : (Fun C.k).Sub Unit} {δ ε : ℝ}

theorem exists_sections_off {P K} (c : S.Countable) (r : R.Countable) (d : Disjoint S R) (y : On S Y) (h : Sys.Valued A.S.V.const δ (Fun.sys e.emb.toPoint P) K ⊤ ⊥ Y) :
    ∃ N B J, (On (S ∪ R)ᶜ N ∧ On (S ∪ R)ᶜ B ∧ On Rᶜ J ∧ A.S.V.const J ∧ J ≤ Fun.map e.emb N) ∧
      exc J (Fun.map e.emb B ⊔ Y) ≤ δ * exc N B ∧ sys N B = P ∧ sys J (Fun.map e.emb B) = K := by
  obtain ⟨N', B', J, U, ⟨-, -, u⟩, n, b, k, l, share, eq, rfl⟩ := h
  obtain ⟨N, B, rfl, rfl, rfl⟩ : ∃ N B, sys N B = P ∧ Fun.map e.emb N = N' ∧ Fun.map e.emb B = B' := by
    obtain ⟨N, B, rfl⟩ := P.exists_rep
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (eq.trans (Algebraicity₂.Gauss.lift_sys e N B)).symm
    exact ⟨perm g N, perm g B, by simp, SitedFieldEmbedding.map_perm .., SitedFieldEmbedding.map_perm ..⟩
  rw [SitedFieldEmbedding.on_iff] at n b
  obtain ⟨T, t, tn, tb, tj⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and (eventually_on J)))
  obtain ⟨g, fix, new⟩ := GaussianFoundations.exists_copy (S := S ∩ U) (T := T \ (S ∩ U)) (c.mono Set.inter_subset_left) (t.mono Set.sdiff_subset) (c.union r) Set.disjoint_sdiff_right
  have off {X : (Fun C.k).Sub Unit} (a : On T X) (b : On Uᶜ X) : On (S ∪ R)ᶜ (perm g X) :=
    On.compl (On.image (On.mono (On.inter a b) (Set.sdiff_subset_sdiff_right (s := T) (Set.inter_subset_right (s := S)))) g) new
  refine ⟨_, _, perm g J, ⟨off tn n, off tb b, On.mono (On.image tj g) ?_, by simpa, by simpa [SitedFieldEmbedding.map_perm] using l⟩, ?_, by simp, by simp [SitedFieldEmbedding.map_perm]⟩
  · rintro _ ⟨x, m, rfl⟩ r
    by_cases h : x ∈ S ∩ U
    exacts [d.notMem_of_mem_left h.1 (fix x h ▸ r), new.notMem_of_mem_left (.inr r) ⟨x, ⟨m, h⟩, rfl⟩]
  · rwa [← On.fixed (On.inter y u) fix, SitedFieldEmbedding.map_perm, ← Hom.map_sup, Emb.excess_hom_eq, Emb.excess_hom_eq, ← (Fun.map e.emb).excess_hom_eq]

theorem twisted (c : S.Countable) (y : On S Y) (r : On Rᶜ Y) (n : On (S ∪ R)ᶜ N) (b : On (S ∪ R)ᶜ B) (j : On Rᶜ J) (h : exc J (Fun.map e.emb B ⊔ Y) ≤ δ * exc N B) :
    Twisted δ (sys N B) (sys N (kernel s J (N ⊓ B) ⊔ B)) ⊤ ⊥ (s.upow _ Y) := by
  have y' := (s.upow (hyperfilter ℕ)).on r y
  have b' := (Fun.map e.emb).on b
  have near : exc (kernel s J (N ⊓ B)) (s.upow _ Y ⊔ B) ≤ δ * exc N B := by
    rw [← (s.upow _).map_sup r (by sites) (On.indep_compl (On.inl y) b')]
    refine ((s.upow _).exc_value_le₂ (Class.sup _ j ((Fun.map e.emb).on (by sites))) (Class.sup _ r ((Fun.map e.emb).on (by sites)))).trans ?_
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right ((Fun.map e.emb).mono (inf_le_right (a := N) (b := B)))), add_zero, sup_comm]; exact h
  generalize s.upow _ Y = Y', kernel s J (N ⊓ B) = D at y' near
  refine ⟨N, B, D ⊔ B, _, ⟨c.union s.countable, Class.top _, Class.bot _, y'⟩, n, b, by simp, ?_, rfl, by simp⟩
  have a : exc N (Y' ⊔ B) = exc ⊤ Y' * exc N B := by simpa using congrArg Sys.rank (sys_mul (Class.top _) y' n b).symm
  have k := excess_sup_right_le D (Y' ⊔ B) (Y' ⊔ B)
  rw [sup_idem] at k
  rw [inf_top_eq]
  linarith [Hulls.exc_sup_eq_sub_of_le (inf_le_left (a := N) (b := Y')) (D ⊔ B), excess_triangle₄ N (D ⊔ (Y' ⊔ B)) (Y' ⊔ B),
    excess_mono₃ (le_refl N) (show D ⊔ B ⊔ N ⊓ Y' ≤ D ⊔ (Y' ⊔ B) by order)]

theorem Opposite.exists_near (O : Opposite e Y ε) (r : On Rᶜ Y) (lo : ε < rk Y) (hi : ε < 1 - rk Y) : ∃ X, C.S.V.family.Subsheaf X ∧
    C.S.V.family.gap X (fun _ => s.upow _ Y) ≤ 3 * ε ∧ ∀ α, Nef α →
      dot α (C.S.proj (C.S.V.family.chern X)) + O.σ * dot (e.cl α) (A.S.proj (A.S.V.family.cls O.K)) ≤ (O.σ * O.x + O.t) * dot α (1, 0) := by
  obtain ⟨S, d, c, y⟩ := On.exists_countable r
  have ⟨e₁, e₂⟩ := abs_le.1 O.near
  have s1 : 0 < 1 - O.σ := by linarith
  have this (n : ℕ) : ∃ N B J, (On (S ∪ R)ᶜ N ∧ On (S ∪ R)ᶜ B ∧ On Rᶜ J ∧ A.S.V.const J ∧ J ≤ Fun.map e.emb N) ∧
      (Sys.Valued A.S.V.const O.δ (Fun.sys e.emb.toPoint ((O.T * O.G) n)) (O.K n) ⊤ ⊥ Y →
        exc J (Fun.map e.emb B ⊔ Y) ≤ O.δ * exc N B ∧ sys N B = O.T n * O.G n ∧ sys J (Fun.map e.emb B) = O.K n) := by
    by_cases h : Sys.Valued A.S.V.const O.δ (Fun.sys e.emb.toPoint ((O.T * O.G) n)) (O.K n) ⊤ ⊥ Y
    · obtain ⟨N, B, J, a, b⟩ := exists_sections_off c s.countable (Set.subset_compl_iff_disjoint_right.1 d) y h
      exact ⟨N, B, J, a, fun _ => b⟩
    · exact ⟨⊥, ⊥, ⊥, ⟨Class.bot _, Class.bot _, Class.bot _, Class.bot _, bot_le⟩, (h · |>.elim)⟩
  choose N B J all h using this
  choose oN oB oJ k l using all
  replace h := (baseFamily_sys e _ ▸ O.fills).sections.mono fun n f => h n (Varieties.Sheaf.valued f)
  have g := O.box.even.rational
  have p := O.rational.mul g
  obtain ⟨rank, q, le⟩ := sequence_le s (N := N) (B := B) (fun n => by sites [oN n]) (fun n => by sites [oB n]) oJ k l (p.congr (h.mono fun _ h => h.2.1.symm))
    (by linarith) (sub_pos.1 s1) (O.fills.share.congr' (h.mono fun n h => by simp [baseFamily_sys, rank_funSys, -Algebraicity₂.Gauss.lift_sys, ← h.2.1, ← h.2.2]))
  obtain ⟨Q, eq⟩ : ∃ Q : ℕ → _, ∀ n, sys (N n) (kernel s (J n) (N n ⊓ B n) ⊔ B n) = Q n := ⟨_, fun _ => rfl⟩
  simp only [eq] at rank q le
  replace rank : Tendsto (fun n => (Q n).rank / (O.T n * O.G n).rank) C.S.V.family.𝒰 (𝓝 (1 - O.σ)) := rank.congr' (h.mono fun n h => by simp only [← h.2.1, Sys.rank_sys])
  obtain ⟨K, η, k, cut, zero, span⟩ := Varieties.Sheaf.untwist (W := ⊤) (B := ⊥) (Y := fun _ => s.upow _ Y) (e := fun _ => O.δ) (C := 2 / (1 - O.σ)) (fun _ => Class.top _)
    bot_le le_top O.roots O.rational.over q (by
      filter_upwards [p.over, (rank.const_mul (2 / (1 - O.σ))).eventually_const_le (u := 1) (by simp [s1.ne'])] with n p h
      simpa [exc] using (one_le_div p.pos).1 (h.trans_eq (mul_div_assoc ..).symm))
    (h.mono fun n h => h.2.1 ▸ eq n ▸ twisted s c y r (oN n) (oB n) (oJ n) h.1)
  obtain ⟨X, span⟩ := skolem.1 span
  have top {X : (Fun C.k).Sub Unit} : exc ⊤ X = 1 - rk X := by simp [exc]
  simp only [Varieties.Sheaf.Spanned, Pi.top_apply, Pi.bot_apply, top, rk_bot, sub_zero, mul_one] at span
  have tx : Tendsto (fun n => 1 - rk (X n)) C.S.V.family.𝒰 (𝓝 (1 - O.σ)) :=
    rank.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (span.mono fun n x => (dist_comm ..).trans_le x.2.2.2.2.1) zero)
  obtain ⟨x, below⟩ := Varieties.Sheaf.cls_below (P := Varieties.quot X) k ((span.and (tx.eventually_const_lt s1)).mono fun n h =>
    Sys.over_sys.2 ⟨Class.top _, h.1.1, top.symm ▸ h.2⟩) (span.mono fun _ x => x.2.2.2.1)
  refine ⟨X, ⟨span.mono fun _ x => x.1, fun _ => x⟩, (le_of_tendsto_of_tendsto (Varieties.tendsto_gap ..)
    ((((zero.const_mul 2).const_add O.δ).const_mul 2).add (tx.add_const (rk Y - 1))) (span.mono fun n x => ?_)).trans (by linarith [O.δ_le]), fun α a => ?_⟩
  · have := x.2.2.2.2.2
    simp only [dist_eq_excess_add_excess, exc, sup_comm _ (X n), (s.upow _).rk_eq r] at this ⊢; linarith
  have a₁ := le α a
  have a₂ := a.dot_proj_mono ((add_le_add below le_rfl).trans cut)
  have a₃ := O.small.dot (e.change.nef a)
  rw [Varieties.cls_congr (Y := O.K) (h.mono fun _ h => h.2.2), Varieties.cls_congr (X := fun n => sys (N n) (B n)) (Y := O.T * O.G) (h.mono fun _ h => h.2.1),
    Varieties.cls_mul O.rational g] at a₁
  rw [baseFamily_sys, ← e.change.cl_proj O.rational, IsChange.dot_cl] at a₃
  simp only [Varieties.chern, tendsto_nhds_unique (Varieties.tendsto_corank X) tx, Roofs.cls_box O.box, map_add, map_smul, proj_rulings, dot_add_right, dot_smul_right,
    dot_rulings_right, IsChange.cl_fst] at a₁ a₂ a₃ ⊢
  linear_combination a₁ + (1 - O.σ) * a₂ + a₃

theorem dot_le_of_true (r : On Rᶜ Y) (y : A.S.V.Subsheaf Y) {α a} (n : Nef α) (n' : Nef ((a, 0) - α)) :
    dot α (C.S.poles (s.upow _ Y : (Fun C.k).Sub Unit)) ≤ dot (e.cl α) (A.S.poles Y) := by
  have pos := (e.change.nef n).dot_nonneg (nef_poles Y)
  have rank := (s.upow (hyperfilter ℕ)).rk_eq r
  obtain lo | lo := le_or_gt (rk Y) 0
  · simpa [← eq_of_le_of_rk_le bot_le (rank.trans_le (by simpa))]
  obtain hi | hi := le_or_gt 1 (rk Y)
  · simpa [eq_of_le_of_rk_le le_top (le_of_le_of_eq (by simpa) rank.symm)]
  obtain ⟨b, b0, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (a i))).exists
  refine Degree.le_of_small (fun δ => dot (e.cl α) (A.S.poles Y) + δ * (b + dot α (1, 0))) fun δ d => ?_
  obtain ⟨g, g0, move⟩ := (Varieties.subsheaf_family_iff.2 (Exact.subsheaf e s r y)).exists_chern_le d
  obtain ⟨ε, p, e₁, e₂, e₃, e₄⟩ := ((eventually_lt_nhds lo).and ((eventually_lt_nhds (sub_pos.2 hi)).and ((eventually_le_nhds d).and
    (eventually_le_nhds (div_pos g0 three_pos))))).exists_gt
  obtain ⟨O⟩ := nonempty_opposite e y hi p
  obtain ⟨X, x, near, h⟩ := O.exists_near s r e₁ e₂
  have a₁ := (proj_le (move X x (by linarith))).dot n
  rw [proj_chern, map_add, map_smul, proj_rulings, dot_add_right, dot_smul_right] at a₁
  suffices (O.σ * O.x + O.t) * dot α (1, 0) ≤ dot (e.cl α) (A.S.poles Y + O.σ • A.S.proj (A.S.V.family.cls O.K)) + b * δ by
    rw [dot_add_right, dot_smul_right] at this; linarith [h α n]
  have le := O.le; have deg := O.degree
  generalize A.S.poles Y + O.σ • A.S.proj (A.S.V.family.cls O.K) = γ, O.σ * O.x + O.t = t at le deg
  have a₂ := le.dot (e.change.nef n'); have l₀ := le.fst 0; have l₁ := le.fst 1
  simp [show ∀ a, e.cl (a, 0) = (a, 0) by simp [IsChange.cl]] at a₂ l₀ l₁ deg ⊢
  linear_combination a₂ + b * (deg + e₃) + mul_le_mul_of_nonneg_right (big 0) (sub_nonneg.2 l₁) + mul_le_mul_of_nonneg_right (big 1) (sub_nonneg.2 l₀)

instance : RetractionsFall where
  le_of_true _ := le_of_true
  exists_opposite _ := exists_opposite
  out e _ s _ r y := ⟨Exact.subsheaf e s r y, fun _ _ => dot_le_of_true s r y⟩

end RankTwoForms.Falls
