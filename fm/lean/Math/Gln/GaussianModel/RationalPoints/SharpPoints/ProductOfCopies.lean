import Gln.GaussianModel.RationalPoints.SharpPoints.CohomologyLimits
import Gln.GaussianModel.RationalPoints.SharpPoints.SlopeSpread
import Gln.GaussianModel.RationalPoints.SharpPoints.Points

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Herm Point
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {σ J X : Type} [Fintype σ] [Fintype J] [Variety k X] {I : Type*}

namespace Spread

def Moves {G : Type*} [AddCommGroup G] (S : G → ℝ) (N : G) (c : ℝ) : Prop := ∀ N', |S (N' + N) - S N'| ≤ c

section
variable {G : Type*} [AddCommGroup G] {S : G → ℝ} {N N' : G} {c c' : ℝ}

theorem Moves.add (h : Moves S N c) (h' : Moves S N' c') : Moves S (N + N') (c + c') := fun V => by
  rw [← add_assoc]; linarith [h V, h' (V + N), abs_sub_le (S (V + N + N')) (S (V + N)) (S V)]

theorem Moves.sub (h : Moves S N c) (h' : Moves S N' c') : Moves S (N - N') (c + c') :=
  sub_eq_add_neg N N' ▸ h.add fun V => by simpa [abs_sub_comm] using h' (V + -N')

theorem Moves.sum {N : J → G} (h : ∀ j, Moves S (N j) 0) : Moves S (∑ j, N j) 0 :=
  Finset.sum_induction _ (Moves S · 0) (fun _ _ a b => by simpa using a.add b) (by simp [Moves]) fun j _ => h j

end

def blocks (j : J) : Herm σ →+ Herm ((J × Bool) × σ) := Herm.push ((j, true), ·) - Herm.push ((j, false), ·)

theorem moves_blocks {D : (σ → GaussianInt) → ℝ} (z : D 0 = 0) (N : Herm σ) : ∃ C, ∀ (J : Type) [Fintype J] [Nonempty J] (S : Herm ((J × Bool) × σ) → ℝ),
    (∀ a, Moves S (square a) (D fun l => ∑ c, a (c, l))) → Moves S (∑ j, blocks j N) C := by
  classical
  have key (a : σ → GaussianInt) (J : Type) [Fintype J] [Nonempty J] (S : Herm ((J × Bool) × σ) → ℝ) (h : ∀ a, Moves S (square a) (D fun l => ∑ c, a (c, l))) :
      Moves S (∑ j, blocks j (square a)) (D a + D a) := by
    let f : ((J × Bool) × σ → GaussianInt) →+ σ → GaussianInt := .mk' (fun a l => ∑ c, a (c, l)) fun _ _ => funext fun _ => Finset.sum_add_distrib
    replace h a : Moves S (square a) (D (f a)) := h a
    obtain ⟨r, e, p⟩ : ∃ r : J × Bool → _, (∀ c, f (r c) = a) ∧ ∀ c, push (c, ·) (square a) = square (r c) :=
      ⟨fun c x => if x.1 = c then a x.2 else 0, fun c => by ext1; simp only [f, AddMonoidHom.mk'_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true], fun c => by
        rw [push_eq, pull_sq]; congr 1; ext1 x; simp [Pi.single_apply, Prod.ext_iff (x := x), ite_and]⟩
    clear_value f
    obtain ⟨b, q⟩ : ∃ b, f b = a := ⟨_, e (Classical.arbitrary _)⟩
    let a₀ := ∑ j, (r (j, true) - r (j, false))
    convert (((h (b + a₀)).sub (h b)).sub (h a₀)).add (Moves.sum (N := fun j => square (r (j, true) - b) - square (r (j, false) - b))
      fun j => by simpa [e, q, z] using (h (r (j, true) - b)).sub (h (r (j, false) - b))) using 1
    · refine ext' fun x y => ?_
      have : (square (b + a₀) - square b - square a₀) x y = star (b x) * a₀ y + star (a₀ x) * b y := by simp; ring
      rw [Herm.add_apply, this]
      simp only [a₀, Herm.sum_apply, Finset.sum_apply, star_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [blocks, p]; ring
    · simp [a₀, e, q, z]
  induction N using Herm.induction with
  | zero => exact ⟨0, by simp [Moves]⟩
  | add N a ih => obtain ⟨C, ih⟩ := ih; exact ⟨_, fun J _ _ S h => by simpa only [map_add, Finset.sum_add_distrib] using (ih J S h).add (key a J S h)⟩
  | sub N a ih => obtain ⟨C, ih⟩ := ih; exact ⟨_, fun J _ _ S h => by simpa only [map_sub, Finset.sum_sub_distrib] using (ih J S h).sub (key a J S h)⟩

theorem exists_size {𝒰 : Ultrafilter I} {P : I → σ → Point k L} (h : ∀ j, Tight 𝒰 (P · j)) (d : ∀ i, OnDistinctSites (P i)) : ∃ S : Herm σ → ℝ,
    (∀ (A : QuotientVectorBundle (σ → M k)) N, A.cls = .L k N → Tendsto (fun i => h0 (pi (P i) A.bot) (pi (P i) A.top) 0 + h1 (pi (P i) A.bot) (pi (P i) A.top) 0) 𝒰 (𝓝 (S N))) ∧
    ∀ a {f : I → ℝ} {c}, Tendsto f 𝒰 (𝓝 c) → (∀ᶠ i in 𝒰, (comb a (P i)).canonical ≤ f i) → Moves S (square a) c := by
  obtain ⟨g⟩ := (nearExact_pi (fun i j => (h j).1 i) d).counts (Tight.tendsto_sum h) (Tight.ht_le h d) 0
  refine ⟨fun N => g.g₀ (.L k N) + g.g₁ (.L k N), fun A N e => by simpa only [e] using (g.tendsto₀ A).add (g.tendsto₁ A), fun a f c t l N => ?_⟩
  have s N : Tendsto (fun i => degree (P i) N) 𝒰 (𝓝 (g.g₀ (.L k N) - g.g₁ (.L k N))) := by
    simpa [h0_sub_h1] using ((g.tendsto₀ (Vect.L k N).out).sub (g.tendsto₁ (Vect.L k N).out)).sub (Tight.tendsto_degree h d (Vect.cls_out (.L k N)))
  have := le_of_tendsto_of_tendsto ((s (N + square a)).sub (s N)) t (l.mono fun i l => by simpa [canonical_comb (fun j => (h j).1 i) (d i)] using l)
  obtain ⟨p, q⟩ := g.add_square N a
  exact abs_le.2 ⟨by linarith, by linarith⟩

structure Wide (R : LPoint X L) (A : QuotientVectorBundle X) (S : Set Site) (c : ℝ) : Prop where
  one : RankOne (R A.bot) (R A.top)
  on : On S (R A.bot) ∧ On S (R A.top)
  le : c ≤ spread (R A.bot) (R A.top)

namespace Wide
variable {R : LPoint X L} {A B C : QuotientVectorBundle X} {S T U : Set Site} {c c' : ℝ} (a : Wide R A S c)
include a

theorem adds (b : Wide R B T c') (d : Disjoint S T) : Adds (R A.bot) (R A.top) (R B.bot) (R B.top) (R (A.mul B).bot) (R (A.mul B).top) := by
  simp only [R.sup_eq (A.bot_bundle.tensor B.top_bundle) (A.top_bundle.tensor B.bot_bundle) (A.mul_bundle B), R.tensor_eq, QuotientVectorBundle.top_bundle, QuotientVectorBundle.bot_bundle]
  exact adds_tens a.1.1 b.1.1 (On.indep (Class.prod _ a.on.1 a.on.2) (Class.prod _ b.on.1 b.on.2) d)

theorem mul (b : Wide R B T c') (d : Disjoint S T) : Wide R (A.mul B) (S ∪ T) c := by
  refine ⟨a.1.adds b.1 (a.adds b d), ?_, a.le.trans (a.1.spread_le_adds b.1 (a.adds b d))⟩
  simp only [R.sup_eq (A.bot_bundle.tensor B.top_bundle) (A.top_bundle.tensor B.bot_bundle) (A.mul_bundle B), R.tensor_eq, QuotientVectorBundle.top_bundle, QuotientVectorBundle.bot_bundle]
  exact ⟨Class.sup _ (Class.tens _ (On.inl a.on.1) (On.inr b.on.2)) (Class.tens _ (On.inl a.on.2) (On.inr b.on.1)), Class.tens _ (On.inl a.on.2) (On.inr b.on.2)⟩

theorem three (b : Wide R B T c) (e : Wide R C U c) (d : Disjoint T U) (d' : Disjoint S (T ∪ U)) : Wide R (A.mul (B.mul C)) (S ∪ (T ∪ U)) (3 / 2 * c) :=
  have m := a.mul (b.mul e d) d'
  ⟨m.1, m.2, by linarith [a.1.spread_three b.1 e.1 (b.adds e d) (a.adds (b.mul e d) d'), a.le, b.le, e.le]⟩

end Wide

theorem exists_wide {J : Type} {R : I → LPoint X L} {A : J → QuotientVectorBundle X} {S : I → J → Set Site} {c : I → ℝ} (h : ∀ i j, Wide (R i) (A j) (S i j) (c i))
    (d : ∀ i, Pairwise fun j l => Disjoint (S i j) (S i l)) (m : ℕ) (s : Finset J) (e : s.card = 3 ^ m) :
    ∃ B : QuotientVectorBundle X, B.cls = ∏ j ∈ s, (A j).cls ∧ ∀ i, Wide (R i) B (⋃ j ∈ s, S i j) ((3 / 2) ^ m * c i) := by
  classical
  induction m generalizing s with
  | zero => obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 e; exact ⟨A j, by simp [h]⟩
  | succ m ih =>
    have split {s : Finset J} {a b} (e : s.card = a + b) : ∃ t u, t.card = a ∧ u.card = b ∧ Disjoint t u ∧ s = t ∪ u :=
      let ⟨t, l, c⟩ := s.exists_subset_card_eq (n := a) (by omega)
      ⟨t, s \ t, c, by rw [Finset.card_sdiff_of_subset l]; omega, Finset.disjoint_sdiff, by simp [l]⟩
    have dis i {t u : Finset J} (n : Disjoint t u) : Disjoint (⋃ j ∈ t, S i j) (⋃ j ∈ u, S i j) :=
      Set.disjoint_iUnion₂_left.2 fun j p => Set.disjoint_iUnion₂_right.2 fun l q => d i (n.forall_ne_finset p q)
    obtain ⟨t, _, p, e', n, rfl⟩ := split (e.trans (by ring : _ = 3 ^ m + (3 ^ m + 3 ^ m)))
    obtain ⟨u, v, q, r, n', rfl⟩ := split e'
    obtain ⟨B, b, x⟩ := ih t p; obtain ⟨C, c, y⟩ := ih u q; obtain ⟨D, e, z⟩ := ih v r
    refine ⟨B.mul (C.mul D), by simp only [← Vect.cls_mul, b, c, e, Finset.prod_union, n, n'], fun i => ?_⟩
    simp only [Finset.set_biUnion_union, pow_succ', mul_assoc]
    exact (x i).three (y i) (z i) (dis i n') (Finset.set_biUnion_union u v (S i) ▸ dis i n)

end Spread

theorem LPoint.In.rankOne {R : LPoint (σ → M k) L} [R.Full] (h : R.In Bdl) {A : QuotientVectorBundle (σ → M k)} {N} (e : A.cls = .L k N) : RankOne (R A.bot) (R A.top) :=
  ⟨h.isSubbundlePair_bot_top₃ A, by simp [R.rk_eq A.top_bundle 0, R.rk_eq A.bot_bundle 0, Vect.rank_cls A, e]⟩

open Spread in
theorem Point.SharpSeq.tendsto_spread {𝒰 : Ultrafilter I} {P : I → σ → Point k L} (h : ∀ j, SharpSeq 𝒰 (P · j)) (d : ∀ i, OnDistinctSites (P i))
    {A : QuotientVectorBundle (σ → M k)} {N} (e : A.cls = .L k N) : Tendsto (fun i => spread (pi (P i) A.bot) (pi (P i) A.top)) 𝒰 (𝓝 0) := by
  choose r bd using fun j => (h j).2
  obtain ⟨C, bound⟩ := moves_blocks (D := fun a => (∑ j, ‖(a j : ℂ)‖ * √(r j)) ^ 2) (by simp) N
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le ENNReal.toReal_nonneg, fun ε pos => ?_⟩
  obtain ⟨m, big⟩ := pow_unbounded_of_one_lt (2 * C / ε) (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨J, _, _, card⟩ : ∃ (J : Type) (_ : Fintype J), Nonempty J ∧ Fintype.card J = 3 ^ m := ⟨Fin (3 ^ m), inferInstance, ⟨0⟩, by simp⟩
  choose T cT o using fun i => exists_on_family fun j => P i j line
  choose g cp _ using fun i => exists_copies (J × Bool) Set.countable_empty (cT i) Set.countable_empty (by simp)
  obtain ⟨Q, eQ⟩ : ∃ Q : I → (J × Bool) × σ → Point k L, ∀ i x, Q i x = (P i x.2).copy (g i x.1) := ⟨_, fun _ _ => rfl⟩
  have hQ x : SharpSeq 𝒰 (Q · x) := by simpa only [eQ] using (h x.2).copy (g · x.1)
  have dQ i : OnDistinctSites (Q i) := fun x y n => by
    simp only [eQ, hom_apply]
    by_cases q : x.1 = y.1
    exacts [q ▸ (d i fun p => n (Prod.ext q p)).perm _, On.indep (On.image (o i _) _) (On.image (o i _) _) ((cp i).pairwise q)]
  have wide i c {A : QuotientVectorBundle (σ → M k)} {N} (e : A.cls = .L k N) :
      Wide (pi (Q i)) (A.pull (fun p j => p (c, j)) (by fun_prop)) (g i c '' T i) (spread (pi (P i) A.bot) (pi (P i) A.top)) := by
    have q {E : (σ → M k) → Submodule k (A.ι → k)} (b : Subbundle E) : pi (Q i) (fun p => E fun j => p (c, j)) = perm (g i c) (pi (P i) E) := by
      rw [← LPoint.map_apply _ (by fun_prop) b, ← (dQ i).joint.pi_comp]; simp only [eQ, (d i).joint.pi_hom (perm (g i c)).toHom, LPoint.hom_apply]
    have one := ((d i).joint.pi_in fun j => (h j).1 i).rankOne e
    constructor <;> simp only [q A.top_bundle, q A.bot_bundle]
    · exact ⟨⟨by simp [one.1.1], by simp [one.1.2], by simp [one.1.3]⟩, by simpa using one.2⟩
    · simp [((d i).joint.pi_in (o i)).mem]
    · rw [spread, spread, slopes_perm _ one.1]
  obtain ⟨B, eB, w⟩ := exists_wide (fun i j => (wide i (j, true) e).mul (wide i (j, false) (Vect.cls_out (.L k (-N)))) ((cp i).pairwise (by simp)))
    (fun i j l n => by simp only [Set.disjoint_union_left, Set.disjoint_union_right]; and_intros <;> exact (cp i).pairwise (by simp [n])) m .univ card
  obtain ⟨S, t, mv⟩ := exists_size (fun x => (hQ x).tight) dQ
  have le := bound J S (fun a => mv a (by simpa only [mul_zero, Finset.sum_const_zero, add_zero] using
      (tendsto_finsetSum .univ fun x _ => (hQ x).variance.const_mul (‖(a x : ℂ)‖ ^ 2)).const_add _) <| (eventually_all.2 bd).mono fun i bd => by
    rw [canonical_comb_eq (fun x => (hQ x).1 i) (dQ i)]; gcongr ?_ ^ 2 + _
    rw [Fintype.sum_prod_type_right]
    simp only [eQ, cls_copy ((h _).1 i), ← Finset.sum_smul, ← map_sum]
    exact norm_sum_le_of_le _ fun j _ => (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le ((norm_cls_le ((h j).1 i)).trans ((canonical_le_naive ((h j).1 i)).trans (bd j)))) (norm_nonneg _))) 0
  have z : S 0 = 0 := tendsto_nhds_unique (t _ 0 (Vect.one_def.symm.trans Vect.L_zero.symm))
    (by simp [(slopesLe_bot _).h0_eq (isSubbundlePair_bot Bdl.top), (slopesGe_top _).h1_eq (isSubbundlePair_bot Bdl.top)])
  rw [z, zero_add, sub_zero] at le; rw [div_lt_iff₀ pos] at big
  filter_upwards [((t B (∑ j, blocks j N) (by
    simp only [eB, Vect.L_sum, ← Vect.cls_mul, blocks, AddMonoidHom.sub_apply]
    simp only [sub_eq_add_neg, ← map_neg, Vect.L_add, Vect.L_push, ← Vect.pull_cls, e, Vect.cls_out])).const_mul 2).eventually_lt_const
    (u := (3 / 2) ^ m * ε) (by linarith [(abs_le.1 le).2])] with i l
  exact lt_of_mul_lt_mul_left (((w i).le.trans ((w i).1.spread_le 0)).trans_lt l) (by positivity)

end GaussianFoundations.Points
