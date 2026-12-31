import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.ChargedBits
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy Filter Topology MeasureTheory

section
variable {L : Lin} {G H : Graph L} {a b : AddMonoid.End L.M}

theorem eq_of_isGraph (g : IsGraph G a) (h : IsGraph G b) : a = b :=
  AddMonoidHom.ext fun u => (g (Sum.elim (fun _ => u) fun _ => b u)).1 ((h _).2 rfl)

theorem isGraph_one : IsGraph (ker (.fst - .snd) : Graph L) 1 := fun x => by simp [funext_iff, Unique.forall_iff, sub_eq_zero]

variable [World L] {C : ℝ} (B : BitPermutationGraphs L)

theorem q_smul {c : ℝ} (p : 0 ≤ c) (ξ) : B.q (c • ξ) = c • B.q ξ := by
  rw [← Flag.d2_eq_zero, ← sq_eq_zero_iff, Flag.d2_sq]
  simp only [← Flag.pair_self, Flag.pair_smul_right _ _ p, Flag.pair_comm (c • B.q ξ) (B.q ξ), B.pair_q]
  rw [sum_smul_index (by simp), sum_smul_index (by simp)]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ c, ← mul_sum]; ring

theorem sum_tail_le {y : Flag (L.Sub Unit)} (k : HasKurtosisBound C y) (one : y.pair y = 1) (N) : ∑ k ∈ Finset.range N, (1 - rk (y (-√√k))) ≤ C + 1 := by
  have e t : 1 - rk (y t) = ∫ x, (Set.Iio t).indicator 1 x ∂y.law := by
    rw [integral_indicator_one measurableSet_Iio, ← Set.compl_Ici, measureReal_compl measurableSet_Ici]; simp
  have i t : Integrable ((Set.Iio t).indicator (1 : ℝ → ℝ)) y.law := (integrable_const 1).indicator measurableSet_Iio
  simp only [e]; rw [← integral_finsetSum _ fun _ _ => i _]
  refine (integral_mono (integrable_finsetSum _ fun _ _ => i _) (k.1.fun_add (integrable_const 1)) fun x => ?_).trans ?_
  · simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card fun k m => ?_).trans_eq (Finset.card_range _))) (Nat.ceil_lt_add_one (by positivity)).le
    have l : √√k < -x := lt_neg.1 (Finset.mem_filter.1 m).2
    rw [Finset.mem_range, Nat.lt_ceil]; linarith [Real.lt_sq_of_sqrt_lt (Real.lt_sq_of_sqrt_lt l)]
  · rw [integral_add k.1 (integrable_const 1)]; simpa [← Flag.pair_self, one] using k.2

theorem exists_tail (C : ℝ) : ∃ t > 0, ∃ r > 0, ∀ {L : Lin} [World L] {y : Flag (L.Sub Unit)}, HasKurtosisBound C y → y.mean = 0 → y.pair y = 2 → r ≤ rk (y t) := by
  obtain ⟨a, one, l⟩ := exists_ge_ge 1 (C + 1)
  let P (x : ℝ) := 2 * a ^ 3 * x + 3 * a ^ 2 * x ^ 2 - x ^ 4
  obtain ⟨t, p, small⟩ := Metric.eventually_nhds_iff.1 (((by fun_prop : Continuous P).tendsto 0).eventually_le_const (u := 1) (by simp [P]))
  refine ⟨t, p, 1 / a ^ 4, by positivity, fun {L _ y} k m v => ?_⟩
  have i := (integrable_const (μ := y.law) (5 * a ^ 4)).indicator (measurableSet_Ici (a := t))
  have j := (y.integrable.const_mul (2 * a ^ 3)).fun_add (y.integrable_sq.const_mul (3 * a ^ 2))
  have := integral_mono (j.sub' k.1) (i.fun_add (integrable_const 1)) fun x => by
    simp only [Set.indicator_apply, Set.mem_Ici]; split_ifs with h
    · linarith [sq_nonneg (x ^ 2 - 2 * a ^ 2), sq_nonneg (a * (a - x))]
    obtain s | s := le_total 0 x
    · exact (small (by simpa [abs_of_nonneg s] using h)).trans (by simp)
    · have := neg_nonneg.2 s; linarith [(by positivity : 0 ≤ (x + a) ^ 2 * -x * (-x + 2 * a))]
  rw [integral_sub j k.1, integral_add (y.integrable.const_mul _) (y.integrable_sq.const_mul _), integral_add i (integrable_const 1),
    integral_const_mul, integral_const_mul, ← norm_sq_eq, integral_indicator_const _ measurableSet_Ici, ← Flag.mean] at this
  replace k := k.2
  simp only [← Flag.pair_self, v, m, Flag.law_Ici, integral_const, Flag.law_univ, rk_top, Nat.card_unique, Nat.cast_one, smul_eq_mul] at this k
  rw [div_le_iff₀ (by positivity)]; linarith [le_self_pow₀ one two_ne_zero]

end

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} {c : ℕ → ℝ} {L' : Lin} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L')

def MapsTo (a : ∀ n, AddMonoid.End (L n).M) (b : AddMonoid.End L'.M) : Prop := ∃ G H, (∀ n, IsGraph (G n) (a n)) ∧ IsGraph H b ∧ Λ.To G H

theorem exists_graph {G : ∀ n, Graph (L n)} {a : ∀ n, AddMonoid.End (L n).M} (g : ∀ n, IsGraph (G n) (a n)) (h : Tame 𝒰 c G) :
    ∃ H b, IsGraph H b ∧ Λ.To G H := by
  obtain ⟨H, t⟩ := Λ.exists_lim h
  obtain ⟨f, rfl⟩ : ∃ f : L'.Map Unit Unit, f.graph = H := ⟨.ofGraph H ((t.map _).unique (by simpa only [(g _).map_fst] using Λ.to_top))
    (le_bot_iff.1 ((t.comap _).le Λ.to_bot fun n x m => funext fun _ => by simpa using ((g n _).1 m).symm)), by simp⟩
  exact ⟨_, AddMonoidHom.mk' (fun u => f (fun _ => u) ()) fun _ _ => congrFun (map_add f _ _) (),
    fun x => Lin.Map.mem_graph.trans (funext_iff.trans Unique.forall_iff), t⟩

namespace MapsTo
variable {Λ} {a a' : ∀ n, AddMonoid.End (L n).M} {b b' : AddMonoid.End L'.M}

theorem unique (h : MapsTo Λ a b) (h' : MapsTo Λ a' b') (e : ∀ᶠ n in 𝒰, a n = a' n) : b = b' := by
  obtain ⟨⟨G, H, g, h, t⟩, G', H', g', h', t'⟩ := And.intro h h'
  exact eq_of_isGraph h ((t.congr (e.mono fun n e => (g n).unique (e ▸ g' n))).unique t' ▸ h')

theorem one : MapsTo Λ (fun _ => 1) 1 := ⟨_, _, fun _ => isGraph_one, isGraph_one, Λ.to_bot.comap _⟩

private def co (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i

theorem add : MapsTo Λ a b → MapsTo Λ a' b' → MapsTo Λ (fun n => a n + a' n) (b + b') := by
  have k {L : Lin} {G H : Graph L} {a b} (g : IsGraph G a) (h : IsGraph H b) :
      IsGraph ((G.comap (.pair (co 0) (co 1)) ⊓ H.comap (.pair (co 0) (co 2))).map (.pair (co 0) (co 1 + co 2))) (a + b) := fun x =>
    show _ ↔ a _ + b _ = _ from ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, co] at m; simp [co, m], fun e =>
      ⟨![x (.inl ()), a (x (.inl ())), b (x (.inl ()))], by simp [g _, h _, co], by simpa [co, funext_iff, Unique.forall_iff]⟩⟩
  exact fun ⟨_, _, g, h, t⟩ ⟨_, _, g', h', t'⟩ => ⟨_, _, fun n => k (g n) (g' n), k h h', ((t.comap _).inf (t'.comap _)).map _⟩

theorem mul : MapsTo Λ a b → MapsTo Λ a' b' → MapsTo Λ (fun n => a n * a' n) (b * b') := by
  have k {L : Lin} {G H : Graph L} {a b} (g : IsGraph G a) (h : IsGraph H b) :
      IsGraph ((H.comap (.pair (co 0) (co 1)) ⊓ G.comap (.pair (co 1) (co 2))).map (.pair (co 0) (co 2))) (a * b) := fun x =>
    ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, co] at m; simp [co, m], fun e =>
      ⟨![x (.inl ()), b (x (.inl ())), x (.inr ())], by simpa [g _, h _, co], by simp [co, funext_iff]⟩⟩
  exact fun ⟨_, _, g, h, t⟩ ⟨_, _, g', h', t'⟩ => ⟨_, _, fun n => k (g n) (g' n), k h h', ((t'.comap _).inf (t.comap _)).map _⟩

end MapsTo

theorem to_sends {G X Y G'} {X' Y' : L'.Sub Unit} (g : Λ.To G G') (x : Λ.To X X') (y : Λ.To Y Y') (h : ∀ n, Sends (G n) (X n) (Y n)) : Sends G' X' Y' :=
  ((g.left _).inf (x.comap _)).le (y.comap _) h

include Λ in
theorem limit_bits {C : ℝ} (B : ∀ n, BitPermutationGraphs (L n)) (k : ∀ n ξ, HasKurtosisBound C ((B n).q ξ)) : ∃ (B : BitPermutationGraphs L') (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  have tame {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} (h : ∀ n, Neutral (X n)) : Tame 𝒰 c X :=
    .of_ht_le (C := 0) (.of_forall fun n => ⟨(h n).1, by simp [(h n).2]⟩)
  choose Y y using fun ξ t => Λ.exists_lim (tame fun n => ((B n).const_q ξ t).2)
  have ex γ : ∃ H b, IsGraph H b ∧ ∀ {I : Finset Site}, IsGate ↑I γ → Λ.To (fun n => (B n).graph γ) H := by
    obtain ⟨I, h⟩ | h := em (∃ I : Finset Site, IsGate ↑I γ)
    · obtain ⟨H, b, g, t⟩ := exists_graph Λ (fun n => (B n).mem_graph γ) (tame fun n => ((B n).const_graph h).2)
      exact ⟨H, b, g, fun _ => t⟩
    · exact ⟨_, _, isGraph_one, fun k => (h ⟨_, k⟩).elim⟩
  choose G a g t using ex
  have m {I : Finset Site} {γ} (h : IsGate ↑I γ) : MapsTo Λ (fun n => (B n).gate γ) (a γ) := ⟨_, _, fun n => (B n).mem_graph γ, g γ, t γ h⟩
  have add n : Flag.Additive (B n).q := (B n).q_add
  obtain ⟨u, v, ne⟩ := exists_pair_ne Site
  exact Raw.exists_bits {
    Y, gate := a, graph := G, isGraph := g
    neutral ξ t := Λ.strict_le ⟨_, y ξ t, fun n => ((B n).const_q ξ t).2⟩
    on ξ t := Λ.on_of_to (y ξ t) fun n => ((B n).const_q ξ t).1
    anti ξ _ _ l := (y ..).le (y ..) fun n => ((B n).q ξ).antitone l
    inf ξ η s t := ((y ..).inf (y ..)).le (y ..) fun n => (B n).q_add ξ η ▸ Flag.inf_le_add _ _ le_rfl
    zero p := le_bot_iff.1 ((y ..).le Λ.to_bot fun n => by simp [(add n).zero, Flag.zero_apply, p.not_ge])
    sup ξ t := top_le_iff.1 (Λ.to_top.le ((y ..).sup (y ..)) fun n => le_trans (by simp [(add n).add_neg, Flag.zero_apply]) (Flag.add_le_sup _ _ le_rfl))
    smul ξ t _ p := (y ..).unique (by simpa only [q_smul _ p.le, Flag.smul_apply _ p] using y ..)
    same a b c t := tendsto_nhds_unique (y ..).tendsto_rk ((y ..).tendsto_rk.congr fun n => by
      simpa using congrArg rk ((B n).perm_q (swap a b) (single b c) t))
    fourth := ⟨u, summable_of_sum_range_le (c := C + 1 + (C + 1)) (fun _ => sub_nonneg.2 (rk_le_one _)) fun N =>
      le_of_tendsto' (tendsto_finsetSum _ fun _ _ => ((y ..).inf (y ..)).tendsto_rk.const_sub 1) fun n => by
        refine le_trans ?_ (add_le_add (sum_tail_le (k n (single u 1)) (by rw [BitPermutationGraphs.pair_q]; simp) N)
          (sum_tail_le (k n (-single u 1)) (by rw [← single_neg, BitPermutationGraphs.pair_q, sum_single_index] <;> simp) N))
        have l (X Y : (L n).Sub Unit) : 1 - rk (X ⊓ Y) ≤ 1 - rk X + (1 - rk Y) := by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => l ..⟩
    ne := by
      obtain ⟨t, p, r, q, h⟩ := exists_tail C
      refine ⟨u, v, t, p, fun e => q.not_ge ((ge_of_tendsto' (y ..).tendsto_rk fun n => h (k ..) ((B n).mean_q _) ?_).trans (rk_eq_zero.2 e).le)⟩
      rw [BitPermutationGraphs.pair_q, ← single_neg, sum_single_add_single _ _ _ _ _ ne (by simp)]; norm_num [ne, ne.symm]
    gate_one := (m (I := ∅) ⟨by simp, by simp⟩).unique .one (.of_forall fun n => (B n).gate_one)
    gate_mul h h' := (m (isGate_mul h h')).unique ((m h).mul (m h')) (.of_forall fun n => (B n).gate_mul h h')
    const_graph h := ⟨Λ.on_of_to (t _ h) fun n => ((B n).const_graph h).1, Λ.strict_le ⟨_, t _ h, fun n => ((B n).const_graph h).2⟩⟩
    perm_graph {I γ δ} σ h e := (Λ.to_perm σ (t _ h)).unique <| by
      simp only [(B _).perm_graph σ h e]
      obtain rfl : bits σ * γ * bits σ⁻¹ = δ := Equiv.ext fun x => (σ.comp_symm_eq _ _).2 (e x).symm
      exact t _ (I := I.image σ) (by simpa using isGate_conj_bits h σ)
    perm_Y σ ξ t := (Λ.to_perm σ (y ..)).unique (by simpa only [(B _).perm_q] using y ..)
    graph_gate_sends_self s h e := to_sends Λ (t _ h) (y ..) (y ..) fun n => (IsGraph.sends ((B n).mem_graph _)).2 ((B n).gate_q s h e)
    move_Y ξ s h := to_sends Λ (t _ (isGate_bits h)) (y ..) (y ..) fun n => (IsGraph.sends ((B n).mem_graph _)).2 (sends_bits _ ξ s h) }

theorem exists_rescale {c' : ℕ → ℝ} {L₀ : Lin} [World L₀] (Λ₀ : ModelUltralimit 𝒰 L c' L₀) (l : c ≤ c') : ∃ φ : Emb L' L₀, ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι),
    (Bdl Y → Bdl (φ Y) ∧ ht (φ Y) ≤ ht Y) ∧ ∃ X, Λ.To X Y ∧ Λ₀.To X (φ Y) := by
  have le {ι : Type} [Finite ι] {n} {Z : (L n).Sub ι} (b : Bdl Z) : ht Z / c' n ≤ ht Z / c n := div_le_div_of_nonneg_left (ht_nonneg b) (Λ.pos n) (l n)
  have ex (ι : Type) [Finite ι] (Y : L'.Sub ι) : ∃ X Y', Λ.To X Y ∧ ∀ {X}, Λ.To X Y → Λ₀.To X Y' := by
    obtain ⟨X, t⟩ := Λ.exists_to Y
    obtain ⟨Y', t'⟩ := Λ₀.exists_lim (X := X) fun ε e => (t.tame ε e).imp fun C h => h.mono fun n ⟨Z, b, d, h⟩ => ⟨Z, b, d, (le b).trans h⟩
    exact ⟨X, Y', t, fun s => t'.congr_dist (s.dist_zero t)⟩
  choose X φ x t using ex
  refine ⟨⟨.mk' (φ _) (fun Y Z => (t _ _ ((x _ Y).inf (x _ Z))).unique ((t _ _ (x _ Y)).inf (t _ _ (x _ Z))))
    (fun f Y => (t _ _ ((x _ Y).map f)).unique ((t _ _ (x _ Y)).map f)) fun f Y => (t _ _ ((x _ Y).comap f)).unique ((t _ _ (x _ Y)).comap f),
    fun Y => tendsto_nhds_unique (t _ _ (x _ Y)).tendsto_rk (x _ Y).tendsto_rk⟩, fun Y => ⟨fun b => ?_, _, x _ Y, t _ _ (x _ Y)⟩⟩
  exact (Λ₀.ht_le_iff (t _ _ (x _ Y))).2 fun ε e => ((Λ.ht_le_iff (x _ Y)).1 ⟨b, le_rfl⟩ ε e).mono fun n ⟨Z, b, d, h⟩ => ⟨Z, b, d, (le b).trans h⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
