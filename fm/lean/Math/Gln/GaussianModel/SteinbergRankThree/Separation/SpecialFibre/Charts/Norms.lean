import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField

variable {L : Lin} [Tensor L] [ValuedField L] {κ N N' : Type} [Finite κ] {Λ : L.Mod κ} {G : N → N → Prop} {G' : N' → N' → Prop}
  {a a' b b' δ δ' e e' ε : ℝ} {X X' : N → L.Sub κ} {O O' : N → L.Sub Unit}

theorem isNorm_ball : IsNorm (ball 0 : L.Mod κ) := ⟨by simp, .rfl⟩

theorem IsNorm.copy (h : IsNorm Λ) (g) : IsNorm (move g Λ) := ⟨by simp [h.spans], by simpa using h.bounded.move g⟩

theorem IsNorm.inf (h : IsNorm Λ) {M : L.Mod κ} (s : span M = ⊤) : IsNorm (Λ ⊓ M) := ⟨by simp [h.spans, s], inf_le_left.trans_within h.bounded⟩

theorem low_copy {Z : L.Sub κ} {M : L.Mod κ} (h : sub Z ⊓ twist a M ≤ Λ) (g) : sub (perm g Z) ⊓ twist a (move g M) ≤ move g Λ := by
  simpa [move_sub] using (move g).mono h

theorem up_copy {Z : L.Sub κ} {M : L.Mod κ} (h : sub Z ⊓ Λ ≤ twist a M) (g) : sub (perm g Z) ⊓ move g Λ ≤ twist a (move g M) := by
  simpa [move_sub] using (move g).mono h

namespace SeparatedByTest

theorem of_empty (h : ∀ i j, ¬G i j) : SeparatedByTest G a b δ X := ⟨_, isNorm_ball, _, lt_add_one b, by simp [h]⟩

theorem mono (h : SeparatedByTest G a b δ X) (la : a ≤ a') (lb : b' ≤ b) (ld : δ' ≤ δ) : SeparatedByTest G a' b' δ' X := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨Λ, n, θ, lb.trans_lt t, fun i g => ?_⟩
  obtain ⟨M, m, Z, z, h⟩ := h i g
  exact ⟨M, m, Z, le_trans (by gcongr) z, fun j g => (h j g).imp fun _ h => ⟨h.1, by linarith [h.2]⟩⟩

theorem comp (h : SeparatedByTest G a b δ X) (f : N' → N) (l : ∀ i j, G' i j → G (f i) (f j)) : SeparatedByTest G' a b δ fun i => X (f i) := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨Λ, n, θ, t, fun i ⟨j, g⟩ => ?_⟩
  obtain ⟨M, m, Z, z, h⟩ := h _ ⟨_, l i j g⟩
  exact ⟨M, m, Z, z, fun j g => h _ (l i j g)⟩

theorem near (h : SeparatedByTest G a b δ X) (d : ∀ i, dist (X i) (X' i) ≤ ε) (l : δ' + 2 * ε ≤ δ) : SeparatedByTest G a b δ' X' := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨Λ, n, θ, t, fun i g => ?_⟩
  obtain ⟨M, m, Z, z, h⟩ := h i g
  refine ⟨M, m, Z, z, fun j g => (h j g).imp fun Z' h => ⟨h.1, ?_⟩⟩
  linarith [h.2, d i, d j, excess_triangle₄ (X' j) (X j) Z', excess_le_dist₂ (X' j) (X j), dist_comm (X j) (X' j), excess_le_dist₂ (X i) (X' i),
    excess_inf_right_le (X i) (X' i) Z, rk_le_rk_add_excess (X i ⊓ Z) (X' i ⊓ Z)]

theorem copy (h : SeparatedByTest G a b δ X) (g) : SeparatedByTest G a b δ fun i => perm g (X i) := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨_, n.copy g, θ, t, fun i k => ?_⟩
  obtain ⟨M, m, Z, z, h⟩ := h i k
  refine ⟨_, (move g).mono m, _, low_copy z g, fun j k => ?_⟩
  obtain ⟨Z', z, h⟩ := h j k
  exact ⟨_, up_copy z g, by rwa [← Hom.map_inf, Emb.rk_eq, Emb.excess_hom_eq]⟩

end SeparatedByTest
namespace Parted

theorem of_empty (h : ∀ i j, ¬G i j) : Parted G a b e O := ⟨_, isNorm_ball, _, lt_add_one b, by simp [h]⟩

theorem near (h : Parted G a b e O) (d : ∀ i, exc (O' i) (O i) ≤ ε) (l : e + ε ≤ e') : Parted G a b e' O' := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨Λ, n, θ, t, fun i g => ?_⟩
  obtain ⟨M, m, Z, z, x, h⟩ := h i g
  have k {j Z} (x : exc (O j) Z ≤ e) : exc (O' j) Z ≤ e' := by linarith [d j, excess_triangle₄ (O' j) (O j) Z]
  exact ⟨M, m, Z, z, k x, fun j g => (h j g).imp fun _ => .imp_right k⟩

theorem of_le (h : Parted G a b e O) (d : ∀ i, O' i ≤ O i) : Parted G a b e O' := h.near (ε := 0) (fun i => (excess_eq_zero₂.2 (d i)).le) (by simp)

theorem mono (h : Parted G a b e O) (la : a ≤ a') (lb : b' ≤ b) (le : e ≤ e') : Parted G a' b' e' O := by
  obtain ⟨Λ, n, θ, t, h⟩ := h.near (O' := O) (ε := 0) (e' := e') (by simp) (by simpa)
  refine ⟨Λ, n, θ, lb.trans_lt t, fun i g => ?_⟩
  obtain ⟨M, m, Z, z, h⟩ := h i g
  exact ⟨M, m, Z, le_trans (by gcongr) z, h⟩

theorem comp (h : Parted G a b e O) (f : N' → N) (l : ∀ i j, G' i j → G (f i) (f j)) : Parted G' a b e fun i => O (f i) := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨Λ, n, θ, t, fun i ⟨j, g⟩ => ?_⟩
  obtain ⟨M, m, Z, z, x, h⟩ := h _ ⟨_, l i j g⟩
  exact ⟨M, m, Z, z, x, fun j g => h _ (l i j g)⟩

theorem copy (h : Parted G a b e O) (g) : Parted G a b e fun i => perm g (O i) := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  refine ⟨_, n.copy g, θ, t, fun i k => ?_⟩
  obtain ⟨M, m, Z, z, x, h⟩ := h i k
  refine ⟨_, (move g).mono m, _, low_copy z g, by simpa, fun j k => ?_⟩
  obtain ⟨Z', z, h⟩ := h j k
  exact ⟨_, up_copy z g, by simpa⟩

end Parted

structure SeparationWitness (S : Set Site) (G : N → N → Prop) (a θ e : ℝ) (O : N → L.Sub Unit) where
  Λ : L.Mod Unit
  M : N → L.Mod Unit
  Z : N → L.Sub Unit
  Z' : N → N → L.Sub Unit
  norm : IsNorm Λ
  le (i) : Λ ≤ M i
  low (i) : sub (Z i) ⊓ twist a (M i) ≤ Λ
  up {i j} : G i j → sub (Z' i j) ⊓ Λ ≤ twist θ (M i)
  excessLeLower (i) : exc (O i) (Z i) ≤ e
  excessLeUpper (i j) : exc (O j) (Z' i j) ≤ e
  lies : Lies S Λ
  «on» (i) : Lies S (M i) ∧ On S (O i) ∧ On S (Z i) ∧ ∀ j, On S (Z' i j)

noncomputable def SeparationWitness.copy {S θ} (h : SeparationWitness S G a θ e O) (g : Equiv.Perm Site) : SeparationWitness (g '' S) G a θ e fun i => perm g (O i) where
  Λ := move g h.Λ
  M i := move g (h.M i)
  Z i := perm g (h.Z i)
  Z' i j := perm g (h.Z' i j)
  norm := h.norm.copy g
  le i := (move g).mono (h.le i)
  low i := low_copy (h.low i) g
  up k := up_copy (h.up k) g
  excessLeLower := by simpa using h.excessLeLower
  excessLeUpper := by simpa using h.excessLeUpper
  lies := by simpa using h.lies
  «on» := by simpa using h.on

open Filter Topology in
theorem Parted.eventually [Finite N] (h : Parted G a b e O) (la : 0 ≤ a) (le : 0 ≤ e) : ∀ᶠ θ in 𝓝[>] b, ∀ᶠ S in Site.large, Nonempty (SeparationWitness S G a θ e O) := by
  obtain ⟨Λ, n, θ, t, h⟩ := h
  have top (i) : exc (O i) ⊤ ≤ e := (excess_eq_zero₂.2 le_top).trans_le le
  have (i : N) : ∃ M ≥ Λ, ∃ Z, sub Z ⊓ twist a M ≤ Λ ∧ exc (O i) Z ≤ e ∧ ∀ j, ∃ Z', (G i j → sub Z' ⊓ Λ ≤ twist θ M) ∧ exc (O j) Z' ≤ e := by
    by_cases g : ∃ j, G i j
    · obtain ⟨M, m, Z, z, x, h⟩ := h i g
      refine ⟨M, m, Z, z, x, fun j => ?_⟩
      by_cases g : G i j
      exacts [(h j g).imp fun _ h => ⟨fun _ => h.1, h.2⟩, ⟨⊤, (absurd · g), top j⟩]
    · exact ⟨Λ, le_rfl, ⊤, inf_le_right.trans (twist_le _ la), top i, fun j => ⟨⊤, fun k => absurd ⟨j, k⟩ g, top j⟩⟩
  choose M m Z z x Z' z' x' using this
  filter_upwards [Ioo_mem_nhdsGT t] with θ' l
  filter_upwards [eventually_lies Λ, eventually_all.2 fun i => (eventually_lies (M i)).and <| (eventually_on (O i)).and <|
    (eventually_on (Z i)).and (eventually_all.2 fun j => eventually_on (Z' i j))] with S o o'
  exact ⟨Λ, M, Z, Z', n, m, z, fun g => (z' _ _ g).trans (twist_le_twist l.2.le le_rfl), x, x', o, o'⟩

end SteinbergRankThree.Separation
