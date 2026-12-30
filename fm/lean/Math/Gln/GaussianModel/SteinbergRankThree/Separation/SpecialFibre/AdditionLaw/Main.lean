import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.FiniteTestSetsSample
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.LagrangeFormula
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Formula Finset
open scoped BigOperators

theorem Formula.exists_list (β : Type) [Finite β] (n : ℕ) : ∃ (N : ℕ) (w : Fin N → β), ∀ b : Fin n → β, ∃ e : Fin n → Fin N, e.Injective ∧ ∀ j, w (e j) = b j :=
  have ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin n × β)
  ⟨N, fun j => (e.symm j).2, fun b => ⟨fun j => e (j, b j), fun _ _ h => by simp_all, by simp⟩⟩

variable [Datum] {ε : ℝ}

theorem Formula.of_sample {I : Type} [Fintype I] [Nonempty I] {x : I → Addr} {R₀ : ℝ} (d : Addr → Addr → ℝ) (c : Continuous fun p : Addr × Addr => d p.1 p.2)
    (h : ∀ v, ∃ r, ∀ u, |𝔼 i, d (u + x i) v - r| ≤ ε / 7 ∧ ∀ R ≥ R₀, |mean R (fun t => d (u + t) v) - r| ≤ ε / 7)
    (k : ∀ u, ∃ r, ∀ v, |𝔼 j, d u (v + x j) - r| ≤ ε / 7 ∧ ∀ R ≥ R₀, |mean R (fun t => d u (v + t)) - r| ≤ ε / 7)
    (u₀) (b : 𝔼 i, 𝔼 j, d (u₀ + x i) (x j) ≤ ε / 7) (v) :
    (∀ R ≥ R₀, ∀ R' ≥ R₀, ∀ u, mean R (fun t => mean R' fun t' => d (u + t) (v + t')) ≤ ε) ∧ ∃ j, ∀ R ≥ R₀, ∀ u, mean R (fun t => d (u + t) (v + x j)) ≤ ε := by
  choose r h h' using h
  choose s k k' using k
  simp only [abs_le] at h h' k k'
  have l : 𝔼 j, r (v + x j) ≤ 4 * (ε / 7) := by
    grw [expect_le_expect (g := fun j => 𝔼 i, d (u₀ + x i) (v + x j) + ε / 7) fun j _ => by linarith [h (v + x j) u₀], expect_add_distrib, expect_comm,
      expect_le_expect (g := fun i => 𝔼 j, d (u₀ + x i) (0 + x j) + 2 * (ε / 7)) (f := fun i => 𝔼 j, d (u₀ + x i) (v + x j))
        fun i _ => by linarith [k (u₀ + x i) v, k (u₀ + x i) 0]]
    simp only [expect_add_distrib, Fintype.expect_const, zero_add]; linarith
  refine ⟨fun R p R' p' u => ?_, (exists_le_of_expect_le univ_nonempty l).imp fun j l R p u => by linarith [h' (v + x j) u R p, l.2]⟩
  have e (v) : Continuous fun t => d (u + t) v := c.comp₂ (by fun_prop) continuous_const
  have m : 𝔼 j, mean R (fun t => d (u + t) (v + x j)) ≤ 𝔼 j, (r (v + x j) + ε / 7) := expect_le_expect fun j _ => by linarith [h' (v + x j) u R p]
  rw [← mean_expect _ _ fun _ => e _, expect_add_distrib, Fintype.expect_const] at m
  refine (mean_le_add_const (g := fun t => 𝔼 j, d (u + t) (v + x j)) (c := 2 * (ε / 7)) (fun t _ => ?_) (continuous_mean continuous_const ?_) ?_).trans (by linarith)
  · linarith [k (u + re t) v, k' (u + re t) v R' p']
  · exact c.comp₂ (by fun_prop) (by fun_prop)
  · simp only [expect_eq_sum_div_card]; exact (continuous_finsetSum _ fun _ _ => e _).div_const _

namespace Coords
variable {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} (h : 𝒞.IsAlgebraic)
include h

theorem IsAlgebraic.exists_few_reduction_of_sums (a) (e : 0 < ε) : ∃ (S : Set Site) (m₀ : ℕ), S.Countable ∧ ∀ (P : Val K) y α, (∀ u, rk (𝒞.val a y 0 u) ≤ α) → ε ≤ α →
    ∀ m ≥ m₀, HasFewProductValues S (fun u v => P.red (𝒞.val a y 0 (u + v))) α ε m := by
  obtain ⟨S, c, f⟩ := h.existsCountableSites a e
  obtain ⟨m₀, f⟩ := Filter.eventually_atTop.1 f
  obtain ⟨T, c', o⟩ := 𝒞.on a
  refine ⟨_, m₀, c.union c', fun P y α le l m l' g v s d => ?_⟩
  simp only [Set.image_union, Set.disjoint_union_left, Set.disjoint_union_right] at d
  refine le_trans ?_ ((P.rk_red _).trans_le (f m l' y α l le g v s (d.mono fun _ _ h => h.1.1)))
  refine rk_mono (Finset.sup_le fun u i => le_trans ?_ (RankTwoForms.ValuedField.red.mono (P.emb.mono (le_sup i))))
  rw [Hom.map_finsetInf, Galois.Point.map_finsetInf]
  · simp [Galois.Point.map_perm, Galois.SitedFieldEmbedding.map_perm]
  · exact fun i j n => P.emb.toPoint.indep (On.indep (On.image (o ..) _) (On.image (o ..) _) (d n).2.2)

variable (W : 𝒞.Windows good)
include W

theorem exists_law (a) (e : 0 < ε) : ∃ (n : ℕ) (I : Type) (_ : Finite I) (_ : Nonempty I) (w : I → RealAddress) (R₀ : ℝ), ∀ P y, good P y → ∃ G : Addr × Addr → _,
    Expr (.range fun (b : Bool × I) p => P.red (𝒞.val a y 0 (cond b.1 p.1 p.2 + re (w b.2)))) n G ∧ ∀ v,
      let d u v := dist (P.red (𝒞.val a y 0 (u + v))) (G (u, v))
      (∀ R ≥ R₀, ∀ R' ≥ R₀, ∀ u, mean R (fun t => mean R' fun t' => d (u + t) (v + t')) ≤ ε) ∧
        ∃ i, ∀ R ≥ R₀, ∀ u, mean R (fun t => d (u + t) (v + re (w i))) ≤ ε := by
  have e' : 0 < ε / 7 := by positivity
  obtain ⟨η, p, f⟩ := exists_formula e'
  obtain ⟨S, m₀, c, few⟩ := h.exists_few_reduction_of_sums a p
  obtain ⟨n, δ, p, f⟩ := f m₀
  obtain ⟨k, x, R₀, s⟩ := W.exists_sample a 1 n e'
  obtain ⟨l, w, high⟩ := h.exists_high a (fun i : _ × _ => re (x i.1) + re (x i.2)) p
  refine ⟨n, Fin (k + 1) ⊕ Fin l × Fin (k + 1), inferInstance, inferInstance, Sum.elim x fun i => w i.1 + x i.2, R₀, fun P y o => ?_⟩
  obtain ⟨α, j, le, high⟩ := high y
  obtain ⟨G, g, b⟩ := f _ (fun i => re (w j) + re (x i)) (fun i => re (x i)) c (few P y α le) fun i i' => by
    rw [P.rk_red, add_rotate]; exact ⟨high (i, i'), le _⟩
  have g₁ (v) : Expr (𝒞.translates P a y) n fun u => G (u, v) := g.comp (·, v) <| by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> dsimp only
    exacts [.base ⟨re (x i), rfl⟩, .const ..]
  have g₂ (u) : Expr (𝒞.translates P a y) n fun v => G (u, v) := g.comp (u, ·) <| by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> dsimp only
    exacts [.const .., .base ⟨re (w j) + re (x i), funext fun v => by rw [add_comm _ v]⟩]
  have c := g.continuous (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fun_prop)
  have t := of_sample (ε := ε) (x := fun i => re (x i)) (R₀ := R₀) (fun u v => dist (P.red (𝒞.val a y 0 (u + v))) (G (u, v))) (by fun_prop)
    (fun v => s P y o (fun u => P.red (𝒞.val a y 0 (u + v))) (fun u => G (u, v)) (.base ⟨v, rfl⟩) (g₁ v))
    (fun u => s P y o (fun v => P.red (𝒞.val a y 0 (u + v))) (fun v => G (u, v)) (.base ⟨u, funext fun v => by rw [add_comm u]⟩) (g₂ u)) (re (w j)) b
  refine ⟨G, g.comp id ?_, fun v => (t v).imp_right fun ⟨j, h⟩ => ⟨.inl j, by simpa only [Sum.elim_inl] using h⟩⟩
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .base ⟨(true, .inl i), by simp only [Bool.cond_true, Sum.elim_inl, id]⟩
  · exact .base ⟨(false, .inr (j, i)), funext fun p => by simp only [Bool.cond_false, Sum.elim_inr, re.map_add, id, add_comm p.2]⟩

theorem addition : 𝒞.Addition good := fun a ε e => by
  obtain ⟨n, I, _, _, w, R₀, k⟩ := exists_law h W a e
  obtain ⟨N, l, s⟩ := exists_list I n
  refine ⟨N, fun j => w (l j), R₀, fun P y o => ?_⟩
  obtain ⟨G, g, k⟩ := k P y o
  obtain ⟨b, g⟩ := g.gives
  obtain ⟨e, i, q⟩ := s fun j => (b j).2
  obtain ⟨B, t⟩ : ∃ B : Addr → I → _, ∀ u i, P.red (𝒞.val a y 0 (u + re (w i))) = B u i := ⟨_, fun _ _ => rfl⟩
  simp only [t] at g ⊢
  obtain ⟨X, x⟩ : Gives (fun p : Addr × Addr => (pi fun j => B p.1 (l j)).prod (pi fun j => B p.2 (l j))) G := by
    refine .trans ?_ (.trans (.select (fun (j : Bool × Fin N) p => B (cond j.1 p.1 p.2) (l j.2)) (e := fun j => ((b j).1, e j))
      fun _ _ h => i congr(($h).2)) (by simpa only [q]))
    exact .of_comap (.pull (Sum.elim (fun j => ((true, j.1), ())) fun j => ((false, j.1), ()))) fun _ => by ext; simp [and_comm]
  exact ⟨X, fun R p R' p' u v => by simpa only [x] using (k v).1 R p R' p' u⟩

theorem translation : 𝒞.Translation good := fun a ε e => by
  obtain ⟨n, I, _, _, w, R₀, k⟩ := exists_law h W a e
  obtain ⟨N, l, s⟩ := exists_list (I × I) n
  refine ⟨N, fun j => w (l j).1 - w (l j).2, R₀, fun P y o v => ?_⟩
  obtain ⟨G, g, k⟩ := k P y o
  obtain ⟨j, k⟩ := (k v).2
  obtain ⟨b, g⟩ := Expr.gives (B := fun (i : I × I) u => P.red (𝒞.val a y 0 (u + re (w i.1 - w i.2)))) <| g.comp (· - re (w j), v + re (w j)) <| by
    rintro _ ⟨⟨_ | _, i⟩, rfl⟩ <;> simp only [Bool.cond_false, Bool.cond_true]
    exacts [.const .., .base ⟨(i, j), funext fun u => by simp only [map_sub, sub_add_eq_add_sub, add_sub_assoc]⟩]
  obtain ⟨e, i, q⟩ := s b
  obtain ⟨X, x⟩ := (Gives.select (fun j u => P.red (𝒞.val a y 0 (u + re (w (l j).1 - w (l j).2)))) i).trans
    (H := fun u => G (u - re (w j), v + re (w j))) (by simpa only [q])
  exact ⟨X, fun R p u => by simpa only [← x, sub_add_add_cancel, ← add_sub_right_comm u] using k R p (u - re (w j))⟩

end Coords
end SteinbergRankThree.Separation
