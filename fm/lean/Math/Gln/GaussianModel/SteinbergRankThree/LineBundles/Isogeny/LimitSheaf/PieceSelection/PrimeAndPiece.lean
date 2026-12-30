import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.RandomChainsSample
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Countable
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Finset Filter
open scoped UpperHalfPlane BigOperators
variable {τ : Bool → ℍ} {ι : Type} {P : Submodule ℚ ℂ}

theorem eventually_prime {p : ℕ → Prop} (h : ∀ᶠ ν in atTop, p ν) : ∀ᶠ z : ℝ in atTop, ∃ ν, p ν ∧ ν.Prime ∧ z ≤ ν ^ 2 ∧ ν ^ 2 ≤ 4 * z := by
  filter_upwards [eventually_ge_atTop 0,
    (tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop).eventually ((eventually_ne_atTop 0).and (eventually_forall_ge_atTop.2 h))] with z z0 k
  obtain ⟨ν, prime, lo, hi⟩ := Nat.bertrand ⌊√z⌋₊ k.1
  refine ⟨ν, k.2 ν lo.le, prime, (Real.sqrt_le_iff.1 (Nat.lt_of_floor_lt lo).le).2, ?_⟩
  have : (ν : ℝ) ≤ 2 * √z := (Nat.cast_le.2 hi).trans (by simpa using Nat.floor_le z.sqrt_nonneg)
  exact (pow_le_pow_left₀ ν.cast_nonneg this 2).trans_eq (by rw [mul_pow, Real.sq_sqrt z0]; ring)

theorem exists_room (c : (P : Set ℂ).Countable) (h : ∀ f p, period (τ f) p ∈ P) : ∃ Q : Submodule ℚ ℂ, (Q : Set ℂ).Countable ∧ Room τ P Q := by
  have : Countable P := c.to_subtype
  let b := Module.Free.chooseBasis ℚ (ℂ ⧸ P)
  have : Infinite (Module.Free.ChooseBasisIndex ℚ (ℂ ⧸ P)) := Cardinal.infinite_iff.2 <| le_of_not_ge fun l => Cardinal.aleph0_lt_continuum.not_ge <| by
    rw [← Complex.rank_rat_complex, ← P.rank_quotient_add_rank, ← b.mk_eq_rank'']
    exact Cardinal.add_le_aleph0.2 ⟨l, (rank_le_card ℚ P).trans Cardinal.mk_le_aleph0⟩
  choose a e using fun n => P.mkQ_surjective (b (Infinite.natEmbedding _ n))
  have le : P ≤ .span ℚ (.range (Sum.elim ((↑) : P → ℂ) a)) := fun x m => Submodule.subset_span ⟨.inl ⟨x, m⟩, rfl⟩
  refine ⟨_, ?_, h, le, a, fun n => Submodule.subset_span ⟨.inr n, rfl⟩, ?_⟩
  · exact Set.countable_coe_iff.1 (inferInstanceAs (Countable (Submodule.span ℚ (.range (Sum.elim ((↑) : P → ℂ) a)))))
  · simp only [e]; exact b.linearIndependent.comp _ (Infinite.natEmbedding _).injective

namespace Presheaf
variable [Fintype ι] {R V : Type} [Ring R] [HasDim R] [AddCommGroup V] [Module R V] [Module ℂ V] {W : Presheaf R V τ ι} {r : ℝ}

theorem NearlyFlat.weaken {f s} {ε ε' : ℝ} (h : W.NearlyFlat P r f s ε) (l : ε ≤ ε') : W.NearlyFlat P r f s ε' := by
  intro x d c α _ y o m a
  exact ⟨(h d c o m a).1.trans (by gcongr), (sub_le_sub_left l _).trans (h d c o m a).2⟩

theorem HasRank.count_le_mul (h : W.HasRank P r) (z : 0 ≤ r) {f f'} (s t) (p : Plane τ ι f f') : W.count s t p ≤ r * #p.Y * #p.Z := by
  have k (x) : dim (W.fibre x) ≤ .ofReal r := by
    by_cases o : Over P x
    exacts [(h.eq o).le, by simp [h.bot o]]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) <|
    (dim_mono (B := .pi .univ fun q : p.Y × p.Z => W.fibre (p.x + along f' t q.2 + along f s q.1)) (Submodule.span_le.2 ?_)).trans <|
      (dim_pi _).trans_le <| (sum_le_sum fun _ _ => k _).trans_eq ?_
  · rintro _ ⟨Φ, o, rfl⟩ q _; exact W.mem_fibre q.1 (o.row q.2 (p.Z_subset q.2.2))
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => z]; congr 1; simp; ring

end Presheaf

namespace Sample
variable (X : Sample ι)

theorem sum_expect_le {A : Type} [Fintype A] [Nonempty A] {u : A → ∀ o, Fin (X.N o).n → ℝ} {b : ℝ} (h : ∀ a, X.sum (u a) ≤ b) :
    X.sum (fun o i => 𝔼 a, u a o i) ≤ b := by
  simp only [sum, ← expect_sum_comm, mul_expect]; exact expect_le univ_nonempty fun a _ => h a

theorem sum_div_const (u : ∀ o, Fin (X.N o).n → ℝ) (c : ℝ) : X.sum (fun o i => u o i / c) = X.sum u / c := by simp only [sum, ← sum_div, ← mul_div_assoc]

variable (ι) in
theorem exists_piece {γ b : ℝ} (γ0 : 0 < γ) (b0 : 0 < b) (B : ℝ) : ∃ C : ℝ, ∃ δ > 0, ∀ (J : Type) [Fintype J], ∀ ε > 0, ∃ η > 0,
    ∀ (X : Sample ι) (u h) (y : J → _), X.sum u ≤ -γ → X.sum h ≤ B → (∀ j, X.sum (y j) ≤ η) →
      (∀ o i, 0 ≤ (X.N o).r i * b + u o i) → (∀ o i, 0 ≤ h o i) → (∀ j o i, 0 ≤ y j o i) →
        ∃ o i, 0 < (X.N o).r i ∧ u o i + (X.N o).r i * δ < 0 ∧ h o i ≤ (X.N o).r i * C ∧ ∀ j, y j o i ≤ (X.N o).r i * ε := by
  have δ0 : 0 < γ / 3 := by positivity
  obtain ⟨l, l0, hl⟩ := exists_pos_mul_lt δ0 B
  refine ⟨b / l, _, δ0, fun J _ ε ε0 => ?_⟩
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt δ0 (b / ε * Fintype.card J)
  refine ⟨η, η0, fun X u h y U H Y u0 h0 y0 => ?_⟩
  have Λ := div_pos b0 ε0
  obtain ⟨o, i, k⟩ : ∃ o i, u o i + γ / 3 * (X.N o).r i + l * h o i + b / ε * ∑ j, y j o i < 0 := by
    by_contra! k
    have k : 0 ≤ X.sum _ := sum_nonneg fun o _ => mul_nonneg (X.nonneg o) (sum_nonneg fun i _ => k o i)
    have add (u v : ∀ o, Fin (X.N o).n → ℝ) : X.sum (fun o i => u o i + v o i) = X.sum u + X.sum v := by simp only [sum, sum_add_distrib, mul_add]
    have mul (c) (v : ∀ o, Fin (X.N o).n → ℝ) : X.sum (fun o i => c * v o i) = c * X.sum v := by simp only [sum, mul_sum, mul_left_comm c]
    have e : X.sum (fun o i => ∑ j, y j o i) = ∑ j, X.sum (y j) := (sum_congr rfl fun o _ => by rw [sum_comm, mul_sum]).trans sum_comm
    rw [add, add, add, mul, mul, mul, X.sum_r, e] at k
    have := mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ _ fun j _ => Y j) Λ.le
    rw [card_univ, nsmul_eq_mul] at this
    linarith [mul_le_mul_of_nonneg_left H l0.le]
  have a := mul_nonneg l0.le (h0 o i)
  have c := mul_nonneg Λ.le (sum_nonneg (s := univ) fun j _ => y0 j o i)
  have d := mul_nonneg δ0.le ((X.N o).r_nonneg i)
  have u0 := u0 o i
  refine ⟨o, i, pos_of_mul_pos_left (by linarith) b0.le, by linarith, by rw [← mul_div_assoc, le_div_iff₀ l0]; linarith, fun j => ?_⟩
  refine (single_le_sum (fun j _ => y0 j o i) (mem_univ j)).trans (le_of_mul_le_mul_left ?_ Λ)
  rw [mul_left_comm, div_mul_cancel₀ _ ε0.ne']; linarith

end Sample
