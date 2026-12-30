import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Translates
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter Topology Finset
open MvPolynomial (X aeval rename)
variable {P Λ : Type} [PseudoMetricSpace Λ] {T : Sheaves P} {Y : Space P} {C k : ℕ} {K a c s : ℝ} {z W D e m u ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ}
  {t : T.Ob → ℝ}

theorem isTest_of_dom {Q} (q : T.IsThick Q) (h : T.IsTest Q c t) (p : 0 < s) (d : T.Dom s u) : T.IsTest Q (s * (T.price 1 * c)) (T.op (X u) t) := by
  simpa [abs_of_pos p, p.ne'] using q.isTest_smul h le_rfl ((d.smul (abs_of_pos (inv_pos.2 p)).le).mono inv_mul_le_one) s

theorem IsBand.abs_le_on (h : IsBand Y z W) {V} (c : -V ∈ Y.Convex) (le : V ≤ W) : ∀ᶠ T in Y.rich, ∀ (l : ℕ) (t a), 0 ≤ a → T.Additive (fun _ => True) t →
    (∀ M, T.LiesOn V M → T.LiesOn z M ∨ T.LiesOn (W - (l : ℝ) • z) M → |t M| ≤ a * T.mass M) → ∀ M, T.LiesOn V M → |t M| ≤ T.cost 1 ^ 2 * a * T.mass M :=
  eventually_countable_forall.2 fun l => (eventually_local c ![(l : ℝ) • z, W - (l : ℝ) • z] (Fin.forall_fin_two.2 ⟨Y.Div.smul_mem _ h.dz, h.deep l⟩) one_le_two
    fun p _ => by have : V p ≤ W p := le p; simp [Fin.exists_fin_two]; grind).mono fun T loc t a p add x => loc t a p add (Fin.forall_fin_two.2
      ⟨fun N f => x N (f.mono inf_le_right).liesOn (.inl (Objects.LiesOn.of_smul (c := l) (f.mono inf_le_left).liesOn)),
        fun N f => x N (f.mono inf_le_right).liesOn (.inr (f.mono inf_le_left).liesOn)⟩)

theorem IsBand.abs_le (h : IsBand Y z W) : ∀ᶠ T in Y.rich, Rules T C K → ∀ s > 0, T.Dom s (W ⊔ 0) → ∀ (t) (a b : ℝ) (l : ℕ), 0 ≤ a → 0 ≤ b →
    T.Additive (fun _ => True) t → (∀ᶠ δ in 𝓝[>] 0, ∀ M, |t M| ≤ b * slope T δ M (W ⊔ 0)) → (∀ M, T.LiesOn z M → T.LiesOn W M → |t M| ≤ a * T.mass M) →
    (∀ M, T.LiesOn (W - (l : ℝ) • z) M → |t M| ≤ a * T.mass M) → ∀ M, |t M| ≤ K * ((2 ^ C) ^ 2 * a + b * s) * T.mass M := by
  filter_upwards [h.abs_le_on h.concave le_rfl] with T loc r s ps d t a b l pa pb add along infty deep M
  refine r.abs_le le_sup_right d ps add (by positivity) pb (fun N _ on => ?_) (along.mono fun δ x N _ => (x N).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (T.mass_nonneg N))))
  simpa [Objects.cost, r.const] using loc l t a pa add (fun N w x => x.elim (infty N · w) (deep N)) N (liesOn_sup_zero ▸ on)

theorem isTest_sum {ι Q} (S : Finset ι) {c : ι → ℝ} {t : ι → T.Ob → ℝ} (h : ∀ i, T.IsTest Q (c i) (t i)) : T.IsTest Q (∑ i ∈ S, c i) (∑ i ∈ S, t i) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨by intro; simp, le_rfl, by simp⟩
  | cons i S n x => simpa only [sum_cons] using (h i).add x

end FormsAsCovers.Near
