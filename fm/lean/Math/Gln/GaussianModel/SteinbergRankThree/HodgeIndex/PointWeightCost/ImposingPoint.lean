import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.LocalVanishing

noncomputable section

namespace SteinbergRankThree.Hodge.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Polarised Ω} {P : Points V.const V.field} {X Y : Sys Ω} {N A A' C Q : Ω.Sub Unit}
  {s s' t t' ε ε' : ℝ} {r r' : ℕ}

theorem saves_zero (e : 0 ≤ ε) : P.Saves X s r 0 ε := fun Y l Λ c _ _ l0 z _ =>
  le_trans (by nlinarith [Y.rank_nonneg, mul_nonneg z e]) (Sys.unnormalised_nonneg (by positivity))

theorem Saves.mono (h : P.Saves X s r t ε) (a : r ≤ r') (b : t' ≤ t) (c : ε ≤ ε') : P.Saves X s r' t' ε' := fun Y l Λ u y u0 l0 z d => by
  have := Y.rank_nonneg
  exact le_trans (by gcongr) ((h Y l Λ u y u0 l0 z d).trans (Sys.unnormalizedHull_mono (by positivity) (by gcongr)))

theorem Saves.of_order_le (h : P.Saves X s r t ε) (p : 0 < s') (l : s' ≤ s) : P.Saves X s' r t ε := fun Y a Λ c y c0 l0 z d =>
  h Y a Λ c y c0 l0 z (d.mono p l le_rfl z le_rfl le_rfl)

theorem Saves.chain (h : P.Saves (sys C A) s r t ε) (h' : P.Saves (sys N (A ⊔ C)) s r t' ε') (c : V.const C) (l : C ≤ N) :
    P.Saves (sys N A) s r (t + t') (ε + ε') := fun Y a Λ u y u0 l0 z d => by
  linarith [h Y a Λ u y u0 l0 z d, h' Y a Λ u y u0 l0 z d, Sys.mul_add_quot (Λ := r * a) c (by positivity) l A Y]

theorem saves_mul_const (x : V.const X.source) (q : V.const Q) (z : Q ≠ ⊥) :
    P.Saves (X * sys Q ⊥) s r (t * rk Q) (ε * rk Q) ↔ P.Saves X s r t ε := by
  refine forall₅_congr fun Y l Λ c y => forall₄_congr fun _ l0 _ _ => ?_
  rw [mul_right_comm X, Sys.unnormalizedHull_mul_const V.polarised_const_rich (Sys.source_mem_mul x y.source) (by simpa) (by simp) (by positivity),
    ← mul_le_mul_iff_left₀ (rk_pos_of_ne z) (b := Y.rank * (t * c - Λ * ε)), Sys.rank_sys, excess_bot₂]
  constructor <;> intro <;> linarith

theorem VanishingCodimGe.step {l Λ c L : ℝ} {Z : P.Pt → Ω.Sub Unit} (d : P.VanishingCodimGe Y s l Λ c) (y : Y.Over V.const V.field) (p : 0 < s) (c0 : 0 ≤ c) (l0 : 0 ≤ l)
    (Λ0 : 0 ≤ Λ) (L0 : 0 ≤ L) (n : V.const N) (a : V.field A) (a' : V.field A') (z : IsNew V.const Z) (le : ∀ y, Z y ≤ N) :
    ∀ᶠ y in P.generic, (sys (Z y) A * Y).raw V.const L + Y.rank * (exc N (A ⊔ A') * c - Λ * P.defect s A' Z) ≤
      (sys N A * Y).raw V.const (L + l) := by
  have dear := d.cost_not_vanishing_bound_sys_mul y.source p l0 Λ0 n (Class.sup _ a a')
  obtain ⟨T, t, oT⟩ := z.sites
  obtain ⟨S, cS, sub, oN, oA, oA'⟩ := Site.exists_large ((Site.eventually_subset t).and ((eventually_on N).and ((eventually_on A).and (eventually_on A'))))
  obtain ⟨M, B, U, -, dj, oM, oB, rfl⟩ := Y.exists_off cS
  replace oM := On.compl oM dj
  replace oB := On.compl oB dj
  have oZ y : On S (Z y) := On.mono (oT y) sub
  have m : V.const M := by simpa using y.source
  have b : V.field B := by simpa using y.kernel
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser V.const (L + l) (N ⊓ M) (A ⊔ B) J := ⟨_, isMinimiser (Class.inf _ n m) (by positivity) _⟩
  rw [sys_mul oN (Class.sup _ oA oA') oM oB, cost_sys_vanishing_bound_iff_has p Λ0] at dear
  simp only [Has, not_exists, not_and, ← Ultrafilter.eventually_not, not_lt] at dear
  have f : V.field ((A' ⊔ B) ⊓ M) := Class.inf _ (Class.sup _ a' b) (V.le m)
  have new := z.inf (.const m)
  have small := (defect_sup_const p f new j.mem).trans (defect_multiple p a' z m b oA' oZ oM oB cS)
  have grow : exc ((A' ⊔ B) ⊓ M ⊔ J) (A ⊔ A' ⊔ B) ≤ exc J (A ⊔ B) := by
    refine (excess_sup_le₂ ..).trans ?_
    rw [excess_eq_zero₂.2 (by order), zero_add]
    exact excess_mono₃ le_rfl (by order)
  filter_upwards [dear _ _ (Class.sup _ f (V.le j.mem)) (new.sup (.const j.mem))] with w h
  rw [Pi.sup_apply, Pi.inf_apply, sup_comm (Z w ⊓ M), exc_sup_eq_sub_of_le (inf_le_inf_right M (le w)), Sys.rank_sys] at h
  rw [sys_mul oN oA oM oB, sys_mul (oZ w) oA oM oB, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, j.eq, Sys.rank_sys]
  linarith [rawHull_le (N := Z w ⊓ M) (A := A ⊔ B) L0 j.mem, mul_le_mul_of_nonneg_left small Λ0, mul_le_mul_of_nonneg_left grow l0]

theorem saves_step {Z : P.Pt → Ω.Sub Unit} (p : 0 < s) (n : V.const N) (a : V.field A) (a' : V.field A') (z : IsNew V.const Z) (le : ∀ y, Z y ≤ N)
    (h : ∀ᶠ y in P.generic, P.Saves (sys (Z y) A) s r t ε) : P.Saves (sys N A) s (r + 1) (t + exc N (A ⊔ A')) (ε + P.defect s A' Z) := by
  intro Y l Λ c y c0 l0 Λ0 d
  obtain ⟨w, h, k⟩ := (h.and (d.step (L := r * l) y p c0 l0 Λ0 (by positivity) n a a' z le)).exists
  rw [Nat.cast_succ, add_one_mul]
  linarith [h Y l Λ c y c0 l0 Λ0 d]

end SteinbergRankThree.Hodge.Points
