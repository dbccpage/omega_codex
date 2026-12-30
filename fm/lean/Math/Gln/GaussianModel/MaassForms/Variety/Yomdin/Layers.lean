import Gln.GaussianModel.MaassForms.Variety.Yomdin.Cuts

namespace Maass.Yomdin
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Real
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y V : Sys Ω} {G G' : Sys Ω → ℝ} {D η Λ ν ν' α β δ ε u c A L : ℝ}

structure IsSuperadditive (k F : SubField Ω) (G : Sys Ω → ℝ) : Prop where
  nonneg {X : Sys Ω} : In k F X → 0 ≤ G X
  add_le {C N A : Ω.Sub Unit} : k C → k N → F A → C ≤ N → G (sys C A) + G (sys N (A ⊔ C)) ≤ G (sys N A)

namespace IsSuperadditive

theorem add (g : IsSuperadditive k F G) (g' : IsSuperadditive k F G') : IsSuperadditive k F fun X => G X + G' X :=
  ⟨fun x => add_nonneg (g.1 x) (g'.1 x), fun c n a l => by linarith [g.2 c n a l, g'.2 c n a l]⟩

theorem mul (g : IsSuperadditive k F G) (p : 0 ≤ c) : IsSuperadditive k F fun X => c * G X :=
  ⟨fun x => mul_nonneg p (g.1 x), fun m n a l => by linear_combination c * g.2 m n a l⟩

theorem div (g : IsSuperadditive k F G) (p : 0 ≤ c) : IsSuperadditive k F fun X => G X / c := by simpa only [div_eq_inv_mul] using g.mul (inv_nonneg.2 p)

theorem sum {ι : Type} {s : Finset ι} {G : ι → Sys Ω → ℝ} (g : ∀ i ∈ s, IsSuperadditive k F (G i)) : IsSuperadditive k F fun X => ∑ i ∈ s, G i X :=
  ⟨fun x => sum_nonneg fun i m => (g i m).1 x, fun c n a l => sum_add_distrib.symm.trans_le (sum_le_sum fun i m => (g i m).2 c n a l)⟩

theorem rank : IsSuperadditive k F Sys.rank := ⟨fun _ => Sys.rank_nonneg _, fun _ _ _ l => by simp [Hulls.exc_sup_eq_sub_of_le l]⟩

theorem tilt (h : Height k F) (p : 0 ≤ Λ) : IsSuperadditive k F fun X => X.rank * h.tilt X Λ :=
  ⟨fun _ => mul_nonneg (Sys.rank_nonneg _) (h.tilt_nonneg _ p), fun c n a l => by simpa using h.tilt_pieces n a c l p⟩

theorem raw (V : Sys Ω) (p : 0 ≤ Λ) : IsSuperadditive k F fun X => (X * V).raw k Λ :=
  ⟨fun _ => Sys.unnormalised_nonneg p, fun c _ _ l => Sys.mul_add_quot c p l _ _⟩

end IsSuperadditive

theorem raw_div_anti (p : 0 < ν) (l : ν ≤ ν') : X.raw k ν' / ν' ≤ X.raw k ν / ν := by
  have : X.raw k (ν' / ν * ν) ≤ ν' / ν * X.raw k ν := unnormalisedHull_mul_le p.le ((one_le_div p).2 l)
  rw [div_mul_cancel₀ _ p.ne'] at this
  rw [div_le_iff₀ (p.trans_le l)]
  linear_combination this

def Low (k F : SubField Ω) (G : Sys Ω → ℝ) (ν α : ℝ) : Prop := ∀ ⦃X⦄, In k F X → α * (X.raw k ν / ν) ≤ G X

theorem Low.mono (h : Low k F G ν α) (p : 0 < ν) (l : ν ≤ ν') (b : 0 ≤ β) (le : β ≤ α) : Low k F G ν' β := fun _ x =>
  (mul_le_mul le (raw_div_anti p l) (div_nonneg (Sys.unnormalised_nonneg (p.le.trans l)) (p.le.trans l)) (b.trans le)).trans (h x)

variable [Complete Ω]

theorem IsSuperadditive.layers (g : IsSuperadditive k F G) (le : k ≤ F) (y : In k F Y) (p : 0 < Λ) (d : 0 ≤ δ) {m : ℕ} (h : ∀ l < m, Low k F G (Λ / (l + 2)) ((m - l) * δ)) :
    δ * ∑ l ∈ range m, share k Λ Y l ≤ G Y := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a⟩ := in_sys.1 y
  obtain ⟨K, hK⟩ : ∃ K : ℕ → _, ∀ l : ℕ, IsMinimiser k (Λ / (l + 2)) N A (K l) := ⟨_, fun l => isMinimiser n (by positivity) A⟩
  have key : ∀ j ≤ m, ∃ C, k C ∧ C ≤ K j ∧ δ * (∑ l ∈ range j, share k Λ (sys N A) l + (m - j) * exc C A) ≤ G (sys C A) := by
    intro j hj
    induction j with
    | zero => exact ⟨⊥, Class.bot _, bot_le, by simpa [exc] using g.1 (in_sys.2 ⟨Class.bot _, a⟩)⟩
    | succ j ih =>
      obtain ⟨C, c, l, e⟩ := ih (by omega)
      refine ⟨K j, (hK j).mem, (hK (j + 1)).le_of_lt (hK j) (by gcongr; simp) le_rfl le_rfl, ?_⟩
      have x := h j hj (in_sys.2 ⟨(hK j).mem, Class.sup _ a (le c)⟩)
      rw [Sys.raw_sys_eq_unnormalisedHull, (hK j).unnormalisedHull_self (hK j).nonneg le_rfl le_sup_left, mul_div_cancel_left₀ _ (by positivity), Hulls.exc_sup_eq_sub_of_le l] at x
      have s : share k Λ (sys N A) j ≤ exc (K j) A := by
        rw [share, div_le_iff₀ (sub_pos.2 (div_add_two_lt_div_add_one_for_price p j)), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
        linarith [(hK j).tangent (Λ' := Λ / (j + 1)) (by positivity)]
      rw [sum_range_succ]; push_cast
      linear_combination e + x + δ * s + g.2 c (hK j).mem a l
  obtain ⟨C, c, l, e⟩ := key m le_rfl
  linear_combination e + g.2 c n a (l.trans (hK m).le) + g.1 (in_sys.2 ⟨n, Class.sup _ a (le c)⟩)

structure Fine (A ε η L : ℝ) : Prop where
  A0 : 0 ≤ A
  ε0 : 0 < ε
  ε1 : 0 < 1 - ε
  η0 : 0 < η
  small : η + A / ε * (η + η / ε) ≤ ε
  large : A / ε + ε ≤ L

theorem Fine.L0 (f : Fine A ε η L) : 0 < L := by obtain ⟨_, _, -, -, -, l⟩ := f; exact lt_of_lt_of_le (by positivity) l

theorem Fine.cuts (f : Fine A ε η L) (r : k.Rich) {h : Height k F} (v : V.Over k F) (e : h.Even V D (η * u) η) (u0 : 0 < u) (hi : ε * u ≤ D)
    (ν0 : 0 < ν) (x : In k F X) (r0 : 0 < X.rank) {m : ℕ} (le : m * ε ≤ A) : m * ε * (X.raw k ν / ν) ≤
      ε * (∑ l ∈ range m, share k (ν * ((1 - ε) * D / u) / ε) (X * V) l) / V.rank + X.rank * h.tilt X (L * u) / u + ε * X.rank := by
  have L0 := f.L0
  obtain ⟨A0, ε0, ε1, η0, small, large⟩ := f
  have D0 := (mul_pos ε0 u0).trans_le hi
  obtain ⟨N, K, rfl⟩ := X.exists_rep
  obtain ⟨n, a⟩ := in_sys.1 x
  obtain ⟨B, b, lB, -, eB⟩ := exists_tiltHt (Λ := L * u) (by positivity) (h.neutral n) (inf_le_left (b := h.emb K))
  rw [Sys.rank_sys] at r0 ⊢
  rw [h.excess_mul_tilt_eq_tiltHt n a (by positivity), ← eB]
  have e₁ : exc B (h.emb K) ≤ dist B (h.emb N ⊓ h.emb K) := (excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)
  have e₂ : exc (h.emb N) B ≤ exc N K + dist B (h.emb N ⊓ h.emb K) := (excess_triangle₄ _ (h.emb N ⊓ h.emb K) _).trans
    (add_le_add (by rw [Hulls.excess_self_inf₃, h.emb.exc_apply_apply (h.le n) a]) ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
  have d0 := dist_nonneg (x := B) (y := h.emb N ⊓ h.emb K)
  generalize dist B (h.emb N ⊓ h.emb K) = d at *
  have mv : Moved h D (η * u) η (sys N K) ((1 - ε) * D * ((ht B + η * u * (exc N K + d)) / ((1 - ε) * D)))
      (ε * D * ((d + (η + η / ε) * (exc N K + d)) / ε)) := by
    refine ⟨N, K, B, rfl, n, a, b, lB, by rw [mul_div_cancel₀ _ (by positivity)]; gcongr, ?_⟩
    rw [mul_right_comm ε, mul_div_cancel₀ _ ε0.ne']
    linear_combination D * e₁ + η * u * e₂ + η * (exc N K + d) * (le_div_iff₀' ε0).2 hi + D * η * d0
  have cuts := mv.cuts (Λ := ν * ((1 - ε) * D / u) / ε) r v e D0 (by positivity) η0.le (by positivity) ν0.le ε0.le ε1 m (by positivity)
  generalize ∑ l ∈ range m, share k (ν * ((1 - ε) * D / u) / ε) (sys N K * V) l = s at cuts ⊢
  have c : m * ε * ((sys N K).raw k ν / ν) ≤ ht B / u + η * (exc N K + d) + ε * s / V.rank + m * ε * ((d + (η + η / ε) * (exc N K + d)) / ε) := by
    exact le_of_eq_of_le (by field_simp) ((mul_le_mul_of_nonneg_left cuts (div_pos ε0 ν0).le).trans_eq (by field_simp; ring))
  rw [add_div, mul_right_comm L, mul_div_cancel_right₀ _ u0.ne']
  linear_combination c + (d + (η + η / ε) * (exc N K + d)) / ε * le + (exc N K + d) * small + d * large

theorem IsSuperadditive.step (g : IsSuperadditive k F G) (r : k.Rich) (f : Fine A ε η L) {h : Height k F} (v : V.Over k F) (e : h.Even V D (η * u) η)
    (u0 : 0 < u) (D0 : 0 < D) (ν0 : 0 < ν) (le : α ≤ A) (H : ∀ z, 0 ≤ z → Low k F G (ν * ((1 - ε) * D / u) * exp (1 - z)) (α - z)) :
    Low k F (fun X => G (X * V) / V.rank + X.rank * h.tilt X (L * u) / u + 4 * ε * X.rank) ν α := by
  have L0 := f.L0
  have ε0 := f.ε0; have ε1 := f.ε1
  have v0 := v.pos
  replace H {z β} (z0 : 0 < z) (b : 0 ≤ β) (l : β ≤ α - z) : Low k F G (ν * ((1 - ε) * D / u) / z) β := by
    refine (H z z0.le).mono (by positivity) ?_ b l
    rw [← neg_sub z, exp_neg, ← div_eq_mul_inv]; gcongr; linarith [add_one_le_exp (z - 1)]
  intro X x
  have xv := x.mul (in_of_over v)
  have r0 := X.rank_nonneg
  have w0 : 0 ≤ X.raw k ν / ν := div_nonneg (Sys.unnormalised_nonneg ν0.le) ν0.le
  have w1 : X.raw k ν / ν ≤ X.rank := (div_le_iff₀' ν0).2 (Sys.raw_le_mul_rank x.1 ν0.le)
  have t0 : 0 ≤ X.rank * h.tilt X (L * u) / u := ((IsSuperadditive.tilt h (by positivity)).div u0.le).1 x
  have g0 := div_nonneg (g.1 xv) v0.le
  beta_reduce
  obtain lo | lo := le_total α (2 * ε)
  · linear_combination X.raw k ν / ν * lo + 2 * ε * (w1 + r0) + t0 + g0
  obtain z | r0 := r0.eq_or_lt
  · rw [← z] at w1 ⊢; simpa [w1.antisymm w0] using g0
  obtain hi | hi := le_total D (ε * u)
  · have z : (1 - ε) * D / u ≤ ε := by rw [div_le_iff₀ u0]; linear_combination hi + ε * D0.le
    have b : 0 ≤ α - ε := by linarith
    have a := H (z := (1 - ε) * D / u) (by positivity) b (by linarith) xv
    rw [mul_div_cancel_right₀ _ (by positivity)] at a
    have : (α - ε) * (X.raw k ν / ν) ≤ G (X * V) / V.rank := by
      rw [le_div_iff₀ v0]; linear_combination a + (α - ε) / ν * Sys.unnormalizedHull_le_mul r x.1 v.1 ν0.le
    linear_combination this + ε * w1 + 3 * ε * r0.le + t0
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, m * ε ≤ α - 2 * ε ∧ α - 2 * ε ≤ (m + 1) * ε := ⟨⌊(α - 2 * ε) / ε⌋₊,
    (le_div_iff₀ ε0).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 lo) ε0.le)), (div_le_iff₀ ε0).1 (Nat.lt_floor_add_one _).le⟩
  have lay := g.layers (Λ := ν * ((1 - ε) * D / u) / ε) (m := m) h.le xv (by positivity) ε0.le fun l lt => by
    rw [div_div]; exact H (by positivity) (mul_nonneg (by simpa using lt.le) ε0.le) (by linarith)
  linear_combination f.cuts (m := m) r v e u0 hi ν0 x r0 (by linarith only [m₁, le, ε0]) + lay / V.rank + X.raw k ν / ν * m₂ + 3 * ε * w1

theorem steps {ι : Type} (s : Finset ι) (g : ∀ M, IsSuperadditive k F fun X => G (X * M)) (r : k.Rich) (f : Fine A ε η L)
    {h : ι → Height k F} {V : ι → Sys Ω} {D u : ι → ℝ} (v : ∀ i ∈ s, (V i).Over k F ∧ (h i).Even (V i) (D i) (η * u i) η ∧ 0 < u i ∧ 0 < D i)
    (o : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ X : Sys Ω, X.Over k F → (h i).tilt (X * V j) (L * u i) ≤ (h i).tilt X (L * u i) + ε * u i)
    (ν0 : 0 < ν) (le : α ≤ A) (H : ∀ z, 0 ≤ z → Low k F G (ν * (∏ i ∈ s, (1 - ε) * D i / u i) * exp (#s - z)) (α - z)) :
    Low k F (fun X => G (X * ∏ i ∈ s, V i) / (∏ i ∈ s, V i).rank + ∑ i ∈ s, X.rank * (h i).tilt X (L * u i) / u i +
      #s * (#s + 3) * ε * X.rank) ν α := by
  have ε0 := f.ε0; have ε1 := f.ε1; have L0 := f.L0
  induction s using Finset.cons_induction generalizing ν α with
  | empty => simpa using H 0 le_rfl
  | cons j s nj ih =>
  obtain ⟨⟨vj, e, u0, D0⟩, v⟩ := (forall_mem_cons ..).1 v
  have vs := Sys.Over.prod fun i m => (v i m).1
  have g' := (((g (∏ i ∈ s, V i)).div vs.pos.le).add (.sum fun i m => (IsSuperadditive.tilt (h i) (mul_pos L0 (v i m).2.2.1).le).div (v i m).2.2.1.le)).add
    (IsSuperadditive.rank.mul (c := #s * (#s + 3) * ε) (by positivity))
  have st := g'.step r f vj e u0 D0 ν0 le fun z z0 => ih v (fun i a j b => o i (by simp [a]) j (by simp [b])) (by positivity) (by linarith) fun w w0 => by
    convert H (z + w) (by positivity) using 1
    · rw [prod_cons, card_cons, show ((#s + 1 : ℕ) : ℝ) - (z + w) = 1 - z + (#s - w) by push_cast; ring, exp_add]; ring
    · ring
  refine fun X x => (st x).trans ?_
  have v0 := vj.pos
  have t : (∑ i ∈ s, (X * V j).rank * (h i).tilt (X * V j) (L * u i) / u i) / (V j).rank ≤
      ∑ i ∈ s, (X.rank * (h i).tilt X (L * u i) / u i + ε * X.rank) := by
    rw [sum_div]
    refine sum_le_sum fun i m => ?_
    obtain z | r0 := X.rank_nonneg.eq_or_lt
    · simp [← z]
    have := (v i m).2.2.1
    grw [Sys.rank_mul, o i (by simp [m]) j (by simp) (by rintro rfl; exact nj m) X ⟨x.1, x.2, r0⟩]
    apply le_of_eq; field_simp
  simp only [prod_cons, sum_cons, card_cons, ← mul_assoc X, Sys.rank_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at t ⊢
  push_cast
  linear_combination t + #s * (#s + 3) * ε * X.rank * mul_inv_cancel₀ v0.ne' + #s * ε * X.rank_nonneg

end
end Maass.Yomdin
