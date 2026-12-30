import Gln.GaussianModel.RankTwo.Points.Cuts.Chains
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Finset Equiv
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {N J Y : K.Sub Unit} {A B : P → K.Sub Unit} {d u v κ σ Λ ν γ : ℝ} {S T : Set Site}

namespace Weight

theorem IsMinimiser.slope_le (m : w.IsMinimiser u N A J) {a b : ℝ} (l : a ≤ b) (k : b ≤ u) :
    w.hull a N A + (b - a) * w.share A J ≤ w.hull b N A := w.le_hull fun X => by
  rcases le_total (w.share A J) (w.share A X) with h | h
  · nlinarith [w.hull_le a N A X]
  · nlinarith [w.hull_le a N A J, m.cost_minimiser_exc_add_share_le X]

end Weight

namespace Samp.SampledCutSharesBounded
variable [Complete K] {X V : Samp K P} (rank : ∀ z, V.rank z = v)
include rank

section
variable (size : V.size = 1) (cS : S.Countable) (cT : T.Countable) (n : On S X.source) (a : ∀ z, On S (X.kernel z)) (b : ∀ z, On T (V.kernel z))
  (k0 : 0 ≤ κ) (k1 : κ < 1) (s0 : 0 < σ)
include size cS cT n a b k0 k1 s0

theorem exists_le (h : w.CutSharesBoundedOff Y X.kernel V.kernel S T d (κ * σ)) (y : Y ≤ X.source) (u0 : 0 < u) :
    ∃ Z ≤ Y, (∀ s t, 0 ≤ s → s ≤ t → t ≤ u → (X * V).hull w s + (t - s) * (v * w.share X.kernel Z - σ) ≤ (X * V).hull w t) ∧
      w.CutSharesBoundedOff Z X.kernel V.kernel S T (d - (1 - κ) * ((rk Y - rk Z) / u)) (κ * σ) := by
  obtain ⟨i, l⟩ := exists_lt_nsmul (mul_pos (sub_pos.2 k1) s0) d
  induction i generalizing Y d with
  | zero => exact (h.nonneg.not_gt (by simpa using l)).elim
  | succ i ih =>
    obtain ⟨U, cU, oY⟩ := GaussianFoundations.exists_on Y
    obtain ⟨g, -, off⟩ := exists_perm_disjoint Set.countable_empty cT (cS.union cU) (by simp)
    have b' (z) : On (S ∪ U)ᶜ (perm g (V.kernel z)) := On.mono (On.image (b z) g) off.subset_compl_left
    have mul {Y} (o : On (S ∪ U) Y) : sampledSystem₂ Y X.kernel * V = sampledSystem₂ Y fun z => X.kernel z ⊔ perm g (V.kernel z) := by
      have := sampledSystem_mul o (fun z => On.mono (a z) Set.subset_union_left) (On _).top b'
      rwa [inf_top_eq, ← (perm g).map_top, sampled_perm, samp_top_kernel size] at this
    have whole : v * w.share X.kernel Y = w.share (fun z => X.kernel z ⊔ perm g (V.kernel z)) Y := by
      rw [← mean_rank_sampled, ← mean_rank_sampled, ← mul (On.mono oY Set.subset_union_right), rank_mul']; simp only [rank, Weight.mul_const]; ring
    obtain ⟨J, m⟩ : ∃ J, w.IsMinimiser u X.source (fun z => X.kernel z ⊔ perm g (V.kernel z)) J := ⟨_, w.isMinimiser_least u _ _⟩
    have removed := m.exc_le_mul_share y
    have step := h.step (Z := Y ⊓ J) inf_le_left (off.mono_left Set.subset_union_left) (by sites)
    have gain : w.share (fun z => X.kernel z ⊔ perm g (V.kernel z) ⊔ J) Y ≤ w fun z => exc Y (Y ⊓ J ⊔ (X.kernel z ⊔ perm g (V.kernel z))) :=
      w.share_mono (fun z => by order) le_rfl
    have split := (w.share_le_share _ le_sup_left).trans_eq (w.share_sup (fun z => X.kernel z ⊔ perm g (V.kernel z)) Y J)
    generalize w.share (fun z => X.kernel z ⊔ perm g (V.kernel z) ⊔ J) Y = r at *
    rcases le_total r σ with small | large
    · refine ⟨Y, le_rfl, fun s t s0 l k => ?_, by simpa using h⟩
      have t0 := s0.trans l
      have e := mul (On.mono n Set.subset_union_left)
      rw [sampled_source_kernel] at e; simp (disch := assumption) only [e, hull_sampled]; nlinarith [m.slope_le l k]
    obtain ⟨Z, z, s, t⟩ := ih (d := d - (1 - κ) * r) (step.mono (by nlinarith)) (inf_le_left.trans y) (by rw [succ_nsmul] at l; nlinarith)
    refine ⟨Z, z.trans inf_le_left, s, t.mono ?_⟩
    rw [excess_eq_rank_sub_rank_inf₂, ← div_le_iff₀' u0] at removed
    linear_combination mul_le_mul_of_nonneg_left removed (sub_pos.2 k1).le

theorem sum_le_off (h : w.CutSharesBoundedOff X.source X.kernel V.kernel S T d (κ * σ)) (l : 0 < Λ) {α : Type} [Fintype α] {p ν : α → ℝ} (p0 : ∀ j, 0 ≤ p j)
    (n0 : ∀ j, 0 ≤ ν j) {δ : ℝ} (d0 : 0 < δ) (hinge : ∀ u ≥ 0, (u + δ) * ∑ j, p j * (ν j - min u (ν j)) ≤ 1) :
    (1 - κ) * Λ * ∑ j, p j * ((X.hull w (Λ * v) / Λ - σ) * ν j - (X * V).hull w (ν j)) ≤ d := by
  let H u := (X * V).hull w u
  let q (Y : K.Sub Unit) := (X.hull w (Λ * v) - exc X.source Y) / Λ - σ
  have claim (i : ℕ) : ∀ u ≥ 0, (∀ j, ν j ≤ u + i * δ) → ∀ Y ≤ X.source, ∀ d, w.CutSharesBoundedOff Y X.kernel V.kernel S T d (κ * σ) →
      (1 - κ) * Λ * ∑ j, p j * (q Y * (ν j - min u (ν j)) - (H (ν j) - H (min u (ν j)))) ≤ d := by
    induction i with
    | zero => exact fun u _ k Y _ d h => by simpa [show ∀ j, ν j ≤ u by simpa using k] using h.nonneg
    | succ i ih =>
      intro u u0 k Y y d h
      have pos : 0 < u + δ := by positivity
      obtain ⟨Z, z, s, t⟩ := exists_le rank size cS cT n a b k0 k1 s0 h y pos
      have next := ih (u + δ) pos.le (fun j => by have := k j; push_cast at this; linarith) Z (z.trans y) _ t
      have stop : q Z ≤ v * w.share X.kernel Z - σ :=
        sub_le_sub_right ((div_le_iff₀ l).2 (by unfold hull; linarith [w.hull_le (Λ * v) X.source X.kernel Z])) _
      have e : q Y = q Z + (rk Y - rk Z) / Λ := by simp only [q, excess_of_ge₂ y, excess_of_ge₂ (z.trans y)]; ring
      have z := sub_nonneg.2 (rk_mono z)
      have : ∑ j, p j * (q Y * (ν j - min u (ν j)) - (H (ν j) - H (min u (ν j)))) ≤
          ∑ j, p j * (q Z * (ν j - min (u + δ) (ν j)) - (H (ν j) - H (min (u + δ) (ν j)))) + (rk Y - rk Z) / Λ * (1 / (u + δ)) := by
        grw [← (le_div_iff₀' pos).2 (hinge u u0), mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have o : min u (ν j) ≤ min (u + δ) (ν j) := by gcongr; linarith
        rw [e]; linear_combination mul_le_mul_of_nonneg_left
          (add_le_add (s _ _ (le_min u0 (n0 j)) o (min_le_left ..)) (mul_le_mul_of_nonneg_left stop (sub_nonneg.2 o))) (p0 j)
      have k1 := sub_pos.2 k1
      grw [this, mul_add, next]; apply le_of_eq; field_simp; ring
  obtain ⟨i, k⟩ := (Filter.eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const d0).eventually_ge_atTop (ν j)).exists
  simpa only [q, excess_self₃, sub_zero, min_eq_left (n0 _), show H 0 = 0 from w.hull_zero ..] using claim i 0 le_rfl (by simpa using k) _ le_rfl d h

end

theorem sum_le (h : X.SampledCutSharesBounded w V d (κ ^ 2)) (k0 : 0 < κ) (k1 : κ < 1) (l : 0 < Λ) (pos : 0 < w (X * V).rank)
    (low : (1 - κ) * Λ * w X.rank ≤ X.hull w Λ) {α : Type} [Fintype α] {p ν : α → ℝ} (p0 : ∀ j, 0 ≤ p j) (n0 : ∀ j, 0 ≤ ν j) {δ : ℝ} (d0 : 0 < δ)
    (hinge : ∀ u ≥ 0, (u + δ) * ∑ j, p j * (ν j - min u (ν j)) ≤ 1) :
    (1 - κ) * Λ * ∑ j, p j * ((1 - 2 * κ) * ν j - (X * V).hull w (ν j) / w (X * V).rank) ≤ d := by
  have e : w (X * V).rank = w X.rank * v := by simp [rank_mul', rank]
  have v0 : 0 < v := pos_of_mul_pos_right (e ▸ pos) (w.share_nonneg ..)
  have x0 : 0 < w X.rank := pos_of_mul_pos_left (e ▸ pos) v0.le
  obtain ⟨S, T, s, t, n, a, b, k⟩ := h.2.exists_on X.source
  rw [sq, mul_assoc] at k
  have main := sum_le_off rank h.1 s t n a b k0.le k1 (by positivity) k (div_pos l v0) p0 n0 d0 hinge
  rw [div_mul_cancel₀ _ v0.ne'] at main
  refine le_of_mul_le_mul_right (le_trans ?_ main) x0
  simp only [mul_sum, sum_mul]; refine sum_le_sum fun j _ => ?_
  have := p0 j; have := n0 j; have := sub_pos.2 k1
  grw [← low, e]; apply le_of_eq; field_simp; ring

theorem yomdin (h : X.SampledCutSharesBounded w V d (γ ^ 4)) (low : (1 - γ ^ 2) * (d * ν) * w X.rank ≤ X.hull w (d * ν))
    (high : (X * V).hull w (2 * ν) ≤ (1 + γ ^ 2) * ν * w (X * V).rank)
    (g : 0 < γ := by positivity) (d0 : 0 < d := by positivity) (n0 : 0 < ν := by positivity) :
    (1 - 8 * γ) * ν * w (X * V).rank ≤ (X * V).hull w ν := by
  have h0 : 0 ≤ (X * V).hull w ν := w.hull_nonneg ..
  obtain e | pos := (show 0 ≤ w (X * V).rank from w.share_nonneg ..).eq_or_lt
  · rwa [← e, mul_zero]
  obtain large | small := le_or_gt 1 (8 * γ)
  · nlinarith [mul_pos n0 pos]
  have g2 : γ ^ 2 ≤ γ / 8 := by nlinarith
  have main := sum_le rank (κ := γ ^ 2) (by rwa [← pow_mul]) (by positivity) (by linarith) (mul_pos d0 n0) pos low
    (p := ![1 / ((1 + γ ^ 2) * ν ^ 2), γ / ((1 + γ ^ 2) * ν ^ 2)]) (ν := ![2 * ν, ν]) (δ := γ ^ 2 * ν / 4)
    (Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩) (by simp [n0.le]) (by positivity) fun u u0 => by
      simp only [Fin.sum_univ_two, Matrix.cons_val]; field_simp; rw [mul_comm ν 2]
      obtain a | a := le_total u ν
      · rw [min_eq_left a, min_eq_left (by linarith)]
        have : 2 * ν - u + γ * (ν - u) ≤ 3 * ν := by nlinarith
        nlinarith [sq_nonneg (2 * (ν - u) - γ * ν), mul_nonneg g.le (sq_nonneg (ν - u)), mul_le_mul_of_nonneg_left this (show 0 ≤ γ ^ 2 * ν by positivity)]
      obtain b | b := le_total u (2 * ν)
      · rw [min_eq_right a, min_eq_left b]; nlinarith [sq_nonneg (ν - u), sq_nonneg (γ * ν), show 0 ≤ γ ^ 2 * ν * u by positivity]
      · rw [min_eq_right a, min_eq_right b]; simp only [sub_self, mul_zero, add_zero]; positivity
  rw [← div_le_iff₀ pos] at high; rw [← le_div_iff₀ pos]
  have k : 0 < 1 - γ ^ 2 := by linarith
  simp only [Fin.sum_univ_two, Matrix.cons_val] at main
  by_contra! lt
  grw [high, lt.le] at main
  field_simp at main
  nlinarith [sq_pos_of_pos g, pow_pos g 5]

theorem le_hull (h : X.SampledCutSharesBounded w V d (γ ^ 2)) (low : (1 - γ) * Λ * w X.rank ≤ X.hull w Λ) (price : d * ν ≤ γ * Λ)
    (g : 0 < γ := by positivity) (l : 0 < Λ := by positivity) (n0 : 0 < ν := by positivity) :
    (1 - 4 * γ) * ν * w (X * V).rank ≤ (X * V).hull w ν := by
  have h0 : 0 ≤ (X * V).hull w ν := w.hull_nonneg ..
  obtain e | pos := (show 0 ≤ w (X * V).rank from w.share_nonneg ..).eq_or_lt
  · rwa [← e, mul_zero]
  obtain large | small := le_or_gt 1 (4 * γ)
  · nlinarith [mul_pos n0 pos]
  have main := sum_le rank h g (by linarith) l pos low (α := Unit) (p := fun _ => 1 / ν ^ 2) (ν := fun _ => ν) (fun _ => by positivity)
    (fun _ => n0.le) n0 fun u u0 => by
      rw [Fintype.sum_unique]; field_simp; rcases min_cases u ν with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
  have k : 0 < 1 - γ := by linarith
  rw [← le_div_iff₀ pos]; by_contra! lt
  grw [Fintype.sum_unique, lt.le, (le_div_iff₀ n0).2 price] at main
  field_simp at main; nlinarith

end Samp.SampledCutSharesBounded
end RankTwoForms
