import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.SampledProduct
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

namespace RankTwoForms.Points.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter Topology ValuedField Lin.Sub
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) {L B : Samp K P} {x y c m μ θ : ℝ} {S : Set Site} {N M X : K.Sub Unit} {A A' : P → K.Sub Unit}

theorem mul_hullAt_le_excMod [HasLim A'] (n : On Sᶜ N) (o : On Sᶜ X) (a : ∀ z, On Sᶜ (A z)) (n' : On S M) (a' : ∀ z, On S (A' z)) (i : X ≤ N) (le : ∀ z, A z ≤ N)
    (l : ∀ z, exc N (A z) = x) (b : (sampledSystem₂ M A').RankLE w y) (t : 0 < θ) (p : 0 ≤ m) (x0 : 0 ≤ x) {J} (j : J ≤ M ⊓ N) : x * w.hullAt θ m (lat M) A' ≤
      excMod θ (M ⊓ X) J + m * (w.share (fun z => A' z ⊔ A z) J + y * (w.mass * x - w fun z => excMod θ X (A z))) := by
  have h := w.mul_hullAt_le_of_le a' a (Z := lat X) (N := lat N) x θ m (by within) (lat M)
  have e (z) : len (lat N) (lat X ⊔ vanish (lat N) A (fun _ => θ) z) / θ = x - excMod θ X (A z) := by
    have h := len_sup_eq (lat N) (lat X) (vanish (lat N) A (fun _ => θ) z) (by rw [sup_of_le_left (lat_le_lat_iff.2 i), vanish]; within)
    have k : len (lat X) (vanish (ball 0) A (fun _ => θ) z) = θ * exc _ _ := (Weight.dirac z).lenShare_eq_share θ (lat_le_ball X) A
    rw [sup_of_le_left (lat_le_lat_iff.2 i), len_congr_right (inf_vanish_lat (Y := lat X) (le_trans (lat_le_lat_iff.2 i) (lat_le_sub N)) (le z)), k, fibMod_lat, ← excMod_eq_excess _ _,
      show len (lat N) (vanish ..) = _ from len_target _ _ t.le, span_lat, l] at h
    rw [div_eq_iff t.ne']; linarith
  have e₁ : lat X • lat M = _ := lat_smul_lat
  have e₂ : lat N • lat M = _ := lat_smul_lat
  simp only [e, e₁, e₂, pow_unit, span_lat, l, sub_self, posPart_zero, zero_add] at h
  have bd := bdd_excMod θ (fun _ => X) A
  have h₁ : (w fun z => (x - excMod θ X (A z)) * exc M (A' z)) ≤ w fun z => y * (x - excMod θ X (A z)) + ((sampledSystem₂ M A').rank z - y)⁺ := w.mono fun z => by
    have : excMod θ X (A z) ≤ x := l z ▸ (reducedExcess_le_excess _ _).trans (by gcongr)
    have : x ≤ 1 := l z ▸ (excess_le_rk₂ ..).trans (by simpa using rk_le_card N)
    have : 0 ≤ excMod θ X (A z) := by rw [excMod_eq_excess _ _]; exact exc_nonneg ..
    rw [rank_sampledSystem]; nlinarith [le_posPart (exc M (A' z) - y), posPart_nonneg (exc M (A' z) - y)]
  rw [Weight.map_add, Weight.const_mul, Weight.map_sub, Weight.const, show (w fun z => ((sampledSystem₂ M A').rank z - y)⁺) = 0 from b] at h₁
  have y : lat (M ⊓ X) ≤ sub (M ⊓ N) := (lat_le_lat_iff.2 (inf_le_inf_left _ i)).trans (lat_le_sub _)
  rw [w.lenHull_congr fun z => (inf_vanish y (lat_le_sub _)).symm.trans (inf_vanish_lat y inf_le_left), w.lenHull_eq_hull θ m (lat_le_ball _), fibMod_lat,
    mul_div_cancel_left₀ _ t.ne'] at h
  have e (X Y : K.Sub Unit) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc]; linarith [rk_sup_add_inf X Y]
  have h₂ : (w fun z => excMod θ J (M ⊓ N ⊓ (A' z ⊔ A z))) ≤ w.share (fun z => A' z ⊔ A z) J :=
    w.mono (fun z => (reducedExcess_le_excess _ _).trans_eq (by simp only [e, ← inf_assoc J (M ⊓ N), inf_of_le_left j])) (bdd_excMod θ _ _)
  grw [w.hull_le m _ _ (redMod θ J), ← excMod_eq_excess _ _, ← w.mean_excMod θ, h₁, h₂] at h
  linarith

theorem le_hull_fibre [w.IsMean] (l : ∀ z, L.rank z = x) (b : B.HasRank w y) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (m0 : 0 ≤ m) (p : 0 ≤ μ) (h : ∀ θ > 0, c ≤ L.hullAt w θ μ) :
    m * y * (c - (L.map red).hull w μ) ≤ μ * ((L * B).hull w (2 * m) - m * x * y + 2 * x * (B.map red).deficit w m) := by
  have flat := ((RankGE.of_forall (w := w) fun z => (l z).ge).map red).mul_hull_le (B.map red) m0
  have depth (θ) (t : 0 < θ) := B.hull_fibre_le_hullAt w θ m
  rw [deficit, (b.map red).mean_eq, mul_comm L]
  rw [mul_comm (L.map red)] at flat
  generalize (B.map red).hull w m = H at flat depth
  obtain ⟨M, A', S, s, -, n', a', le', rfl⟩ := B.exists_off Set.countable_empty
  obtain ⟨N, A, T, t, d, n, a, le, rfl⟩ := L.exists_off s
  have := HasLim.of_on s a'; have := HasLim.of_on t a
  have ac (z) : On Sᶜ (A z) := On.compl (a z) d
  have nc : On Sᶜ N := On.compl n d
  have min := w.isMinimiser μ (red N) fun z => red (A z)
  obtain ⟨X, U, -, -, d', o, i, e⟩ := exists_lift_fresh (Y := lat N) t s (by sites) (w.on_minimiser μ (red.on n) fun z => red.on (a z)) (by simpa using min.le)
  have o : On Sᶜ X := On.compl o (by simp [d, d'])
  rw [lat_le_lat_iff] at i
  rw [← e] at min
  obtain ⟨J, j⟩ : ∃ J, w.IsMinimiser (2 * m) (M ⊓ N) (fun z => A' z ⊔ A z) J := ⟨_, w.isMinimiser ..⟩
  simp only [rank_sampledSystem, hullAt_sampled] at l h depth
  rw [map_sampled_of_le _ le, map_sampled_of_le _ le', sampledSystem_mul (red.on n') (fun z => red.on (a' z)) (red.on nc) fun z => red.on (ac z), hull_sampled ..] at flat
  rw [sampledSystem_mul n' a' nc ac, map_sampled_of_le _ le, hull_sampled .., hull_sampled .., ← min.eq, ← j.eq]
  have h := (w.forall_le_hullAt_iff le).1 h X i
  have h₁ := ge_of_tendsto ((tendsto_excMod_zero (M ⊓ X) J).add (((((w.tendsto_limShare A X).const_sub _).const_mul y).const_add _).const_mul m)) <|
    eventually_nhdsWithin_of_forall fun θ t => (mul_le_mul_of_nonneg_left (depth θ t) x0).trans (mul_hullAt_le_excMod w nc o ac n' a' i le l b.le t m0 x0 j.le)
  have h₂ : w.share (fun z => red (A' z) ⊔ red (A z)) (red J) ≤ w.share (fun z => A' z ⊔ A z) J := w.mono fun z => by
    dsimp only; rw [← red.map_sup_of_indep ⟨S, a' z, ac z⟩]; exact red.excess_spec_le ..
  have h₃ : w.share (fun z => red (A' z) ⊔ red (A z)) (red (M ⊓ X)) ≤ w fun z => y * exc (red X) (red (A z)) + ((sampledSystem₂ M A').rank z - y)⁺ := w.mono fun z => by
    dsimp only
    rw [red.map_inf_of_indep ⟨S, n', o⟩, excess_inf_sup_of_on_compl₂ (red.on n') (red.on (a' z)) (red.on o) (red.on (ac z)), ← rank_map _ red, map_sampled_of_le _ le', rank_sampledSystem]
    have : exc (red X) (red (A z)) ≤ 1 := (excess_le_rk₂ ..).trans (by simpa using rk_le_card X)
    nlinarith [le_posPart (exc (red M) (red (A' z)) - y), posPart_nonneg (exc (red M) (red (A' z)) - y), exc_nonneg (red X) (red (A z))]
  rw [Weight.map_add, Weight.const_mul, show (w fun z => ((sampledSystem₂ M A').rank z - y)⁺) = 0 from b.le, ← Weight.share] at h₃
  have sub {Y Z : K.Sub Unit} (l : Y ≤ Z) : exc (red Z) (red Y) = exc Z Y := by simp [exc, l, red.mono l]
  have h₄ : exc (red M ⊓ red N) (red (M ⊓ X) ⊔ red J) = exc (M ⊓ N) J - exc (red (M ⊓ X)) (red J) := by
    rw [← sub j.le, ← red.map_inf_of_indep ⟨S, n', nc⟩, exc, exc, exc, ← sup_assoc, sup_of_le_left (red.mono (inf_le_inf_left M i))]; ring
  grw [w.hull_le m _ _ (red (M ⊓ X) ⊔ red J), w.share_sup_le, h₂, h₃, h₄] at flat
  rw [show w.mass = 1 by simp] at h₁ ⊢
  rw [sub i]
  linear_combination m * y * h + μ * (h₁ + flat)

end RankTwoForms.Points.Pads
