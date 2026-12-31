import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.FrobeniusDense
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.SelfTwists
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean

namespace LanglandsGroupTheory.RankThree
open Filter Topology Finset MeasureTheory ComplexConjugate SteinbergRankThree.Analysis SteinbergRankThree.Full SteinbergRankThree.Full.Cases
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)
open Automorphic.Curve (Schur char_induction)

theorem mean_le {g : ℕ → ℝ} {m n} (h : Density g n) (pos : ∀ p, 0 ≤ g p) (k : HasMean (fun v : Place ℚ => g (pnorm v)) m) : m ≤ n := by
  by_contra! l
  obtain ⟨r, l, l'⟩ := exists_between l
  obtain ⟨δ, d, lt⟩ := (((Real.continuous_exp.tendsto 0).mul_const n).eventually_lt_const (u := r) (by simpa)).exists_gt
  have t : Tendsto (fun x => 1 + δ / Real.log x) atTop (𝓝[>] 1) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (Real.tendsto_log_atTop.const_div_atTop δ).const_add 1, (Real.tendsto_log_atTop.eventually_gt_atTop 0).mono (by simp [d])⟩
  have e := half_pos (sub_pos.2 l')
  obtain ⟨x, a, ⟨b, s, c⟩, one, big⟩ := ((k.loglog e).and <| (t.eventually <| ((h.3.const_mul (Real.exp δ)).eventually_lt_const lt).and <|
    eventually_mem_nhdsWithin.and (AutomorphicGLn.Converse.Rational.tendsto_log_pole.eventually_gt_atTop 0)).and <| (eventually_gt_atTop 1).and <|
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop e).eventually_gt_atTop (-r * Real.log δ)).exists
  have log := Real.log_pos one
  rw [add_sub_cancel_left, one_div_div, Real.log_div log.ne' d.ne'] at b c
  rw [← mul_div_assoc, div_lt_iff₀ c, ← tsum_mul_left] at b
  have := ((h.1 _ s).mul_left (Real.exp δ)).sum_le_tsum ((primes ℚ x).map Rat.HeightOneSpectrum.primesEquiv.toEmbedding) fun p _ => by
    have := pos p; positivity
  rw [sum_map] at this
  rw [Function.comp] at big
  refine absurd (this.trans' (sum_le_sum (f := fun v => g (pnorm v) / pnorm v) fun v m => ?_)) (by linarith [neg_le_of_abs_le a])
  have p := Automorphic.pnorm_pos v
  rw [Equiv.coe_toEmbedding, ← GaussianFoundations.Theta.pnorm_rat, neg_add, Real.rpow_add p, Real.rpow_neg_one, Real.rpow_neg p.le]
  have le : (pnorm v : ℝ) ^ (δ / Real.log x) ≤ Real.exp δ := by
    grw [Automorphic.mem_primes.1 m]; rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ log.ne']
  have := pos (pnorm v)
  grw [← le]; exact le_of_eq (by field_simp)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (W : Motivic G) {d : ℕ} {f : G → ℂ} {Q : RationalCuspForms}
  {F : AllForms} {π : Q.Form}

open SteinbergRankThree.Analysis.Image in
theorem hasMean_of_mean {m} (c : IsChar d f) : Input.Mean f m → HasMean (fun v : Place ℚ => f (W.frob (pnorm v))) m := fun ⟨_, s, a, g, one, h⟩ => by
  obtain ⟨e, k, same⟩ := char_extend c
  refine (hasMean_char W.toWeil k).of_eq (fun v => by rw [same, W.Fr_eq]) ?_
  have cont := k.continuous
  have all : (fun y => ∑ i ∈ s, a i * e (bohr (g i) * y)) = fun _ => m :=
    dense_bohr.equalizer (by fun_prop) continuous_const (funext fun y => by simpa only [Function.comp, ← map_mul, same, one_mul] using h 1 y)
  have := congr(∫ y, $all y ∂haar G)
  rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at this
  simpa [integral_const_mul, integral_mul_left_eq_self, ← sum_mul, one] using this

theorem hasMean_of_schur {ρ : G →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = star (ρ g)) (s : Schur ρ) :
    HasMean (fun v : Place ℚ => ‖(ρ (W.frob (pnorm v))).trace‖ ^ 2) 1 := by
  obtain ⟨V, mem, h⟩ := Input.mean_mul u u
  obtain rfl : ℂ ∙ 1 = V := le_antisymm (by simp [mem, ← map_mul]) fun M m => Submodule.mem_span_singleton.2 <|
    (s M fun g => by simpa [mul_assoc, ← map_mul] using! congr($((mem M).1 m g) * ρ g).symm).imp fun _ => .symm
  have k := isChar_of_inv ρ c u
  exact (hasMean_of_mean W (k.mul k.star) h).re.of_eq (by simp [Complex.mul_conj, Complex.sq_norm])
    (by rw [finrank_span_singleton one_ne_zero]; simp)

omit [OpensMeasurableSpace G] in
theorem card_le_one (H : Q.RationalCuspFormHypotheses) (c : IsChar d f) (one : HasMean (fun v : Place ℚ => ‖f (W.frob (pnorm v))‖ ^ 2) 1) {l : Multiset Q.Form}
    (e : ∀ᶠ p in large, (∀ z ∈ Q.params l p, ‖z‖ ≤ 1) ∧ (Q.params l p).sum = f (W.frob p)) : l.card ≤ 1 := by
  obtain ⟨m, le, t⟩ := AutomorphicGLn.Converse.Rational.tendsto_meanSquare H l (large_iff.1 (e.mono fun _ h => h.1))
  have bound g : ‖f g‖ ^ 2 ≤ d ^ 2 := by grw [c.norm_le]
  have h : Density (fun p => ‖(Q.params l p).sum‖ ^ 2) m := ⟨fun s l => .of_norm_bounded_eventually ((Density.const (d ^ 2)).1 s l) <|
    (eventually_map.1 e).mono fun p e => by dsimp only; grw [Real.norm_of_nonneg (by positivity), e.2, bound],
      bounded_term fun p => ‖(Q.params l p).sum‖ ^ 2, t⟩
  have := mean_le (g := fun p => d ^ 2 - ‖f (W.frob p)‖ ^ 2) (((Density.const (d ^ 2)).add (h.smul (-1))).congr (e.mono fun p e => by rw [e.2]; ring))
    (fun _ => sub_nonneg.2 (bound _)) ((hasMean_const _).sub one)
  exact le.trans (Nat.cast_le_one.1 (by linarith : (m : ℝ) ≤ 1))

theorem orthogonal_of_not [IsTopologicalGroup G] (K : AllSatisfyClassicalTheorems Q F) (tame : Tame (Q.α π))
    (no : ∀ {d f}, IsChar d f → ¬∀ᶠ p in large, ∀ j : ℕ, f (W.frob p ^ j) = ((Q.α π p).map (· ^ j)).sum) (c : IsChar d f) :
    Density (fun p => ((Q.α π p).sum * conj (f (W.frob p))).re) 0 := by
  refine char_induction (P := fun _ f => Density (fun p => ((Q.α π p).sum * conj (f (W.frob p))).re) 0) c (by simpa using Density.const 0)
    (fun _ _ a b => (a.add b).of_eq (by simp only [Pi.add_apply, map_add, mul_add, Complex.add_re, implies_true]) (add_zero _)) fun ρ c u s => ?_
  have k := isChar_of_inv ρ c u
  obtain ⟨l, -, roots⟩ := W.exists_sum K k
  replace roots := large_iff.2 roots
  have e : ∀ᶠ p in large, (∀ z ∈ Q.params l p, ‖z‖ ≤ 1) ∧ (Q.params l p).sum = (ρ (W.frob p)).trace :=
    roots.mono fun p e => ⟨fun z m => (e.1 z m).le, by simpa using (e.2 1).symm⟩
  refine (orthogonal_sum K.1 tame (fun m => no k ?_) (e.mono fun _ h => h.1)).congr (e.mono fun p e => by rw [e.2])
  obtain ⟨l, rfl⟩ := Multiset.exists_cons_of_mem m
  obtain rfl : l = 0 := by simpa using card_le_one W K.1 k (hasMean_of_schur W c u s) e
  exact roots.mono fun p e => by simpa only [AutomorphicGLn.Converse.Rational.params_cons, AutomorphicGLn.Converse.Rational.params_zero, add_zero] using e.2

end LanglandsGroupTheory.RankThree
