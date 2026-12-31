import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Coprime
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.CoprimeDivisors
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.ExactRoofs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.CoprimeIdeal
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Roof.Rescaling

namespace RankTwoForms.Hybrid.Origins₃.Small
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology BallRoof
variable {A L : Multi} {n : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}
  (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem ball_mul_box (z : (A.gen n).Hom L) (t : ℝ) :
    (z.ns (O.ball u s B)).cyc * (z.ns ((A.diag _).ns (t • ∑ i ∈ s ×ˢ .univ, NS.ruling (A.scaled u n) i))).cyc = 0 := by
  rw [Finset.sum_product, map_smul, map_smul, map_sum, map_sum, NS.coe_smul, NS.coe_sum, mul_smul_comm, Finset.mul_sum, Finset.sum_eq_zero, smul_zero]
  exact fun j m => by simpa only [pullback_rulings pos, Pi.one_apply, one_smul] using h.ball_mul_pullback ne pos top z m ((A.S j).nef_rulings zero_le_one)

theorem ball_mul_ideal (z : (A.gen n).Hom L) {X} (x : IsIdeal (A.scaled u n) X)
    (e : (NS.cls (A.scaled u n) fun i => (X i).whole) = t • ∑ i ∈ s ×ˢ .univ, NS.ruling (A.scaled u n) i) :
    (z.ns (O.ball u s B)).cyc * (z.ns ((A.diag _).ns (NS.cls (A.scaled u n) fun i => (X i).sub))).cyc = 0 := by
  have c {A L : Multi} (f : A.Hom L) (u) : Carries (A.scaled u n) (L.scaled u n) (MultiSurfaceFunctions.map n f.emb) f.ns := by
    refine ⟨rfl, fun _ C (m : (A.var n).const C) => show (L.var n).const _ from ?_, (f.arrow u n).rational, f.numericalMap_cls⟩
    rw [var_const] at m ⊢
    obtain ⟨C, -, rfl⟩ := m
    exact ⟨_, trivial, (MultiSurfaceFunctions.map_const ..).symm⟩
  have J := h.isIdeal_hamming₃ ne pos top one_pos
  have y := (c (A.diag (Fun.tuples n)) u).isIdeal x
  have w {X} (x : (A.scaled u n).Rational X) := (congrArg z.ns ((c (A.diag (Fun.tuples n)) u).cls x)).trans ((c z u).cls ((c _ u).rational x))
  have := divisor_mul_cls ((c z u).isIdeal J) ((c z u).isIdeal y)
  simp only [SitedFieldEmbedding.whole_subsystemMap, SitedFieldEmbedding.sub_subsystemMap] at this
  rw [(c z u).divisor J.toIsPart, h.divisor_hamming₂ ne pos top one_pos, Nat.cast_one, one_smul, ← w x.whole, ← w x.sub, e] at this
  refine this (h.ball_mul_box ne pos top z t) ?_
  filter_upwards [rescale_ideal (𝓕 := A.scaled u n) x, slow_pos, slow_unit pos top, BallRoof.divisor_pow₃ pos top h ne one_pos, up_cls pos x.whole, up_ruling A n pos]
    with k ⟨x', _⟩ p ⟨pos', top'⟩ ⟨K, d⟩ ⟨_, w⟩ r
  rw [Varieties.scale_scale _ pos p] at x' ⊢
  rw [e, map_smul, map_sum, Finset.sum_congr rfl fun i _ => r i] at w
  have o := h.coprime_of_mul ne pos' top' one_pos x' (.trans (by simp only [SubsystemClass.whole_pow]) w)
    (fun j m i => by rw [map_smul, (NS.Along.rulings _ _).zero _ (by simpa), smul_zero]) (by simpa only [Hom.numericalMap_id] using h.ball_mul_box ne pos' top' (Multi.id _) t)
  have y' := ((c (A.diag (Fun.tuples n)) _).isIdeal x').toIsPart
  have l := localShare_anti K (h.isIdeal_hamming₃ ne pos' top' one_pos) (.of_forall fun i => by simpa using hamming_pow_le₂ O s B (u i) (k i)) y'
  rw [localShare, localShare, o, d, sub_le_sub_iff_left] at l
  have := (c z _).divisor (K.toIsPart.add y')
  rw [l.antisymm (divisor_nonneg (K.toIsPart.add y')), map_zero] at this
  simpa only [Pi.add_def, SitedFieldEmbedding.subsystemMap_add, map_pow] using this.le

theorem ball_mul (z : (A.gen n).Hom L) (x : ξ.Nef) (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0) :
    (z.ns (O.ball u s B) : Cyc (L.scaled u n)) * (z.ns ((A.diag _).ns ξ) : Cyc (L.scaled u n)) = 0 := Cyc.ext_pow fun ρ _ m => by
  obtain ⟨t, r⟩ := frequently_box_roof_of_nef pos x o ne
  obtain ⟨k, ⟨X, x, w, e⟩, p, v, a, b, c, d, f⟩ := (r.and_eventually <| slow_pos.and <| (slow_unit pos top).and <| (up_ball₃ pos top h ne).and <|
    (eventually_up_neronSeveri pos z (O.ball u s B)).and <| (eventually_up_neronSeveri pos z ((A.diag _).ns ξ)).and <| (eventually_up_neronSeveri pos (A.diag (Fun.tuples n)) ξ).and <|
    NS.deg_rescale (z.ns (O.ball u s B)) (z.ns ((A.diag _).ns ξ)) ρ m).exists
  have := h.ball_mul_ideal ne v.1 v.2 z x w
  rw [e, ← a, ← b, ← d, ← c] at this
  rw [Varieties.scale_scale _ pos p, this] at f
  simpa using f.symm

end RankTwoForms.Hybrid.Origins₃.Small
