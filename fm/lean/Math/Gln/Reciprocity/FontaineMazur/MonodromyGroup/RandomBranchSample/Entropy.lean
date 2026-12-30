import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.PolynomialGerms
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.ShortPolynomialDetermination

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A : ℝ → G.Sub} {σ ε : ℝ}

theorem Algebraic.exists_piece [IsThick 𝓠] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A) (hσ : 0 < σ) :
    ∃ t > (0 : ℝ), ∃ r > (0 : ℝ), ∀ η > (0 : ℝ), ∃ T' β T R : ℝ → G.Sub,
      Rational P atTop T' ∧ Tame P atTop β ∧ Rational P atTop T ∧ Rational P atTop R ∧ T' ≤ β ∧ β ≤ T ∧
      (∀ S : ℝ → G.Sub, Rational P atTop S → ∀ᶠ u in atTop,
        t * relVal (G.tensor.left (T u)) (S u) ≤ relVal (G.tensor.left (β u)) (S u) + η) ∧
      ∀ᶠ u in atTop, r - η ≤ val (T u) - val (T' u) ∧ val (β u) - val (T' u) ≤ (1 + σ) * t * r ∧
        relVal (G.tensor.left (β u) ⊓ G.tensor.right (A u)) (R u) ≤ σ * t * r ∧
        relVal (R u) (G.tensor.left (T' u)) ≤ (val (A u) + σ) * r := by
  obtain ⟨Λ', H, ⟨v⟩⟩ := exists_value G
  have lim := v.tendsto_val_atTop hA
  have le_one : val (v A) ≤ 1 := (CompleteMetricLattice.val_le_mass _).trans_eq H.dim_eq
  obtain small | large := lt_or_ge (val (v A)) σ
  · refine ⟨1, one_pos, 1, one_pos, fun η hη => ⟨_, _, _, _, .bot, .top, .top, .bot, fun _ => bot_le, le_rfl,
      fun S _ => .of_forall fun u => by linarith, (lim.eventually_le_const small).mono fun u h => ?_⟩⟩
    have top : val (⊤ : G.Sub) = 1 := G.dim_eq
    simp only [relVal, Tensor.val_inf, top, inf_bot_eq, bot_inf_eq, CompleteMetricLattice.val_bot]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [CompleteMetricLattice.val_nonneg (A u)]
  obtain ⟨k, F, _, -, b, hb, pieces⟩ := Entropy.exists_pieces (a := σ / 2) v base (hA.fine (F := (⊤ : Filter Unit)))
    ⟨by linarith, by linarith⟩ (.of_forall fun _ => lim.eventually_const_le (by linarith)) (half_pos hσ)
  obtain ⟨x, t, T', T, R, piece, size⟩ := pieces.exists
  have hy : Algebraic P atTop 𝓠 (Entropy.productOf (fun _ => A) x.2) := Entropy.algebraic_product fun _ => hA
  generalize Entropy.productOf (fun _ => A) x.2 = y at *
  have share := piece.lower.relVal_le piece.upper.mem
  rw [← InfHomClass.map_inf, Tensor.relVal_left, Tensor.relVal_left, H.dim_eq, mul_one, mul_one] at share
  have ht := piece.pos
  have hr : 0 < relVal T T' := pos_of_mul_pos_right (hb.trans_le (size.trans share)) (by positivity)
  have unit := mul_pos hσ (mul_pos ht hr)
  refine ⟨t, ht, _, hr, fun η hη => ?_⟩
  obtain ⟨T', (hT' : Rational P atTop T'), rfl⟩ := piece.mem_lower
  obtain ⟨T, (hT : Rational P atTop T), rfl⟩ := piece.mem_upper
  obtain ⟨R, (hR : Rational P atTop R), rfl⟩ := piece.mem
  have hβ := (hy.inf hT.of_rational).sup hT'.of_rational
  have eq := sup_eq_left.2 piece.le
  refine ⟨T', _, _, _, hT', hβ.tame, hT.sup hT', hR.sup hT'.left, fun _ => le_sup_right,
    fun _ => sup_le_sup_right inf_le_right _, fun S hS => ?_, .and ?_ (.and ?_ (.and ?_ ?_))⟩
  · refine (((v.tendsto_relVal_atTop (hT.sup hT').left hS).const_mul t).eventually_lt
      ((v.tendsto_relVal_atTop hβ.left hS.of_rational).add_const η) ?_).mono fun _ => le_of_lt
    simp only [v.map_left, v.map_sup, v.map_inf, eq]
    exact lt_add_of_le_of_pos ((piece.upper.le_relVal ⟨S, hS, rfl⟩).trans (relVal_mono (by simp) le_rfl)) hη
  · refine ((v.tendsto_val_atTop (hT.sup hT')).sub (v.tendsto_val_atTop hT')).eventually_const_le ?_
    rw [v.map_sup, ← relVal_eq_val_sup_sub]
    linarith
  · refine ((v.tendsto_val_atTop hβ).sub (v.tendsto_val_atTop hT')).eventually_le_const ?_
    rw [v.map_sup, v.map_inf, ← relVal_eq_val_sup_sub]
    linarith
  · refine (v.tendsto_relVal_atTop (hβ.left.inf hA.right) (hR.sup hT'.left).of_rational).eventually_le_const ?_
    simp only [v.map_left, v.map_right, v.map_sup, v.map_inf]
    rw [Tensor.left_sup_inf_right, relVal_sup_eq_of_le (inf_le_left.trans le_sup_right)]
    refine ((relVal_mono le_rfl le_sup_left).trans piece.holds).trans_lt ?_
    linarith [mul_le_mul_of_nonneg_left share hσ.le, mul_le_mul_of_nonneg_left (large.trans le_one) unit.le]
  · refine ((v.tendsto_relVal_atTop (hR.sup hT'.left) hT'.left).eventually_lt ((lim.add_const σ).mul_const _) ?_).mono
      fun _ => le_of_lt
    rw [v.map_sup, v.map_left, relVal_sup_eq_of_le le_rfl]
    refine lt_of_mul_lt_mul_left (piece.small.trans_lt ?_) ht.le
    linarith [mul_le_mul_of_nonneg_left share (hσ.le.trans large), mul_le_mul_of_nonneg_left le_one unit.le]

theorem Algebraic.exists_generator [IsThick 𝓠] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A) (hε : 0 < ε) :
    ∃ (y : ℝ → G.Sub) (n : ℕ), Algebraic P atTop 𝓠 y ∧ ∀ c : ℝ, ∃ B : ℝ → G.Sub, Built P y n B ∧
      ∀ᶠ u in atTop, dist (B u) (G.tensor.left (A (u + c))) ≤ ε := by
  obtain ⟨k, n, F, _, -, built⟩ := ((hA.fine (F := (⊤ : Filter ℝ))).shift id).exists_built base hε
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.1 built
  obtain ⟨i, hi⟩ := hq.exists
  exact ⟨_, n, Entropy.algebraic_product fun j => hA.shift (i j), fun c => h (eventually_top.1 hp c) hi⟩

end FontaineMazurTheory.Monodromy
