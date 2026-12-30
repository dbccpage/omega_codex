import Gln.Motives.AbelianVarieties.Weights.LFunction.AnalyticContinuation
import Gln.Motives.AbelianVarieties.Weights.NumberField.Main
import Gln.Motives.AbelianVarieties.Weights.Purity.Defs
import Gln.Motives.AbelianVarieties.Weights.Representation.Semisimple

noncomputable section
namespace Weights.LFunction
open Weights.Statement Filter Topology Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {d W : ℕ}
  {Q : Place K → M[X]} {ρ : Reps ℓ K M d} {S : Finset (Place K)}

theorem eventually_outside {ι : Type} {P : ι → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ S : Finset ι in atTop, ∀ v ∉ S, P v :=
  (eventually_ge_atTop (eventually_cofinite.1 h).toFinset).mono fun _ sub _ hv =>
    not_not.1 fun n => hv (sub (by simpa))

theorem card_rootsIn (h : IsSystem Q ρ) (e : M →+* ℂ) : ∀ᶠ v in cofinite, (rootsIn e (Q v)).card = d :=
  (Field.eventually_monic h).mono fun v hv => by rw [rootsIn, IsAlgClosed.card_roots_eq_natDegree, natDegree_map, hv.2]

theorem bounded (h : IsSystem Q ρ) (hw : HasWeight Q S W) (e : M →+* ℂ) : Bounded (fun v => rootsIn e (Q v)) S (W / 2) :=
  ⟨⟨d, (card_rootsIn h e).mono fun _ => le_of_eq⟩, fun v hv α hα => (hw v hv e α hα).le⟩

theorem lFunctionTheorem (H : PrimeSumTheorem ℓ) : LFunctionZeroFreeHalfPlane ℓ := by
  intro K M _ _ _ _ d w Q ρ S h hw
  obtain ⟨m, hm, sum⟩ := H K M d w Q ρ S h hw
  refine ⟨m, hm, fun e => ⟨sum e, ?_⟩⟩
  obtain ⟨C, hC⟩ := sum e
  obtain ⟨F, dF, hF⟩ := (bounded h hw e).continues hC
  exact ⟨F, fun z hz => dF z (by linarith), fun z hz => by simpa using hF z hz⟩

theorem continues_rankin (H : TraceSumTheorem ℓ) (h : IsSystem Q ρ) (hw : HasWeight Q ∅ W) (e : M →+* ℂ) :
    ∃ m : ℕ, (∀ ι, multiplicityOf ((ρ ι).linHom (ρ ι)) (1 : NumberFieldGaloisGroup K →* PadicAlgCl ℓ) = m) ∧
      ∀ S, Continues (rankin (fun v => rootsIn e (Q v)) fun v => rootsIn e (Q v)) S W (W + 1 / 2) m := by
  classical
  obtain ⟨Q', ρ', S', h', hw', conj, mat⟩ := Field.exists_conj h hw
  have T := (Field.hasTraces_system h hw).tprod (Field.hasTraces_system h' hw')
  obtain ⟨m, hm, sum⟩ := H K M (W + W) _ _ _ T.galois T.trace T.small
  refine ⟨m, fun ι => ?_, fun S => ?_⟩
  · rw [hm ι, ite_eq_left (Even.add_self W), show (W + W) / 2 = W by omega,
      ← Rep.multiplicityOf_twist (τ := (ρ ι).tprod (ρ' ι)) (Rep.χHom ℓ W) fun g => ?_]
    · simp
    have tr (f : Module.End (PadicAlgCl ℓ) (Fin d → PadicAlgCl ℓ)) : LinearMap.trace _ _ f = f.toMatrix'.trace :=
      LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _) f
    have : (ρ' ι).character g = χPow ℓ W g * (ρ ι).character g⁻¹ := by
      simp only [Representation.character, tr, mat, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
    rw [Representation.char_tensor, Representation.char_linHom, Pi.mul_apply, this, Rep.coe_χHom]
    ring
  obtain ⟨C, hC⟩ := sum e
  have b := bounded (S := S) h (fun v _ => hw v (by simp)) e
  have b2 := b.rankin b
  rw [add_halves] at b2
  rw [Nat.cast_add, add_self_div_two] at hC
  refine b2.continues' ?_ hC
  filter_upwards [Field.eventually_monic h, S'.eventually_cofinite_notMem] with v hv hS
  have := congrArg nextCoeff (conj v hS e)
  have s := (IsAlgClosed.splits ((Q v).map e)).nextCoeff_eq_neg_sum_roots_of_monic (hv.1.map e)
  simp only [nextCoeff_map_eq] at this s
  simp [sum_rankin, rootsIn, this, s]

theorem cuspFormTheorem (H : TraceSumTheorem ℓ) (H' : PrimeSumTheorem ℓ) (D : Purity.WeightDecomposition ℓ) :
    CuspFormTheorem ℓ := by
  classical
  intro K M _ _ _ _ d w Q ρ e Λ hd h cusp
  obtain ⟨dim, τ, sys, pure, ev⟩ := D K M d Q ρ h
  obtain ⟨n, -, hn, prod, -, tr⟩ := ev.exists
  obtain ⟨W, hW, top⟩ := Finset.exists_max_image ((Finset.range n).filter (dim · ≠ 0)) id (by
    obtain ⟨i, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ hd.ne')
    exact ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hW
  set r := fun v => rootsIn e (Q v) with hr
  let p (i v) := rootsIn e (Purity.part Q i v)
  let u (v) := ∑ i ∈ (Finset.range n).erase W, p i v
  have size {i v α} (hα : α ∈ p i v) : ‖α‖ = (ResidueFieldSize v : ℝ) ^ (i / 2 : ℝ) := pure i v (by simp) e α hα
  have cards : ∀ᶠ v in cofinite, ∀ i ∈ Finset.range n, (p i v).card = dim i :=
    (Finset.range n).eventually_all.2 fun i _ => card_rootsIn (sys i) e
  have split : ∀ᶠ v in cofinite, r v = ∑ i ∈ Finset.range n, p i v := by
    filter_upwards [prod, Field.eventually_monic h] with v hv mon
    have ne := (mon.1.map e).ne_zero
    simp only [hr, p, rootsIn]
    rw [hv, Polynomial.map_prod] at ne ⊢
    exact roots_prod _ _ ne
  have split' : ∀ᶠ v in cofinite, r v = p W v + u v :=
    split.mono fun v hv => hv.trans (Finset.add_sum_erase _ (p · v) hW.1).symm
  have low : ∀ᶠ v in cofinite, ∀ α ∈ u v, ‖α‖ ≤ (ResidueFieldSize v : ℝ) ^ ((W - 1) / 2 : ℝ) := by
    filter_upwards [cards] with v hv α hα
    obtain ⟨i, hi, hα⟩ := Multiset.mem_sum.1 hα
    rw [Finset.mem_erase] at hi
    have lt : i < W := lt_of_le_of_ne (top i (Finset.mem_filter.2
      ⟨hi.2, hv i hi.2 ▸ (Multiset.card_pos_iff_exists_mem.2 ⟨α, hα⟩).ne'⟩)) hi.1
    have : (i : ℝ) + 1 ≤ W := mod_cast lt
    exact (size hα).trans_le (Real.rpow_le_rpow_of_exponent_le (one_lt_placeNorm₅ v).le (by linarith))
  have all : ∀ᶠ v in cofinite, ∀ α ∈ r v, ‖α‖ ≤ (ResidueFieldSize v : ℝ) ^ (W / 2 : ℝ) := by
    filter_upwards [split', low] with v h1 h2 α hα
    rcases Multiset.mem_add.1 (h1 ▸ hα) with hα | hα
    · exact (size hα).le
    · exact (h2 α hα).trans (Real.rpow_le_rpow_of_exponent_le (one_lt_placeNorm₅ v).le (by linarith))
  have card : ∀ᶠ v in cofinite, (r v).card = d := card_rootsIn h e
  have br : ∀ᶠ S in atTop, Bounded r S (W / 2) :=
    (eventually_outside all).mono fun S hS => ⟨⟨d, card.mono fun _ => le_of_eq⟩, hS⟩
  obtain ⟨m, hm, cont⟩ := continues_rankin H (sys W) (pure W) e
  have m1 : 1 ≤ m := by
    have : NeZero (dim W) := ⟨hW.2⟩
    rw [← hm (IsAlgClosed.lift (R := ℚ) (S := M) (M := PadicAlgCl ℓ)).toRingHom]
    exact Rep.one_le_multiplicityOf_linHom _
  obtain ⟨S₀, R, x, c, dR, eu, -, res⟩ := cusp.rankinSelberg
  obtain ⟨S, sub, b, sp, lo⟩ := ((eventually_ge_atTop S₀).and
    (br.and ((eventually_outside split').and (eventually_outside low)))).exists
  have bu : Bounded u S ((W - 1) / 2) :=
    ⟨⟨d, (split'.and card).mono fun v hv => by rw [← hv.2, hv.1]; simp⟩, lo⟩
  have bt : Bounded (p W) S (W / 2) := bounded (sys W) (fun v _ => pure W v (by simp)) e
  have c2 : Continues (rankin r r) S W (W + 1 / 2) m := by
    refine ((cont S).add (bt.rankin bu) (by linarith) fun _ _ => rfl).add (bu.rankin b) (by linarith) fun v hv => ?_
    change _ = rankin (p W) (p W) v + _ + _
    simp only [rankin, sp v hv, Multiset.add_product, Multiset.product_add, Multiset.map_add]
    abel
  obtain ⟨le, simple⟩ := c2.pole sub m1 dR eu res
  have ram : ∀ᶠ v in cofinite, ∀ α ∈ r v, ‖α‖ = (ResidueFieldSize v : ℝ) ^ (w / 2) := by
    filter_upwards [all, card, cusp.central] with v h1 h2 h3
    refine norm_eq_of_prod (fun α hα => (h1 α hα).trans
      (Real.rpow_le_rpow_of_exponent_le (one_lt_placeNorm₅ v).le (by linarith))) ?_
    rw [h3, h2, ← Real.rpow_mul_natCast (placeNorm_pos₅ v).le]
    congr 1
    ring
  have only {i} (hi : i ∈ Finset.range n) (ne : dim i ≠ 0) : (i : ℝ) = w := by
    obtain ⟨v, h1, h2, h3⟩ := (ram.and (split.and cards)).exists
    obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1 (h3 i hi ▸ Nat.pos_of_ne_zero ne)
    have := (size hα).symm.trans (h1 α (h2 ▸ Multiset.mem_sum.2 ⟨i, hi, hα⟩))
    linarith [(Real.rpow_right_inj (placeNorm_pos₅ v) (one_lt_placeNorm₅ v).ne').1 this]
  obtain rfl := only hW.1 hW.2
  refine ⟨ram, fun ι => ?_, fun z hz => ?_⟩
  · have ch (g) : (ρ ι).character g = (τ W ι).character g := by
      refine (tr ι g).trans (Finset.sum_eq_single_of_mem W hW.1 fun i hi ne => ?_)
      have : IsEmpty (Fin (dim i)) := ⟨fun j => ne (mod_cast only hi j.pos.ne')⟩
      rw [Subsingleton.elim (τ i ι g) 0, map_zero]
    rw [Rep.irreducible_iff, Rep.multiplicityOf_congr (ρ := (τ W ι).linHom (τ W ι)) fun g => by
      simp only [Representation.char_linHom, ch], hm, simple rfl]
  obtain ⟨k, -, sum⟩ := H' K M _ W _ _ ∅ (sys W) (pure W)
  obtain ⟨C, hC⟩ := sum e
  have c1 : ∀ᶠ S in atTop, Continues r S (W / 2) (W / 2 + 1 / 2) k := by
    filter_upwards [eventually_outside split', eventually_outside low] with S sp lo
    exact ((bounded (sys W) (fun v _ => pure W v (by simp)) e).continues hC).add ⟨bu.card, lo⟩ (by linarith) sp
  have h0 := tendsto_zero_of_meromorphicOrderAt_pos hz
  obtain ⟨Λ', ε, comp, dε, ne, eq⟩ := cusp.equation
  have h1 : Tendsto (fun z => Λ' (1 + (W : ℝ) - z)) (𝓝[≠] z) (𝓝 0) := by
    have := h0.div ((dε.continuous.tendsto z).mono_left nhdsWithin_le_nhds) (ne z)
    rw [zero_div] at this
    refine this.congr' ?_
    have := mem_codiscrete.1 eq z
    rw [disjoint_principal_right, compl_compl] at this
    filter_upwards [this] with y (hy : Λ y = _)
    rw [Pi.div_apply, hy, mul_div_cancel_left₀ _ (ne y)]
  have h2 : Tendsto Λ' (𝓝[≠] (1 + (W : ℝ) - z)) (𝓝 0) := by
    have := (Homeomorph.subLeft (1 + (W : ℝ) : ℂ)).map_punctured_nhds_eq z
    rw [Homeomorph.subLeft_apply] at this
    rw [← this]
    exact h1
  have r1 := not_zero c1 cusp.completed h0
  have r2 := not_zero (c1.mono fun _ => Continues.star) comp h2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at r2
  linarith

end Weights.LFunction
