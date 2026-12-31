import Gln.GaussianModel.RankTwo.Heights.Sections.Square.PolynomialInterpolation
import Gln.GaussianModel.RankTwo.Square.Kernels.Main
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {ε Λ : ℝ} {U X Y : L.Sub Unit} [HasCopies L]

theorem neutral_of_tr (m : Θ.field X) (h : ∀ t, Θ.tr t X = X) : Neutral X := by
  refine SubspaceFamilyCondition.neutral (Z := posFlow) (A := fun _ => X) (fun ε e => ?_) fun ε e t => ⟨posFlow.real t, by simp [e.le]⟩
  obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt X (half_pos e)
  obtain ⟨c, p, big⟩ := exists_pos_lt_mul (half_pos e) (ht B)
  have l := Low.tilt_le (P := ⊤) ⟨B, SubField.top_apply, b, (dist_comm ..).trans_le d.le, le_rfl⟩ c
  rw [← ExactField.tilt_eq m, abs_of_pos p] at l
  refine ⟨c * ε, fun z => ?_⟩
  obtain ⟨C, -, k⟩ := h _ ▸ (low_of_tilt (P := Θ.field) (X := X) (η := ε) p (by linarith) le_rfl).tr m (posFlow.out z)
  exact ⟨C, by rwa [mul_comm] at k⟩

theorem exists_neutral (Q : Square Θ) (u : Θ.field U) (m : Θ.field Y) (n : 0 ≤ Λ) :
    ∃ Γ, Neutral Γ ∧ rk U - Λ * genericExcess (fun _ => U) (Θ.tr · Y) ≤ rk Γ - Λ * exc Γ Y := by
  let g (X : L.Sub Unit) := genericExcess (fun _ => X) (Θ.tr · Y)
  have lim X : Tendsto (fun t => exc X (Θ.tr t Y)) (cocompact Posn) (𝓝 (g X)) :=
    (IsFn.const (Q := Q) (P := ⊤) SubField.top_apply).tendsto_excess₂ (.tr (P := ⊤) m)
  have cont : Continuous g := (LipschitzWith.of_le_add fun X X' => le_of_tendsto_of_tendsto' (lim X) ((lim X').add_const _) fun t => by
    linarith [excess_triangle₄ X X' (Θ.tr t Y), excess_le_dist₂ X X']).continuous
  have s : Maass.Supermodular (Θ.field ·) fun X => rk X - Λ * g X :=
    ⟨⟨U, u⟩, Class.sup _, Class.inf _, fun {X X'} _ _ => by
      linear_combination -rk_sup_add_inf X X' +
        Λ * le_of_tendsto_of_tendsto' ((lim _).add (lim _)) ((lim X).add (lim X')) fun _ => Super.excess_submodular₃ X X' _,
      fun c => (Θ.field.closed _).inter (isClosed_le (g := fun X => rk X - Λ * g X) continuous_const (by fun_prop)),
      1, fun X _ => (sub_le_self _ (mul_nonneg n (ge_of_tendsto' (lim X) fun _ => exc_nonneg ..))).trans (by simpa using rk_le_card X)⟩
  have max := s.greatest
  set Γ := Maass.greatestMax (Θ.field ·) fun X => rk X - Λ * g X
  have k := max.mem
  have fix t : Θ.tr t Γ = Γ := by
    have e : g (Θ.tr t Γ) = g Γ := tendsto_nhds_unique ((lim _).comp (Posn.tendsto_add_cocompact t)) ((lim Γ).congr fun s => by
      rw [Function.comp, ← Θ.tr_tr _ _ m, (Θ.tr t).exc_apply_apply k (Θ.tr_mem _ m)])
    exact eq_of_le_of_rk_le (max.of_le (Θ.tr_mem t k) (by rw [e, (Θ.tr t).rk_eq k])).le_greatestMax ((Θ.tr t).rk_eq k).ge
  have e : g Γ = exc Γ Y := tendsto_nhds_unique (lim Γ) (tendsto_const_nhds.congr fun t => by rw [← (Θ.tr t).exc_apply_apply k m, fix])
  exact ⟨Γ, neutral_of_tr k fix, e ▸ max.le u⟩

theorem exists_constant [Q.Crossings] (u : Θ.field U) (b : Bdl U) (o : On G.sitesᶜ U) (w : G.width = 1) (a : Posn) (e : 0 < ε) : ∀ᶠ x in thinStripFilter,
    ∃ Γ, Neutral Γ ∧ exc Γ (U ⊔ probe G x a) ≤ area x * ε ∧ exc U (Γ ⊔ probe G x a) ≤ area x * (ht U / exp a.1 + ε) := by
  obtain ⟨η, p, small⟩ := exists_small (fun η => 4 * η + 3 * η ^ 2) ε
  have m := Θ.tr_mem (-a) u; have b' := Θ.bundle_transport (-a) u b; have c := BoundedAtBothEndsCost.tr m b'
  have f : Q.IsFn Θ.field _ := .tr m
  have r : grk (Θ.tr · (Θ.tr (-a) U)) = rk U := tendsto_nhds_unique f.tendsto_rk (by simp [m, u])
  obtain ⟨M, one, big⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.const_div_atTop (ht (Θ.tr (-a) U))).eventually_le_const (pow_pos p 2))).exists
  have off t := Θ.on_tr t m (Θ.on_tr _ u o)
  obtain ⟨V, v, -, -, rank, -, h⟩ := exists_polynomials f c.fst off w .zero c.snd one (by simp) (pow_pos p 2)
  rw [r, Θ.ht_tr _ u b, Prod.fst_neg, exp_neg, inv_mul_eq_div] at rank
  filter_upwards [h, fine w p, eventually_testElements_lt (fun x => x.1 * x.2) η] with x h fx (thin : area x < η)
  have pos := fx.pos; have y : Θ.field (U ⊔ probe G x a) := Class.sup _ u (G.K_mem _)
  obtain ⟨Γ, n, k⟩ := exists_neutral Q v y (Λ := (area x * η)⁻¹) (by positivity)
  have near : genericExcess (fun _ => V) (Θ.tr · (U ⊔ probe G x a)) ≤ area x * (2 * η ^ 2) := by
    refine le_of_tendsto (((IsFn.const (Q := Q) v).tendsto_excess₂ (.tr (P := ⊤) y)).mono_left Posn.atTop_le_cocompact)
      ((((Posn.tendsto_add_atTop a).congr (add_comm · a)).eventually h).mono fun t h => ?_)
    specialize h _ (Θ.bundle_transport (a + t) m b') (off _)
    grw [Θ.ht_tr _ m b', mul_comm M, mul_div_mul_left _ _ (exp_ne_zero _), show _ / M ≤ _ from big] at h
    rw [PHom.map_sup _ u (G.K_mem _), G.tr_K (fx.profile a)]
    simpa [Θ.tr_tr _ _ u, two_mul] using h
  grw [near] at k; field_simp at k
  have fill := G.rk_le_excess_strip (ξ := a) n fx.long fx.thick
  rw [w, pow_unit, ← area] at fill
  have top := (excess_mono₃ (le_top (a := Γ)) le_rfl).trans_eq (fx.excess_sup_probe_eq_area_mul (Class.top _) (Class.bot _) a)
  have swap := G.jets_swap (φ := strip a x.1 x.2) Γ U
  simp only [fx.jets_eq, fx.excess_sup_probe_eq_area_mul o (Class.bot _)] at swap; field_simp at swap
  have le : rk Γ ≤ 1 := by simpa using rk_le_card Γ
  simp at top swap
  have first : exc Γ (U ⊔ probe G x a) ≤ area x * (η + 2 * η ^ 2) := by linear_combination k + area x * η * (le + rk_nonneg V)
  have second : rk V ≤ rk Γ + 2 * η := le_of_mul_le_mul_left (by linear_combination k + exc_nonneg Γ (U ⊔ probe G x a)) (mul_pos pos p)
  exact ⟨Γ, n, by linear_combination first + area x * (small.le + 3 * p.le + sq_nonneg η),
    by linear_combination swap + first + fill + area x * (second + rank + top + thin.le + small.le)⟩

end RankTwoForms.Square.Narrow
