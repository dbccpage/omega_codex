import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.WhittakerIntegral
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.HilbertOperatorNorm
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.Weight

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r M N q₁ q : ℕ} {ψ : UnramifiedTraceCharacter E} {β : Place E → Fin r → ℂ}
  {f : ∀ v : V E, LocalOddUnitary r v → ℂ} {m : BorelRadicalQuotientMeasure E r} {κ : ℝ} {σ₀ : Sigma0 ψ r κ}

theorem exists_representatives : ∃ R : Set (GG r E), UnitaryConverseTheorem.IsUnipotentCosetTransversal R ∧
    ∀ 𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ, poincare 𝒲 = fun g => ∑' γ : R, 𝒲 (rationalPointsToAdelic₂ γ.1 * g) := by
  refine ⟨Set.range fun γ : GG r E ⧸ OddUnitaryBorelRadical r E => γ.out⁻¹, fun γ => ?_, fun 𝒲 => funext fun g =>
    (tsum_range (fun γ => 𝒲 (rationalPointsToAdelic₂ γ * g)) (inv_injective.comp Quotient.out_injective)).symm⟩
  obtain ⟨ν, e⟩ := QuotientGroup.mk_out_eq_mul (OddUnitaryBorelRadical r E) γ⁻¹
  refine ⟨_, ⟨⟨(γ⁻¹ : GG r E), rfl⟩, ν, ν.2, by simp only [e]; group⟩, ?_⟩
  rintro _ ⟨⟨δ, rfl⟩, ν', hν', rfl⟩
  simp only [_root_.mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (inv_mem hν'), QuotientGroup.out_eq']

theorem eLpNorm_poincare_le (hU : Unr E) (glob : UnitaryWhittaker.Glob ψ m) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ 0) (h35 : UnitaryWhittaker.UnfoldingIdentity m σ₀) (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀)
    {w w₀ : ℝ → ∀ v : V E, LocalOddUnitary r v → ℂ} {h h₀ : ℝ → ℂ} (fw : UnitaryWhittaker.IsLocalFunctionFamily ψ w) (fw₀ : UnitaryWhittaker.IsLocalFunctionFamily ψ w₀) (int : Integrable h)
    (int₀ : Integrable h₀) {η : ℝ} (hη : 0 ≤ η)
    (eigen : ∀ σ 𝒲, IsCusp m σ → Generic ψ m σ → IsComp ψ m σ 𝒲 → (∀ x, Contains m σ (σ₀.re x) (archimedeanInclusion₂ x)) →
      ∃ c : ℂ, ‖c‖ ≤ η ∧ ∀ W : ∀ v : V E, LocalOddUnitary r v → ℂ, (∀ v, W v ∈ 𝒲 v) → (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (w τ v)) →
        (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (w₀ τ v)) →
        ∫ τ, h τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (w τ v) = c * ∫ τ, h₀ τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (w₀ τ v)) :
    Continuous (poincare (t.wI w h)) ∧ eLpNorm (poincare (t.wI w h)) 2 (m.μ.restrict m.D) ≤
      .ofReal η * eLpNorm (poincare (t.wI w₀ h₀)) 2 (m.μ.restrict m.D) := by
  obtain ⟨places, -, -, -, flath, -, -, -, -, ⟨-, -, ⟨b, hb⟩, -⟩, -⟩ := id glob
  obtain ⟨R, hR, eq⟩ := exists_representatives (E := E) (r := r)
  obtain ⟨k, -, unfolding⟩ := h35 b hb
  obtain ⟨-, cusp, U⟩ := unfolding t w h R fw int hR
  obtain ⟨-, cusp₀, U₀⟩ := unfolding t w₀ h₀ R fw₀ int₀ hR
  rw [eq, eq]
  refine ⟨cusp.1, eLpNorm_le_of_eigenvalues hU glob cusp cusp₀ hη fun σ hσ => ?_⟩
  by_cases generic : Generic ψ m σ
  swap
  · refine ⟨0, by simpa, fun φ hφ => ((U σ φ hσ hφ).1 (funext fun g => not_not.1 fun ne => generic ?_)).trans (zero_mul _).symm⟩
    exact ⟨rt g φ, hσ.1.2.1 g φ hφ.1, by simpa only [Wφ, rt, mul_one, Pi.zero_apply] using ne⟩
  obtain ⟨⟨𝒲, comp⟩, pure⟩ := flath σ hσ generic
  obtain ⟨-, split, bounded, -⟩ := pure 𝒲 comp
  choose! c hc value using eigen σ 𝒲 hσ generic comp
  refine ⟨if ∀ x, Contains m σ (σ₀.re x) (archimedeanInclusion₂ x) then c else 0, by split_ifs with h; exacts [hc h, by simpa], fun φ hφ => ?_⟩
  obtain ⟨l, φ, rfl, parts⟩ := split φ hφ
  have sum {P} (hP : P ∈ SymplecticTransfer.C2 (ΓG E r) (𝒩G E r) m.μ m.D) :
      ∫ g in m.D, P g * (∑ j, φ j) g ∂m.μ = ∑ j, ∫ g in m.D, P g * φ j g ∂m.μ := by
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ => hP.2.2.1.integrable_mul (hσ.1.1 (parts j).1.1).2.2.1
  rw [sum cusp, sum cusp₀, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨smooth, WR, W, -, hW, factor⟩ := parts j
  by_cases zero : Wφ ψ m (φ j) = 0
  · rw [(U σ _ hσ smooth).1 zero, (U₀ σ _ hσ smooth).1 zero, mul_zero]
  have good (v) : FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C :=
    ⟨(comp.1 v).1.2.2.1 _ (hW.1 v), (comp.1 v).2.1 _ (hW.1 v), (bounded W hW).1 v⟩
  obtain ⟨mul, -, e⟩ := (U σ _ hσ smooth).2 WR W good hW.2 factor zero
  obtain ⟨mul₀, -, e₀⟩ := (U₀ σ _ hσ smooth).2 WR W good hW.2 factor zero
  rw [e, e₀]
  by_cases inf : ∫ y : ArchimedeanUnitarySubgroup E r, (b y : ℝ) * (WR y.1 * t.w y.1) ∂SymplecticTransfer.haarAny _ = 0
  · simp only [inf, mul_zero, zero_mul]
  obtain ⟨g, ne⟩ := Function.ne_iff.1 zero
  obtain ⟨iso, hiso⟩ := places.2.2.2.2.1
  obtain ⟨⟨y₀, x₀⟩, rfl⟩ := iso.surjective g
  rw [hiso, factor _ y₀.2 _ x₀.2] at ne
  have contains := (h34.2 t).2.2.2.2 σ (φ j) b hσ smooth hb x₀.1 x₀.2 <| by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (right_ne_zero_of_mul ne) inf)
    rw [← integral_const_mul]
    congr 1; ext y
    rw [factor _ y.2 _ x₀.2]; ring
  rw [if_pos contains, value contains W hW.1 mul mul₀]; ring

theorem norm_cpow_neg_le {q a : ℝ} {s : ℂ} (hq : 2 ≤ q) (hs : a ≤ s.re) : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-a) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)

theorem rpow_neg_le_half {q a : ℝ} (hq : 2 ≤ q) (ha : 1 ≤ a) : q ^ (-a) ≤ 1 / 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg ha)).trans (by rw [Real.rpow_neg_one, one_div]; gcongr)

def asai (β : Place E → Fin r → ℂ) (s : ℂ) (v : V E) : ℂ :=
  ∏ i, (1 - asaiRoot (fun (w : Ov v) i => (residueCardAbove v : ℂ) ^ (-s) * β w.1 i) i)

theorem exists_asai (le : ∀ w i, ‖β w i‖ ≤ 1) : ∃ (L : ℂ → ℂ) (C : ℝ), ∀ s : ℂ, 2 ≤ s.re →
    DifferentiableAt ℂ L s ∧ L s ≠ 0 ∧ ‖L s‖ ≤ C ∧ HasProd (fun v => (asai β s v)⁻¹) (L s) := by
  have isOpen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have half (v : V E) := rpow_neg_le_half (a := 3 / 2) (two_le_residueCardAbove v) (by norm_num)
  obtain ⟨L, C, diff, h⟩ := exists_euler isOpen (z := fun s v => asaiRoot fun (w : Ov v) i => (residueCardAbove v : ℂ) ^ (-s) * β w.1 i)
    (fun v i => by
      have : Differentiable ℂ fun s : ℂ => (residueCardAbove v : ℂ) ^ (-s) :=
        differentiable_neg.const_cpow (.inl (mod_cast (residueCardAbove_pos₂ v).ne'))
      simp only [asaiRoot]; split_ifs
      exacts [(this.mul_const _).mul (this.mul_const _), this.mul_const _, differentiable_const _])
    (summable_placeAboveCard_rpow_neg (by norm_num)) half fun s hs v => norm_asaiRoot_le
      (fun w i => by grw [norm_mul, le, mul_one, norm_cpow_neg_le (two_le_residueCardAbove v) (le_of_lt hs)]) (by linarith [half v])
  refine ⟨L, C, fun s hs => ?_⟩
  have mem : 3 / 2 < s.re := by linarith
  exact ⟨diff.differentiableAt (isOpen.mem_nhds mem), h s mem⟩

theorem Setting.tprod_eq (S : Setting ψ M N q₁ q f β) (le : ∀ w i, ‖β w i‖ ≤ 1) {𝒲 : WMs E r}
    (model : ∀ v, IsUnitaryWhittakerModel (ψ.at v) (𝒲 v)) {t} (ht : HasParameters N 𝒲 t) {W : ∀ v : V E, LocalOddUnitary r v → ℂ} (hW : ∀ v, W v ∈ 𝒲 v)
    {s L : ℂ} (hs : 3 ≤ s.re) (ne : L ≠ 0) (hL : HasProd (fun v => (asai β s v)⁻¹) L)
    (mul : Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (family ψ M q₁ q f β (s + (r + 1) / 2) v))
    (mul₀ : Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (family ψ M q₁ q f 0 0 v)) :
    L * ∏' v, OddUnitaryWhittakerIntegral (W v) (family ψ M q₁ q f β (s + (r + 1) / 2) v) =
      (∏' w, (∏ i, (1 - tensor β t w i * (qv w : ℂ) ^ (-s)))⁻¹) * ∏' v, OddUnitaryWhittakerIntegral (W v) (family ψ M q₁ q f 0 0 v) := by
  have two (w : Place E) : 2 ≤ qv w := qE_orb_eq_qv w ▸ two_le_residueCardAbove _
  have half (w) := rpow_neg_le_half (two w) one_le_two
  have small (w) (hw : ¬Divides w N) (a) : ‖t w a * (qv w : ℂ) ^ (-s)‖ ≤ qv w ^ (-2 : ℝ) := by
    have sq : ‖t w a‖ ^ 2 < qv w := ht.norm_sq_lt w hw a
    have pos : 0 < qv w := by linarith [two w]
    grw [norm_mul, norm_cpow_neg_le (two w) hs, show ‖t w a‖ ≤ qv w by nlinarith [two w], mul_comm,
      ← Real.rpow_add_one pos.ne']
    norm_num
  have euler := (hasProd_euler (z := fun w i => tensor β t w i * (qv w : ℂ) ^ (-s)) (SymplecticTransfer.summable_residueCard_rpow_neg₂ one_lt_two) half
    fun w i => by
      by_cases hw : Divides w N
      · simp only [tensor, S.eq_zero w hw, Pi.zero_apply, zero_mul, norm_zero]
        exact Real.rpow_nonneg (by linarith [two w]) _
      · grw [tensor, mul_assoc, norm_mul, le, one_mul, small w hw]).multipliable.hasProd
  refine (hL.mul mul.hasProd).unique (((hasProd_V euler).mul mul₀.hasProd).congr_fun fun v => ?_)
  by_cases hv : IsOver N v
  · have zero (w : Ov v) := S.eq_zero _ ((isOver_iff w).1 hv)
    simp only [S.family_of_zero zero, asai, asaiRoot, tensor, zero]
    simp
  have : asai β s v ≠ 0 := fun e => ne (hL.unique (hasProd_zero_of_exists_eq_zero ⟨v, by simp [e]⟩))
  simp only [family, if_neg (S.not_over hv)]
  rw [(S.outer v (S.not_over hv)).pairing_eq (S.unit v hv) (model v) (ht.formula v hv) (fun w a => by
    rw [← qv_placeOver_eq_qE w]; linarith [small _ (mt (isOver_iff w).2 hv) a, half w.1]) (hW v), ← mul_assoc, localFactor, ← asai,
    div_eq_mul_inv, inv_mul_cancel_left₀ this, Finset.prod_inv_distrib]
  congr 2
  simp only [Fintype.prod_prod_type_right, tensor, qv_placeOver_eq_qE]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by ring

end FontaineMazurTheory.Automorphy.Twists.Outer
