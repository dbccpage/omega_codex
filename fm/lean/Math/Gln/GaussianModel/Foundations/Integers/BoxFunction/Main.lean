import Gln.GaussianModel.Foundations.Integers.BoxFunction.Defs
import Gln.GaussianModel.Foundations.Integers.BoxFunction.PurePlaces
import Gln.GaussianModel.Foundations.Integers.BoxFunction.Integral
import Gln.GaussianModel.Foundations.Graphs.DivisorKernels
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Sections

namespace GaussianFoundations.Integers.Box
open Lin.Sub Places Filter Topology MeasureTheory Graphs Curve.Point
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

theorem van_eq {J} (r : R.base.Regular J) (k) : R.curve.σ.van k J = R.base.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom R.base.σ r Set.countable_empty
  exact tendsto_nhds_unique (Vanishing.tendsto_van (σ := R.curve.σ)
    (fun n => ⟨R.curve.C.sheaves_mono (fun _ => R.curve.reg_of_alg (R.alg_theta _)) (d n).1, (d n).2⟩) t k) (Vanishing.tendsto_van d t k)

variable [MovingDivisors R.curve] [Graphs R.curve] [MovingDivisors R.base] [Graphs R.base]

theorem ratio_le : ∀ᶠ y in R.curve.generic, ∀ y', Restricts y y' →
    (∀ v, 0 < y'.unit v → ∀ a, excessAtDepth R.base.B (y' (R.base.tr (y'.offset v) R.base.B)) v (y'.unit v * a) = R.base.drift R.base.B R.base.B a) →
    ∀ v w, 0 < y.unit v → 0 < y'.unit v → 0 < y.unit w → 0 < y'.unit w → y.unit v / y'.unit v ≤ y.unit w / y'.unit w := by
  have alg := R.base.alg_of_expr R.base.expr_B
  filter_upwards [R.curve.excessAt_eq_drift (base_le R alg) (base_le R alg)] with y e y' r e' v w p p' q q'
  have key {v} (p : 0 < y.unit v) (p' : 0 < y'.unit v) a :
      R.base.S.s 1 (y.unit v / y'.unit v * a) = R.base.S.γ - R.curve.drift R.base.B R.base.B a := by
    rw [R.base.s_eq, inv_one, Curve.tr_one, ← e' v p', r.apply, (r.pure (pure_of_unit p)).offset_eq, tr_base R alg, ← mul_assoc,
      mul_div_cancel₀ _ p'.ne']
    simpa using e v p 1 (y.offset v) a
  obtain ⟨t, l, l'⟩ := exists_between R.base.S.t₁_lt
  have pos := R.base.S.q_one_pos l l'
  have h := R.base.S.s_q_le l 1
  rw [← mul_div_cancel₀ (R.base.S.q t 1) (div_pos p p').ne', key p p', ← key q q'] at h
  exact le_of_mul_le_mul_right ((mul_div_cancel₀ _ (div_pos p p').ne').trans_le (R.base.S.q_le (by positivity) h)) (by positivity)

theorem eventually_graph {p : R.base.Point → Prop} (h : ∀ᶠ y in R.base.generic, p y) :
    ∀ᶠ y in R.curve.generic, ∃ y', Restricts y y' ∧ p y' ∧ ∀ φ, y.graph (φ ∘ Z.toLine) =ᵐ[volume] y'.graph φ := by
  have alg := R.base.alg_of_expr R.base.expr_B
  filter_upwards [ratio_le R, eventually_Ω R, R.curve.normal, eventually_restricts R (h.and (R.base.normal.and (R.base.excessAt_eq_drift alg alg)))]
    with y le same n ⟨y', r, h, n', e⟩
  replace le := le y' r fun v p a => by simpa using e v p 1 (y'.offset v) a
  have pos := same y' r ▸ n'.ae_unit_pos
  obtain ⟨w, q, q'⟩ := n.exists_place pos
  replace q' := q' ⟨_, trivial, pure_of_unit q⟩
  have key φ : y.graph (φ ∘ Z.toLine) =ᵐ[volume] fun v => y.unit w / y'.unit w * y'.graph φ v := by
    filter_upwards [n.ae_unit_pos, pos] with v p p'
    by_cases m : v ∈ y.Ω .univ
    · rw [← (le v w (p m) (p' m) q q').antisymm (le w v q q' (p m) (p' m))]
      simp [graph, (r.pure (pure_offset m)).offset_eq, ← mul_assoc, (p' m).ne']
    · simp [graph, y.unit_eq_zero m, y'.unit_eq_zero (same y' r ▸ m)]
  obtain ⟨t, l, l'⟩ := exists_between R.base.S.t₁_lt
  have b := R.base.S.isProfile_bump l
  have one := integral_congr_ae (key (R.base.S.bump t)).symm
  rw [integral_const_mul, n'.integral_graph b.integrable.1, n.integral_graph (isProfile_comp _ b).integrable.1,
    integral_comp Z.toLine.measurePreserving b.integrable, mul_eq_right₀ (R.base.S.integral_bump_pos l l').ne'] at one
  exact ⟨y', r, h, by simpa [one] using key⟩

theorem K_eq {φ} (p : IsProfile φ) (k) : R.curve.K k (φ ∘ Z.toLine) = R.base.K k φ := by
  obtain ⟨y, f, y', r, f', e⟩ := (R.curve.fine.and (eventually_graph R R.base.fine)).exists
  have q := isProfile_comp Z.toLine p
  rw [← y.emb.eq_iff (f.dom_K q k) (r.dom (f'.dom_K p k)), f.apply_K q, ← r.apply, f'.apply_K p, ← van_eq R (f'.regular p)]
  exact Vanishing.van_congr _ (e φ) k

theorem boxIntegral_eq [GraphBoxes R.curve] [GraphBoxes R.base] (ψ φ' φ : Flow.line → ℝ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    boxIntegral (GraphBoxes.ℓ R.curve) ψ φ' φ = boxIntegral (GraphBoxes.ℓ R.base) ψ φ' φ := by
  obtain ⟨y, f, y', r, f', e⟩ := ((GraphBoxes.Λ_eq (isProfile_comp Z.toLine h) (isProfile_comp Z.toLine p') (isProfile_comp Z.toLine p)).and
    (eventually_graph R (GraphBoxes.Λ_eq h p' p))).exists
  rw [← boxIntegral_comp Z.toLine GraphBoxes.isEven.toIsForm h p' p, ← f, ← f']
  simp only [Λ, K_eq R h, K_eq R p, r.apply, excMod_congr (e φ')]

instance sameBoxes : SameBoxes where
  out R _ _ _ _ _ _ _ _ _ _ _ _ m a b := by
    have F := (GraphBoxes.isEven (c := R.curve)).toIsForm
    have F' := (GraphBoxes.isEven (c := R.base)).toIsForm
    exact (le_of_boxIntegral F F' (fun ψ φ' φ h p' p => (boxIntegral_eq R ψ φ' φ h p' p).symm) m a b).antisymm
      (le_of_boxIntegral F' F (boxIntegral_eq R) m a b)

end GaussianFoundations.Integers.Box
