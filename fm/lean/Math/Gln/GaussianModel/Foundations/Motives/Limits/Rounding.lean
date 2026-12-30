import Gln.GaussianModel.Foundations.Motives.Limits.Flags

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {y : ℕ → L.SubspaceFlag} {w : L'.SubspaceFlag}

structure Stepwise (Λ : SubspaceLimitRule 𝒰 L L') (S : Finset ℝ) (y : ℕ → L.SubspaceFlag) (w : L'.SubspaceFlag) : Prop where
  lawSupportedInSeq (n) : (y n).LawSupportedIn S
  w_lawSupportedIn : w.LawSupportedIn S
  step (t) : Λ.To (y · t) (w t)

theorem Stepwise.mono {S T} (h : Λ.Stepwise S y w) (l : S ⊆ T) : Λ.Stepwise T y w := ⟨fun n => (h.1 n).mono l, h.2.mono l, h.3⟩

theorem Tends.exists_round (h : Λ.Tends y w) {ε : ℝ} (e : 0 < ε) :
    ∃ z v, (∀ᶠ S in atTop, Λ.Stepwise S z v) ∧ (∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) ∧ d2 v w ≤ ε := by
  obtain ⟨θ, lim⟩ := exists_shift h.step
  obtain ⟨δ, p, small⟩ := exists_rat_btwn (half_pos e)
  have q : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨R, r, a, b⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_pow_atTop two_ne_zero).eventually
    ((h.unifSq.eventually q).and (w.tendsto_sqTail.eventually_le_const q)))).exists
  let ψ (x : ℝ) : ℝ := δ * ⌊(δ : ℝ)⁻¹ * (x + θ)⌋ + -θ
  let φ x := max (min (ψ x) R) (-R)
  have s : Score φ := (Score.max _).comp ((Score.min _).comp ((Score.add _).comp ((Score.mul p.le).comp
    (Score.floor.comp ((Score.mul (by positivity)).comp (.add _))))))
  have near x : x - δ < ψ x ∧ ψ x ≤ x := by
    constructor <;> linarith [(le_inv_mul_iff₀ p).1 (Int.floor_le ((δ : ℝ)⁻¹ * (x + θ))), (inv_mul_lt_iff₀ p).1 (Int.lt_floor_add_one ((δ : ℝ)⁻¹ * (x + θ)))]
  have fin : (range φ).Finite := by
    refine ((((finite_Icc ⌊(δ : ℝ)⁻¹ * (-R + θ)⌋ ⌊(δ : ℝ)⁻¹ * (R + δ + θ)⌋).image fun k : ℤ => (δ : ℝ) * k + -θ).insert R).insert (-R)).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain k | k | ⟨k, _, _⟩ : φ x = -R ∨ φ x = R ∨ ψ x = φ x ∧ -R ≤ ψ x ∧ ψ x ≤ R := by simp only [φ]; generalize ψ x = u; clear * - r; grind
    exacts [.inl k, .inr (.inl k), .inr (.inr ⟨_, by constructor <;> gcongr <;> linarith [near x], k⟩)]
  have d {L : Lin} [World L] (z : L.SubspaceFlag) (l : z.sqTail (R ^ 2) ≤ ε ^ 2 / 4) : d2 (z.comp φ s) z ≤ ε := by
    refine le_of_sq_le_sq ?_ e.le
    have i := (z.integrable_sqTail (R ^ 2)).const_mul 2
    rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i.add (integrable_const (2 * δ ^ 2 : ℝ))) (.of_forall fun x => ?_)).trans ?_
    · have u : |φ x - x| ≤ max (|x| - R) 0 + δ := by
        have k := near x; simp only [φ]; generalize ψ x = u at k; generalize (δ : ℝ) = d at k; clear * - k r; grind
      have v : max (|x| - R) 0 ^ 2 ≤ max (x ^ 2 - R ^ 2) 0 := by
        obtain k | k := le_total (|x| - R) 0
        · simp [max_eq_right k]
        · rw [max_eq_left k]; exact le_max_of_le_left (by nlinarith [sq_abs x])
      simp only [Pi.add_apply]
      linarith [pow_le_pow_left₀ (abs_nonneg _) u 2, sq_abs (φ x - x), sq_nonneg (max (|x| - R) 0 - δ)]
    · rw [integral_add' i (integrable_const _), integral_const_mul, ← sqTail]; simp; nlinarith
  have sc {L : Lin} [World L] (z : L.SubspaceFlag) : (z.comp φ s).LawSupportedIn fin.toFinset := z.lawSupportedIn_comp s (Finset.measurableSet _) (by simp)
  refine ⟨fun n => (y n).comp φ s, w.comp φ s, (eventually_ge_atTop _).mono fun _ => Stepwise.mono ⟨fun _ => sc _, sc _, fun t => ?_⟩, a.mono fun _ => d _, d _ b⟩
  obtain e | e | ⟨a, e⟩ := s.cases t
  · simpa only [comp_apply_bot _ s fun x => not_le.1 (e x)] using Λ.to_bot
  · simpa only [comp_apply_top _ s e] using Λ.to_top
  have : ψ a = a := (near a).2.antisymm ((e _).1 (by simpa [φ, ψ, p.ne'] using (e a).2 le_rfl))
  simp only [comp_apply _ s e]
  rw [← this]; simpa using! lim (δ * ⌊(δ : ℝ)⁻¹ * (a + θ)⌋)

theorem exists_coefficients (S : Finset ℝ) (f : ℝ × ℝ → ℝ) : ∃ c : ℝ × ℝ →₀ ℝ, ∀ {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α},
    y.LawSupportedIn S → z.LawSupportedIn S → ∫ p, f p ∂joint y z = ∑ q ∈ c.support, c q * rk (y q.1 ⊓ z q.2) := by
  obtain ⟨c, h⟩ : ∃ c : ℝ × ℝ →₀ ℝ, ∀ p ∈ S ×ˢ S, f p = c.sum fun q r => r * (Ici q).indicator 1 p := by
    induction S ×ˢ S using Finset.induction_on_max_value (f := fun p : ℝ × ℝ => toLex p) with
    | empty => simp
    | insert a T n m i =>
    obtain ⟨c, h⟩ := i
    refine ⟨c + .single a (f a - c.sum fun q r => r * (Ici q).indicator 1 a), fun p k => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp)]
    obtain rfl | k := Finset.mem_insert.1 k
    · simp
    · simp [← h p k, show ¬a ≤ p from fun l => n (toLex.injective ((m p k).antisymm (Prod.Lex.toLex_mono l)) ▸ k)]
  refine ⟨c, fun {_ _ _ _ y z} a b => ?_⟩
  rw [integral_congr_ae (((ae_fst y z a).and (ae_snd y z b)).mono fun p m => h p (Finset.mem_product.2 m))]
  refine (integral_finsetSum _ fun _ _ => ((integrable_const 1).indicator measurableSet_Ici).const_mul _).trans (Finset.sum_congr rfl fun q _ => ?_)
  simp [integral_const_mul, ← joint_quadrant]

end GaussianFoundations.Motives.SubspaceLimitRule
