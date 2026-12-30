import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Gates
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Carries
import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory Filter Topology
export GaussianFoundations.Motives.Boxes (gauss4 gauss4_nonneg)
variable {L : Lin} [World L] {ℓ r s j n N a : ℕ} [Fact ℓ.Prime] {α : Type} {b b' : Fin s → ℤ_[ℓ]} {δ δ' : Controls ℓ → UnitAddCircle} {ε : ℝ}

theorem exists_solve {ι : Type} [Fintype ι] {b : ι → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) :
    ∃ a : ℕ, ∀ w : ι → ℤ_[ℓ], ∃ v, ∀ i, b i ⬝ᵥ v = ℓ ^ a * w i := by
  classical
  have li : LinearIndependent ℚ_[ℓ] (Matrix.of fun i j => (b i j : ℚ_[ℓ])).row := (LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1
    (h.map_injOn ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _) Subtype.val_injective.comp_left.injOn)
  obtain ⟨B, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq (li.rank_matrix.trans (by simp))
  obtain ⟨⟨d, p⟩, q⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) fun i : _ × _ => B i.1 i.2
  choose V q using q
  have E : Matrix.of b * Matrix.of V.curry = d • 1 := by
    ext i k; apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]
    have q i : (V i : ℚ_[ℓ]) = d * B i.1 i.2 := q i
    by_cases n : i = k <;> simpa [-mul_eq_zero, mul_apply, one_apply, q, Finset.mul_sum, n, mul_left_comm] using congr((d : ℚ_[ℓ]) * $e i k)
  obtain ⟨u, k⟩ : d ∣ ℓ ^ d.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero p)]; exact Units.mul_left_dvd.2 dvd_rfl
  refine ⟨d.valuation, fun w => ⟨Matrix.of V.curry *ᵥ u • w, fun i => show (Matrix.of b *ᵥ _) i = _ from ?_⟩⟩
  rw [mulVec_mulVec, E, smul_mulVec, k]; simp [mul_assoc]

structure Ample (N n : ℕ) (b : Fin s → ℤ_[ℓ]) : Prop where
  pos : 0 < N
  solve : ∃ v, fracPow n (b ⬝ᵥ v) = ↑((ℓ : ℝ) ^ N)⁻¹

namespace Ample

theorem of_eq {v} (e : b ⬝ᵥ v = ℓ ^ a) (p : 0 < N) (l : N + a ≤ n) : Ample N n b := by
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  refine ⟨p, (ℓ : ℤ_[ℓ]) ^ m • v, ?_⟩
  simpa [e, add_assoc, pow_add, mul_comm] using (fracPow_pow_mul (m := a + m) _).trans (fracPow_natCast (ℓ := ℓ) (n := N) 1)

theorem mono (h : Ample N j b) (l : j ≤ n) : Ample N n b := by
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨v, e⟩ := h.2
  exact ⟨h.1, (ℓ : ℤ_[ℓ]) ^ m • v, by simpa [fracPow_pow_mul]⟩

theorem vecMul (h : Ample N n b) (g : GL (Fin s) ℤ_[ℓ]) : Ample N n (b ᵥ* g.1) :=
  let ⟨v, e⟩ := h.2; ⟨h.1, g⁻¹.1 *ᵥ v, by rwa [← dotProduct_mulVec, mulVec_mulVec, g.mul_inv, one_mulVec]⟩

theorem variesOn_add (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} {f} (d : DependsOn k (↑(block r s 0 j))ᶜ) (F : Finitary f)
    (d' : DependsOn f (↑(block r s 0 j))ᶜ) : VariesOn N k fun x => coefficient r n b x + f x := by
  obtain ⟨v, e⟩ := h.2
  refine ⟨h.1, ((finitary_coefficient r n b).pair F).map fun v => v.1 + v.2, (push r j fun _ => v)⁻¹, fun x => ?_⟩
  have q i := push_apply (r := r) (n := j) (e := fun _ => v) x (i := i)
  have := dependsOn_coefficient_sub (r := r) (b := b) l fun i m => q i (Finset.disjoint_left.1 (disjoint_block (by simp)) m)
  simp only [coefficient_push (.const v), e] at this
  exact ⟨d q, by rw [← pull, d' q]; grind⟩

theorem variesOn (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} (d : DependsOn k (↑(block r s 0 j))ᶜ) : VariesOn N k (coefficient r n b) := by
  simpa using h.variesOn_add l d (.const 0) fun _ _ _ => rfl

theorem variesOn_shift (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} (d : DependsOn k (↑(block r s 0 j))ᶜ) (F : Finitary δ) :
    VariesOn N k fun x => coefficient r n b x + δ (x ∘ .inr) :=
  h.variesOn_add l d F.controls ((dependsOn_inr δ).mono (by simp [subset_def]))

theorem isVariable (h : Ample N n b) (F : Finitary δ) : IsVariable N fun x => coefficient r n b x + δ (x ∘ .inr) :=
  h.variesOn_shift le_rfl (fun _ _ _ => rfl) F

end Ample

namespace Lead
variable {R : Digits L ℓ} (c : Lead R)

theorem neutral_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).In (Neutral ·) := c.neutral _ _
@[simp] theorem mean_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).mean = 0 := c.mean_eq ..
theorem norm_mark_le (N n) (b : Fin s → ℤ_[ℓ]) (δ) : ‖c.mark N n b δ‖ ≤ 1 := c.norm_le ..

omit [Fact ℓ.Prime] in
theorem momentLE_smul (N x) {t : ℝ} (p : 0 ≤ t) : (t • c.flag N x).MomentLE (t ^ 4 * gauss4) := by
  rw [MomentLE, smul_eq _ p, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  refine (c.moment N x (Boxes.isYoung_four.mul t)).trans ?_
  simp only [mul_pow, ENNReal.ofReal_mul (pow_nonneg p 4), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Boxes.lintegral_gauss4]; simp

theorem momentLE_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).MomentLE gauss4 := by
  simpa [mark] using c.momentLE_smul N _ zero_le_one

theorem on_mark (N n) (b : Fin s → ℤ_[ℓ]) {S} (d : DependsOn δ S) : (c.mark N n b δ).In (On (R.site '' (block 0 s 0 n ∪ .inr '' S)) ·) :=
  c.on N (dependsOn_map (dependsOn_union (dependsOn_coefficient 0 n b) (dependsOn_controls d)) fun v => v.1 + v.2)

theorem mark_congr (h : residue n b = residue n b') : c.mark N n b δ = c.mark N n b' δ := by simp [mark, coefficient_congr h]

theorem pair_mark_nonneg (h : Ample N j b) (l : j ≤ n) (F : Finitary δ) {k : State ℓ → α} {m} (r : Reads k m)
    (d : DependsOn k (↑(block 0 s 0 j))ᶜ) : 0 ≤ pair (c.mark N n b δ) (R.flag k) := c.pair_nonneg r (h.variesOn_shift l d F)

theorem digit_lemma1 {γ} (h : ∀ x, coefficient 0 n b (pull γ x) + δ (pull γ x ∘ .inr) = coefficient 0 j b' x + δ' (x ∘ .inr)) :
    R.gate γ • c.mark N n b δ = c.mark N j b' δ' := by simp only [mark, digits_lemma1, h]

theorem push_mark {e : Controls ℓ → Fin s → ℤ_[ℓ]} (h : Finitary e) :
    R.gate (push 0 n e) • c.mark N n b δ = c.mark N n b fun u => δ u + fracPow n (b ⬝ᵥ e u) :=
  c.digit_lemma1 fun x => by rw [coefficient_push h, push_inr]; abel

theorem push_mark_ne (e : Controls ℓ → Fin s → ℤ_[ℓ]) (h : r ≠ 0) : R.gate (push r j e) • c.mark N n b δ = c.mark N n b δ :=
  c.digit_lemma1 (by simp [coefficient_push_ne h.symm])

theorem linear_mark (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear 0 n g) • c.mark N n b δ = c.mark N n (b ᵥ* g⁻¹.1) δ :=
  c.digit_lemma1 fun x => by rw [coefficient_linear, linear_inr]

theorem control_mark (γ) : R.gate (control γ) • c.mark N n b δ = c.mark N n b fun u => δ (pull γ u) := c.digit_lemma1 (by simp)

theorem d2_mark_le (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ') (e : ∀ u, dist (δ u) (δ' u) ≤ ε) :
    d2 (c.mark N n b δ) (c.mark N n b δ') ≤ c.C * (ℓ ^ N * ε) ^ (3⁻¹ : ℝ) :=
  c.d2_le (h.isVariable F) (h.isVariable F') fun x => by simpa [NeZero.ne] using e _

theorem exists_d2_mark_le (N) (p : 0 < ε) : ∃ η > 0, ∀ {s n} {b : Fin s → ℤ_[ℓ]} {δ δ'}, Ample N n b → Finitary δ → Finitary δ' →
    (∀ u, dist (δ u) (δ' u) ≤ η) → d2 (c.mark N n b δ) (c.mark N n b δ') ≤ ε := by
  have := c.C_pos; have := NeZero.pos ℓ
  refine ⟨(ε / c.C) ^ (3 : ℝ) / ℓ ^ N, by positivity, fun h F F' e => (c.d2_mark_le h F F' e).trans_eq ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.rpow_rpow_inv (by positivity) three_ne_zero, mul_div_cancel₀ _ c.C_pos.ne']

theorem d2_mark_le_of_rare (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ') {E : Set (Controls ℓ)} (rare : unif.real E ≤ ε)
    (e : ∀ u ∉ E, dist (δ u) (δ' u) ≤ ((ℓ : ℝ) ^ N)⁻¹) : d2 (c.mark N n b δ) (c.mark N n b δ') ≤ 2 * √ε + (2 * c.C + 4) / √N :=
  c.d2_le_of_rare (h.isVariable F) (h.isVariable F') ((unif_controls ((F.pair F').map fun v => ¬dist v.1 v.2 ≤ ((ℓ : ℝ) ^ N)⁻¹)).trans_le
    (le_trans (measureReal_mono fun u => not_imp_comm.1 (e u)) rare)) (by simp)

variable {Ω : Type*} {K : Finset ℕ}

theorem converges_mark {l : Filter Ω} {B : Ω → Fin s → ℤ_[ℓ]} {Δ : Ω → Controls ℓ → UnitAddCircle} (h : Ample N n b)
    (e : ∀ᶠ i in l, residue n (B i) = residue n b) (d : DependsOn δ K) (d' : ∀ i, DependsOn (Δ i) K) (t : ∀ u, Tendsto (Δ · u) l (𝓝 (δ u))) :
    Converges (fun i => c.mark N n (B i) (Δ i)) l (c.mark N n b δ) := converges_iff_eventually.2 fun ε p => by
  obtain ⟨η, q, H⟩ := c.exists_d2_mark_le N (half_pos p)
  filter_upwards [e, eventually_all.2 fun z => Metric.tendsto_nhds.1 (t (updateFinset 0 K z)) η q] with i e k
  rw [c.mark_congr e]
  refine (H h ⟨K, d' i⟩ ⟨K, d⟩ fun u => ?_).trans_lt (half_lt_self p)
  have := restrict_eq_iff_eqOn.1 (restrict_update 0 (K.restrict u))
  exact d this ▸ d' i this ▸ (k _).le

theorem measurable_mark [MeasurableSpace Ω] {b : Ω → Fin s → ℤ_[ℓ]} {δ : Ω → Controls ℓ → UnitAddCircle} (h : ∀ ω, Ample N n (b ω))
    (m : Measurable fun ω => residue n (b ω)) (d : ∀ ω, DependsOn (δ ω) K) (m' : ∀ u, Measurable (δ · u)) :
    StronglyMeasurable fun ω => Sq.mk (c.mark N n (b ω) (δ ω)) := by
  let f ω := (residue n (b ω), fun z => δ ω (updateFinset 0 K z))
  have e (v : range f) := apply_rangeSplitting f v
  have q ω u : δ ω u = (f ω).2 (K.restrict u) := (d ω (restrict_eq_iff_eqOn.1 (restrict_update 0 _))).symm
  have C : Continuous fun v => Sq.mk (c.mark N n (b (rangeSplitting f v)) (δ (rangeSplitting f v))) := continuous_iff_continuousAt.2 fun v => by
    refine (c.converges_mark (h _) ?_ (d _) (fun _ => d _) fun u => ?_).sq
    · change ∀ᶠ w in _, (f _).1 = (f _).1
      simpa only [e, nhds_discrete, tendsto_pure] using continuous_subtype_val.fst.tendsto v
    · simp only [q, e]; exact Continuous.tendsto (by fun_prop) v
  have M : Measurable f := m.prodMk (measurable_pi_iff.2 fun _ => m' _)
  convert C.comp_stronglyMeasurable (f := rangeFactorization f) M.subtype_mk.stronglyMeasurable using 3 with ω
  refine (c.mark_congr (congrArg Prod.fst (e (rangeFactorization f ω))).symm).trans ?_
  congr 1; ext u; rw [q, q, e]; rfl

end GaussianFoundations.SlidingFunctions.Lead
