import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Jets
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.JetRanks
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

namespace SteinbergRankThree.Separation
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology Exhaust
open scoped Kronecker

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K]

namespace Exhaust
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {𝒜 : Adic σ F K} (T : JetDual 𝒜) {z : Fin 3 → F}
  (ind : LinearIndependent ℚ_[ℓ] z) (g : Addrˣ)

theorem takes_op {a : ∀ i, Matrix (T.Jet i) (T.Jet i) F} {c : Set Addr} {s : ℝ} (b : Bounded a)
    (h : ∀ᶠ i in σ.𝒰, ∀ p q : T.Jet i, addr q.1.1 * g ∈ c → a i p q ≠ 0 → p.1.1 = q.1.1 ∧ p.1.2.degree + s * σ.N i ≤ q.1.2.degree) :
    (T.jets ind g).Takes (𝒜.op T.chart a) c s ⊤ ⊥ := fun c' sub t x _ m => by
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (show x ∈ (T.proj g c' t).range from m)
  refine le_sup_right (b := (T.proj g c' (t - s)).range) (Lin.Map.mem_image.2 ⟨𝒜.op T.chart a (T.proj g c' t y), trivial, ?_⟩)
  rw [JetDual.proj, JetDual.proj, 𝒜.op_op _ b (bounded_proj ..), 𝒜.op_op _ (bounded_proj ..) (b.mul (bounded_proj ..))]
  refine congr($(𝒜.op_congr _ (h.mono fun i h => ?_)) y)
  ext p q
  simp only [JetDual.projMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases k : addr q.1.1 * g ∈ c' ∧ (q.1.2.degree : ℝ) < t * σ.N i
  · obtain e | n := eq_or_ne (a i p q) 0
    · simp [e]
    · obtain ⟨e, l⟩ := h p q (sub k.1) n
      rw [ite_eq_left ⟨e ▸ k.1, by linarith [k.2]⟩, one_mul]
  · simp [k]

theorem hasCutoffs {B : ℝ} (hz : HasBoundedDistortion z B) : (T.jets ind g).HasCutoffs := fun w pos => by
  classical
  obtain ⟨U, cU, out⟩ := T.isThickness.compact
  obtain ⟨C, hC, k⟩ := exists_jets (stdLevel σ) ((cU.prod cU).image continuous_sub) B
  refine ⟨w / C, by positivity, fun c => ?_⟩
  obtain ⟨f, k⟩ := skolem.1 <| (k hz (w / C) (by positivity) (addr ⁻¹' U) fun a x b y => ⟨(_, _), ⟨x, y⟩, by simp⟩).mono fun i k =>
    k (fun r => if addr r.1 * g ∈ c ∧ r.2 = 0 then 1 else 0) fun _ => by split_ifs <;> simp
  rw [mul_div_cancel₀ _ hC.ne'] at k
  let M (i : σ) : Matrix Unit Unit (Pol F) := .of fun _ _ => f i
  have poly : IsPolyMatrix z w M := ⟨k.mono fun _ k _ _ => k.1, w, k.mono fun _ k _ _ =>
    size_zero_le_iff.1 ((Coordinates.size_mono le_rfl zero_le_one).trans k.2.1)⟩
  let a (i : σ) : Matrix (T.Jet i) (T.Jet i) F := (T.mulMat z (M i)).submatrix ((), ·) ((), ·)
  have b : Bounded a := (T.bounded_mulMat ind poly).submatrix ..
  have d : Disjoint (Chart.unit σ).sites T.chart.sites := by simp
  have e : T.act z _ d M = 𝒜.op T.chart a := by
    have := 𝒜.op_kronecker _ _ d .one b
    rw [𝒜.op_eq (.unit σ) .one, 𝒜.act_unit, one_mul] at this
    rw [← this, JetDual.act]; congr 1; ext i p q; simp [a]
  have one : 𝒜.op T.chart (fun _ => 1) = 1 := Lin.Map.ext fun _ => 𝒜.op_one _ (by simp [T.full])
  have low : ∀ᶠ i in σ.𝒰, ∀ p q : T.Jet i, (p.1.1 = q.1.1 → q.1.2.degree < p.1.2.degree + w / C * σ.N i) →
      a i p q = if addr q.1.1 * g ∈ c ∧ p = q then 1 else 0 := k.mono fun i k p q l => by
    simp only [a, M, JetDual.mulMat, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases h : p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2
    · obtain ⟨n, e⟩ := exists_add_of_le h.2
      have m : addr q.1.1 ∈ U := not_not.1 fun n => (out _ n).not_gt (pos_of_mul_pos_left (q.2.2.trans_le' (by positivity)) (by positivity))
      rw [ite_eq_left h, k.2.2 _ m q.2.1 _ (by simpa [e] using l h.1)]
      simp [Subtype.ext_iff, Prod.ext_iff, e, h.1]
    · simp [h, show p ≠ q by rintro rfl; simp at h]
  refine ⟨_, 𝒜.on_op T.chart a, e ▸ T.isPoly_act ind g _ d poly pos, ?_, takes_op T ind g b (low.mono fun i h p q m n => ?_)⟩
  · rw [← one, ← 𝒜.op_sub _ b .one]
    refine takes_op T ind g (b.sub .one) (low.mono fun i h p q m n => ?_)
    contrapose! n; simp [h p q n, m, Matrix.one_apply]
  · contrapose! n; rw [h p q n, ite_eq_right fun k => m k.1]

end Exhaust

variable (σ K) in
theorem exists_isFibre {𝒦 : Set Addrˣ} (c : IsCompact 𝒦) (B : ℝ) : ∃ C, ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
    [IsUltrametricDist F] (𝒜 : Adic σ F K) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z), HasBoundedDistortion z B → ∀ g ∈ 𝒦,
      IsFibre C ((jetDualFilter 𝒜).map (·.jets hz g)) := by
  obtain ⟨C₁, inj⟩ := exists_inject σ K ((((isCompact_closedCell 1 1).prod (isCompact_closedCell 1 1)).prod c).image
    (f := fun p => (p.1.1 - p.1.2) * p.2⁻¹.1) (by fun_prop)) B
  obtain ⟨C₂, vol⟩ := (c.image (f := fun g => 12 * modulus g ^ 3 / density) (by fun_prop)).bddAbove
  obtain ⟨C, one, l₁, l₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop C₁).and (eventually_ge_atTop C₂))).exists
  refine ⟨C, fun 𝒜 z ind hz g m => ⟨one, inferInstance, eventually_fresh 𝒜, eventually_map.2 (.of_forall fun T => hasCutoffs T ind g hz),
    fun o p => (eventually_volume (𝒜 := 𝒜) g o p).mono fun T h => le_trans ?_ h, eventually_map.2 (.of_forall fun T u t p => ?_),
    eventually_onto (𝒜 := 𝒜) ind hz g⟩⟩
  · have := mass_pos T.isThickness T.pos; have := density_pos; have := modulus_pos g
    exact div_le_div_of_nonneg_left (a := (mass T.thick)⁻¹ * _ * _) (by positivity) (by positivity) ((vol ⟨g, m, rfl⟩).trans l₂)
  · refine eq_bot_mono (inf_le_inf_left _ ((T.jets ind g).null_anti (by gcongr))) (inj T ind hz g (about unitCell u) (fun v a v' b => ?_) t p)
    exact ⟨((v - u, v' - u), g), ⟨⟨⟨a.1, a.2.le⟩, b.1, b.2.le⟩, m⟩, by simp⟩

end SteinbergRankThree.Separation
