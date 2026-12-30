import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.SchwarzLiouville
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Composition
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped Pointwise

variable {n : ℕ} {B B' U Q : Set (V n)} {f g : V n → ℝ} {δ δ' M M' r : ℝ} {s : Finset ℕ} {x : ℕ → V n}

noncomputable def total (Q : Set (V n)) (s : Finset ℕ) (x : ℕ → V n) (w : V n) (f : V n → ℝ) : ℝ := ∑ i ∈ s, ∫ u in Q, f (w + x i + u)

def Level (B Q : Set (V n)) (δ M r : ℝ) (f : V n → ℝ) : Prop :=
  ∃ m, ∀ s x w, Cells B Q s x → |total Q s x w f - s.card * m| ≤ (δ * (s.card * volume.real Q) + M) * r

theorem integrableOn (c : IsCompact Q) (h : Continuous f) : IntegrableOn f Q := h.continuousOn.integrableOn_compact c

theorem sum_volume_le {S} (h : TranslateVolumeLe B M S) (p : 0 ≤ M) (c : Cells B Q s x) (w) : ∑ i ∈ s, volume.real (Q ∩ {u | w + x i + u ∈ S}) ≤ M := by
  let μ := volume.restrict {a ∈ B | w + a ∈ S}
  have m (i) : MeasurableSet ((-x i + ·) ⁻¹' Q) := measurable_const_add _ c.compact.measurableSet
  have e := measure_biUnion_finset (μ := μ) (s := s) (f := fun i => (-x i + ·) ⁻¹' Q)
    (fun i a j b k => disjoint_left.2 fun u p q => c.sep a b k ⟨_, q, _, p, by dsimp only; abel⟩) fun i _ => m i
  rw [← ENNReal.ofReal_le_ofReal_iff p, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  refine (Finset.sum_le_sum fun i a => ?_).trans (e.ge.trans ((measure_mono (subset_univ _)).trans (by simpa [μ] using h w)))
  rw [Measure.restrict_apply (m i), ← measure_preimage_add _ (x i)]
  exact ENNReal.ofReal_toReal_le.trans (measure_mono fun u k => ⟨by simpa using k.1, c.sub i a u k.1, by simpa [add_assoc] using k.2⟩)

theorem Level.level_of_few_deviations (p : 0 ≤ M) (q : 0 ≤ δ) (cf : Continuous f) (cg : Continuous g) (le : ∀ a, |f a - g a| ≤ r) (few : TranslateVolumeLe B M {a | δ * r < |f a - g a|})
    {m} (level : ∀ a, |(∫ u in Q, g (a + u)) - m| ≤ δ * volume.real Q * r) : Level B Q (2 * δ) M r f := ⟨m, fun s x w c => by
  have pr := (abs_nonneg _).trans (le 0)
  have one (a) : |(∫ u in Q, f (a + u)) - m| ≤ 2 * δ * volume.real Q * r + volume.real (Q ∩ {u | a + u ∈ {a | δ * r < |f a - g a|}}) * r := by
    have ms : MeasurableSet {u | a + u ∈ {a | δ * r < |f a - g a|}} := (isOpen_lt (g := fun u => |f (a + u) - g (a + u)|) continuous_const (by fun_prop)).measurableSet
    have const (r : ℝ) := integrableOn c.compact (continuous_const (y := r))
    have k := norm_integral_le_of_norm_le (f := fun u => f (a + u) - g (a + u)) ((const (δ * r)).add (Integrable.indicator (const r) ms)) <| .of_forall fun u => by
      simp only [Pi.add_apply, indicator_apply, mem_ofPred, Real.norm_eq_abs]; split_ifs <;> linarith [le (a + u), mul_nonneg q pr]
    rw [integral_sub (integrableOn c.compact (by fun_prop)) (integrableOn c.compact (by fun_prop)), integral_add' (const _) (Integrable.indicator (const r) ms),
      setIntegral_indicator ms] at k
    simp only [setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at k
    linarith [level a, abs_sub_le (∫ u in Q, f (a + u)) (∫ u in Q, g (a + u)) m]
  grw [total, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i _ => one (w + x i), Finset.sum_add_distrib,
    Finset.sum_const, ← Finset.sum_mul, sum_volume_le few p c w, nsmul_eq_mul]
  linarith⟩

theorem exists_bump [NeZero n] (c : IsCompact Q) (p : 0 < δ) : ∃ ψ : Ball.CompactlySupportedFunctions n, ψ.Nonneg ∧ Test.IsTest ψ ∧
    ∀ f r, Continuous f → (∀ u, |f u| ≤ r) → |(∫ u in Q, f u) - ∫ u, ψ u * f u| ≤ 2 * δ * r := by
  obtain ⟨O, sub, o, vol⟩ := c.exists_isOpen_lt_add (μ := volume) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨φ, one, zero, cs, range⟩ := exists_continuous_one_zero_of_isCompact c o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
  obtain ⟨β, l, t, m⟩ := Grand.Jets.exists_smooth_below (n := n) (ε := δ) (.ofFun (G := FarGroup n) φ (range · |>.1) φ.2 cs) p
  rw [mass_eq, mass_eq β] at m
  obtain ⟨ψ, nonneg, test, below, close⟩ : ∃ ψ : Ball.CompactlySupportedFunctions n, ψ.Nonneg ∧ Test.IsTest ψ ∧ (∀ u, ψ u ≤ φ u) ∧ (∫ u, φ u) - ∫ u, ψ u ≤ δ :=
    ⟨⟨⟨fun u => β (Grand.shift u), by fun_prop⟩, β.hasCompactSupport⟩, β.nonneg, t, Maass.Divisor.le_def.1 l, sub_le_comm.1 m.le⟩
  refine ⟨ψ, nonneg, test, fun f r cf le => ?_⟩
  have iφ : Integrable φ := φ.2.integrable_of_hasCompactSupport cs
  have ind {f} (cf : Continuous f) := (integrableOn c cf).integrable_indicator c.measurableSet
  have top : ∫ u, φ u ≤ volume.real Q + δ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add measureReal_nonneg p.le, ofReal_measureReal c.measure_ne_top]
    exact (integral_le_measure (fun u _ => (range u).2) fun u m => (zero m).le).trans vol.le
  have k := norm_integral_le_of_norm_le (f := fun u => Q.indicator f u - ψ u * f u) (((iφ.sub (ind (continuous_const (y := 1)))).add (iφ.sub ψ.integrable)).mul_const r) <| .of_forall fun u => by
    rw [show Q.indicator f u = Q.indicator (fun _ => 1) u * f u by by_cases m : u ∈ Q <;> simp [m], ← sub_mul]
    refine norm_mul_le_of_le ?_ (le u)
    have := below u; have := nonneg u
    by_cases m : u ∈ Q
    · have e : φ u = 1 := one m
      simp [m, abs_le]; constructor <;> linarith
    · simp [m, abs_le]; constructor <;> linarith
  rw [integral_sub (ind cf) (ψ.integrable_mul cf), integral_mul_const, integral_add' (iφ.sub (ind continuous_const)) (iφ.sub ψ.integrable), integral_sub' iφ (ind continuous_const),
    integral_sub' iφ ψ.integrable, integral_indicator c.measurableSet, integral_indicator c.measurableSet] at k
  exact k.trans (mul_le_mul_of_nonneg_right (by simp; linarith) ((abs_nonneg _).trans (le 0)))

variable [NeZero n]

structure IsThin (α₀ : Profile (FarGroup n)) (U : Set (V n)) (α : Profile (FarGroup n)) : Prop where
  similar : Curves.Similar α₀ α
  sub : tsupport (α ∘ shift) ⊆ U

theorem exists_small_shapes (α₀ : Profile (FarGroup n)) (q : 0 < δ) (l : δ ≤ 1 / 4) :
    ∃ C > 0, ∀ U α, IsThin α₀ U α → 0 < α.mass → ∃ S : Shape α δ C, S.Q ⊆ U - U := by
  obtain ⟨C, pC, h⟩ := exists_shapes α₀ q (by linarith)
  refine ⟨C, pC, fun U α t p => ?_⟩
  obtain ⟨S⟩ := h α t.similar p
  have c : IsCompact (tsupport (α ∘ shift)) := α.hasCompactSupport
  have mem (u) (z : S.φ u ≠ 0) : u ∈ tsupport (α ∘ shift) - tsupport (α ∘ shift) := by_contra fun out => by
    have k := S.near u z
    have zero (x : V n) : min (α (shift x)) (α (shift (x - u))) = 0 := le_antisymm (not_lt.1 fun p =>
      out ⟨x, subset_tsupport _ (lt_min_iff.1 p).1.ne', x - u, subset_tsupport _ (lt_min_iff.1 p).2.ne', by simp⟩) (le_min (α.nonneg _) (α.nonneg _))
    simp [drift, zero] at k; linarith
  obtain ⟨u, z⟩ : ∃ u, S.φ u ≠ 0 := by by_contra! z; exact p.not_ge (by simpa [z] using S.bump)
  obtain ⟨a, m, -⟩ := mem u z
  exact ⟨{ S with
    Q := tsupport (α ∘ shift) - tsupport (α ∘ shift), compact := isCompact_sub c c, zero := ⟨a, m, a, m, sub_self a⟩, mem, poles := le_rfl
    vol := (measureReal_mono (sub_subset_sub S.poles S.poles) (isCompact_sub S.compact S.compact).measure_ne_top).trans S.vol }, sub_subset_sub t.sub t.sub⟩

end FormsAsCovers.Blur.Equation
