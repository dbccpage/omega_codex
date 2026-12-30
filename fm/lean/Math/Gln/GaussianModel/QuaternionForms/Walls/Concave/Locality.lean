import Gln.GaussianModel.QuaternionForms.Walls.Concave.Hypotheses

noncomputable section
namespace QuaternionForms.Walls.Concave
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [IsCone H] [Boxed H]
  [LocallyCompactSpace X] {S : Setup H ι} {i : ι} {m : (X → ℝ) → Measure X} {K L U : Set X} {ψ χ w g A A' : X → ℝ} {δ : ℝ}

theorem integral_sub_eq {μ ν : Measure X} (l : MeasurableSet L) (e : μ.restrict Lᶜ = ν.restrict Lᶜ) (a : Integrable g μ) (b : Integrable g ν) :
    ∫ x, g x ∂μ - ∫ x, g x ∂ν = ∫ x in L, g x ∂μ - ∫ x in L, g x ∂ν := by
  rw [← integral_add_compl l a, ← integral_add_compl l b, e]; ring

namespace Setup.IsSlot
variable (M : S.IsSlot i m)
include M

theorem local_of_walls (p : S.Proper i ψ) (q : S.Proper i χ) (o : IsRegion H U) (e : EqOn ψ χ U)
    (W : ∀ f, f = ψ ∨ f = χ → ∀ b, S.Proper i b → S.ProperMinimum i b → ∀ h ∈ H, Continuous h → ∀ (R : ℝ≥0) K, IsCompact K →
      (∀ x ∈ K, h x < R ∧ 1 + tr h R x < f x + b x) → m (fun x => min ((f + b) x) (1 + tr h R x)) (inside H K) = 0) :
    (m ψ).restrict U = (m χ).restrict U := by
  refine restrict_eq_of_local (M.inner _) (M.inner _) o.isOpen.measurableSet fun x n => ?_
  obtain ⟨C, c⟩ := S.bounded (S.potential_add (S.pot p) (S.pot q))
  obtain ⟨h, hH, hc, b, hb, -, near, far⟩ := exists_tilted (o x n) (C + 1)
  obtain ⟨D, d⟩ := S.bounded (S.potential_of_isMin hb)
  obtain ⟨K, box, s, k, -⟩ := exists_box near
  have hb := hb.add (isMin_const zero_le_one)
  obtain ⟨n, np, steep⟩ := S.exists_steep i k (S.potential_of_isMin hb)
  obtain ⟨β, pβ, mβ, le, eq⟩ : ∃ β, S.Proper i β ∧ S.ProperMinimum i β ∧ (∀ y, β y ≤ 1 + (b y + 1)) ∧ ∀ y ∈ K, β y = 1 + (b y + 1) :=
    ⟨_, S.proper_min (S.proper_smul (S.proper_depth i) np) (S.potential_of_isMin hb), .min (.depth np) hb, fun _ => min_le_right ..,
      fun y m => min_eq_right (steep y m).le⟩
  let R := D + (C + 1)
  let E (f : X → ℝ) (x) := min ((f + β) x) (1 + tr h R x)
  have pE {f} (p : S.Proper i f) : S.Proper i (E f) := S.proper_min (S.proper_add p pβ) (S.potential_of_isMin (.tr R hH))
  have null {f} (p : S.Proper i f) (t : f = ψ ∨ f = χ) : (m (E f)).restrict (inside H K) = 0 := by
    refine Measure.restrict_eq_zero.2 (W f t β pβ mβ h hH hc R K k fun y m => ?_)
    have e : h y = b y := s m
    have l : h y < R := e ▸ ENNReal.coe_lt_coe.2 (lt_add_of_le_of_pos (d y) (by positivity))
    rw [tr_of_le l.le, eq y m]
    exact ⟨l, by rw [e, ENNReal.coe_toReal]; linarith [S.nonneg (S.pot p) y]⟩
  have key : ψ + E χ = χ + E ψ := by
    ext y
    simp only [E, Pi.add_apply]
    by_cases n : y ∈ U
    · rw [e n]
    have : (b y + (C + 1) : ℝ≥0) ≤ tr h R y := le_tr (by rw [ENNReal.ofReal_coe_nnreal]; exact far y n) (by simpa [R] using d y)
    push_cast at this
    rw [min_eq_left, min_eq_left] <;> linarith [le y, c y, S.nonneg (S.pot p) y, S.nonneg (S.pot q) y]
  refine ⟨inside H K, isOpen_inside.mem_nhds box, ?_⟩
  simpa [M.add p (pE q), M.add q (pE p), null p, null q] using congr((m $key).restrict (inside H K))

theorem integral_pair (P : S.Pair i L A A') (l : MeasurableSet L) (e : (m A).restrict Lᶜ = (m A').restrict Lᶜ) (p : S.Proper i ψ) :
    ∫ x, A x - A' x ∂m ψ = ∫ x in L, ψ x ∂m A - ∫ x in L, ψ x ∂m A' := by
  have := M.finite
  rw [integral_sub (S.integrable (S.pot P.1)) (S.integrable (S.pot P.2)), M.comm P.1 p, M.comm P.2 p]
  exact integral_sub_eq l e (S.integrable (S.pot p)) (S.integrable (S.pot p))

theorem exists_null (k : IsCompact K) (t : Term H K w) : ∃ ψ, S.Proper i ψ ∧ (∀ x ∈ K, ψ x = 1 + w x) ∧ m ψ (inside H K) = 0 := by
  obtain ⟨h, n, R, c, e⟩ := t.exists_tr k
  have p := S.potential_of_isMin (.tr R n)
  obtain ⟨r, q, l⟩ := S.exists_steep i k p
  refine ⟨_, S.proper_min (S.proper_smul (S.proper_depth i) q) p, fun x m => (e x m).2 ▸ min_eq_right (l x m).le, measure_mono_null ?_ (M.wall R (.depth q) n)⟩
  exact fun x m => ⟨c.continuousAt (nhds_le_boxes m), (e x (inside_subset m)).1, l x (inside_subset m)⟩

theorem null (k : IsCompact K) (t : Term H K w) (p : S.Proper i ψ) (e : ∀ x ∈ K, ψ x = 1 + w x) : m ψ (inside H K) = 0 := by
  have := M.finite
  have := M.inner
  simp only [isOpen_inside.measurableSet.measure_eq_iSup_isCompact (m ψ), ENNReal.iSup_eq_zero]
  intro C s c
  obtain ⟨L, l, o, a, b⟩ := exists_between c s
  obtain ⟨A, A', P, u, u', le⟩ := S.exists_properMinimum_pair_measure_le_integral i c l a
  obtain ⟨χ, q, e', z⟩ := M.exists_null k t
  have loc := M.local_of_walls P.1 P.2 o P.eq fun f t b _ n h m c R K _ e => measure_mono_null (fun x m => by exact ⟨c.continuousAt, e x (inside_subset m)⟩)
    (M.wall R (.add (by obtain rfl | rfl := t <;> assumption) n) m)
  have h : EqOn ψ χ L := fun x m => by rw [e x (inside_subset (b m)), e' x (inside_subset (b m))]
  refine (measureReal_eq_zero_iff).1 (le_antisymm ((le _).trans_eq ?_) measureReal_nonneg)
  simp only [M.integral_pair P l.measurableSet loc p, setIntegral_congr_fun l.measurableSet h]
  rw [← M.integral_pair P l.measurableSet loc q]
  exact integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 z).mono fun x n => sub_eq_zero.2 (P.eq x fun m => n (b m)))

theorem congr_region (p : S.Proper i ψ) (q : S.Proper i χ) (o : IsRegion H U) (e : EqOn ψ χ U) : (m ψ).restrict U = (m χ).restrict U :=
  M.local_of_walls p q o e fun f t b n _ h m c R K k e =>
    M.null (w := tr h R) k ⟨h, m, c.continuousOn, fun x m => ⟨(e x m).1.ne_top, (tr_of_le (e x m).1.le).symm⟩⟩
      (S.proper_min (S.proper_add (by obtain rfl | rfl := t <;> assumption) n) (S.potential_of_isMin (.tr R m))) fun x m => min_eq_right (e x m).2.le

theorem congr (k : IsCompact K) (p : S.Proper i ψ) (q : S.Proper i χ) : Near H K 0 ψ χ →
    (m ψ).restrict (inside H K) = (m χ).restrict (inside H K) := by
  rintro ⟨l, n, e⟩
  obtain ⟨u, w, a, b, h⟩ := exists_terms n
  obtain ⟨α, a, ea, za⟩ := M.exists_null k a
  obtain ⟨β, b, eb, zb⟩ := M.exists_null k b
  simpa [M.add p b, M.add q a, Measure.restrict_eq_zero.2 za, Measure.restrict_eq_zero.2 zb] using
    M.congr_region (U := inside H K) (S.proper_add p b) (S.proper_add q a) isRegion_interior fun x m => by
      have m := inside_subset m
      simp only [Pi.add_apply]
      linarith [ea x m, eb x m, h x, abs_nonpos_iff.1 (e x m)]

variable (k : IsCompact K) (s : L ⊆ inside H K) (o : IsRegion H Lᶜ) (P : S.Pair i L A A') (p : S.Proper i ψ)
include k s o P p

theorem reciprocity : Near H K 0 ψ g → ∫ x, A x - A' x ∂m ψ = ∫ x in L, g x ∂m A - ∫ x in L, g x ∂m A' := by
  rintro ⟨l, n, e⟩
  have := M.finite
  have c := o.isOpen.measurableSet.of_compl
  have r {ψ} := M.integral_pair (ψ := ψ) P c (M.congr_region P.1 P.2 o P.eq)
  have z {ψ} (z : m ψ (inside H K) = 0) : ∫ x, A x - A' x ∂m ψ = 0 :=
    integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 z).mono fun x n => sub_eq_zero.2 (P.eq x fun m => n (s m)))
  obtain ⟨u, w, a, b, h⟩ := exists_terms n
  obtain ⟨α, a, ea, za⟩ := M.exists_null k a
  obtain ⟨β, b, eb, zb⟩ := M.exists_null k b
  have (A : X → ℝ) : ∫ x in L, g x ∂m A = ∫ x in L, ψ x ∂m A + ∫ x in L, β x ∂m A - ∫ x in L, α x ∂m A := by
    rw [← integral_add (S.integrable (S.pot p)) (S.integrable (S.pot b)),
      ← integral_sub (S.integrable (S.potential_add (S.pot p) (S.pot b))) (S.integrable (S.pot a))]
    refine setIntegral_congr_fun c fun x m => ?_
    have m := inside_subset (s m)
    linarith [ea x m, eb x m, h x, abs_nonpos_iff.1 (e x m)]
  linarith [this A, this A', r p, r a, r b, z za, z zb]

theorem reciprocity' (n : Near H K 0 ψ g) (q : S.Pot g) : ∫ x, A x - A' x ∂m ψ = ∫ x, g x ∂m A - ∫ x, g x ∂m A' := by
  have := M.finite
  rw [M.reciprocity k s o P p n, integral_sub_eq o.isOpen.measurableSet.of_compl (M.congr_region P.1 P.2 o P.eq) (S.integrable q) (S.integrable q)]

theorem estimate (q : ∀ A, IntegrableOn g L (m A)) : Near H K δ ψ g →
    |∫ x, A x - A' x ∂m ψ - (∫ x in L, g x ∂m A - ∫ x in L, g x ∂m A')| ≤ δ * ((m A).real L + (m A').real L) := by
  rintro ⟨l, n, e⟩
  have := M.finite
  have t := s.trans inside_subset
  have (A : X → ℝ) : |∫ x in L, ψ x - l x ∂m A - ∫ x in L, g x ∂m A| ≤ δ * (m A).real L := by
    rw [← integral_sub (f := fun x => ψ x - l x)
      ((S.integrable (S.pot p)).sub (((Elem.continuousOn_linear n).integrableOn_compact k).mono_set t)) (q A)]
    exact norm_setIntegral_le_of_norm_le_const (E := ℝ) (measure_lt_top ..) fun x m => e x (t m)
  rw [M.reciprocity k s o P p (g := fun x => ψ x - l x) ⟨l, n, by simp⟩, sub_sub_sub_comm, mul_add]
  exact (abs_sub ..).trans (add_le_add (this A) (this A'))

end Setup.IsSlot
end QuaternionForms.Walls.Concave
