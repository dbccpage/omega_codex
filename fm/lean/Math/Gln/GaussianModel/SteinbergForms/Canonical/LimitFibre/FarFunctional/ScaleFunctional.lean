import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.NarrowIdeals
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.Hall
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.Gauge

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations RankTwoForms Filling Lifting Filter
open scoped NNRat
variable {n q : ℕ} [NeZero n]

abbrev widen (A : Cox n) (T : ℕ) [NeZero T] : Cox n where
  R := A.R
  sec D := A.sec (T • D)
  one_mem := by simpa using A.one_mem
  mul_mem h k := by rw [smul_add]; exact A.mul_mem h k
  generates {D k δ} p d l := by
    simp only [smul_sub, ← Pi.single_smul]
    exact A.generates (nsmul_pos p (NeZero.ne T)) (by rw [map_nsmul]; exact nsmul_nonneg d T) (by rw [map_nsmul, mul_smul_comm, Pi.smul_apply]; gcongr)

def Marked.widen {A : Cox n} (γ : Marked A q) (T : ℕ) [NeZero T] : Marked (widen A T) q where
  Low p t := γ.Low p (T * t)
  low_zero p h := by rw [mul_zero]; exact γ.low_zero p h
  low_mono h l := γ.low_mono h (by gcongr)
  low_mul h k := by rw [mul_add]; exact γ.low_mul h k
  ϖ t := γ.ϖ (T * t)
  ϖ_mem _ := by simpa using γ.ϖ_mem _
  ϖ_comm _ := γ.ϖ_comm _
  low_ϖ p _ := γ.low_ϖ p _
  divide := γ.divide
  one_mem e := by dsimp only; rw [← map_nsmul]; exact γ.one_mem _
  relation {J ε} k two p := by
    have pT := NeZero.pos T
    obtain ⟨t, pt, h⟩ := γ.relation (ε := T * ε) k two (by positivity)
    have e (x : ℚ≥0) (f : Exp n) : T • x • f = (T * x) • f := by rw [mul_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨t / T, by positivity, by simpa only [smul_sub, ← map_nsmul, Finset.smul_sum, e, mul_left_comm (T : ℚ≥0), mul_div_cancel₀ t (NeZero.natCast_ne T ℚ≥0)] using h⟩

variable (A : Cox n) (T : ℕ)

def stretch : A.Sum →+* A.Sum := AddMonoidAlgebra.mapDomainRingHom _ (nsmulAddMonoidHom T)

omit [NeZero n] in
theorem stretch_single (D a) : stretch A T (.single D a) = .single (T • D) a := by simp [stretch]

omit [NeZero n] in
theorem stretch_mem [NeZero T] (w) : (widen A T).form w 0 ≤ (A.form (T • w) 0).comap (stretch A T).toAddMonoidHom.toRatLinearMap := Submodule.span_le.2 <| by
  rintro _ ⟨D, x, a, m, o, s, -, rfl⟩
  exact Submodule.subset_span ⟨T • D, T • x, a, m, by rw [map_nsmul]; exact nsmul_nonneg o T, fun k => by rw [map_nsmul, ← smul_add, map_nsmul, Pi.smul_apply, s]; simp,
    zero_le, by rw [map_nsmul, ← smul_add]; exact (stretch_single ..).symm⟩

omit [NeZero n] in
theorem stretch_ideal [NeZero T] (γ : Marked A q) (p w u d) :
    (γ.widen T).ideal p w u d ≤ (γ.ideal p (T * w) (T * u) (T • d)).comap (stretch A T).toAddMonoidHom.toRatLinearMap := Submodule.span_le.2 <| by
  rintro _ ⟨D, x, a, m, l, o, lt, s, rfl⟩
  exact Submodule.subset_span ⟨T • D, T • x, a, m, l, by rw [map_nsmul]; exact nsmul_nonneg o T, fun k => by rw [map_nsmul]; simpa [NeZero.pos] using lt k,
    fun k => by rw [map_nsmul, ← smul_add, map_nsmul, Pi.smul_apply, s]; simp, by rw [map_nsmul, ← smul_add]; exact (stretch_single ..).symm⟩

variable (n q) [NeZero q]

theorem exists_side : ∃ U : ℕ, ∀ᶠ W : ℕ in atTop, ∀ {A : Cox n} (γ : Marked A q), ∃ F : Nets.Functional (fun _ => (γ.weak (2 * (degree n q : ℚ≥0)⁻¹) (degree n q)⁻¹).parts) (farSides n q) U,
    F.IsLong ∧ ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z S} {T : ℕ} {c : ℝ} {l : U ≤ W} (φ : A.Sum →+* Y.germs S), 0 ≤ c →
      (∀ {p d s}, s ∈ γ.ideal p (2 * (degree n q : ℚ≥0)⁻¹) (degree n q)⁻¹ (Scheme.weight d) → Y.Low (if Z · = p then T * c / degree n q else 0) (φ s)) →
        Y.Sided Z (F.mono l) c T φ := (Marked.exists_number n q).imp fun U number => by
  filter_upwards [exists_faint n U _ (ν := farSides n q) fun _ => ite_mem.2 ⟨fun _ => Scheme.beta_mem n q, fun _ => zero_mem _⟩, eventually_ge_atTop (degree n q)] with W faint big A γ
  obtain ⟨F, long⟩ := number γ (η := (degree n q)⁻¹) (by positivity) (inv_mul_le_one.trans (by simp))
  exact ⟨F, long, fun φ pc low mem p e C N tor slight => faint F p e tor fun a d l w s m =>
    slight a d l w _ (mem (Lifting.Forms.mem_hom (γ.ideal_le m) rfl)) ((low m).mono fun _ => by dsimp only; split; exacts [by gcongr, le_rfl])⟩

theorem exists_wide : ∀ᶠ W in atTop, ∀ [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {Y : Fibre n K} {Z S c} {A : Cox n} {γ : Marked A q},
    γ.Action Y Z S c → S.Countable → ∀ T [NeZero T], Nonempty (Y.Wide Z S q W c T) := by
  obtain ⟨U, side⟩ := exists_side n q
  filter_upwards [side, eventually_ge_atTop U] with W side le _ K _ _ _ Y Z S c A γ σ cS T _
  have pc : 0 < c := σ.pos
  have pT := NeZero.pos T
  obtain ⟨F, -, h⟩ := side (γ.widen T)
  obtain ⟨φ, e⟩ : ∃ φ : A.Sum →+* Y.germs S, ∀ s, σ.eval (stretch A T s) = φ s := ⟨(σ.eval.codRestrict _ (σ.gauge 0 one_pos).germ).comp (stretch A T), fun _ => rfl⟩
  have eφ (D a) : σ.res a * σ.unit (T • D) = (φ (.single D a)).1 := by rw [← e, stretch_single, σ.eval_single]
  have mem {a b s} (m : s ∈ (widen A T).scheme.nets.hom a b) : φ s ∈ (Y.widths S).hom (T * a ·) (T * b ·) := by
    obtain rfl | ⟨d, rfl, k⟩ := Lifting.Forms.hom_cases m; · rw [map_zero]; exact zero_mem _
    change (φ s).1 ∈ Y.sec S _
    rw [← e, show (fun k => (T * (a + d) k : ℝ)) - (fun k => (T * a k : ℝ)) = fun k => ((T • Scheme.weight d) k : ℝ) by ext; simp; ring]; exact σ.eval_mem (stretch_mem A T _ k)
  refine ⟨(widen A T).scheme.nets, _, φ, mem, fun k i => ⟨σ.unit.toMonoidHom.toHomUnits (.ofAdd (T • Poles.axis k i)), .trans ?_ (eφ ..), ?_, ?_⟩,
    ⟨_, ?_, (eφ ..).symm.trans (by rw [smul_zero, AddChar.map_zero_eq_one, mul_one]; exact σ.scalar (T * (degree n q : ℚ≥0)⁻¹))⟩, F.mono le,
    h φ pc.le fun {p d s} m => ?_⟩
  · rw [map_one, one_mul]; exact congrArg (σ.unit <| T • ·) (by ext a b; by_cases a = k <;> by_cases b = i <;> simp [Poles.ofExp, Scheme.coord, *])
  · rw [← map_nsmul]; exact σ.unit_mem _
  · rw [← map_nsmul, ← map_neg]; exact σ.unit_mem _
  · positivity
  have := stretch_ideal A T γ _ _ _ _ m
  rw [← map_nsmul Scheme.weight] at this; rw [← e]
  convert (σ.gauge _ (u := T * (degree n q : ℚ≥0)⁻¹) (by positivity)).low (p := p) (a := T • d) this using 3; exacts [by push_cast; ring, rfl]

end SteinbergForms.Canonical.Limit
