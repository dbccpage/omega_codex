import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Moments

noncomputable section

open Real Set Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local

variable {K : Type} (ψ : K → Circle) (φ : Pt K) (n m : ℤ × ℝ) (z w : ℂˣ)

theorem unitaryChar_add : unitaryChar (n + m) z = unitaryChar n z * unitaryChar m z := by
  simp [unitaryChar, zpow_add₀, add_mul, Complex.exp_add, mul_mul_mul_comm]

@[simp] theorem unitaryChar_zero : unitaryChar 0 z = 1 := by simp [unitaryChar]

@[simp] theorem unitaryChar_one : unitaryChar n 1 = 1 := by simp [unitaryChar]

theorem unitaryChar_mul : unitaryChar n (z * w) = unitaryChar n z * unitaryChar n w := by
  simp [unitaryChar, log_mul, mul_div_mul_comm, mul_zpow, mul_add, add_mul, Complex.exp_add, mul_mul_mul_comm]

@[simp] theorem norm_unitaryChar : ‖unitaryChar n z‖ = 1 := by
  rw [unitaryChar, norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

theorem conj_unitaryChar : conj (unitaryChar n z) = unitaryChar (-n) z :=
  (Complex.inv_eq_conj (by simp)).symm.trans (inv_eq_of_mul_eq_one_right (by simp [← unitaryChar_add]))

@[fun_prop] theorem continuous_unitaryChar : Continuous (unitaryChar n) := by
  have := Units.continuous_val (M := ℂ)
  unfold unitaryChar
  fun_prop (disch := simp)

@[fun_prop] theorem continuous_parameterTrace (P : Multiset (ℤ × ℝ)) : Continuous (parameterTrace P) :=
  continuous_multiset_sum _ fun n _ => continuous_unitaryChar n

@[simp] theorem norm_complexCoord : ‖(complexCoord ψ φ : ℂ)‖ = exp (φ.u / 2) := by
  simp [complexCoord, -Complex.ofReal_exp, Circle.norm_coe]

theorem complexCoord_eq_iff {ψ : K → Circle} {φ z} :
    complexCoord ψ φ = z ↔ φ.u = 2 * log ‖(z : ℂ)‖ ∧ (ψ φ.sheet : ℂ) = z / ‖(z : ℂ)‖ := by
  constructor
  · rintro rfl
    rw [norm_complexCoord]
    simp [complexCoord, mul_div_cancel₀]
  · rintro ⟨u, e⟩
    ext
    simp [complexCoord, -Complex.ofReal_exp, u, e, exp_log, mul_div_cancel₀]

theorem unitaryChar_complexCoord :
    unitaryChar n (complexCoord ψ φ) = (ψ φ.sheet : ℂ) ^ n.1 * Complex.exp ((n.2 * φ.u : ℝ) * Complex.I) := by
  obtain ⟨u, e⟩ := complexCoord_eq_iff.1 (rfl : complexCoord ψ φ = _)
  rw [unitaryChar, ← u, ← e]

theorem continuous_complexCoord [Group K] [TowerGroup K] {ψ : K → Circle} (h : Continuous ψ) : Continuous (complexCoord ψ) :=
  Units.isEmbedding_val₀.continuous_iff.2 (.mul (by fun_prop) (continuous_subtype_val.comp (h.comp TowerGroup.continuous_sheet)))

namespace Groups

structure IsCoefficient (f : ℂˣ → ℂ) : Prop where
  continuous : Continuous f
  finite : ∃ V : Submodule ℂ (ℂˣ → ℂ), V.FG ∧ ∀ a, (fun z => f (a * z)) ∈ V

variable {f g : ℂˣ → ℂ}

theorem IsCoefficient.of_sum {ι : Type*} [Fintype ι] (cont : Continuous f) (a b : ι → ℂˣ → ℂ)
    (eq : ∀ z w, f (z * w) = ∑ i, a i z * b i w) : IsCoefficient f :=
  ⟨cont, _, Submodule.fg_span (finite_range b), fun z =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · z), by ext; simp [eq]⟩⟩

theorem isCoefficient_parameterTrace (P : Multiset (ℤ × ℝ)) : IsCoefficient (parameterTrace P) := by
  classical
  exact .of_sum (ι := P) (by fun_prop) (fun n => unitaryChar n) (fun n => unitaryChar n) fun z w => by
    rw [parameterTrace, ← Multiset.map_univ]
    exact Finset.sum_congr rfl fun _ _ => unitaryChar_mul ..

theorem IsCoefficient.eq (hf : IsCoefficient f) (hg : IsCoefficient g) {z : ℂˣ} (near : f =ᶠ[𝓝 z] g) : f = g := by
  obtain ⟨V, hV, mf⟩ := hf.finite
  obtain ⟨W, hW, mg⟩ := hg.finite
  let Z : Submodule ℂ (ℂˣ → ℂ) :=
    { carrier := {k | k =ᶠ[𝓝 1] 0}
      zero_mem' := EventuallyEq.rfl
      add_mem' := fun a b => by simpa using EventuallyEq.add a b
      smul_mem' := fun c _ a => Eventually.mono a fun _ e => by simp [e] }
  obtain ⟨s, span⟩ := (hV.sup hW).of_le (inf_le_left (b := Z))
  have common : ∀ᶠ w in 𝓝 1, ∀ k ∈ (V ⊔ W) ⊓ Z, k w = 0 :=
    (s.eventually_all.2 fun k hk => (span.le (Submodule.subset_span hk)).2).mono fun w hw =>
      span.ge.trans (Submodule.span_le (p := LinearMap.ker (LinearMap.proj w)).2 hw)
  have closed : IsClosed {a | f =ᶠ[𝓝 a] g} := isClosed_iff_frequently.2 fun a often => by
    obtain ⟨b, hb, close⟩ := (often.and_eventually (((continuous_inv.mul_const a).tendsto' a 1 (inv_mul_cancel a)).eventually
      common.eventually_nhds)).exists
    filter_upwards [((continuous_const_mul b⁻¹).tendsto a).eventually close] with w hw
    simpa [sub_eq_zero] using hw _ ⟨Submodule.sub_mem_sup (mf b) (mg b),
      (((continuous_const_mul b).tendsto' 1 b (mul_one b)).eventually hb).mono fun _ => sub_eq_zero.2⟩
  exact funext fun a => EventuallyEq.eq_of_nhds
    (eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨closed, isOpen_setOf_eventually_nhds⟩ ⟨z, near⟩) a)

theorem exists_forall_eq {ι J : Type} [Finite J] {f g : J → ι → ℂˣ → ℂ} (hf : ∀ τ i, IsCoefficient (f τ i))
    (hg : ∀ τ i, IsCoefficient (g τ i)) (h : ∀ z : ℂˣ, 1 < ‖(z : ℂ)‖ → ∃ τ, ∀ i, f τ i z = g τ i z) :
    ∃ τ, ∀ i z, f τ i z = g τ i z := by
  by_contra! none
  choose i w ne using none
  have := (Units.isOpenEmbedding_val (R := ℂ)).locallyCompactSpace
  obtain ⟨z, out, big⟩ := (dense_iInter_of_isOpen (fun τ => isOpen_ne_fun (hf τ (i τ)).continuous (hg τ (i τ)).continuous)
    fun τ z => mem_closure_iff_frequently.2 (not_eventually.1 fun near =>
      ne τ (congrFun ((hf τ _).eq (hg τ _) near) _))).exists_mem_open
      (isOpen_lt (continuous_const (y := (1 : ℝ))) Units.continuous_val.norm) ⟨.mk0 2 two_ne_zero, by simp⟩
  obtain ⟨τ, eq⟩ := h z big
  exact mem_iInter.1 out τ (eq _)

end Groups

end FontaineMazurTheory.Local
