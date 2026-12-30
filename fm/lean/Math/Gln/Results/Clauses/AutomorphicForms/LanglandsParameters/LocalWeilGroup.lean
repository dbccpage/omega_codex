import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonSteps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.DecompositionGroup
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.UnitQuaternions

set_option autoImplicit false

open NumberField Matrix Complex Topology
open scoped ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Weil WeilDeligne WeilReal phase norm_pow_sub)

section
variable (L : Langlands) (p : ℕ) [hp : Fact p.Prime]

def weilMap : Weil p →* L.Z := (L.fin p).toMonoidHom.comp (MonoidHom.inl _ _)

theorem res_apply (w : Weil p) (a) : L.padic p (L.gal (L.fin p (w, 1)) a) = w.val.1 (L.padic p a) := L.gal_fin p (w, 1) a

theorem res_injective : Function.Injective fun w : Weil p => L.gal (L.fin p (w, 1)) := by
  refine (injective_iff_map_eq_one (L.gal.toMonoidHom.comp (weilMap L p))).2 fun w h => ?_
  have h : L.gal (L.fin p (w, 1)) = 1 := h
  have k : w.val.1 = 1 := eq_one_of_fixes (L.padic p) fun a => by rw [← res_apply, h]; rfl
  obtain ⟨a, b, e, j⟩ := w.2
  rw [k] at j
  have : a = b := by
    by_contra n
    rcases lt_or_gt_of_ne n with l | l
    · obtain ⟨x, hx, t⟩ := not_frob (p := p) l
      have := j x hx
      rw [AlgEquiv.one_apply, t, norm_one] at this
      exact lt_irrefl _ this
    · obtain ⟨x, hx, t⟩ := not_frob (p := p) l
      have := j x hx
      rw [AlgEquiv.one_apply, norm_sub_rev, t, norm_one] at this
      exact lt_irrefl _ this
  rw [this, sub_self] at e
  exact Subtype.ext (Prod.ext k (Multiplicative.toAdd.injective e))

theorem mem_iff (σ : GQ) (x : 𝓞 Qb) (m n : ℕ) :
    (σ • x) ^ m - x ^ n ∈ primeOf (L.padic p) ↔ ‖L.padic p (σ x) ^ m - L.padic p x ^ n‖ < 1 := by
  rw [mem_primeOf, ← map_pow (L.padic p), ← map_pow (L.padic p), ← map_sub]; rfl

theorem deg_iff (σ : GQ) (n : ℤ) : Deg (primeOf (L.padic p)) p σ n ↔ ∃ w : Weil p, w.val.2.toAdd = n ∧ L.gal (L.fin p (w, 1)) = σ := by
  constructor
  · rintro ⟨a, b, e, h⟩
    have pr := (primeOf_max (L.padic p)).isPrime
    obtain ⟨τ, hτ⟩ := exists_ext (L.padic p) σ (Ideal.ext fun x => by
      change _ ↔ σ • x ∈ primeOf (L.padic p)
      rw [← pr.pow_mem_iff_mem (p ^ a) (pow_pos hp.out.pos _), ← pr.pow_mem_iff_mem (r := σ • x) (p ^ b) (pow_pos hp.out.pos _)]
      exact ⟨fun k => by simpa using add_mem (h x) k, fun k => by simpa using sub_mem k (h x)⟩)
    refine ⟨⟨(τ, Multiplicative.ofAdd n), a, b, e, fun x hx => ?_⟩, rfl, AlgEquiv.ext fun c => (L.padic p).injective ((res_apply L p _ c).trans (hτ c))⟩
    obtain ⟨y, hy⟩ := approx (L.padic p) hx one_pos
    have h1 := (mem_iff L p σ y _ _).1 (h y)
    have ny := norm_int (L.padic p) y
    rw [← hτ] at h1
    have h2 := (norm_pow_sub (x := τ x) (y := τ (L.padic p y)) (by rwa [norm_aut]) (by rwa [norm_aut]) (p ^ b)).trans_lt (by rwa [← map_sub, norm_aut])
    have h3 := (norm_pow_sub ny hx (p ^ a)).trans_lt (by rwa [norm_sub_rev])
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)) h3)
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
  · rintro ⟨w, rfl, rfl⟩
    obtain ⟨a, b, e, h⟩ := w.2
    exact ⟨a, b, e, fun x => (mem_iff L p _ x _ _).2 (by rw [res_apply]; exact h _ (norm_int _ x))⟩

def ofLocalWeilElement (σ : GQ) : L.Z := L.fin p (Function.invFun (fun w : Weil p => L.gal (L.fin p (w, 1))) σ, 1)

theorem wOf_res (w : Weil p) : ofLocalWeilElement L p (L.gal (L.fin p (w, 1))) = L.fin p (w, 1) :=
  congrArg (fun w => L.fin p (w, 1)) (Function.leftInverse_invFun (res_injective L p) w)

theorem gal_fin_eq (g : WeilDeligne p) : L.gal (L.fin p g) = L.gal (L.fin p (g.1, 1)) :=
  AlgEquiv.ext fun a => (L.padic p).injective ((L.gal_fin p g a).trans (res_apply L p g.1 a).symm)

theorem wOf_cont {U : Set L.Z} (hU : U ∈ 𝓝 (1 : L.Z)) :
    ∃ A : Finset Qb, ∀ σ, Deg (primeOf (L.padic p)) p σ 0 → (∀ a ∈ A, σ a = a) → ofLocalWeilElement L p σ ∈ U := by
  have c : Continuous (weilMap L p) := (L.fin p).continuous.comp (Continuous.prodMk_left 1)
  have h := c.continuousAt (x := 1) (by rwa [map_one])
  rw [Filter.mem_map, nhds_induced, Filter.mem_comap] at h
  obtain ⟨T, hT, k⟩ := h
  obtain ⟨a, ha⟩ := exists_fix (L.padic p) ((Continuous.prodMk_left (1 : Multiplicative ℤ)).continuousAt (x := 1) hT)
  refine ⟨{a}, fun σ d f => ?_⟩
  obtain ⟨w, e, rfl⟩ := (deg_iff L p σ 0).1 d
  rw [wOf_res]
  have := ha w.val.1 (by rw [← res_apply, f a (Finset.mem_singleton_self a)])
  have e : w.val = (w.val.1, 1) := Prod.ext rfl (Multiplicative.toAdd.injective e)
  exact k (show w.val ∈ T by rw [e]; exact this)
end

def weilRealQuaternionJ : WeilReal := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩
def bar : ℂˣ →* WeilReal :=
  (Units.map (Quaternion.ofComplex.toRingHom.comp (starRingEnd ℂ)).toMonoidHom).codRestrict _ fun _ => .inl ⟨rfl, rfl⟩

theorem bar_val (u : ℂˣ) : (bar u).1.val = (conj (u : ℂ) : ℂ) := rfl

theorem bar_cont : Continuous bar :=
  Continuous.subtype_mk (Continuous.units_map _ (Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp continuous_conj)) _

theorem phase_bar (u : ℂˣ) : phase (bar u) ≠ 0 := by
  refine div_ne_zero ?_ (by exact_mod_cast norm_ne_zero_iff.2 (bar u).1.ne_zero)
  rw [bar_val, Quaternion.re_coeComplex, Quaternion.imI_coeComplex, re_add_im]
  simp

theorem phase_j : phase weilRealQuaternionJ = 0 := by
  refine div_eq_zero_iff.2 (.inl ?_)
  simp [weilRealQuaternionJ]

def datum (L : Langlands) (e : Metric.sphere (0 : Quaternion ℝ) 1 ≃ₜ* SU2) : Datum where
  Z := L.Z
  gal := L.gal.toMonoidHom
  onto := L.onto
  isOpen a := (stabilizer_isOpen_of_isIntegral a).preimage L.gal.continuous
  P p := haveI : Fact p.1.Prime := ⟨p.2⟩; primeOf (L.padic p.1)
  max p := haveI : Fact p.1.Prime := ⟨p.2⟩; ⟨primeOf_max _, prime_mem _⟩
  w p := haveI : Fact p.1.Prime := ⟨p.2⟩; ofLocalWeilElement L p.1
  w_mul p σ τ m n h k := by
    haveI : Fact p.1.Prime := ⟨p.2⟩
    obtain ⟨v, -, rfl⟩ := (deg_iff L p.1 σ m).1 h
    obtain ⟨w, -, rfl⟩ := (deg_iff L p.1 τ n).1 k
    have : L.fin p.1 (v, 1) * L.fin p.1 (w, 1) = L.fin p.1 (v * w, 1) := (map_mul (weilMap L p.1) v w).symm
    rw [← map_mul, wOf_res, wOf_res, this, wOf_res]
  w_gal p σ n h := by
    haveI : Fact p.1.Prime := ⟨p.2⟩
    obtain ⟨v, -, rfl⟩ := (deg_iff L p.1 σ n).1 h
    rw [wOf_res]; rfl
  w_cont p _ h := haveI : Fact p.1.Prime := ⟨p.2⟩; wOf_cont L p.1 h
  s p := haveI : Fact p.1.Prime := ⟨p.2⟩; (L.fin p.1).toMonoidHom.comp ((MonoidHom.inr _ _).comp e.symm.toMulEquiv.toMonoidHom)
  s_cont p := haveI : Fact p.1.Prime := ⟨p.2⟩; (L.fin p.1).continuous.comp ((Continuous.prodMk_right 1).comp e.symm.continuous)
  s_gal p c := by
    haveI : Fact p.1.Prime := ⟨p.2⟩
    exact AlgEquiv.ext fun a => (L.padic p.1).injective (L.gal_fin p.1 (1, e.symm c) a)
  comm p σ n c h := by
    haveI : Fact p.1.Prime := ⟨p.2⟩
    obtain ⟨v, -, rfl⟩ := (deg_iff L p.1 σ n).1 h
    rw [wOf_res]
    change L.fin p.1 (v, 1) * L.fin p.1 (1, e.symm c) = L.fin p.1 (1, e.symm c) * L.fin p.1 (v, 1)
    rw [← map_mul, ← map_mul]; simp
  e := L.complex
  ι := L.inf.toMonoidHom.comp bar
  ι_cont := L.inf.continuous.comp bar_cont
  ι_gal u := AlgEquiv.ext fun a => L.complex.injective ((L.gal_inf (bar u) a).trans (if_neg (phase_bar u)))
  j := L.inf weilRealQuaternionJ
  j_sq := by
    change _ = L.inf (bar (-1))
    rw [← map_mul]
    refine congrArg _ (Subtype.ext (Units.ext ?_))
    rw [bar_val]
    ext <;> simp [weilRealQuaternionJ]
  j_conj u u' h := by
    change L.inf weilRealQuaternionJ * L.inf (bar u) = L.inf (bar u') * L.inf weilRealQuaternionJ
    rw [← map_mul, ← map_mul]
    refine congrArg _ (Subtype.ext (Units.ext ?_))
    change weilRealQuaternionJ.1.val * (bar u).1.val = (bar u').1.val * weilRealQuaternionJ.1.val
    rw [bar_val, bar_val, h]
    ext <;> simp [weilRealQuaternionJ]
  j_gal a := (L.gal_inf weilRealQuaternionJ a).trans (if_pos phase_j)

theorem s_datum : St_datum := fun L => by
  obtain ⟨e, he'⟩ := exists_unit
  have he : ∀ y, (e y).val = quaternionMatrix y := fun y => by rw [he']; rfl
  refine ⟨datum L e, ContinuousMulEquiv.refl _, fun _ => rfl, fun _ _ _ => Iff.rfl, fun p _ => ⟨res_injective L p, deg_iff L p⟩, ⟨e, he⟩, fun p _ g c h => ?_, rfl,
    fun u => ⟨bar u, rfl, rfl⟩, ⟨weilRealQuaternionJ, rfl, rfl⟩⟩
  obtain rfl : c = e g.2 := Subtype.ext (h.trans (he g.2).symm)
  change L.fin p g = ofLocalWeilElement L p (L.gal (L.fin p g)) * L.fin p (1, e.symm (e g.2))
  rw [gal_fin_eq, wOf_res, ← map_mul, e.symm_apply_apply]
  simp

end MainClauses.ArithmeticGeometry.Param
