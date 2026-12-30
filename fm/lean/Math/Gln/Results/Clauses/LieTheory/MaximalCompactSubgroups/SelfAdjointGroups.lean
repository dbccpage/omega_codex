import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace SelfAdj

variable {n : Type} [Fintype n] [DecidableEq n]

def dg (l : n → ℝ) (z : ℂ) : GL n ℂ where
  val := diagonal fun i => Complex.exp (z * l i)
  inv := diagonal fun i => Complex.exp (-z * l i)
  val_inv := by simp [diagonal_mul_diagonal, ← Complex.exp_add]
  inv_val := by simp [diagonal_mul_diagonal, ← Complex.exp_add]

theorem diagonalExp_val (l : n → ℝ) (z : ℂ) : (dg l z).val = diagonal fun i => Complex.exp (z * l i) := rfl

theorem diagonalExp_add₂ (l : n → ℝ) (z w : ℂ) : dg l (z + w) = dg l z * dg l w := by
  apply Units.ext
  simp only [Units.val_mul, diagonalExp_val, diagonal_mul_diagonal, add_mul, Complex.exp_add]

theorem diagonalExp_zero₂ (l : n → ℝ) : dg l 0 = 1 := by
  apply Units.ext
  simp [diagonalExp_val]

theorem star_dg_eq (l : n → ℝ) (z : ℂ) : star (dg l z) = dg l (star z) := by
  apply Units.ext
  rw [Units.coe_star, diagonalExp_val, diagonalExp_val, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext i
  simp [← Complex.exp_conj]

def pw (U : GL n ℂ) (l : n → ℝ) (z : ℂ) : GL n ℂ := U * dg l z * U⁻¹

theorem oneParameterSubgroup_add₃ (U : GL n ℂ) (l : n → ℝ) (z w : ℂ) : pw U l (z + w) = pw U l z * pw U l w := by
  simp only [pw, diagonalExp_add₂]; group

theorem oneParameterSubgroup_zero₅ (U : GL n ℂ) (l : n → ℝ) : pw U l 0 = 1 := by
  simp only [pw, diagonalExp_zero₂]; group

theorem star_pw_eq_of_unitary {U : GL n ℂ} (hU : star U = U⁻¹) (l : n → ℝ) (z : ℂ) : star (pw U l z) = pw U l (star z) := by
  simp only [pw, star_mul, star_inv, hU, star_dg_eq]; group

theorem pw_natCast_mul (U : GL n ℂ) (l : n → ℝ) (z : ℂ) (k : ℕ) : pw U l (k * z) = pw U l z ^ k := by
  induction k with
  | zero => simp [oneParameterSubgroup_zero₅]
  | succ k ih => rw [pow_succ, ← ih, ← oneParameterSubgroup_add₃]; congr 1; push_cast; ring

theorem unit_iff (u : GL n ℂ) : u.valᴴ * u.val = 1 ↔ star u = u⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, Units.ext_iff]; rfl

theorem posDef (h : GL n ℂ) : (star h * h).val.PosDef :=
  PosDef.conjTranspose_mul_self h.val (mulVec_injective_iff_isUnit.2 h.isUnit)

theorem spectral (p : GL n ℂ) (hp : p.val.PosDef) : ∃ (U : GL n ℂ) (l : n → ℝ), star U = U⁻¹ ∧ p = pw U l 1 := by
  refine ⟨Unitary.toUnits hp.1.eigenvectorUnitary, fun i => Real.log (hp.1.eigenvalues i), Units.ext rfl, Units.ext ?_⟩
  refine hp.1.spectral_theorem.trans ?_
  have : (RCLike.ofReal ∘ hp.1.eigenvalues : n → ℂ) = fun i => Complex.exp (1 * (Real.log (hp.1.eigenvalues i) : ℝ)) := by
    funext i
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hp.eigenvalues_pos i)]; rfl
  rw [this]; rfl

def normCpow (z α : ℂ) : ℂ := Complex.exp (z * (Real.log ‖α‖ : ℝ))

theorem psi_mult (z : ℂ) : IsMult (normCpow z) := by
  refine ⟨by simp [normCpow], fun α hα β hβ => ?_⟩
  simp only [normCpow]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hβ), Complex.ofReal_add, mul_add, Complex.exp_add]

theorem part (hP : St_Part) (U : GL n ℂ) (l : n → ℝ) (z : ℂ) : IsPart (normCpow z) (pw U l 1).val (pw U l z).val := by
  have h := hP.conj U (hP.diagonal (normCpow z) fun i => Complex.exp (1 * (l i : ℂ)))
  have e : (normCpow z ∘ fun i => Complex.exp (1 * (l i : ℂ))) = fun i => Complex.exp (z * l i) := by
    funext i
    simp only [Function.comp, normCpow, one_mul, Complex.norm_exp_ofReal, Real.log_exp]
  rw [e] at h
  exact h

theorem diff_entry (U : GL n ℂ) (l : n → ℝ) (i j : n) : Differentiable ℂ fun z => (pw U l z).val i j := by
  have e : (fun z => (pw U l z).val i j) = fun z => ∑ k, U.val i k * Complex.exp (z * l k) * U⁻¹.val k j := by
    funext z
    simp only [pw, Units.val_mul, diagonalExp_val]
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
  rw [e]
  fun_prop

theorem diff_eval (U : GL n ℂ) (l : n → ℝ) (f : MvPolynomial (n × n) ℂ) :
    Differentiable ℂ fun z => f.eval fun q => (pw U l z).val q.1 q.2 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p q hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (diff_entry U l _ _)

theorem entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∀ t : ℝ, F (t * Complex.I) = 0) (z : ℂ) : F z = 0 := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
      exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) (ht.frequently (Eventually.of_forall h).frequently) (Set.mem_univ z)

theorem eq_one {C : Subgroup (GL n ℂ)} (hC : IsCompact (C : Set (GL n ℂ))) {s : GL n ℂ} (hs : s ∈ C) (hp : s.val.PosDef) : s = 1 := by
  obtain ⟨U, l, -, rfl⟩ := spectral s hp
  have key : ∀ (t : ℝ) (i : n), pw U l t ∈ C → t * l i ≤ 0 := by
    intro t i ht
    have hc : Continuous fun g : GL n ℂ => (U⁻¹ * g * U).val i i :=
      (Units.continuous_val.comp (by fun_prop)).matrix_elem i i
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨k, hk⟩ := exists_nat_gt (B / (t * l i))
    have h1 := hB _ (C.pow_mem ht k)
    have h2 : U⁻¹ * pw U l t ^ k * U = dg l (k * t) := by rw [← pw_natCast_mul]; simp only [pw]; group
    have h3 : ((k : ℂ) * t * l i) = ((k * (t * l i) : ℝ) : ℂ) := by push_cast; ring
    simp only [h2, diagonalExp_val, diagonal_apply_eq, h3, Complex.norm_exp_ofReal] at h1
    rw [div_lt_iff₀ hpos] at hk
    linarith [Real.add_one_le_exp (k * (t * l i))]
  have hi : pw U l ((-1 : ℝ) : ℂ) = (pw U l 1)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← oneParameterSubgroup_add₃]; simp [oneParameterSubgroup_zero₅]
  have hl : l = 0 := by
    funext i
    have a := key 1 i (by simpa using hs)
    have b := key (-1) i (hi ▸ C.inv_mem hs)
    simp only [Pi.zero_apply]; linarith
  have : dg l 1 = 1 := by
    apply Units.ext
    simp [diagonalExp_val, hl]
  simp [pw, this]

def uni (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) where
  carrier := {u | u ∈ H ∧ u.valᴴ * u.val = 1}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    rw [unit_iff] at ha' hb'
    exact ⟨H.mul_mem ha hb, (unit_iff _).2 (by rw [star_mul, ha', hb', _root_.mul_inv_rev])⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    rw [unit_iff] at ha'
    exact ⟨H.inv_mem ha, (unit_iff _).2 (by rw [star_inv, ha'])⟩

theorem polar (hS : St_Sqrt) {H : Subgroup (GL n ℂ)} (hH : IsAlg H) (hA : IsSelfAdj H) {h : GL n ℂ} (hh : h ∈ H) :
    ∃ u ∈ uni H, ∃ s : GL n ℂ, h = u * s ∧ s.val.PosDef ∧ (∀ x : GL n ℂ, Commute x (star h * h) → Commute x s) ∧
      s ∈ zariskiClosureGL (uni H : Set (GL n ℂ)) := by
  obtain ⟨h', hh', e⟩ := hA h hh
  obtain rfl : h' = star h := Units.ext e
  obtain ⟨s, hs, hp, hss, hc, hz⟩ := hS n H hH _ (H.mul_mem hh' hh) (posDef h)
  have hst : star s = s := Units.ext hp.1
  refine ⟨h * s⁻¹, ⟨H.mul_mem hh (H.inv_mem hs), (unit_iff _).2 ?_⟩, s, by group, hp,
    fun x hx => Commute.units_val_iff.1 (hc _ (Commute.units_val_iff.2 hx)), hz⟩
  have : star h = s * s * h⁻¹ := by rw [hss]; group
  rw [star_mul, star_inv, hst, this]; group

theorem compact (hZ : St_Zar) {H : Subgroup (GL n ℂ)} (hH : IsAlg H) : IsCompact (uni H : Set (GL n ℂ)) := by
  have b : ∀ g ∈ uni H, ∀ i j, ‖g.val i j‖ ≤ 1 := fun g hg i j =>
    entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 hg.2) i j
  refine hZ.compact _ 1 ?_ fun g hg i j => ⟨b g hg i j, b _ ((uni H).inv_mem hg) i j⟩
  have h1 : IsClosed (H : Set (GL n ℂ)) := by
    rw [Set.Subset.antisymm (subset_zariskiClosureGL (H : Set (GL n ℂ))) hH]
    exact hZ.isClosed _
  exact h1.inter (isClosed_eq (Units.continuous_val.matrix_conjTranspose.matrix_mul Units.continuous_val) continuous_const)

end SelfAdj

open SelfAdj

theorem st_sqrt : St_Zar → St_Part → St_Jordan → St_Sqrt := by
  intro _ hP hJ n _ _ H hH p hp hpos
  obtain ⟨U, l, hU, rfl⟩ := spectral p hpos
  have mem : ∀ z, pw U l z ∈ H := fun z =>
    hH (zariskiClosure_subset_of_subset (by rintro _ ⟨k, rfl⟩; exact subset_zariskiClosureGL _ (H.pow_mem hp k)) (hJ.mem _ _ (psi_mult z) (part hP U l z)))
  refine ⟨pw U l (1 / 2), mem _, ?_, ?_, fun x hx => hP.comm (part hP U l _) hx, fun f hf => ?_⟩
  · have h := posDef (pw U l (1 / 4))
    rw [star_pw_eq_of_unitary hU, ← oneParameterSubgroup_add₃] at h
    have e : star (1 / 4 : ℂ) + 1 / 4 = 1 / 2 := by simp; norm_num
    rwa [e] at h
  · rw [← oneParameterSubgroup_add₃]; norm_num
  · refine entire (diff_eval U l f) (fun t => hf _ ⟨mem _, (unit_iff _).2 ?_⟩) _
    rw [star_pw_eq_of_unitary hU, eq_inv_iff_mul_eq_one, ← oneParameterSubgroup_add₃]
    simp [oneParameterSubgroup_zero₅]

theorem st_selfAdj : St_Zar → St_Sqrt → St_Cartan → St_SelfAdj := by
  intro hZ hS hC n _ _ H hH hA
  refine ⟨uni H, fun _ h => h.1, compact hZ hH, fun C hle hc => ?_, fun C hle hc hK c hcC => ?_, fun k hk h hh hk' => ?_,
    LinearMap.id, fun h hh => ⟨h, ?_, rfl⟩, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨h, hh, e⟩ := hC n H C hH hA hle hc
    exact ⟨h, hh, fun c hc => ⟨H.mul_mem (H.mul_mem hh (hle hc)) (H.inv_mem hh), e c hc⟩⟩
  · obtain ⟨u, hu, s, rfl, hp, -⟩ := polar hS hH hA (hle hcC)
    rw [eq_one hc ((C.mul_mem_cancel_left (hK hu)).1 hcC) hp, mul_one]
    exact hu
  · obtain ⟨u, hu, s, e, -, hcomm, -⟩ := polar hS hH hA hh
    have h1 := (unit_iff _).1 hk'.2
    rw [star_mul, star_mul, star_inv, (unit_iff _).1 hk.2] at h1
    have h2 : k * (star h * h) = star h * h * k := by
      calc k * (star h * h) = k * star h * (h * k * h⁻¹)⁻¹ * (h * k) := by group
        _ = star h * h * k := by rw [← h1]; group
    have h3 : k * s = s * k := hcomm k h2
    refine ⟨u, hu, ?_⟩
    calc h * k * h⁻¹ = u * (s * k) * s⁻¹ * u⁻¹ := by rw [e]; group
      _ = u * k * u⁻¹ := by rw [← h3]; group
  · obtain ⟨u, hu, s, rfl, -, -, hz⟩ := polar hS hH hA hh
    obtain ⟨G, hG⟩ := hZ.group (uni H)
    have hu' := subset_zariskiClosureGL _ hu
    rw [← hG] at hz hu' ⊢
    exact G.mul_mem hu' hz

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
