import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.CyclotomicCharacter
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder
import Gln.Results.Clauses.IntegralRepresentations.ScalarDescent
import Gln.Results.Clauses.IntegralRepresentations.TransportOfStructure
import Gln.Results.Clauses.IntegralRepresentations.Towers
import Gln.Results.Clauses.IntegralRepresentations.EulerProducts
import Gln.Results.Clauses.IntegralRepresentations.PadicModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Polynomial Filter Topology Matrix
open scoped Classical ComplexConjugate

namespace ConstituentGrowth

open TransportOfStructure in
theorem growth_of_matches {D D' : Datum} (M : D.Matches D') (h : D'.Growth) : D.Growth := by
  intro ℓ r d _ R ι T S α F hR hT hS hg hα hF
  refine h ℓ r d _ ι _ (M.b '' S) (fun v => α (M.b.symm v)) F (admissible M hR) (occurs_push M hT) (hS.image _)
    ((forall_place M).2 fun v hv => good M (hg v (by simpa using hv))) ?_ ?_
  · simpa only [forall_place M, forall_group M, M.frob, push_apply, Equiv.symm_apply_apply, M.b.injective.mem_set_image] using hα
  simp only [forall_group M, push_apply, M.cyc]
  refine ⟨fun s hs => ?_, hF.holomorphic, hF.riemann, hF.count⟩
  let c : (Sᶜ : Set D.P) ≃ ((M.b '' S)ᶜ : Set D'.P) := M.b.subtypeEquiv (by simp)
  refine c.hasProd_iff.1 ((hF.hasProd s hs).congr_fun fun v => ?_)
  change factorOf (α (M.b.symm (M.b v))) (D'.norm (M.b v)) s = _
  rw [Equiv.symm_apply_apply, M.norm]

theorem re_sub_half (s : ℂ) (w : ℕ) : (s - w / 2).re = s.re - w / 2 := by simp

theorem re_add_half (s : ℂ) (w : ℕ) : (s + w / 2).re = s.re + w / 2 := by simp

theorem growth_shift {F : ℂ → ℂ} (h : Growth F (1 / 2)) (w : ℕ) : Growth (fun s => F (s - w / 2)) (((w : ℝ) + 1) / 2) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨|C|, fun s hs => (hC _ (by rw [re_sub_half]; linarith)).trans ?_⟩
  have : ‖s - w / 2‖ ≤ ‖s‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq s, re_sub_half, show (s - w / 2).im = s.im by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [w.cast_nonneg (α := ℝ)])
  gcongr
  exact le_abs_self C

end ConstituentGrowth

open ConstituentGrowth

open PadicModel in
theorem growth (hnumberFieldArith : NumberFieldArithmeticProperties) (hraw : AdicLFunctionGrowth) : St_growth := by
  intro K _ _ ℓ n d w _ ρ U ι S hρ hU hw hS hgood
  have hsf := series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces
  obtain ⟨r, R, e, hR⟩ := model hnumberFieldArith entries restriction hsf places irred_map split_unique flag_charpoly series charpoly_of_traces K ℓ n ρ hρ
  have hg (v) (hv : v ∉ S) := hR.good v (hgood v hv)
  obtain ⟨α, F, hα, hF⟩ := (hnumberFieldArith K).riemannUnitary ℓ r d R _ _ S hR.admissible (hR.occurs ι U hU) hS hg
  obtain ⟨k, _, ⟨M⟩⟩ := «matches» discr K
  have hG := growth_of_matches M (hraw k) ℓ r d R _ _ S α F hR.admissible (hR.occurs ι U hU) hS hg hα hF
  have hiff : (∃ j : ℤ, ∀ σ, U.complex ι σ = (ι.comp (algebraMap _ _)) ((ofField K).cyc ℓ σ) ^ j • 1) ↔
      Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 := by
    refine (exists_congr fun j => forall_congr' fun σ => complex_eq_iff U ι σ j).trans ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
    · have h2 := weight_eq places frobenius (cyclotomic_facts places) ι hU.1.1 hw j hj
      obtain rfl : j = (w / 2 : ℕ) := by omega
      exact ⟨⟨w / 2, by omega⟩, by simpa only [zpow_natCast] using hj⟩
    · exact ⟨(w / 2 : ℕ), by simpa only [zpow_natCast] using h.2⟩
  rw [if_congr hiff rfl rfl] at hF
  have hL := shift _ _ S w _ F (fun ho => ite_eq_right fun h => Nat.not_even_iff_odd.2 ho h.1) hF
  refine ⟨_, ⟨fun s hs => (hL.hasProd s hs).congr_fun ?_, hL.holomorphic, hL.riemann, hL.count⟩, growth_shift hG w⟩
  rintro ⟨v, hv⟩
  obtain ⟨σ, hσ⟩ := exists_frobenius frobenius v
  change factorOf ((U.localPolynomial v).map ι).roots (norm v) s = factorOf (α v) (norm v) (s - w / 2)
  rw [hα v hv σ hσ, («local» K ℓ d U v).2 σ (unramified_of_constituent hU (hgood v hv)) hσ, complex_apply, charpoly_map]
  refine (factorOf_unitary (two_pos.trans_le ((places K).two_le v)) (fun z hz => ?_) s).symm
  rw [(IsAlgClosed.splits _).roots_map] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  exact norm_of_isWeilInteger (hw v σ (hgood v hv) hσ y hy) ι

namespace ConstituentGrowth

def ZeroFree (u : ℂ → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ u s ∧ u s ≠ 0

theorem ZeroFree.mul {u v : ℂ → ℂ} (hu : ZeroFree u) (hv : ZeroFree v) : ZeroFree fun s => u s * v s :=
  fun s hs => ⟨(hu s hs).1.mul (hv s hs).1, mul_ne_zero (hu s hs).2 (hv s hs).2⟩

theorem ZeroFree.inv {u : ℂ → ℂ} (hu : ZeroFree u) : ZeroFree fun s => (u s)⁻¹ :=
  fun s hs => ⟨(hu s hs).1.inv (hu s hs).2, inv_ne_zero (hu s hs).2⟩

theorem zeroFree_prod {I : Type} {T : Multiset I} {u : I → ℂ → ℂ} (h : ∀ i ∈ T, ZeroFree (u i)) :
    ZeroFree fun s => (T.map fun i => u i s).prod := by
  induction T using Multiset.induction with
  | empty => simp [ZeroFree]
  | cons i T ih =>
    rw [Multiset.forall_mem_cons] at h
    simpa only [Multiset.map_cons, Multiset.prod_cons] using h.1.mul (ih h.2)

theorem zeroFree_cpow {Q : ℂ} (hQ : Q ≠ 0) : ZeroFree fun s => Q ^ s :=
  fun s _ => ⟨differentiableAt_id.const_cpow (.inl hQ), by simp [hQ]⟩

theorem zeroFree_gamma {m : ℂ} (hm : 0 ≤ m.re) : ZeroFree fun s => Complex.Gammaℝ (s + m) := by
  have : ZeroFree fun s => (Complex.Gammaℝ (s + m))⁻¹ := fun s hs =>
    ⟨Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m) s,
      inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (add_pos_of_pos_of_nonneg hs hm))⟩
  simpa only [inv_inv] using this.inv

theorem zeroFree_term (p : Nat.Primes) {x : ℂ} (hx : ‖x‖ ≤ 1) : ZeroFree fun s => 1 - x * (p : ℂ) ^ (-s) := by
  refine fun s hs => ⟨((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 p.2.ne_zero))).const_mul x).const_sub 1 s, ?_⟩
  have : factorOf {x} p s ≠ 0 := EulerProductModification.factorOf_ne_zero p.2.two_le fun z hz =>
    Multiset.mem_singleton.1 hz ▸ hx.trans_lt (Real.one_lt_rpow (Nat.one_lt_cast.2 p.2.one_lt) hs)
  simpa [factorOf] using this

theorem zeroFree_eval {R : FiniteProduct} (h : ∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) : ZeroFree R.eval :=
  (zeroFree_prod (T := R.num) fun e he => zeroFree_term e.1 (h e (Multiset.mem_add.2 (.inl he)))).mul
    (zeroFree_prod (T := R.den) fun e he => zeroFree_term e.1 (h e (Multiset.mem_add.2 (.inr he)))).inv

theorem exists_mul {R₁ R₂ : FiniteProduct} (h₁ : ∀ e ∈ R₁.num + R₁.den, ‖e.2‖ ≤ 1) (h₂ : ∀ e ∈ R₂.num + R₂.den, ‖e.2‖ ≤ 1) :
    ∃ R : FiniteProduct, (∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) ∧ ∀ s, R.eval s = R₁.eval s * R₂.eval s := by
  refine ⟨⟨R₁.num + R₂.num, R₁.den + R₂.den⟩, fun e he => ?_, fun s => ?_⟩
  · rw [add_add_add_comm] at he
    exact (Multiset.mem_add.1 he).elim (h₁ e) (h₂ e)
  · simp only [FiniteProduct.eval, Multiset.map_add, Multiset.prod_add, div_mul_div_comm]

theorem exists_shift {R : FiniteProduct} (h : ∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) (w : ℕ) :
    ∃ R' : FiniteProduct, (∀ e ∈ R'.num + R'.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ ((w : ℝ) / 2)) ∧ ∀ s, R'.eval s = R.eval (s - w / 2) := by
  let f (e : Nat.Primes × ℂ) : Nat.Primes × ℂ := (e.1, e.2 * (e.1 : ℂ) ^ ((w : ℂ) / 2))
  refine ⟨⟨R.num.map f, R.den.map f⟩, ?_, fun s => ?_⟩
  · rw [← Multiset.map_add, Multiset.forall_mem_map_iff]
    intro e he
    simp only [f]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos e.1.2.pos, Complex.div_ofNat_re, Complex.natCast_re]
    exact mul_le_of_le_one_left (by positivity) (h e he)
  · have (p : Nat.Primes) : (p : ℂ) ^ (-(s - w / 2)) = (p : ℂ) ^ ((w : ℂ) / 2) * (p : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 p.2.ne_zero), neg_sub, sub_eq_add_neg]
    simp only [FiniteProduct.eval, Multiset.map_map, Function.comp_apply, f, this, mul_assoc]

theorem re_weilShifts_nonneg {A B : Multiset ℝ} {C : Multiset (ℝ × ℕ)} {m : ℂ} (h : m ∈ weilShifts A B C) : 0 ≤ m.re := by
  simp only [weilShifts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_bind, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at h
  rcases h with (⟨β, -, rfl⟩ | ⟨β, -, rfl⟩) | ⟨e, -, rfl | rfl⟩ <;> norm_num <;> positivity

theorem gamma_eq (D : CompletionData) (w : ℕ) (s : ℂ) :
    D.gamma w s = ((D.shifts w).map fun m => Complex.Gammaℝ (s - w / 2 + m)).prod := by
  have (h : ℕ) : Complex.Gammaℝ (s - w / 2 + (w / 2 - h)) * Complex.Gammaℝ (s - w / 2 + (w / 2 - h + 1)) = Complex.Gammaℂ (s - h) := by
    rw [← add_assoc, sub_add_sub_cancel, Complex.Gammaℝ_mul_Gammaℝ_add_one]
  simp only [CompletionData.gamma, CompletionData.shifts, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, add_zero, Multiset.map_bind, Multiset.prod_bind, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, this]

theorem pole_eq {w m : ℕ} (hm : Odd w → m = 0) (s : ℂ) : (s - (w / 2 : ℕ) - 1) ^ m = (s - w / 2 - 1) ^ m := by
  rcases Nat.even_or_odd w with hw | hw
  · simp [Nat.cast_div_charZero hw.two_dvd]
  · simp [hm hw]

end ConstituentGrowth

theorem completion_one (hgrowth : St_growth) (hadic : St_adic) (hraw : AdicFamilyCompletion) (hshifts : St_shifts) (hpoles : St_poles)
    (hregroup : EulerProductRegrouping) (horder : St_order) : St_completion_one := by
  intro K _ _ ℓ n d w _ ρ U ι S hρ hU hw hS hgood
  obtain ⟨F, hF, hG⟩ := hgrowth K ℓ n d w ρ U ι S hρ hU hw hS hgood
  set m : ℕ := if Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 then 1 else 0
  have hm (ho : Odd w) : m = 0 := ite_eq_right fun h => Nat.not_even_iff_odd.2 ho h.1
  clear_value m
  obtain ⟨β, A, B, C, R₁, P, Q, η, Ξ, hβ, hβP, htypes, hΞ⟩ := hraw ℓ _ _ w (hadic K ℓ n d w ρ U ι hρ hU hw)
  obtain ⟨a, b, H, hodd, hH, hdeg, hμ⟩ := hshifts A B C _ w htypes
  obtain ⟨R₂, hR₂, hreg⟩ := hregroup K ℓ n d w ρ U ι S β hU hw hS hgood hβ hβP
  obtain ⟨R, hR, hmul⟩ := exists_mul hΞ.norm_R hR₂
  have hQ : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΞ.Q_pos.ne'
  let u (s : ℂ) : ℂ := (Q : ℂ) ^ s * ((weilShifts A B C).map fun m => Complex.Gammaℝ (s + m)).prod * R.eval s
  have hu : ZeroFree u :=
    ((zeroFree_cpow hQ).mul (zeroFree_prod fun _ h => zeroFree_gamma (re_weilShifts_nonneg h))).mul (zeroFree_eval hR)
  have hprod (s : ℂ) (hs : 1 < s.re) :
      Ξ s = (P.map fun τ : ℝ => (s - τ * .I) * (s - τ * .I - 1)).prod * u s * (F (s + w / 2) / (s - 1) ^ m) := by
    obtain ⟨L, hL, h⟩ := hΞ.product s hs
    rw [h, hreg s _ L hs (hF.hasProd _ (by rw [re_add_half]; linarith)) hL, pole_eq hm, add_sub_cancel_right]
    simp only [u, hmul, mul_assoc]
  have mem (s : ℂ) (hs : 0 < s.re) : (w : ℝ) / 2 < (s + w / 2).re := by simpa using hs
  obtain rfl := hpoles P Ξ (fun s => F (s + w / 2)) u m hΞ.entire hΞ.riemann (hF.holomorphic.comp (by fun_prop) mem)
    (fun s hs h0 => by linarith [hF.riemann _ (mem s hs) h0, re_add_half s w]) (fun s hs => (hu s hs).1.differentiableWithinAt)
    (fun s hs => (hu s hs).2) hprod
  obtain ⟨R', hR', hshift⟩ := exists_shift hR w
  let D : CompletionData := ⟨a, b, H, Q, η, R'⟩
  let ξ (s : ℂ) : ℂ := (Q : ℂ) ^ ((w : ℂ) / 2) * Ξ (s - w / 2)
  have hentire : Differentiable ℂ ξ := (hΞ.entire.comp (differentiable_id.sub_const _)).const_mul _
  have hequation (s : ℂ) : ξ s = η * conj (ξ (w + 1 - conj s)) := by
    have h₁ : (Q : ℂ) ^ ((w : ℂ) / 2) = (Q ^ ((w : ℝ) / 2) : ℝ) := by simp [Complex.ofReal_cpow hΞ.Q_pos.le]
    have h₂ : 1 - conj (s - w / 2) = w + 1 - conj s - w / 2 := by
      rw [map_sub, map_div₀, map_natCast, map_ofNat]
      ring
    simp only [ξ]
    rw [hΞ.equation (s - w / 2), h₁, h₂, map_mul, Complex.conj_ofReal, mul_left_comm]
  have hξ (s : ℂ) (hs : (w : ℝ) / 2 + 1 < s.re) : ξ s = ((s - w / 2) * (s - w / 2 - 1)) ^ m *
      ((Q : ℂ) ^ s * D.gamma w s * R'.eval s * (F s / (s - (w / 2 : ℕ) - 1) ^ m)) := by
    have h : (Q : ℂ) ^ s = (Q : ℂ) ^ (s - w / 2) * (Q : ℂ) ^ ((w : ℂ) / 2) := by rw [← Complex.cpow_add _ _ hQ, sub_add_cancel]
    rw [h, gamma_eq, ← hμ Q η R', hshift, pole_eq hm]
    simp only [ξ, hprod (s - w / 2) (by rw [re_sub_half]; linarith), u, Multiset.map_replicate, Multiset.prod_replicate,
      Complex.ofReal_zero, zero_mul, sub_zero, sub_add_cancel]
    ac_rfl
  refine ⟨D, ξ, hodd, hH, hdeg, hΞ.Q_pos, hΞ.norm_η, hR', fun s hs => ⟨_, hF.hasProd s hs, hξ s hs⟩, hentire,
    horder D w m ξ F hm hH hΞ.Q_pos hR' hentire hequation hF.holomorphic hG hξ, hequation, fun s h0 => ?_⟩
  linarith [hΞ.riemann (s - w / 2) ((mul_eq_zero.1 h0).resolve_left (by simp [hQ])), re_sub_half s w]

end MainClauses.IntegralRep
