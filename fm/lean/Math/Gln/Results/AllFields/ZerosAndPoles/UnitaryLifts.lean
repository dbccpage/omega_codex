import Gln.Results.AllFields.ZerosAndPoles.CompletedOrders
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Main
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.MeansOverPlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry.Growth
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI)

variable {k : Fld} [NumberField k] {A : Isob k}

theorem frobenius {D : Datum} (h : D.IsLanglands) (u : AutomorphicTensorProduct.Unit A) :
    ∀ᶠ v in cofinite, ∀ σ ∈ WW k (ptV k v).P, deg k (ptV k v).P σ = -1 → finiteParameterCharacter A (ptV k v).P σ 1 = (satI A v).sum := by
  have B := Pairs.base h
  obtain ⟨ρ, a⟩ := (B.lawsA k).par A u
  filter_upwards [a.2.2] with v un
  suffices H : ∀ (P : Ideal (𝓞 Qb)) (max : P.IsMaximal), (ptP k inferInstance P max).v = v → ∀ σ ∈ WW k P, deg k P σ = -1 → finiteParameterCharacter A P σ 1 = (satI A v).sum from
    H _ (ptV k v).max (IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov)
  intro P max
  obtain ⟨p, x, rfl⟩ := B.weil.onto P max
  intro e σ m d
  have w := Transfer.Global.weilAt B m
  rw [d] at w
  subst e
  simpa using (((localGlobal.2 D h).1 k A _ ρ a).fin p x 1 _ m).symm.trans (un p x σ 1 1 w)

theorem unit_sub (u : AutomorphicTensorProduct.Unit A) {x : ℝ} (m : x ∈ exponents A) : x = 0 := ((exponents_main k).2 A).2.2.1.1 u m

theorem ord_unit (u : AutomorphicTensorProduct.Unit A) (τ : ℝ) : ord A (1 + τ * I) = -(poles A).count τ ∧ ord A (τ * I) = -(poles A).count τ := by
  have n (s : ℂ) (h : s.re ≠ 1 / 2) : xiOrder A s = 0 := by_contra fun c => h (by have := unit_sub u (mem_exponents_of_nul_ne_zero c); linarith)
  have z (s : ℂ) (h : s.re ≠ 0) : A.count (normPower k s) = 0 := Multiset.count_eq_zero.2 fun m => h (unit_sub u (power_mem m))
  rw [ord, ord, n _ (by norm_num), n _ (by norm_num), polesAt, polesAt, z (-(1 + τ * I)) (by simp), z (1 - τ * I) (by simp), sub_add_cancel_left, ← MainClauses.ArithmeticGeometry.LFunctionPoles.count_poles]
  simp

theorem lifts (Z : St_zeros) : Lifts := fun D hD k _ s E _ f hf φ g m r l F cr o => by
  obtain ⟨F₀, Y, -, -, -, -, o₀, -, -, -, -, -, eu, u, rk, a, b, c, -⟩ := (grand_riemann_langlands_lFunctions_holds.2 k s E f hf).2.2 m r cr
  obtain rfl := (o₀ l F).1 o
  have y : Transfer.IsLift r Y := ⟨u, F, o₀, a, b, c⟩
  obtain ⟨t, -, G, -⟩ := (((transfers_holds.2.2.2.2.2.2.2.2.2.2.2.2.2 D hD).2 k).2 s E f hf).2.2.2 m r cr |>.2 Y y
  obtain ⟨-, irr, cnt⟩ := G φ g
  have e₁ : (fun v => euler (RamanujanSelberg.q v) (F.artin v)) = localLFactorInv Y := funext₂ fun v z => by rw [eu, ← a]; rfl
  have e₂ : F.archimedeanLFactorInv = inverseArchimedeanLFactor Y := funext fun z => by rw [Lift.Constituents.archimedeanLFactorInv, ← b, ← c]; rfl
  rw [e₁, e₂]
  obtain ⟨Λ₀, h₀⟩ := ((isOrder Z).order Y).1
  have h₁ : Continues (localLFactorInv Y) (inverseArchimedeanLFactor Y) {s | 1 < s.re} Λ₀ := ⟨h₀.1, fun s hs => h₀.2 s fun x m => by rwa [unit_sub u m, sub_zero]⟩
  refine ⟨poles Y, cnt, cnt 0 1 ⟨continuous_const, by simp, fun p x a z σ _ _ => by simp [nrm]⟩, fun lt i => ?_, ⟨⟨_, h₁⟩, fun Λ h => ?_⟩, fun Φ d => ?_⟩
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (irr.2 i)
    refine MainClauses.ArithmeticGeometry.LFunctionPoles.poles_other fun τ e => ?_
    subst e
    exact lt.ne rk
  · have e (s) : meromorphicOrderAt Λ s = ord Y s := (h.order h₁ (fun _ => id) s).trans (order_eq h₀ s)
    simp only [e]
    refine ⟨fun τ => by rw [(ord_unit u τ).1, (ord_unit u τ).2]; exact ⟨rfl, rfl⟩, fun s => ⟨fun n => ?_, fun n => ?_⟩, fun p => ?_⟩
    · have n : ord Y s < 0 := by exact_mod_cast n
      exact (polesAt_pos (A := Y) (s := s) (by rw [ord] at n; omega)).imp (fun m => by have := unit_sub u m; linarith) fun m => by have := unit_sub u m; linarith
    · have n : 0 < ord Y s := by exact_mod_cast n
      have := unit_sub u (mem_exponents_of_nul_ne_zero (A := Y) (s := s) (by rw [ord] at n; omega))
      linarith
    · obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero (s := Y) (by rintro rfl; exact p.ne rk)
      exact (infinite Z (x := 0) ⟨π, u π m, (MainClauses.ArithmeticGeometry.LFunctionPoles.twist_zero π).symm ▸ m⟩).mono fun s n => by exact_mod_cast n.2
  · have P := (cusp_form_definitions_comparison_holds.2 k).primes Y u (fun v => (r (l.fin v (Φ v, 1))).val.trace) ((frobenius hD u).mono fun v e =>
      ((FunctorialOperations.lift_trace l y).1 v _).trans ((FunctorialOperations.characterAt_tempered _ _ _ t).trans (e _ (Φ v).2 (d v))))
    exact ⟨P, Joint.PartialSummation.logarithmic P⟩

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
