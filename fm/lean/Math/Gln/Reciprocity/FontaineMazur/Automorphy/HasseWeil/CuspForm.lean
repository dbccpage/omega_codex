import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.Gamma
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Unramified

noncomputable section

open NumberField Complex Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.HasseWeil

open Completion Completion.Equations Character Character.Euler
open BaseChangeAndInduction.SupportCharacterSeparation (Ent IsEulerProductFarRight ent_evq_of_eval_zero_eq_one)
open AutomorphicRepresentationsGL (evq Cusp)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n k l : ℕ} {π : Cusp E (Fin n)} {Z : Completion.System E} {f Q : ℂ → ℂ}

private def IsGamma (k : ℕ) (f : ℂ → ℂ) : Prop := ∃ μ : Multiset ℂ, μ.card = k ∧ ∀ s, f s = invGamma μ s

private theorem IsGamma.mul (h : IsGamma k f) (h' : IsGamma l Q) : IsGamma (k + l) fun s => f s * Q s := by
  obtain ⟨μ, rfl, e⟩ := h
  obtain ⟨ν, rfl, e'⟩ := h'
  exact ⟨μ + ν, Multiset.card_add .., by simp only [e, e', invGamma, Multiset.map_add, Multiset.prod_add, implies_true]⟩

private theorem IsGamma.prod {ι : Type} (S : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, IsGamma k (f i)) :
    IsGamma (∑ _ ∈ S, k) fun s => ∏ i ∈ S, f i s := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, rfl, fun _ => rfl⟩
  | cons i S _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h i).mul ih

private theorem isGamma_series (e : AutomorphicRepresentationsGL.RP E → Fin n → ℕ) (u : AutomorphicRepresentationsGL.RP E → Fin n → ℂ) (l : AutomorphicRepresentationsGL.CP E → Fin n → ℤ) (z : AutomorphicRepresentationsGL.CP E → Fin n → ℂ) :
    IsGamma (n * Module.finrank ℚ E) fun s => (∏ w, ∏ i, RankinSelbergTheory.iR (e w i) (s + u w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (l w i) (s + z w i) := by
  have real (e z) : IsGamma 1 fun s => RankinSelbergTheory.iR e (s + z) := ⟨{z + (e % 2 : ℕ)}, rfl, by simp [RankinSelbergTheory.iR, invGamma, add_assoc]⟩
  have complex (l z) : IsGamma 2 fun s => RankinSelbergTheory.iC l (s + z) := ⟨{z + l.natAbs / 2, z + l.natAbs / 2 + 1}, rfl, by
    simp [RankinSelbergTheory.iC, invGamma, ← Gammaℝ_mul_Gammaℝ_add_one, add_assoc, mul_comm]⟩
  refine Eq.subst (motive := (IsGamma · _)) ?_ ((IsGamma.prod .univ fun w => .prod .univ fun i => real (e w i) (u w i)).mul
    (.prod .univ fun w => .prod .univ fun i => complex (l w i) (z w i)))
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces,
    ← Nat.card_eq_fintype_card, Nat.card_fin]
  ring

theorem exists_gamma_quotient (hn : 0 < n) (u : π.Unitary) : ∃ a b, RankinSelbergTheory.Gam π (trivialForm E) a b ∧
    ∃ μ ν c, μ.card = n * Module.finrank ℚ E ∧ ∀ s, a s * invGamma ν (1 - s) = c * b s * invGamma μ s := by
  have u' : (trivialForm E).Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨a, b, gam⟩ := RankinSelbergTheory.Main.fe E n 1 π _ hn one_pos u u'
  replace gam := gam _ _ u u' (BaseChangeAndInduction.SupportCharacterSeparation.same_self _) (BaseChangeAndInduction.SupportCharacterSeparation.same_self _)
  obtain ⟨d, hd⟩ := TotallyRealFunctoriality.Ba.ind_ex π
  obtain ⟨d', hd'⟩ := TotallyRealFunctoriality.Ba.ind_ex (trivialForm E)
  obtain ⟨c, -, eq⟩ := RankinSelbergTheory.Main.gj0 E n π _ _ _ _ _ _ _ _ _ a b hn u u' hd hd' gam
  choose μ card hμ using isGamma_series (E := E) (n := n)
  simp only [sub_eq_add_neg ((1 : ℂ) - _), hμ] at eq
  exact ⟨a, b, gam, _, _, c, card .., eq⟩

abbrev exponent (π : Cusp E (Fin n)) (v : Place E) : ℤ := (factor v π (trivialForm E)).2

def conductorOf (π : Cusp E (Fin n)) : ℝ := ∏ᶠ v, SymplecticTransfer.qv v ^ exponent π v

theorem conductorOf_pos (π : Cusp E (Fin n)) : 0 < conductorOf π :=
  finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _

theorem exists_finite_data (hn : 0 < n) (u : π.Unitary) : ∃ ε C, RankinSelbergTheory.AreFiniteLocalFactors π (trivialForm E) (fun v => (factor v π (trivialForm E)).1)
    (fun v => (factor v π (trivialForm E)).1.map (starRingEnd ℂ)) ε ∧ ∀ s, ∏ᶠ v, ε v s = C * (conductorOf π : ℂ) ^ (-s) := by
  choose Pd c ne data using fun v => exists_factor v π (trivialForm E) hn one_pos
  obtain rfl : Pd = _ := funext fun v => dual_eq_conj hn one_pos u BaseChangeAndInduction.Ar.one_unitary (data v)
  have trivial : ∀ᶠ v in cofinite, (fun s : ℂ => c v * (SymplecticTransfer.qv v : ℂ) ^ (-(exponent π v * s))) = 1 := by
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae (trivialForm E),
      (finite_setOf_residueChar_dvd (Int.natAbs_ne_zero.2 (discr_ne_zero E))).eventually_cofinite_notMem] with v h h' good
    exact (BaseChangeAndInduction.SupportCharacterSeparation.lPolynomial_eq_eulerPolynomial_of_unramified BaseChangeAndInduction.Main.glob hn one_pos ((RamanujanSelberg.satakeLocalComponentProperties_holds E n π v).2.2.1.1 h).choose_spec ((RamanujanSelberg.satakeLocalComponentProperties_holds E 1 _ v).2.2.1.1 h').choose_spec
      (data v)).2.2 (unram good)
  obtain ⟨U, hU⟩ := (eventually_cofinite.1 trivial).exists_finset
  refine ⟨_, ∏ v ∈ U, c v, data, fun s => ?_⟩
  have log : Real.log (conductorOf π) = ∑ v ∈ U, exponent π v * Real.log (SymplecticTransfer.qv v) := by
    rw [conductorOf, finprod_eq_prod_of_mulSupport_subset (s := U), Real.log_prod fun v _ => (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).ne']
    · simp only [Real.log_zpow]
    · exact fun v hv => (hU v).2 fun e => hv (by
        simp only [exponent_unique (c' := 1) (k' := 0) (ne v) (e.trans (funext fun _ => by simp)), zpow_zero])
  rw [finprod_eq_prod_of_mulSupport_subset (s := U), Finset.prod_mul_distrib, cpow_def_of_ne_zero (ofReal_ne_zero.2 (conductorOf_pos π).ne'),
    ← ofReal_log (conductorOf_pos π).le, log, ofReal_sum, Finset.sum_mul, exp_sum]
  · exact congrArg _ (Finset.prod_congr rfl fun v _ => by rw [residueCard_cpow]; congr 1; push_cast; ring)
  · exact fun v hv => (hU v).2 fun e => hv (congrFun e s)

theorem exists_balanced (hn : 0 < n) (u : π.Unitary) (df : Differentiable ℂ f) (dQ : Differentiable ℂ Q)
    (l : RankinSelbergTheory.HasEulerProductFarRight (fun v => (factor v π (trivialForm E)).1) Q f) :
    ∃ μ ν, μ.card = n * Module.finrank ℚ E ∧ Balanced (fun s => (conductorOf π : ℂ) ^ (s / 2) * mirror Q s * f s) μ ν := by
  obtain ⟨a, b, ⟨-, db, -, b0, gam⟩, μ, ν, c, card, quotient⟩ := exists_gamma_quotient hn u
  obtain ⟨ε, C, data, total⟩ := exists_finite_data hn u
  obtain ⟨f₁, g, Q₁, df₁, dg, dQ₁, Q0, l₁, l₂, fe⟩ := gam _ _ _ data
  have pos := conductorOf_pos π
  generalize conductorOf π = N at *
  have N0 := ofReal_ne_zero.2 pos.ne'
  have each (v : Place E) := ent_evq_of_eval_zero_eq_one (v := v) (factor_eval_zero (π := π) (π' := trivialForm E) hn one_pos v)
  have dual : IsEulerProductFarRight (fun v => evq v (factor v π (trivialForm E)).1) (mirror Q₁) (mirror fun s => g (1 - s)) := l₂.imp fun x k s hs => by
    obtain ⟨y, prod, eq⟩ := k (conj s) hs
    refine ⟨conj y, (prod.map (starRingEnd ℂ) continuous_conj).congr_fun fun v => ?_, by simp [mirror, eq]⟩
    change _ = conj (evq v _ _)⁻¹
    simp [← conj_eval_residueCard_cpow]
  have right (s) : f s * Q₁ s = f₁ s * Q s := by simpa using IsEulerProductFarRight.cmp (S := ∅) l l₁ each each df df₁ dQ dQ₁ (fun _ _ => rfl) s
  have left (s) : mirror f s * Q₁ s = g (1 - s) * mirror Q s := by
    simpa [mirror] using congrArg conj (IsEulerProductFarRight.cmp (S := ∅) l dual each each df (by fun_prop) dQ (by fun_prop) (fun _ _ => rfl) (1 - conj s))
  have prod : Ent fun s => Q₁ s * b s := Ent.mul ⟨dQ₁, Q0⟩ ⟨db, b0⟩
  have power : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (-s) := differentiable_neg.const_cpow (.inl N0)
  have main : ∀ s, f s * mirror Q s * invGamma ν (1 - s) = (N : ℂ) ^ (-s) * (c * C * invGamma μ s * mirror f s * Q s) :=
    cancel prod.1 prod.2 (by fun_prop) (power.mul (by fun_prop)) fun s => by
      have fe := total s ▸ fe s
      linear_combination mirror Q s * invGamma ν (1 - s) * (b s * right s + Q s * fe) +
        C * (N : ℂ) ^ (-s) * Q s * (g (1 - s) * mirror Q s * quotient s - c * b s * invGamma μ s * left s)
  refine ⟨μ, ν, card, c * C * (N : ℂ) ^ (-1 / 2 : ℂ), fun s => ?_⟩
  have shift : (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (-1 / 2 : ℂ) * (N : ℂ) ^ ((1 - s) / 2) := by
    rw [← cpow_add _ _ N0, ← cpow_add _ _ N0]; congr 1; ring
  rw [show mirror (fun s => (N : ℂ) ^ (s / 2) * mirror Q s * f s) s = (N : ℂ) ^ ((1 - s) / 2) * Q s * mirror f s by
    simp [mirror, conj_cpow_ofReal pos, map_ofNat]]
  linear_combination (N : ℂ) ^ (s / 2) * main s + c * C * invGamma μ s * mirror f s * Q s * shift

theorem isBounded_inverseRoots (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v)) (rh : ObeysRiemann Z) :
    IsBounded n (inverseRoots π) :=
  ⟨card_inverseRoots_le hn, fun v => norm_le_one hn u almost rh (hasRoots_inverseRoots hn v)⟩

theorem exists_isCompleted (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v)) (rh : ObeysRiemann Z) :
    ∃ m μ ξ, μ.card = n * Module.finrank ℚ E ∧ IsCompleted (eulerProduct (fieldSums (inverseRoots π))) (conductorOf π) μ m ξ := by
  have bounded := isBounded_inverseRoots hn u almost rh
  obtain ⟨R, Y, m, hY, eq, continues⟩ := rh
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 (eventually_above ((eq.and almost).mono fun v k => k.1.trans (k.2.inverseRoots_eq hn).symm))).exists_finset
  obtain ⟨Λ, dΛ, zeros, value⟩ := continues.congr T ⟨_, hY.sumsLE⟩ ⟨_, bounded.sumsLE⟩ fun p hp _ j _ =>
    congrFun (fieldSums_congr (by_contra fun no => hp ((hT p).2 no))) j
  obtain ⟨ε, -, data, -⟩ := exists_finite_data hn u
  obtain ⟨entire, pole⟩ := RankinSelbergTheory.Main.ent E n 1 π _ _ _ _ hn one_pos u BaseChangeAndInduction.Ar.one_unitary data
  obtain ⟨f, Q, df, dQ, l, poles⟩ : ∃ f Q, Differentiable ℂ f ∧ Differentiable ℂ Q ∧ RankinSelbergTheory.HasEulerProductFarRight (fun v => (factor v π (trivialForm E)).1) Q f ∧
      ∀ s, Q s = 0 → s.re = 1 ∧ f s ≠ 0 := by
    by_cases! h : ∃ t, RankinSelbergTheory.Du π (trivialForm E) t
    · obtain ⟨t, h⟩ := h
      obtain ⟨f, df, -, ne, l⟩ := pole t h
      refine ⟨f, _, df, by fun_prop, l, fun s zero => ?_⟩
      obtain rfl : s = 1 + t * I := by linear_combination zero
      exact ⟨by simp, ne⟩
    · obtain ⟨f, df, -, l⟩ := entire h
      exact ⟨f, 1, df, differentiable_const 1, l, by simp⟩
  obtain ⟨μ, ν, card, fe⟩ := exists_balanced hn u df dQ l
  have far := LeavesOut.eventually_eq (S := ∅) ⟨⟨n, bounded⟩, by simp, fun v _ => hasRoots_inverseRoots hn v⟩ (factor_eval_zero hn one_pos) l
  simp only [Finset.prod_empty, mul_one] at far
  exact ⟨m, card ▸ IsHalf.completed_of_equation ⟨dΛ, zeros, value⟩ (conductorOf_pos π) df dQ poles far fe⟩

theorem isCompleted_of_isGaloisSystem {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra E Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {σ : PadicAlgCl ℓ →+* ℂ} (galois : IsGaloisSystem Ω σ Z) (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v)) :
    ∃ m μ ξ, μ.card = n * Module.finrank ℚ E ∧ IsCompleted (eulerProduct (fieldSums (inverseRoots π))) (conductorOf π) μ m ξ :=
  exists_isCompleted hn u almost galois.obeysRiemann

end FontaineMazurTheory.Automorphy.HasseWeil
