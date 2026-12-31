import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.AllFields.AbelianVarieties.SatakeTransport
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter
open scoped Classical

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (Pair WeightForm)
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (CF satI)
open Model (Has eventually_equiv)
open AbelianModularity (motivic)
open MainClauses.ArithmeticGeometry.Field (inputs st_galois st_factors)

namespace Transport
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} {A : AutomorphicTensorProduct.Isob k} {π : CF k}

theorem rank_motivic (π : CF k) : AutomorphicTensorProduct.rank {motivic π} = π.rk := (congrArg Multiset.sum (Multiset.map_singleton ..)).trans (Multiset.sum_singleton _)

theorem frob_iff (h : Has σ ψ A) (b) : CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ↔ ∀ᶠ v in cofinite, satI A (plE σ v) = b v :=
  have u := (eventually_equiv (plE σ) _).2 (Transfer.Finite.unr_ae A)
  ⟨fun f => (u.and (CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f)).mono fun _ a => a.1.2.symm.trans a.2.2,
    fun e => CompletedLFunctionTheory.FrobeniusEigenvalues.frob_sat σ h.1 ((u.and e).mono fun _ a => ⟨a.1.1, a.1.2.trans a.2⟩)⟩

theorem finrank_wt (h : Has σ ψ A) (τ l u) : Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) l u) = (BaseChangeAndInduction.pE A (τ.comp σ.toRingHom)).count (l, u) := by
  have W := ArchimedeanWeilGroup.wAll
  have i : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
    (ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm
  obtain ⟨b, x, y, w, e⟩ : ∃ b x y, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (ψ.inf τ) b x y ∧ BaseChangeAndInduction.pE A (τ.comp σ.toRingHom) = Finset.univ.val.map fun a => (x a, y a) := by
    rw [← Model.atEm_family transfers_holds.2.1]
    by_cases c : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · obtain ⟨b, x, y, _, _, _, _, _, w, _⟩ := CompletedLFunctionTheory.RealBlockParameter.par_of W (i.2 c) _ _ ((h.2 τ).1 c)
      rw [AdmissibleField.In.atEm, dite_eq_left c]
      exact ⟨b, x, y, w, (W.w3e.2.2.2 F τ _ _ n b x y w).1 _ ((h.2 τ).1 c)⟩
    · have hc := (h.2 τ).2 c
      generalize AdmissibleField.In.atEm (Model.family A) (τ.comp σ.toRingHom) = φ at hc
      have hd : φ.card = n := by
        have h1 := (W.w4a F τ _ _ _ hc).2.1
        rw [W.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 φ] at h1
        simpa using h1
      have hs : ArchimedeanWeilGroup.IsStandardComplexParameter (n := n) (fun _ => True) φ := hd ▸ W.w3e.2.1 φ
      obtain ⟨b, x, y, w, -⟩ := ((W.w3 F τ _ _ n).2 (mt i.1 c) _).2 ⟨φ, hs, hc⟩
      exact ⟨b, x, y, w, (W.w3e.2.2.2 F τ _ _ n b x y w).2 φ hc⟩
  rw [CompletedLFunctionTheory.ContragredientOnModels.fr_wt w Finset.univ l u fun _ _ => Finset.mem_univ _, e, Multiset.count_map, Finset.card_def, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun _ _ => ?_)
  exact eq_comm

theorem count_motivic (u : π.f.Unitary) (τ) (m : ℤ) : (BaseChangeAndInduction.pE {motivic π} τ).count (m, -1 / 2) = (π.f.inf τ).count ((m : ℂ) / 2) := by
  have t := LocalLanglandsTheory.Inf.re_eq_zero_of_mem_pE_of_tempered (AbelianModularity.result.1.2.2.2.2.2.2.2 k {π} (MainClauses.ArithmeticGeometry.Pairs.unit u)).2 τ
  rw [BaseChangeAndInduction.pE, Multiset.singleton_bind] at t
  rw [BaseChangeAndInduction.pE, Multiset.singleton_bind, show (motivic π).f.parameterAtEmbedding τ = _ from ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π.f (-1 / 2) τ, LocalLanglandsTheory.Inf.inf_eq, AutomorphicRepresentationsGL.pz, Multiset.count_map, Multiset.count_map]
  refine congrArg Multiset.card (Multiset.filter_congr fun a ha => Prod.ext_iff.trans ⟨fun ⟨p, q⟩ => ?_, fun p => ?_⟩)
  · rw [show m = a.1 from p]
    linear_combination (q : (-1 / 2 : ℂ) = a.2 + -1 / 2)
  · have e : m = a.1 := by
      have := congrArg Complex.re p
      rw [Complex.add_re, t a ha, ← Factor.half, ← Factor.half, Complex.ofReal_re, Complex.ofReal_re] at this
      exact Int.cast_injective (α := ℝ) (by linarith)
    rw [← e] at p
    exact ⟨e, show (-1 / 2 : ℂ) = a.2 + -1 / 2 by linear_combination p⟩

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem same_iff {g f} (m : Moved σ g f) (s : AbelianModularity.Same g π) : Same rec f ψ ↔ Has σ ψ {motivic π} := by
  have e : ∀ᶠ v in cofinite, satI {motivic π} (plE σ v) = (f.α v).map ((√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) * ·) := by
    filter_upwards [(eventually_equiv (plE σ) _).2 ((AbelianModularity.sat_motivic π).and s.2)] with v x
    rw [x.1, x.2, m.α, absNorm_placeEquiv]
  have p := ((Field.forms inputs L σ).isobaric n ψ).2.1
  refine ⟨fun ⟨i, x⟩ => ?_, fun h => ⟨p.2 ⟨_, h⟩, (frob_iff h _).2 e⟩⟩
  obtain ⟨A, h⟩ := p.1 i
  obtain rfl : A = {motivic π} := Dict.isobaric_unique ((eventually_equiv (plE σ) _).1 ((((frob_iff h _).1 x).and e).mono fun _ y => y.1.trans y.2.symm))
  exact h

variable (σ) in
theorem weightFamily_iff : IsWeightFamily rec ψ ↔ ∃ π, AbelianModularity.IsWeightOne π ∧ Has σ ψ {motivic π} := by
  have p := Field.forms inputs L σ
  refine ⟨fun ⟨⟨ρ, cusp, r, x⟩, w⟩ => ?_, fun ⟨π, b, h⟩ => ⟨?_, Field.weights_motivic h b⟩⟩
  · obtain ⟨π₀, car, -⟩ := (p.bijection n).2 ρ cusp
    have pos : 0 < n := cusp.1
    have one := p.cuspidal n pos π₀ ρ car
    have h := (one.parameters ψ).1 r
    have e : AutomorphicTensorProduct.cf π₀ pos = motivic (normTwist (1 / 2) (AutomorphicTensorProduct.cf π₀ pos)) := by
      rw [motivic, LFunctionPoles.twist_twist, show (1 : ℂ) / 2 + -1 / 2 = 0 by norm_num, LFunctionPoles.twist_zero]
    have u := (one.exponent _).1 x
    rw [show ((-(-1 / 2) : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at u
    rw [e] at h
    exact ⟨normTwist (1 / 2) (AutomorphicTensorProduct.cf π₀ pos), ⟨u, fun τ z hz =>
      ((Field.weights_iff h).1 w _ (Multiset.mem_singleton_self _) τ _ (Multiset.mem_of_le (AbelianModularity.inf_motivic _ τ).ge (Multiset.mem_map_of_mem _ hz))).imp
        (fun q => by linear_combination q) fun q => by linear_combination q⟩, h⟩
  · obtain rfl : π.rk = n := (rank_motivic π).symm.trans (p.unique n ψ _ h).1
    obtain ⟨ρ, car, -⟩ := (p.bijection _).1 π.2 (motivic π).f
    have one := p.cuspidal _ π.2 _ ρ car
    refine ⟨ρ, one.cuspidal, (one.parameters ψ).2 h, (one.exponent _).2 ?_⟩
    show (normTwist _ (motivic π)).f.Unitary
    rw [motivic, LFunctionPoles.twist_twist, show -1 / 2 + ((-(-1 / 2) : ℝ) : ℂ) = 0 by push_cast; ring, LFunctionPoles.twist_zero]
    exact b.1

end Transport
open Transport

theorem st_forms (h : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields) : St_forms := fun _ ε rec L F _ _ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have p := Field.forms inputs L σ
  have q := AbelianModularity.forms k
  have C := AbelianModularity.result.2.1.correspondence h k
  have ex (f : WeightForm F) : ∃ g π, Moved σ g f ∧ AbelianModularity.Same g π := (exists_moved σ f).imp fun g m => (q.1 g).exists.imp fun _ s => ⟨m, s⟩
  refine ⟨fun f => ?_, fun n ψ => (weightFamily_iff σ L).trans ⟨fun ⟨π, b, x⟩ => ?_, fun ⟨f, x⟩ => ?_⟩, fun f n ψ x => ?_, fun f n ψ P x => ?_, fun f n ψ τ x => ?_⟩
  · obtain ⟨g, π, m, s⟩ := ex f
    exact (Field.exists_family inputs L σ ((rank_motivic π).trans ((q.2.2 g π s).1.trans m.rank))).imp fun _ => (same_iff L m s).2
  · obtain ⟨g, s⟩ := (q.2.1 π).1 b
    obtain ⟨f, m⟩ := exists_moved σ.symm g
    exact ⟨f, (same_iff (σ := σ) L m.symm s).2 x⟩
  · obtain ⟨g, π, m, s⟩ := ex f
    exact ⟨π, (q.2.1 π).2 ⟨g, s⟩, (same_iff L m s).1 x⟩
  · obtain ⟨g, π, m, s⟩ := ex f
    have y := (same_iff L m s).1 x
    have u := p.unique n ψ _ y
    refine ⟨u.1.symm.trans ((rank_motivic π).trans ((q.2.2 g π s).1.trans m.rank)), fun ψ' _ => (same_iff L m s).trans (u.2.1 ψ'),
      fun f' => (and_iff_right x.1).trans ((frob_iff y _).trans (eventually_congr (((frob_iff y _).1 x.2).mono fun v e => ?_)))⟩
    have z : (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))))
    rw [e]
    exact (Multiset.map_injective (mul_right_injective₀ z)).eq_iff
  · obtain ⟨g, π, m, s⟩ := ex f
    have y := (same_iff L m s).1 x
    obtain ⟨P', l⟩ := Field.exists_pairLink σ P
    refine (m.matches_iff l).trans (((q.2.2 g π s).2.2 P').trans ⟨fun b => Field.belongs inputs st_galois st_factors L t c l (C.everyPlace P' π b) y, fun b => ?_⟩)
    obtain ⟨π', b', -⟩ := C.automorphic P'
    exact AbelianModularity.motivic_injective (Multiset.singleton_inj.1 ((p.unique n ψ _ y).2.2.1 _ (Field.has_of_belongs inputs st_galois L t c l (C.everyPlace P' π' b') b))) ▸ b'
  · obtain ⟨g, π, m, s⟩ := ex f
    have y := (same_iff L m s).1 x
    rw [finrank_wt y, finrank_wt y, count_motivic s.1, count_motivic s.1, (q.2.2 g π s).2.1, m.l, Int.cast_neg, Int.cast_one]
    exact ⟨rfl, rfl⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
