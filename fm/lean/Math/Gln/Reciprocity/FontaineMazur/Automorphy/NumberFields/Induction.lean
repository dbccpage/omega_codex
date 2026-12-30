import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.BaseChange
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Rational

open Filter Topology
open NumberField hiding Place
open scoped Pointwise

namespace FontaineMazurTheory.InducesExactly

open Character Character.Euler Traces.Galois Automorphy Automorphy.Completion Automorphy.Parameters Automorphy.CMFields Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F}

private theorem eventually_primes {A : Place F → Prop} (h : ∀ᶠ v in cofinite, A v) : ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Place F, v.residueChar = p → A v :=
  Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Completion.eventually_above h)

theorem _root_.FontaineMazurTheory.Automorphy.CMFields.IsAttached.areAttached (h : IsAttached σ w τ π) : AreAttached σ w τ fun _ : Fin 1 => π :=
  let ⟨Z, h, sat⟩ := h
  ⟨fun _ => Z, h.congr (by simp), fun _ => sat⟩

variable [Correspondence]

theorem of_totallyReal_or_cm (hF : IsTotallyReal F ∨ IsCMField F) : InducesExactly F :=
  hF.elim (Correspondence.transfers.firstClauseTotallyReal rationals F bot_le) (Correspondence.transfers.firstClauseCM rationals F bot_le)

variable (hF : InducesExactly F)
include hF

theorem exists_tempered (h : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π) : ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum rationals, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) ∧
    (∀ v, SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v)) ∧ ∀ v, ∀ a ∈ (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v, a.2 = 0 := by
  obtain ⟨S, unitary, induced⟩ := hF π
  have tempered (x) (hx : x ∈ S) : TotallyRealAndCMFunctoriality.Tempered x.1 := by
    obtain ⟨p, above, unr⟩ := ((eventually_primes h).and (placeAt_bijective.1.tendsto_cofinite.eventually (eventually_unr x.1))).exists
    have all : SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin (placeAt p)) := fun a mem => by
      obtain ⟨v, hv, mem⟩ := Multiset.mem_sum.1 (induced.1 _ ▸ mem : a ∈ AutomorphicRepresentationsGL.indFin ..)
      obtain ⟨b, hb, mem⟩ := Multiset.mem_bind.1 mem
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 mem
      exact above v (liesOver_placeAt_iff.1 ((AutomorphicRepresentationsGL.finite_placeLiesOver _ _).mem_toFinset.1 hv)) b hb
    refine Correspondence.transfers.c3c rationals x.1 (.inl ⟨placeAt p, fun c mem => ?_⟩)
    obtain ⟨a : WeilDeligneTheory.IrrF (pointAt p) × ℝ, ha, mem⟩ := Multiset.mem_bind.1 mem
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 mem
    have zero : a.1.2 = 0 := (unr a ha).1
    have lt : i < a.1.2 + 1 := Multiset.mem_range.1 hi
    have centre : a.2 + x.2 = 0 := all (a.1, _) (Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map_of_mem _ ha⟩)
    change a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) = 0
    simpa [zero, show i = 0 by omega, unitary x hx] using centre
  refine ⟨S, unitary, induced, fun v c mem => ?_, fun v c mem => ?_⟩
  all_goals
    obtain ⟨x, hx, mem⟩ := Multiset.mem_bind.1 mem
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
    simp only [unitary x hx, add_zero]
  exacts [(tempered x hx).1 v a ha, (tempered x hx).2.1 v a ha]

theorem exists_tempered_induction (h : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π) : ∃ (φ : TotallyRealAndCMFunctoriality.Fam rationals) (P : Parameter chosen),
    TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) φ ∧ Writes P φ ∧ P ∈ AddSubmonoid.closure cuspidal :=
  let ⟨_, unitary, induced, finite, real⟩ := hF.exists_tempered h
  ⟨_, (exists_writes_sum unitary finite real).imp fun _ k => ⟨induced, k.symm⟩⟩

theorem exists_induction_sum {ι : Type} [Fintype ι] {π : ι → AutomorphicRepresentationsGL.UC F} {Z : ι → Completion.System F}
    (h : Matches σ w τ fun v => ∑ i, Z i v) (sat : ∀ i, ∀ᶠ v in cofinite, Equations.HasSatake v (π i).1.2 (Z i v)) :
    ∃ (φ : ι → TotallyRealAndCMFunctoriality.Fam rationals) (P : ι → Parameter chosen),
      (∀ i, TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (π i)) (φ i) ∧ Writes (P i) (φ i)) ∧
      Belongs σ cuspidal w (ind (galois F) τ) (∑ i, P i) := by
  have sat := eventually_all.2 fun i => (sat i).mono fun _ => unramified_of_hasSatake
  have tempered (i) : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere (π i) := (sat.and h.eventually_unitary).mono fun v ⟨k, _, unit⟩ =>
    tempered_of_unramified (k i).1 fun z mem => unit z (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, (k i).2 ▸ mem⟩)
  choose φ P induced writes mem using fun i => hF.exists_tempered_induction (tempered i)
  refine ⟨φ, P, fun i => ⟨induced i, writes i⟩, sum_mem fun i _ => mem i, ?_⟩
  obtain ⟨bad, arithmetic⟩ := h.1
  have := arithmetic.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  filter_upwards [eventually_primes (sat.and h.2), Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually bad.eventually_cofinite_notMem]
    with p above good j g deg
  choose x v lifts carries using exists_carries (F := F) p
  have mackey (i) : (P i).trace p j g = ∑ y, WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters (π i)).fin (v y)) ((x y)⁻¹ * g * x y) := by
    rw [(writes i).trace_eq deg, (induced i).1, parameterTrace_induced_eq_finsum_mackey _ lifts carries deg, finsum_eq_sum_of_fintype]
  refine (map_sum (AddMonoidHom.mk' (Parameter.trace p · j g) fun _ _ => Parameter.trace_add ..) P _).trans ((Fintype.sum_congr _ _ mackey).trans ?_)
  dsimp only
  rw [Finset.sum_comm, ind, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]
  refine Fintype.sum_congr _ _ fun y => ?_
  have same : τ (y.out⁻¹ * g * y.out) = τ ((x y)⁻¹ * g * x y) := by
    rw [← arithmetic.isTrace.conj _ (QuotientGroup.eq.1 (y.out_eq.trans (lifts y).symm))]
    congr 1; group
  rw [same]
  by_cases fixes : (x y)⁻¹ * g * x y ∈ galois F
  swap
  · simp [arithmetic.isTrace.zero _ fixes, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ (mt mem_galois_of_mem_weil fixes)]
  have weil := ((carries y).mem_weil_iff deg).2 fixes
  have degrees := (carries y).deg_eq weil
  rw [show x y * ((x y)⁻¹ * g * x y) * (x y)⁻¹ = g by group, (hasDegree_iff_deg.1 deg).2] at degrees
  have pos := residueDegree_pos (v y)
  obtain ⟨d, hd⟩ := Int.exists_eq_neg_ofNat (nonpos_of_mul_nonpos_right (degrees.ge.trans (by simp)) (mod_cast pos))
  have hj : j = residueDegree (v y) * d := by rw [hd] at degrees; linarith
  obtain ⟨f, one⟩ := (chosen p).exists_degree 1
  obtain ⟨satake, eq⟩ := above (v y) (carries y).residueChar_eq
  have power : τ ((x y)⁻¹ * g * x y) = τ (((x y)⁻¹ * f * x y) ^ j) := by
    have inertia := ((one.pow j).inv_mul (j := 0) (ψ := g) (by simpa)).mem_inertiaOutside good
    rw [← arithmetic.unramified _ (Subgroup.Normal.conj_mem' inferInstance _ inertia (x y)) (_ ^ j),
      show ((x y)⁻¹ * f * x y) ^ j = (x y)⁻¹ * f.val ^ j * x y by simpa using conj_pow (a := (x y)⁻¹) (b := f.val)]
    simp [mul_assoc]
  have eq := eq _ ((carries y).isFrobeniusOver one) j
  rw [(carries y).residueChar_eq] at eq
  rw [power, eq, Euler.powerSum, if_pos ⟨d, hj⟩, Nat.div_eq_of_eq_mul_right pos hj]
  refine (Fintype.sum_congr _ _ fun i => ?_).trans (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ d))) (Z · (v y)) _).symm
  rw [parameterTrace_of_unramified (satake i).1 weil hd, (satake i).2]; rfl

theorem exists_induction (h : IsAttached σ w τ π) : ∃ (φ : TotallyRealAndCMFunctoriality.Fam rationals) (P : Parameter chosen),
    TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) φ ∧ Writes P φ ∧ Belongs σ cuspidal w (ind (galois F) τ) P := by
  obtain ⟨Z, h, sat⟩ := h.areAttached
  obtain ⟨φ, P, induced, belongs⟩ := hF.exists_induction_sum h sat
  exact ⟨φ 0, P 0, (induced 0).1, (induced 0).2, by rwa [Fin.sum_univ_one] at belongs⟩

theorem exists_angles {π : Fin n → AutomorphicRepresentationsGL.UC F} (h : AreAttached σ w τ π) :
    ∃ P, Belongs σ cuspidal w (ind (galois F) τ) P ∧ P.angles = ∑ e, (∑ i, (π i).1.2.parameterAtEmbedding e).map Prod.fst := by
  obtain ⟨Z, h, sat⟩ := h
  obtain ⟨φ, P, each, belongs⟩ := hF.exists_induction_sum h sat
  refine ⟨_, belongs, (map_sum (⟨⟨Parameter.angles, rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : Parameter chosen →+ _) P _).trans ?_⟩
  simp only [CMFields.map_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (angles_of_writes (each i).2).trans ?_
  rw [restrictRealToComplex_of_isInduced (each i).1, CMFields.map_finset_sum, atEmbedding_recC]

variable [Borrowed] [Modularity] [Inputs.EllipticCurves]

theorem exponents_sum {π : Fin n → AutomorphicRepresentationsGL.UC F} (h : AreAttached σ w τ π) (i : Fin n) (e : F →+* ℂ) :
    ∀ x ∈ (π i).1.2.parameterAtEmbedding e, ∃ a ≤ w, x = ((w - 2 * a : ℤ), 0) := by
  intro x hx
  obtain ⟨Z, h, sat⟩ := h
  obtain ⟨φ, P, each, belongs⟩ := hF.exists_induction_sum h sat
  obtain ⟨induced, writes⟩ := each i
  obtain ⟨bad, ar⟩ := h.1
  have part {b} (mem : b ∈ (P i).real) : b ∈ (∑ i, P i).real := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact Multiset.mem_add.2 (.inl mem)
  have mem : x ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex ((φ i).re realPlace) := restrictRealToComplex_of_isInduced induced ▸ Multiset.mem_sum.2 ⟨e, Finset.mem_univ _, atEmbedding_recC (π i) ▸ hx⟩
  have angle : x.1 ∈ (P i).angles := angles_of_writes writes ▸ Multiset.mem_map_of_mem Prod.fst mem
  obtain ⟨a, le, angle⟩ := belongs.exists_angle_eq (isComplete _) ar.induce (Multiset.mem_bind.2 ((Multiset.mem_bind.1 angle).imp fun _ => .imp_left part))
  obtain ⟨b, hb, mem⟩ := Multiset.mem_bind.1 mem
  refine ⟨a, le, Prod.ext angle (.trans ?_ (belongs.real_shift_eq_zero (isComplete _) ar.induce (part (writes.real ▸ Multiset.mem_map_of_mem realBlock hb))))⟩
  rcases b with ⟨_ | _, _⟩ <;> simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mem
  · subst mem; rfl
  · rcases mem with rfl | rfl <;> rfl

theorem exponents (h : IsAttached σ w τ π) (e : F →+* ℂ) : ∀ x ∈ π.1.2.parameterAtEmbedding e, ∃ a ≤ w, x = ((w - 2 * a : ℤ), 0) :=
  hF.exponents_sum h.areAttached 0 e

end FontaineMazurTheory.InducesExactly
