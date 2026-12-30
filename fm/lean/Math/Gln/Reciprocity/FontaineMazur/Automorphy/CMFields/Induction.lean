import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Twist
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Tempered
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Mackey

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

section

open SymmetricPowerDeduction.Loc

variable {x : WeilDeligneTheory.Pt} {ψ : WeilDeligneTheory.Par x}

theorem parameterTrace_of_unramified (unr : Unr ψ) {g : CharactersWithLocalConditions.G} (mem : g ∈ x.W) {d : ℕ} (deg : WeilDeligneTheory.deg x.k x.P g = -d) :
    WeilDeligneTheory.chP x ψ g = ((sat ψ).map (· ^ d)).sum := by
  rw [WeilDeligneTheory.chP, Pi.multiset_sum_apply, sat, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun (a : WeilDeligneTheory.IrrF x × ℝ) ha => ?_)
  obtain ⟨zero, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a ha
  change a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g = (a.1.1.1 (WeilDeligneTheory.Phi _ _) * ((x.q : ℝ) : ℂ) ^ (-(a.2 : ℂ))) ^ d
  rw [unr.val WeilDeligneTheory.weil _ mem, mul_pow, ← Complex.cpow_nat_mul]
  simp [zero, WeilDeligneTheory.seg, WeilDeligneTheory.nrm, deg]

theorem tempered_of_unramified (unr : Unr ψ) (unit : ∀ z ∈ sat ψ, ‖z‖ = 1) : IsTemperedParameter₂ ψ := fun (a : WeilDeligneTheory.IrrF x × ℝ) ha => by
  obtain ⟨-, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a ha
  have q := (WeilDeligneTheory.weil.phi x).2.2.1
  have one : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(a.2 : ℂ))‖ = 1 := unit _ (Multiset.mem_map_of_mem _ ha)
  rw [norm_mul, unr.norm WeilDeligneTheory.weil _, one_mul, Complex.norm_natCast_cpow_of_pos q.pos, ← Real.rpow_zero x.q,
    Real.rpow_right_inj (mod_cast q.pos) (mod_cast q.ne')] at one
  simpa using one

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F}

theorem Carries.isFrobeniusOver {p x} {v : Place F} (h : Carries p x v) {φ : (chosen p).group} (deg : HasDegree 1 φ) :
    IsFrobeniusOver v (x⁻¹ * φ.val * x : CharactersWithLocalConditions.G) := by
  refine ⟨_, (WeilDeligneTheory.ptV F v).max, ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩, fun a => (Ideal.smul_mem_pointwise_smul_iff (a := x)).1 ?_⟩
  rw [← h, h.residueChar_eq]
  simpa [smul_sub, mul_smul] using deg (x • a)

private theorem eventually_primes {A : Place F → Prop} (h : ∀ᶠ v in cofinite, A v) : ∀ᶠ p : Nat.Primes in cofinite, ∀ v : Place F, v.residueChar = p → A v :=
  Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Completion.eventually_above h)

variable [Correspondence]

theorem unramified_of_hasSatake {v : Place F} {Y : Multiset ℂ} (h : Equations.HasSatake v π.1.2 Y) :
    SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ∧ SymmetricPowerDeduction.Loc.sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = Y := by
  obtain ⟨α, h, rfl⟩ := h
  exact AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.1.2 v).1.1 h

theorem IsAttached.tempered [Transfers] (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) : TotallyRealAndCMFunctoriality.Tempered π :=
  let ⟨_, h, sat⟩ := h
  tempered_of_hasSatake hF sat (h.eventually_unitary.mono fun _ k => k.2)

theorem exists_tempered_induction (h : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π) (hF : IsTotallyReal F ∨ IsCMField F) : ∃ (φ : TotallyRealAndCMFunctoriality.Fam rationals) (P : Parameter chosen),
    TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) φ ∧ Writes P φ ∧ P ∈ AddSubmonoid.closure cuspidal := by
  obtain ⟨S, unitary, induced⟩ := hF.elim (Correspondence.transfers.firstClauseTotallyReal rationals F bot_le · π) (Correspondence.transfers.firstClauseCM rationals F bot_le · π)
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
  refine ⟨_, (exists_writes_sum unitary (fun v c mem => ?_) fun v c mem => ?_).imp fun _ k => ⟨induced, k.symm⟩⟩
  all_goals
    obtain ⟨x, hx, mem⟩ := Multiset.mem_bind.1 mem
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
    simp only [unitary x hx, add_zero]
  exacts [(tempered x hx).1 v a ha, (tempered x hx).2.1 v a ha]

theorem exists_induction_sum {ι : Type} [Fintype ι] {π : ι → AutomorphicRepresentationsGL.UC F} {Z : ι → Completion.System F} {σ : PadicAlgCl ℓ →+* ℂ}
    (h : Matches σ w τ fun v => ∑ i, Z i v) (sat : ∀ i, ∀ᶠ v in cofinite, Equations.HasSatake v (π i).1.2 (Z i v))
    (hF : IsTotallyReal F ∨ IsCMField F) : ∃ (φ : ι → TotallyRealAndCMFunctoriality.Fam rationals) (P : ι → Parameter chosen),
      (∀ i, TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (π i)) (φ i) ∧ Writes (P i) (φ i)) ∧
      Belongs σ cuspidal w (ind (galois F) τ) (∑ i, P i) := by
  have sat := eventually_all.2 fun i => (sat i).mono fun _ => unramified_of_hasSatake
  have tempered (i) : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere (π i) := (sat.and h.eventually_unitary).mono fun v ⟨k, _, unit⟩ =>
    tempered_of_unramified (k i).1 fun z mem => unit z (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, (k i).2 ▸ mem⟩)
  choose φ P induced writes mem using fun i => exists_tempered_induction (tempered i) hF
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

theorem IsAttached.exists_induction (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) :
    ∃ (φ : TotallyRealAndCMFunctoriality.Fam rationals) (P : Parameter chosen), TotallyRealAndCMFunctoriality.IsInd (show rationals ≤ F from bot_le) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) φ ∧ Writes P φ ∧
      Belongs σ.toRingHom cuspidal w (ind (galois F) τ) P := by
  obtain ⟨Z, h, sat⟩ := h
  obtain ⟨φ, P, induced, belongs⟩ := exists_induction_sum (π := fun _ : Unit => π) (Z := fun _ => Z) (h.congr (by simp)) (fun _ => sat) hF
  exact ⟨φ (), P (), (induced ()).1, (induced ()).2, by rwa [Fintype.sum_unique] at belongs⟩

end FontaineMazurTheory.Automorphy.CMFields
