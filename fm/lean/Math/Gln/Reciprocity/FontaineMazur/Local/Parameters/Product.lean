import Gln.Reciprocity.FontaineMazur.Local.Parameters.FunctionalEquations
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Separation
import Gln.Reciprocity.FontaineMazur.Local.Parameters.TraceHypotheses
import Gln.Reciprocity.FontaineMazur.Character.Means

open Filter Topology MeasureTheory FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters

open Parameter

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
  {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P Q R : Parameter 𝔔} {bad : Finset ℕ} {w w' j : ℕ}
  {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {p : Nat.Primes} {φ : (𝔔 p).group}

theorem Parameter.exists_nhds (P : Parameter 𝔔) (S : Finset Nat.Primes) :
    ∃ U ∈ 𝓝 (1 : Gal(Ω/ℚ)), ∀ p ∈ S, ∀ a ∈ P.finite p, ∀ φ : (𝔔 p).group, φ.val ∈ U → a.rep φ = 1 :=
  ⟨_, S.eventually_all.2 fun p _ => eventually_comap.1 ((P.eventually_rep_eq_one p).filter_mono (nhds_induced Subtype.val 1).ge),
    fun p m a k φ h => h p m φ rfl a k⟩

namespace IsSystem

variable (h : IsSystem 𝒮)
include h

theorem standard_closure (S : Finset Nat.Primes) {U} (hU : U ∈ 𝓝 (1 : Gal(Ω/ℚ))) : ∃ C : ℕ, ∀ P ∈ AddSubmonoid.closure 𝒮,
    (∀ p ∉ S, P.IsUnramified p) → (∀ p ∈ S, ∀ a ∈ P.finite p, ∀ φ, HasDegree 0 φ → φ.val ∈ U → a.rep φ = 1) →
    ∃ N ≤ C ^ P.rank, P.HasEquation N := (h.standard S U hU).imp fun C k P m => by
  induction m using AddSubmonoid.closure_induction with
  | mem P m => exact k P m
  | zero => exact fun _ _ => ⟨1, le_rfl, hasEquation_zero⟩
  | add P Q m m' a b =>
    simp only [isUnramified_add, finite_add, Multiset.mem_add]
    intro x y
    obtain ⟨N, le, a⟩ := a (fun p k => (x p k).1) fun p k a m => y p k a (.inl m)
    obtain ⟨M, le', b⟩ := b (fun p k => (x p k).2) fun p k a m => y p k a (.inr m)
    exact ⟨N * M, by rw [Parameter.rank_add, pow_add]; gcongr, a.add b (h.isBounded m) (h.isBounded m')⟩

theorem exists_equation (m : P ∈ AddSubmonoid.closure 𝒮) : ∃ N, P.HasEquation N := by
  have fin := eventually_cofinite.1 (h.isBounded m).unramified
  obtain ⟨U, hU, one⟩ := P.exists_nhds fin.toFinset
  obtain ⟨C, k⟩ := h.standard_closure fin.toFinset hU
  exact (k P m (by simp) fun p m a k φ _ => one p m a k φ).imp fun _ => And.right

theorem exists_equation_tensor (m : P ∈ AddSubmonoid.closure 𝒮) (m' : Q ∈ AddSubmonoid.closure 𝒮) :
    ∃ N, (P.tensor Q).HasEquation N := by
  have b {P Q} m m' := (h.isBounded (P := P) m).tensor (h.isBounded (P := Q) m')
  induction m, m' using AddSubmonoid.closure_induction₂ with
  | mem P Q m m' => exact h.pairs P m Q m'
  | zero_left => exact ⟨1, hasEquation_zero⟩
  | zero_right => exact ⟨1, by simpa using hasEquation_zero⟩
  | add_left P Q R x y z k l => rw [add_tensor]; exact ⟨_, k.choose_spec.add l.choose_spec (b x z) (b y z)⟩
  | add_right P Q R x y z k l => rw [tensor_add]; exact ⟨_, k.choose_spec.add l.choose_spec (b z x) (b z y)⟩

theorem sameFactors_tensor (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w' τ' Q)
    (c : Belongs σ 𝒮 (w + w') (τ * τ') R) : R.SameFactors (P.tensor Q) :=
  sameFactors_of_trace (h.isBounded c.1) ((h.isBounded a.1).tensor (h.isBounded b.1)) <| by
    filter_upwards [a.2, b.2, c.2] with p a b c j φ deg
    simp only [trace_tensor, a j φ deg, b j φ deg, c j φ deg, Pi.mul_apply, map_mul]; ring

end IsSystem

theorem Parameter.SameFactors.integral_eq {θ θ'} (same : P.SameFactors Q) (a : ∃ N, P.HasEquation N) (b : ∃ N, Q.HasEquation N)
    (x : P.IsBounded θ) (y : Q.IsBounded θ') (p : Nat.Primes) (pos : 0 < j) :
    ∫ φ, P.trace p j φ ∂(𝔔 p).measure j = ∫ φ, Q.trace p j φ ∂(𝔔 p).measure j := by
  classical
  let f (β : ℂ) : ℂ := (p : ℕ) / conj β
  have inv : Function.Involutive f := fun β => by simp [f, Block.cast_ne_zero p]
  have count (s : Multiset ℂ) β : (s.map f).count β = s.count (f β) := by rw [← Multiset.count_map_eq_count' f s inv.injective, inv]
  have e : P.roots p + (Q.roots p).map f = Q.roots p + (P.roots p).map f := Multiset.ext.2 fun β => by
    simp only [Multiset.count_add, count]
    exact same.count_roots a.choose_spec b.choose_spec x y p β
  refine mul_left_cancel₀ (a := 1 - ((p : ℕ) : ℂ) ^ j) (sub_ne_zero.2 (mod_cast (Nat.one_lt_pow pos.ne' p.2.one_lt).ne)) ?_
  rw [x.mul_integral_trace p pos, y.mul_integral_trace p pos, sub_eq_sub_iff_add_eq_add]
  simpa only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, powerSum] using congrArg (fun s => (s.map (· ^ j)).sum) e

theorem Parameter.hasTraces_sum {ι : Type} {P : ι → Parameter 𝔔} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} (s : Finset ι)
    (h : ∀ i, (P i).HasTraces p w fun g => σ (τ i g)) : (∑ i ∈ s, P i).HasTraces p w fun g => σ ((∑ i ∈ s, τ i) g) := fun j φ deg => by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => simp only [Finset.sum_insert m, trace_add, ih, h i j φ deg, Pi.add_apply, map_add, add_div]

structure IsArtin (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop where
  isArithmetic : ∃ bad, IsArithmetic bad ⊤ 0 τ
  smooth : ∀ᶠ s in 𝓝 1, ∀ g, τ (g * s) = τ g

theorem exists_isArithmetic_mul (a : ∃ bad, IsArithmetic bad ⊤ w τ) (b : ∃ bad, IsArithmetic bad ⊤ w' τ') :
    ∃ bad, IsArithmetic bad ⊤ (w + w') (τ * τ') :=
  ⟨_, (a.choose_spec.mono Finset.subset_union_left).mul (b.choose_spec.mono Finset.subset_union_right)⟩

theorem IsArtin.mul (a : IsArtin τ) (b : IsArtin τ') : IsArtin (τ * τ') :=
  ⟨exists_isArithmetic_mul a.1 b.1, by filter_upwards [a.2, b.2] with s x y; simp [x, y]⟩

theorem isArtin_one : IsArtin (1 : Gal(Ω/ℚ) → PadicAlgCl ℓ) := ⟨⟨_, isArithmetic_trivial (Finset.mem_singleton_self ℓ)⟩, by simp⟩

variable (ℓ) in
theorem isArtin_fixedCount {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ))) : IsArtin fun g => (fixedCount H g : PadicAlgCl ℓ) := by
  classical
  have := H.quotient_finite_of_isOpen hH
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  have iff (g : Gal(Ω/ℚ)) (x : Gal(Ω/ℚ) ⧸ H) : g • x = x ↔ x.out⁻¹ * g * x.out ∈ H := by
    rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq', eq_comm]
  constructor
  · obtain ⟨bad, inertia, ell⟩ := ((eventually_inertiaOutside_le hH).and (eventually_ge_atTop {ℓ})).exists
    refine ⟨bad, ?_⟩
    convert ((isArithmetic_trivial (ell (Finset.mem_singleton_self ℓ))).restrict le_top hH inertia).induce using 2 with g
    simp [fixedCount, ind, finsum_eq_sum_of_fintype, res, Set.indicator_apply, iff, Fintype.card_subtype]
  · have near (x : Gal(Ω/ℚ) ⧸ H) : ∀ᶠ s : Gal(Ω/ℚ) in 𝓝 1, s • x = x := by
      simp only [iff]
      exact (Continuous.tendsto' (by fun_prop) 1 1 (by simp)).eventually (hH.eventually_mem H.one_mem)
    filter_upwards [eventually_all.2 near] with s k g
    simp only [fixedCount, mul_smul, k]

namespace IsComplete

variable (h : IsComplete σ 𝒮)
include h

theorem exists_belongs (ar : IsArithmetic bad ⊤ w τ) : ∃ P, Belongs σ 𝒮 w τ P := by
  obtain ⟨n, χ, k, rfl⟩ := ar.isTrace.exists_eq_sum
  choose P m tr using fun i => h.exists_mem (ar.of_isSummand (k i).2) (k i).1
  exact ⟨∑ i, P i, sum_mem fun i _ => AddSubmonoid.subset_closure (m i), (eventually_all.2 tr).mono fun _ => hasTraces_sum _⟩

theorem exists_artin (a : IsArtin τ) : ∃ P, Belongs σ 𝒮 0 τ P ∧ ∀ {p j φ}, HasDegree j φ → P.trace p j φ = σ (τ φ) := by
  obtain ⟨⟨bad, ar⟩, smooth⟩ := a
  obtain ⟨n, χ, k, eq⟩ := ar.isTrace.exists_eq_sum
  choose P m tr using fun i => h.exists_mem (ar.of_isSummand (k i).2) (k i).1
  have all p := hasTraces_sum (σ := σ) (p := p) (w := 0) (P := P) (τ := χ) .univ fun i => by
    obtain ⟨r, -, ρ, e, -, -, one⟩ := exists_matrices (k i).1
    have e' : (fun g => σ (χ i g)) = fun g => (σ.mapMatrix.toMonoidHom.comp ρ g).trace := e ▸ funext fun g => AddMonoidHom.map_trace σ _
    refine e' ▸ h.artin _ (m i) r _ (smooth.mono fun s same => ?_) (e' ▸ tr i) p
    obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (k i).2.mem_translates
    rw [MonoidHom.comp_apply, one s (by simp [← e, Finsupp.sum, ← mul_assoc, same]), map_one]
  rw [← eq] at all
  exact ⟨∑ i, P i, ⟨sum_mem fun i _ => AddSubmonoid.subset_closure (m i), .of_forall all⟩, fun deg => by simpa using all _ _ _ deg⟩

end IsComplete

theorem Parameter.trace_eq_of_integral (h : ∀ j > 0, ∀ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) →
    ∫ φ, P.trace p j φ * fixedCount H φ.val ∂(𝔔 p).measure j = ∫ φ, Q.trace p j φ * fixedCount H φ.val ∂(𝔔 p).measure j)
    (deg : HasDegree j φ) : P.trace p j φ = Q.trace p j φ :=
  trace_eq_of_pos (fun j pos _ => eq_of_integral_fixedCount pos (P.isLocallyConstant_trace p j) (Q.isLocallyConstant_trace p j)
    (P.trace_conj p j) (Q.trace_conj p j) (h j pos)) deg

theorem IsSystem.integral_mul_eq (h : IsSystem 𝒮) {P' Q' v v' t t'} (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w' τ' Q)
    (c : Belongs σ 𝒮 v t P') (d : Belongs σ 𝒮 v' t' Q') (weight : w + w' = v + v') (eq : τ * τ' = t * t') (p : Nat.Primes) (pos : 0 < j) :
    ∫ φ, P.trace p j φ * Q.trace p j φ ∂(𝔔 p).measure j = ∫ φ, P'.trace p j φ * Q'.trace p j φ ∂(𝔔 p).measure j := by
  have x := (h.isBounded a.1).tensor (h.isBounded b.1)
  have y := (h.isBounded c.1).tensor (h.isBounded d.1)
  simp only [← trace_tensor]
  refine (sameFactors_of_trace x y ?_).integral_eq (h.exists_equation_tensor a.1 b.1) (h.exists_equation_tensor c.1 d.1) x y p pos
  filter_upwards [a.2, b.2, c.2, d.2] with p a b c d j φ deg
  simp only [trace_tensor, a j φ deg, b j φ deg, c j φ deg, d j φ deg, div_mul_div_comm, ← pow_add, ← mul_add, weight, ← map_mul,
    show τ φ * τ' φ = t φ * t' φ from congrFun eq _]

namespace IsComplete

variable (h : IsComplete σ 𝒮)
include h

theorem trace_mul_of_twists (twists : ∀ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) →
      ∃ Q', Belongs σ 𝒮 w' (τ' * fun g => (fixedCount H g : PadicAlgCl ℓ)) Q' ∧
        ∀ {j φ}, HasDegree j φ → Q'.trace p j φ = Q.trace p j φ * fixedCount H φ.val)
    (a : Belongs σ 𝒮 w τ P) (c : Belongs σ 𝒮 (w + w') (τ * τ') R) (deg : HasDegree j φ) :
    R.trace p j φ = P.trace p j φ * Q.trace p j φ := by
  refine (trace_eq_of_integral (fun j pos H hH => ?_) deg).trans (trace_tensor ..)
  obtain ⟨A, d, eq⟩ := h.exists_artin (isArtin_fixedCount ℓ hH)
  obtain ⟨Q', b, eq'⟩ := twists H hH
  exact (PrimeAbove.integral_congr fun φ deg => by rw [eq deg, map_natCast]).trans <|
    (h.integral_mul_eq c d a b rfl (mul_assoc ..) p pos).trans (PrimeAbove.integral_congr fun φ deg => by rw [eq' deg, trace_tensor, mul_assoc])

theorem trace_mul_artin (art : IsArtin τ') (a : Belongs σ 𝒮 w τ P) (c : Belongs σ 𝒮 w (τ * τ') R) (deg : HasDegree j φ) :
    R.trace p j φ = P.trace p j φ * σ (τ' φ) := by
  obtain ⟨A, -, eq⟩ := h.exists_artin art
  rw [← eq deg]
  exact h.trace_mul_of_twists (w' := 0) (fun H hH => (h.exists_artin (art.mul (isArtin_fixedCount ℓ hH))).imp fun B k =>
    ⟨k.1, fun deg => by simp [k.2 deg, eq deg]⟩) a c deg

theorem trace_eq (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w τ Q) (deg : HasDegree j φ) : P.trace p j φ = Q.trace p j φ := by
  simpa using h.trace_mul_artin (R := P) isArtin_one b (by rwa [mul_one]) deg

theorem trace_artin (art : IsArtin τ) (a : Belongs σ 𝒮 0 τ P) (deg : HasDegree j φ) : P.trace p j φ = σ (τ φ) :=
  have ⟨_, b, eq⟩ := h.exists_artin art
  (h.trace_eq a b deg).trans (eq deg)

theorem trace_mul (ar : IsArithmetic bad ⊤ w' τ') (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w' τ' Q)
    (c : Belongs σ 𝒮 (w + w') (τ * τ') R) (deg : HasDegree j φ) : R.trace p j φ = P.trace p j φ * Q.trace p j φ :=
  h.trace_mul_of_twists (fun _ hH =>
    have art := isArtin_fixedCount ℓ hH
    (h.exists_belongs (exists_isArithmetic_mul ⟨_, ar⟩ art.1).choose_spec).imp fun _ k =>
      ⟨k, fun deg => by rw [h.trace_mul_artin art b k deg, map_natCast]⟩) a c deg

omit h in
theorem _root_.FontaineMazurTheory.Local.Parameters.Parameter.HasTraces.isUnramified (tr : P.HasTraces p w fun g => σ (τ g)) (b : P.IsBounded (1 / 2))
    (ar : IsArithmetic bad ⊤ w τ) (good : (p : ℕ) ∉ bad) : P.IsUnramified p := fun a m => by
  refine ⟨?_, fun ι deg => rep_eq_one_of_trace ?_ a m⟩
  · obtain ⟨φ, deg⟩ := (𝔔 p).exists_degree 1
    refine b.power_eq_zero (φ := φ) (Z := (eigenvalues τ φ.val).map (σ · / (√(p : ℕ) : ℝ) ^ w))
      (Multiset.forall_mem_map_iff.2 fun α k => ?_) (fun i => ?_) a m
    · simp [(ar.pure (deg.isGoodFrobenius good) 1 trivial α (by rwa [pow_one])).norm_eq_pow σ, abs_of_nonneg, p.2.ne_zero]
    · rw [tr i _ (by simpa using deg.pow i)]
      simp [ar.isTrace.apply_pow trivial, map_multiset_sum, div_pow, Multiset.sum_map_div, pow_mul']
  · rw [tr _ _ deg, tr _ _ hasDegree_one]
    simpa using congrArg σ (ar.unramified _ (deg.mem_inertiaOutside good) 1)

theorem exists_conductor_le {ι : Type} [Finite ι] {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (ar : ∀ i, IsArithmetic bad ⊤ (w i) (τ i)) :
    ∃ C : ℕ, ∀ (m : Multiset ι) P, Belongs σ 𝒮 (m.map w).sum (m.map τ).prod P → ∃ N ≤ C ^ P.rank, P.HasEquation N := by
  choose Q b using fun i => h.exists_belongs (ar i)
  obtain ⟨S, fin, good⟩ := hasBasis_cofinite.eventually_iff.1 ((eventually_good (insert ℓ bad)).and (eventually_all.2 fun i => (b i).2))
  lift S to Finset Nat.Primes using fin
  choose U hU one using fun i => (Q i).exists_nhds S
  have prod (m : Multiset ι) : IsArithmetic (insert ℓ bad) ⊤ (m.map w).sum (m.map τ).prod := by
    induction m using Multiset.induction with
    | empty => exact isArithmetic_trivial (Finset.mem_insert_self ..)
    | cons i m ih => simpa only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons] using ((ar i).mono (Finset.subset_insert ..)).mul ih
  refine (h.standard_closure S (iInter_mem.2 hU)).imp fun C k m P a => ?_
  have eq {p j φ} (deg : HasDegree j φ) : P.trace p j φ = (m.map fun i => (Q i).trace p j φ).prod := by
    induction m using Multiset.induction generalizing P with
    | empty => simpa using h.trace_artin isArtin_one a deg
    | cons i m ih =>
      obtain ⟨R, c⟩ := h.exists_belongs (prod m)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons] at a ⊢
      rw [h.trace_mul (prod m) (b i) c a deg, ih R c]
  refine k P a.1 (fun p out => HasTraces.isUnramified (σ := σ) (fun j φ deg => ?_) (h.isBounded a.1) (prod m) (good out).1)
    fun p mem c hc φ deg near => rep_eq_one_of_trace ?_ c hc
  · rw [eq deg]
    refine m.induction_on (by simp) fun i m ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, ih, (good out).2 i j φ deg, Pi.mul_apply, map_mul]; ring
  · rw [eq deg, eq hasDegree_one]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ =>
      trace_congr (fun c hc => by rw [one i p mem c hc φ (Set.mem_iInter.1 near i), map_one]) 0)

end IsComplete

end FontaineMazurTheory.Local.Parameters
