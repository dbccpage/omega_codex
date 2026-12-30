import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ZeroCount
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.CompletedLFunction
import Gln.GaussianModel.Foundations.Hecke.LFunctions.EulerProduct

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open NumberField IsDedekindDomain Filter Set Complex
open Statement (factorAt)
variable {k : Type} [Field k] [NumberField k] {good good' : Set (HeightOneSpectrum (𝓞 k))} {α α' : HeightOneSpectrum (𝓞 k) → Multiset ℂ}
  {𝔭 : HeightOneSpectrum (𝓞 k)} {p d r : ℕ} {s : ℂ}

theorem existsUnique_under (𝔭 : HeightOneSpectrum (𝓞 k)) : ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → ((q : 𝓞 k) ∈ 𝔭.asIdeal ↔ p = q) := by
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  have prime := CharP.prime_ringChar (𝓞 k ⧸ 𝔭.asIdeal)
  exact ⟨_, prime, fun q h => by rw [← Nat.prime_dvd_prime_iff_eq prime h, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]⟩

theorem finite_over (good : Set (HeightOneSpectrum (𝓞 k))) (h : p.Prime) : {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}.Finite :=
  (Ideal.finite_factors (I := .span {(p : 𝓞 k)}) (by simpa using h.ne_zero)).subset fun _ m => Ideal.dvd_span_singleton.2 m.2

theorem eventually_over {Q : HeightOneSpectrum (𝓞 k) → Prop} :
    (∀ᶠ 𝔭 in cofinite, Q 𝔭) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭, (p : 𝓞 k) ∈ 𝔭.asIdeal → Q 𝔭 := by
  choose u prime iff using existsUnique_under (k := k)
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨fun h => ((eventually_cofinite.1 h).image u).eventually_cofinite_notMem.mono fun p n hp 𝔭 m => by_contra fun c => n ⟨𝔭, c, (iff 𝔭 p hp).1 m⟩, fun h => ?_⟩
  exact eventually_cofinite.2 (((eventually_cofinite.1 h).biUnion fun p m => finite_over (k := k) univ (of_not_imp m)).subset fun 𝔭 n =>
    have m := (iff 𝔭 _ (prime 𝔭)).2 rfl; mem_biUnion (x := u 𝔭) (fun h => n (h (prime 𝔭) 𝔭 m)) ⟨trivial, m⟩)

theorem Continues.change {n z} (h : Continues (factorsOver good α) n r z) (e : ∀ᶠ 𝔭 in cofinite, (𝔭 ∈ good ↔ 𝔭 ∈ good') ∧ α 𝔭 = α' 𝔭) :
    Continues (factorsOver good' α') n r z := h.congr <| (eventually_over.1 e).mono fun p e prime s _ =>
  finprod_mem_congr (ext fun 𝔭 => and_congr_left fun m => (e prime 𝔭 m).1) fun 𝔭 m => by rw [eulerFactor, (e prime 𝔭 m.2).2]; rfl

theorem two_le_normOf (𝔭 : HeightOneSpectrum (𝓞 k)) : 2 ≤ normOf 𝔭 := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭

theorem norm_term_le {z : ℂ} (h : ‖z‖ ≤ 1) (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ‖z * (normOf 𝔭 : ℂ) ^ (-s)‖ ≤ ((normOf 𝔭 : ℝ) ^ s.re)⁻¹ := by
  grw [norm_mul, h, one_mul, cpow_neg, norm_inv, norm_natCast_cpow_of_pos (two_pos.trans_le (two_le_normOf 𝔭))]

theorem term_ne_zero {z : ℂ} (h : ‖z‖ ≤ 1) (l : 0 < s.re) : 1 - z * (normOf 𝔭 : ℂ) ^ (-s) ≠ 0 := fun e => by
  simpa [← sub_eq_zero.1 e] using (norm_term_le h 𝔭 s).trans_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (mod_cast two_le_normOf 𝔭) l))

def units : Submonoid (ℂ → ℂ) where
  carrier := {f | ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0}
  one_mem' _ _ := ⟨analyticAt_const, one_ne_zero⟩
  mul_mem' f g s l := ⟨(f s l).1.mul (g s l).1, mul_ne_zero (f s l).2 (g s l).2⟩

theorem inv_mem_units {f} (h : f ∈ units) : f⁻¹ ∈ units := fun s l => ⟨(h s l).1.inv (h s l).2, inv_ne_zero (h s l).2⟩

theorem eulerFactor_mem (b : ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) : eulerFactor α 𝔭 ∈ units := by
  have : NeZero (normOf 𝔭) := ⟨(two_pos.trans_le (two_le_normOf 𝔭)).ne'⟩
  have (z) (m : z ∈ α 𝔭) : (fun s => 1 - z * (normOf 𝔭 : ℂ) ^ (-s)) ∈ units := fun s l => ⟨Differentiable.analyticAt (by fun_prop) _, term_ne_zero (b z m) l⟩
  convert inv_mem_units (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 this))
  ext; simp [eulerFactor, Pi.multiset_prod_apply]

theorem factorsOver_mem (b : ∀ 𝔭 ∈ good, ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (h : p.Prime) : factorsOver good α p ∈ units := by
  convert prod_mem (t := (finite_over good h).toFinset) fun 𝔭 m => eulerFactor_mem (b 𝔭 ((Finite.mem_toFinset _).1 m).1)
  ext; rw [Finset.prod_apply]; exact finprod_mem_eq_finite_toFinset_prod _ _

theorem factorAt_mem {a : ℝ → ℂ} {d : ℝ} (b : ∀ ξ, ‖a ξ‖ ≤ d) (h : p.Prime) : factorAt a p ∈ units := fun _ l =>
  ⟨(Zeros.LFun.differentiableOn_loc (b := fun j => a (j * Real.log p)) h fun _ _ => b _).cexp.analyticAt ((Zeros.LFun.isOpen_re 0).mem_nhds l), exp_ne_zero _⟩

theorem multipliable_euler (b : ∀ 𝔭 ∈ good, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (l : 1 < s.re) : Multipliable fun 𝔭 : good => eulerFactor α 𝔭 s := by
  refine (Summable.hasSum (f := fun 𝔭 : good => -((α 𝔭).map fun z => log (1 - z * (normOf 𝔭.1 : ℂ) ^ (-s))).sum) ?_).cexp.multipliable.congr fun 𝔭 => ?_
  · refine ((((Statement.Hecke.summable_ideals k l).comp_injective (i := fun 𝔭 : good => 𝔭.1.asIdeal)
      fun _ _ e => Subtype.ext (HeightOneSpectrum.ext e)).mul_left (3 / 2)).mul_left (d : ℝ)).of_norm_bounded fun 𝔭 => ?_
    grw [norm_neg, norm_multiset_sum_le, Function.comp, ← (b 𝔭 𝔭.2).1, ← nsmul_eq_mul, Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun z m => ?_)).trans_eq (by rw [Multiset.card_map])
    have le := (norm_neg _).trans_le (norm_term_le ((b 𝔭 𝔭.2).2 z m) 𝔭.1 s)
    have two : (2 : ℝ) ≤ normOf 𝔭.1 := mod_cast two_le_normOf _
    refine (norm_log_one_add_half_le_self (le.trans ?_)).trans (mul_le_mul_of_nonneg_left le (by norm_num))
    rw [one_div]; exact inv_anti₀ two_pos (two.trans (Real.self_le_rpow_of_one_le (by linarith) l.le))
  · rw [Function.comp, exp_neg, exp_multiset_sum, Multiset.map_map]
    exact congrArg (·.prod⁻¹) (Multiset.map_congr rfl fun z m => exp_log (term_ne_zero (𝔭 := 𝔭.1) ((b 𝔭 𝔭.2).2 z m) (one_pos.trans l)))

theorem hasProd_over {f : HeightOneSpectrum (𝓞 k) → ℂ} {x : ℂ} (h : HasProd (good.mulIndicator f) x) :
    HasProd (fun p : ℕ => if p.Prime then ∏ᶠ 𝔭 ∈ {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}, f 𝔭 else 1) x := by
  choose u prime iff using existsUnique_under (k := k)
  refine ((Equiv.sigmaFiberEquiv u).hasProd_iff.2 h).sigma fun p => (hasProd_subtype_iff_mulIndicator (s := u ⁻¹' {p}) (f := good.mulIndicator f)).2 ?_
  rw [mulIndicator_mulIndicator, inter_comm]
  split_ifs with hp
  · have fin := (finite_over good hp).subset (mulSupport_mulIndicator_subset (f := f))
    rw [show good ∩ u ⁻¹' {p} = {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal} by ext; simp [iff _ p hp], finprod_mem_def, ← tprod_eq_finprod (L := .unconditional _) fin]
    exact (multipliable_of_hasFiniteMulSupport fin).hasProd
  · simp [show u ⁻¹' {p} = ∅ from eq_empty_of_forall_notMem fun 𝔭 (e : _ = _) => hp (e ▸ prime 𝔭)]

theorem hasProd_factorsOver {x : ℂ} (h : HasProd (fun 𝔭 : good => eulerFactor α 𝔭 s) x) :
    HasProd (fun p : ℕ => if p.Prime then factorsOver good α p s else 1) x := by
  unfold factorsOver; exact hasProd_over (f := (eulerFactor α · s)) (by rwa [← hasProd_subtype_iff_mulIndicator, Function.comp_def])

theorem Continues.exists_isLFunction {z} (h : Continues (factorsOver good α) (Module.finrank ℚ k * d) r z)
    (b : ∀ 𝔭 ∈ good, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) : ∃ F, IsLFunction good α d r F ∧ zerosAt F = z := by
  obtain ⟨a, o, e⟩ := h
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  obtain ⟨F, prod, holo, riemann, order, Q, ε, Λ, pos, norm, eq, entire, reflect⟩ := exists_completed o.formula N
  let g (s) := ∏ p ∈ N.primesBelow, factorsOver good α p s
  have unit : g ∈ units := by
    simpa only [Finset.prod_fn] using prod_mem (t := N.primesBelow) fun p m => factorsOver_mem (fun 𝔭 m => (b 𝔭 m).2) (Nat.prime_of_mem_primesBelow m)
  have zeros : zerosAt (F * g) = z := funext fun t => by
    have l : 0 < (1 / 2 + t * I : ℂ).re := by simp
    rw [zerosAt, analyticOrderNatAt, analyticOrderAt_mul (holo.analyticAt ((Zeros.LFun.isOpen_re 0).mem_nhds l)) (unit _ l).1, order,
      (unit _ l).1.analyticOrderAt_eq_zero.2 (unit _ l).2]; simp
  refine ⟨F * g, ⟨fun s l => ?_, holo.mul fun s l => (unit s l).1.differentiableWithinAt,
    fun s l e => riemann s l ((mul_eq_zero.1 e).resolve_right (unit s l).2), by simpa only [ZeroCountNearHeightLE, zeros] using count_le o,
    a, N, Q, ε, Λ, o.measurable, mod_cast o.bound, pos, norm, fun s l => ⟨fun p le prime => e p le prime s l, ?_⟩, entire.1, entire.2, reflect⟩, zeros⟩
  · obtain ⟨x, all⟩ := multipliable_euler b l
    have far : HasProd ({p : ℕ | p.Prime ∧ N ≤ p}.mulIndicator (factorsOver good α · s)) (F s / (s - 1) ^ r) := by
      rw [← hasProd_subtype_iff_mulIndicator]; exact (prod s l).congr_fun fun p => (e p p.2.2 p.2.1 s (one_pos.trans l)).symm
    have := (hasProd_factorsOver all).unique ((far.mul ((hasProd_subtype_iff_mulIndicator).1 (N.primesBelow.hasProd (factorsOver good α · s)))).congr_fun fun p => ?_)
    · rwa [Pi.mul_apply, mul_div_right_comm, ← this]
    by_cases prime : p.Prime <;> by_cases le : N ≤ p <;> simp [mulIndicator_apply, Nat.mem_primesBelow, prime, le, ← not_le (a := N)]
  · have := (unit s l).2
    rw [eq s l, Finset.prod_div_distrib, Pi.mul_apply]
    change _ = _ * (_ / g s) * _
    field_simp

end GaussianFoundations.SlidingFunctions.Consequences
