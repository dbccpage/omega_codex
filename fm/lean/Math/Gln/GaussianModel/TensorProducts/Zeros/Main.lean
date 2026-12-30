import Gln.GaussianModel.TensorProducts.Zeros.EulerProduct
import Gln.GaussianModel.TensorProducts.Zeros.CharactersAndTwists

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Finset Statement
open scoped ComplexConjugate

variable {a : Primes → ℂ} {q : ℕ}

def Datum.conjugate (D : Datum q) : Datum q :=
  { D with
    dense i := conj (D.dense i)
    sparse i := conj (D.sparse i)
    dense_roots z e := by simpa using D.dense_roots (conj z) (by simpa using congrArg conj e)
    sparse_roots z e := by simpa using D.sparse_roots (conj z) (by simpa using congrArg conj e) }

theorem Datum.Small.conjugate {D : Datum q} {a : ℕ → ℂ} {M t y θ θ'} : D.Small (conj a) M t y θ θ' → D.conjugate.Small a M t y θ θ'
  | ⟨b, l, e, h⟩ => ⟨conj b, by simpa, fun p x y => by simp [e p x y, -Complex.natCast_log], by
    rw [← Complex.norm_conj]; simpa only [Datum.conjugate, crossing, map_sum, map_mul, Complex.conj_tsum, Complex.conj_ofReal, Pi.conj_apply, Complex.conj_conj]⟩

theorem Holds.exists_traces {E} (H : Holds E) (c : ∀ a q, E (conj a) q → E a q) (h : a ∈ Subsemigroup.closure forms) :
    ∃ b A, b =ᶠ[cofinite] a ∧ (∀ p, ‖(b ∘ place) p‖ ≤ A) ∧ {q : ℕ | q.Prime ∧ E (b ∘ place) q}.Nontrivial := by
  obtain ⟨I, _, _, f, two, e⟩ := Zeros.exists_traces h
  obtain ⟨A, l⟩ := exists_bound (algebra.prod_mem (t := univ) fun i _ => trace_mem (f i).2)
  refine ⟨_, A, e, fun p => by simpa using l (place p), ?_⟩
  obtain ⟨_, rfl | rfl, h⟩ := H I _ (f · |>.2) two
  exacts [h, h.mono fun _ => .imp_right (c _ _)]

theorem Geometry.regular (H : Geometry) (h : a ∈ algebra) : a ∘ place ∈ regular :=
  algebra_le (V := Zeros.regular.comap (.funLeft ℂ ℂ place)) (fun _ => regular_of_character) (fun _ m =>
    let ⟨_, _, e, l, h⟩ := Holds.exists_traces H (fun _ _ ⟨D, h⟩ => ⟨D.conjugate, fun ε e => (h ε e).mono fun _ h y θ θ' l => (h y θ θ' l).conjugate⟩) m
    (Submodule.sub_mem_iff_right _ (regular_of_sharp l h)).1 (regular_sub e)) h

theorem WeakGeometry.continues (H : WeakGeometry) (h : a ∈ algebra) : a ∘ place ∈ continues :=
  algebra_le (V := Zeros.continues.comap (.funLeft ℂ ℂ place))
    (fun _ m => let ⟨_, l⟩ := exists_bound (char_mem m); continues_of_regular (fun _ => l _) (regular_of_character m)) (fun _ m =>
    let ⟨_, _, e, l, h⟩ := Holds.exists_traces H (fun _ _ ⟨D, h⟩ => ⟨D.conjugate, fun ε e y θ θ' => (h ε e y θ θ').mono fun _ => .conjugate⟩) m
    continues_congr (continues_of_weak l h) e) h

theorem hasPrimeSums_of_regular (h : a ∘ place ∈ regular) : HasPrimeSums a := by
  obtain ⟨_, m, e, sm, eq⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  refine ⟨c.support, c, fun ε pos => ?_⟩
  obtain ⟨κ, lo, hi⟩ := exists_between (max_lt one_half_pos (sub_lt_self _ pos))
  rw [max_lt_iff] at lo
  obtain ⟨C, cp, b⟩ := (sm κ ⟨lo.1, hi⟩).exists_pos
  refine .of_bound C (Real.map_exp_atTop ▸ eventually_map.2 ?_)
  filter_upwards [b.bound, eventually_ge_atTop 0] with t b tp
  have x : ∑ᶠ (p : Primes) (_ : p.val ≤ t.exp), a p * Real.log p.val = t.exp * sums (a ∘ place) t := by
    simp only [sums, LinearMap.coe_mk, AddHom.coe_mk, Real.exp_neg, Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 t.exp_ne_zero)]
    rw [← finsum_mem_coe_finset]
    refine finsum_mem_eq_of_bijOn (s := {p : Primes | p.val ≤ t.exp}) Primes.val ⟨fun p m => Nat.mem_primesLE.2 ⟨Nat.le_floor m, prime_val p⟩, val_injective.injOn,
      fun p m => ?_⟩ fun p _ => by simp only [Function.comp, place_val, mul_comm]
    obtain ⟨le, pr⟩ := Nat.mem_primesLE.1 m
    exact ⟨place p, by simpa [val_place pr] using (Nat.le_floor_iff t.exp_nonneg).1 le, val_place pr⟩
  have y (τ : ℝ) : (t.exp : ℂ) ^ (1 + τ * .I : ℂ) = t.exp * exponentialCharacter₂ τ t := by
    rw [GaussianFoundations.Statement.Hecke.ofReal_cpow_eq t.exp_pos]; simp [exponentialCharacter₂, ← Complex.exp_add]; ring_nf
  simp only [x, y, mul_left_comm _ (t.exp : ℂ), ← mul_sum, ← mul_sub, ← eq, Finsupp.sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  grw [norm_mul, b]
  simp only [Complex.norm_real, ← Real.exp_mul, Real.norm_eq_abs, Real.abs_exp, mul_left_comm t.exp, ← Real.exp_add]
  gcongr; nlinarith

variable {k : ℕ} {n : Fin k → ℕ}

theorem prod_mem_algebra {a : Fin k → Primes → ℂ} (h : ∀ i, a i ∈ algebra) : (fun p => ∏ i, a i p) ∈ algebra := prod_fn univ a ▸ algebra.prod_mem fun i _ => h i

theorem Geometry.primeSums (H : Geometry) : PrimeSums := fun _ _ f => hasPrimeSums_of_regular (H.regular (prod_mem_algebra fun i => trace_mem (f i)))

theorem Geometry.smallRanks (H : Geometry) : SmallRanks := fun _ _ m f _ h => hasPrimeSums_of_regular <| H.regular <| prod_mem_algebra fun i =>
  algebra.mul_mem ((h i).elim (fun h => symmetric_mem _ h.1 h.2) fun e => by simpa [e] using trace_mem (f i)) (pow_mem (char_mem (inv_mem_characters (det_mem (f i)))) (m i))
    |> fun x => by convert x using 1; ext; simp [div_eq_mul_inv, -prod_inv_distrib]

theorem WeakGeometry.riemannHypothesis (H : WeakGeometry) : GaussianTensorProducts.Statement.RiemannHypothesis := fun k n f =>
  (fun h => ⟨h, h.hasNoZeros⟩ : IsRiemann _ _ → _) <| isRiemann_of_continues (Set.finite_iUnion fun i => (f i).S.finite_toSet)
    (fun p o j => by simp [fun i => norm_satake (f i) fun m => o (Set.mem_iUnion_of_mem i m)])
    (by simpa only [Function.comp_def, Fintype.prod_sum] using H.continues (prod_mem_algebra fun i => trace_mem (f i)))

theorem WeakGeometry.symmetricPowers (H : WeakGeometry) : SymmetricPowers := fun f m => by
  refine (fun h => ⟨h, h.hasNoZeros⟩ : IsRiemann _ _ → _) (isRiemann_of_continues f.S.finite_toSet (fun p o j => by simp [norm_satake f o]) ?_)
  have := H.continues (symmetric_mem f (by simp) (F := ∑ j : Fin (m + 1), .X 0 ^ (j : ℕ) * .X 1 ^ (m - j)) fun σ => by
    obtain rfl | rfl : σ = 1 ∨ σ = .swap 0 1 := by revert σ; decide
    · simp
    rw [map_sum]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [mul_comm, Nat.sub_sub_self j.is_le])
  simpa [Function.comp_def] using this

end GaussianTensorProducts.Zeros
