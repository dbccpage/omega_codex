import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import Gln.PadicHodgeTheory.DeRham.SenTheory.PadeBinomial

noncomputable section

namespace DeRhamLocal

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace PadeApproximant

def shifts (b : ℚ_[p][X]) (J n : ℕ) : ℚ_[p][X] := ∏ j ∈ Finset.range n, b.comp (X - C ((J + j : ℕ) : ℚ_[p]))

theorem comp_ne {b : ℚ_[p][X]} (ne : b ≠ 0) (c : ℚ_[p]) : b.comp (X - C c) ≠ 0 := by
  intro h
  have := congrArg (fun f : ℚ_[p][X] => f.comp (X + C c)) h
  simp [comp_assoc] at this
  exact ne this

theorem shifts_ne {b : ℚ_[p][X]} (ne : b ≠ 0) (J n : ℕ) : shifts b J n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => comp_ne ne _

theorem exists_coprime_part {f : ℚ_[p][X]} (c : ℚ_[p][X]) (hf : f ≠ 0) :
    ∃ (n : ℕ) (t : ℚ_[p][X]), IsCoprime t c ∧ f ∣ c ^ n * t := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ u hu => exact ⟨0, 1, isCoprime_one_left, hu.dvd⟩
  | h₃ a π ha hπ ih =>
    obtain ⟨n, t, h1, h2⟩ := ih ha
    by_cases h : π ∣ c
    · refine ⟨n + 1, t, h1, ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_dvd_mul h h2
    · refine ⟨n, π * t, ((hπ.irreducible.coprime_iff_not_dvd).2 h).mul_left h1, ?_⟩
      rw [mul_left_comm]
      exact mul_dvd_mul_left π h2

theorem eventually_coprime {f b : ℚ_[p][X]} (hf : f ≠ 0) (ne : b ≠ 0) :
    ∃ J : ℕ, ∀ l : ℕ, J < l → IsCoprime f (b.comp (X - C (l : ℚ_[p]))) := by
  let L := AlgebraicClosure ℚ_[p]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have fin : (Set.image2 (· - ·) (f.rootSet L) (b.rootSet L)).Finite :=
    (f.rootSet_finite L).image2 _ (b.rootSet_finite L)
  obtain ⟨J, hJ⟩ := (fin.preimage (f := (Nat.cast : ℕ → L)) Nat.cast_injective.injOn).bddAbove
  refine ⟨J, fun l hl => ?_⟩
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ_[p]) (K := L)]
  intro α
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [aeval_comp] at h2
  have : l ≤ J := hJ ⟨α, (mem_rootSet_of_ne hf).2 h1, _, (mem_rootSet_of_ne ne).2 h2, by simp⟩
  omega

theorem int_roots {b : ℚ_[p][X]} (ne : b ≠ 0) : ∃ a : ℕ, ∀ c : ℤ, b.eval (c : ℚ_[p]) = 0 → c.natAbs ≤ a := by
  classical
  have fin := ((b.roots.toFinset.finite_toSet).preimage (f := (Int.cast : ℤ → ℚ_[p]))
    Int.cast_injective.injOn).image Int.natAbs
  obtain ⟨a, ha⟩ := fin.bddAbove
  exact ⟨a, fun c hc => ha ⟨c, by simp [ne, hc], rfl⟩⟩

variable {D : Type} [AddCommGroup D] [Module ℚ_[p] D] {N : Module.End ℚ_[p] D}

theorem aeval_mem {G : Submodule ℚ_[p] D} (st : ∀ v ∈ G, N v ∈ G) (r : ℚ_[p][X]) {v : D} (hv : v ∈ G) :
    aeval N r v ∈ G := by
  induction r using Polynomial.induction_on with
  | C a => simpa using G.smul_mem a hv
  | add r s hr hs => simpa using G.add_mem hr hs
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, mul_comm, map_mul, aeval_X]
    exact st _ h

def ann {G : Submodule ℚ_[p] D} (st : ∀ v ∈ G, N v ∈ G) (z : D) : Ideal ℚ_[p][X] where
  carrier := {r | aeval N r z ∈ G}
  add_mem' := fun ha hb => by simpa using G.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := fun c r h => by simpa using aeval_mem st c h

theorem mem_ann {G : Submodule ℚ_[p] D} (st : ∀ v ∈ G, N v ∈ G) (z : D) (r : ℚ_[p][X]) :
    r ∈ ann st z ↔ aeval N r z ∈ G := Iff.rfl

theorem shifts_mem {F : ℕ → Submodule ℚ_[p] D} {b : ℚ_[p][X]}
    (sen : ∀ k, ∀ v ∈ F k, aeval (N - k) b v ∈ F (k + 1)) (J n : ℕ) {v : D} (hv : v ∈ F J) :
    aeval N (shifts b J n) v ∈ F (J + n) := by
  induction n with
  | zero => simpa [shifts] using hv
  | succ n ih =>
    have := sen _ _ ih
    rw [shifts, Finset.prod_range_succ, mul_comm, map_mul, aeval_comp, map_sub, aeval_X, aeval_C, map_natCast]
    exact this

theorem mem_of_coprime {I : Ideal ℚ_[p][X]} {t c r : ℚ_[p][X]} (h : IsCoprime t c) (hc : c ∈ I)
    (hr : r * t ∈ I) : r ∈ I := by
  obtain ⟨u, v, huv⟩ := h
  have : r = u * (r * t) + (r * v) * c := by linear_combination (-r) * huv
  rw [this]
  exact I.add_mem (I.mul_mem_left _ hr) (I.mul_mem_left _ hc)

end PadeApproximant

open PadeApproximant in
theorem pade_filtered_dichotomy {D : Type} [AddCommGroup D] [Module ℚ_[p] D] (N : Module.End ℚ_[p] D)
    (F : ℕ → Submodule ℚ_[p] D) (top : F 0 = ⊤) (anti : Antitone F) (stable : ∀ k, ∀ v ∈ F k, N v ∈ F k)
    {b : ℚ_[p][X]} (ne : b ≠ 0) (sen : ∀ k, ∀ v ∈ F k, aeval (N - k) b v ∈ F (k + 1)) :
    (∃ a w : ℕ, ∀ k v, bin p (N + a) (w + k) v ∈ F k) ∨
    ∀ Δ₀ : ℕ, ∃ (W P o : ℕ) (z : ℕ → D), W + o + Δ₀ ≤ P ∧ (∀ k, W < k → z k = 0) ∧
      (∀ k, W < k → k < P → ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, bin p N x.1 (z x.2) ∈ F P) ∧
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal P, bin p N x.1 (z x.2) ∉ F (o + 1) := by
  classical
  by_cases H : ∀ (o : ℕ) (z : D) (s : ℚ_[p][X]), s ≠ 0 → s ∈ ann (stable (o + 1)) z →
      (∀ l : ℕ, o < l → IsCoprime s (b.comp (X - C (l : ℚ_[p])))) →
      ∃ S : Finset ℤ, ∏ c ∈ S, (X - (c : ℚ_[p][X])) ∈ ann (stable (o + 1)) z
  · left
    obtain ⟨a, ha⟩ := int_roots ne
    refine ⟨a, 2 * a + 1, fun k v => ?_⟩
    have hv : v ∈ F 0 := by rw [top]; trivial
    have hB : ∀ n, shifts b 0 n ∈ ann (stable n) v := fun n => by
      have := shifts_mem sen 0 n hv
      rwa [zero_add] at this
    obtain ⟨J, hJ⟩ := eventually_coprime (shifts_ne ne 0 k) ne
    obtain ⟨n, t, ht, hd⟩ := exists_coprime_part (shifts b 0 k) (shifts_ne ne 0 (J + k + 1))
    obtain ⟨S, hS⟩ := H (J + k) (aeval N t v) (shifts b 0 k ^ n) (pow_ne_zero _ (shifts_ne ne 0 k))
      (by
        have := Ideal.mem_of_dvd _ hd (hB _)
        rwa [mem_ann, map_mul] at this)
      (fun l hl => (hJ l (by omega)).pow_left)
    have h1 : ∏ c ∈ S, (X - (c : ℚ_[p][X])) ∈ ann (stable k) v := by
      refine mem_of_coprime ht (hB k) ?_
      rw [mem_ann, map_mul]
      exact anti (by omega : k ≤ J + k + 1) hS
    set T := (Finset.range (2 * a + 1 + k)).image (fun j : ℕ => (j : ℤ) - a) with hT
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ T)] at h1
    have h2 := mem_of_coprime (IsCoprime.prod_left fun c hc => by
      have hc' := (Finset.mem_filter.1 hc).2
      have e : (c : ℚ_[p][X]) = C (c : ℚ_[p]) := by simp
      rw [e, (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot, shifts, eval_prod,
        Finset.prod_eq_zero_iff]
      rintro ⟨j, hj, h0⟩
      have h3 := ha (c - j) (by simpa using h0)
      rw [Finset.mem_range] at hj
      exact hc' (Finset.mem_image.2 ⟨(c + a).toNat, Finset.mem_range.2 (by omega), by omega⟩)) (hB k) h1
    have h3 : bin p (X + (a : ℚ_[p][X])) (2 * a + 1 + k) ∈ ann (stable k) v := by
      refine Ideal.mem_of_dvd _ (Dvd.dvd.trans ?_ (prod_dvd_bin _ _)) h2
      have : ∏ i ∈ Finset.range (2 * a + 1 + k), (X + (a : ℚ_[p][X]) - (i : ℚ_[p][X])) = ∏ c ∈ T, (X - (c : ℚ_[p][X])) := by
        rw [hT, ← prod_range_eq]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [this]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun c hc => (Finset.mem_filter.1 hc).2
    rw [mem_ann, map_bin] at h3
    simpa using h3
  · right
    push Not at H
    obtain ⟨o, z, s, hs, hsI, hcop, hS⟩ := H
    intro Δ₀
    set I := ann (stable (o + 1)) z with hI
    have fin : Module.Finite ℚ_[p] (ℚ_[p][X] ⧸ I) := by
      have : Module.Finite ℚ_[p] (ℚ_[p][X] ⧸ Ideal.span {s}) := (AdjoinRoot.powerBasis hs).finite
      have hle : Ideal.span {s} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hsI
      exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℚ_[p] hle).toLinearMap
        (Ideal.Quotient.factor_surjective hle)
    obtain ⟨W, P, q, hP, hq, hz, hnz⟩ := exists_pade_binomialSeries (p := p) (Ideal.Quotient.mkₐ ℚ_[p] I X) (fun S h => by
      apply hS S
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h]
      simp [map_prod]) (o + 1 + Δ₀)
    obtain ⟨n, rfl⟩ : ∃ n, P = o + 1 + n := ⟨P - (o + 1), by omega⟩
    obtain ⟨u, v, huv⟩ : IsCoprime s (shifts b (o + 1) n) :=
      IsCoprime.prod_right fun j _ => hcop _ (by omega)
    set c : ℕ → ℚ_[p][X] := fun k => ∑ t ∈ Finset.HasAntidiagonal.antidiagonal k, q t.2 • bin p X t.1 with hc
    have key : ∀ k, c k ∈ I ↔ ∑ t ∈ Finset.HasAntidiagonal.antidiagonal k,
        q t.2 • bin p (Ideal.Quotient.mkₐ ℚ_[p] I X) t.1 = 0 := fun k => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ_[p], hc]
      simp only [map_sum, map_smul, map_bin]
    have val : ∀ k, ∑ t ∈ Finset.HasAntidiagonal.antidiagonal k,
        bin p N t.1 (q t.2 • aeval N (v * shifts b (o + 1) n) z) =
          aeval N (c k * (v * shifts b (o + 1) n)) z := fun k => by
      rw [map_mul _ (c k), Module.End.mul_apply, hc]
      simp only [map_sum, map_smul, map_bin, aeval_X, LinearMap.sum_apply, LinearMap.smul_apply]
    refine ⟨W, o + 1 + n, o, fun k => q k • aeval N (v * shifts b (o + 1) n) z, by omega,
      fun k hk => by simp only [hq k hk, zero_smul], fun k h1 h2 => ?_, fun h => hnz ((key _).1 ?_)⟩
    · rw [val, mul_comm, map_mul, map_mul]
      exact aeval_mem (stable _) v (shifts_mem sen _ _ ((key k).2 (hz k h1 h2)))
    · rw [val] at h
      exact mem_of_coprime (t := v * shifts b (o + 1) n) ⟨1, u, by linear_combination huv⟩ hsI h

end DeRhamLocal
