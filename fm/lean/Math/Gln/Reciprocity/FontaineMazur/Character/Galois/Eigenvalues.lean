import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Polynomial Filter Topology

namespace FontaineMazurTheory.Character

theorem coeff_prod_mem_of_powerSums {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι] (A : Subalgebra ℚ R)
    (z : ι → R) (mem : ∀ k : ℕ, ∑ i, z i ^ k ∈ A) (n : ℕ) : (∏ i, (X - C (z i))).coeff n ∈ A := by
  have sign (k : ℕ) : (-1 : R) ^ k ∈ A := pow_mem (neg_mem A.one_mem) k
  have esymm (k : ℕ) : MvPolynomial.aeval z (MvPolynomial.esymm ι ℚ k) ∈ A := by
    induction k using Nat.strong_induction_on with | _ k ih
    rcases eq_or_ne k 0 with rfl | ne
    · simp
    refine (A.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.2 ne : (k : ℚ) ≠ 0)).1 ?_
    rw [← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, MvPolynomial.mul_esymm_eq_sum]
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum, MvPolynomial.aeval_X]
    exact A.mul_mem (sign _) (sum_mem fun a ha =>
      mul_mem (mul_mem (sign _) (ih _ (Finset.mem_filter.1 ha).2)) (mem _))
  have := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map z)
  rw [Multiset.map_map, Function.comp_def] at this
  rw [Finset.prod_eq_multiset_prod, this, finset_sum_coeff]
  refine sum_mem fun j _ => ?_
  rw [← C_1, ← C_neg, ← C_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow,
    ← MvPolynomial.aeval_esymm_eq_multiset_esymm ι ℚ]
  exact mul_mem (sign _) (mul_mem (esymm _) (by split_ifs <;> simp))

theorem exists_enumeration {α : Type} (Z : Multiset α) {n : ℕ} (h : Z.card = n) :
    ∃ z : Fin n → α, Z = Finset.univ.val.map z := by
  obtain ⟨l⟩ := Z
  subst h
  exact ⟨l.get, ((Fin.univ_val_map l.get).trans (congrArg _ l.ofFn_get)).symm⟩

section Algebra

variable {k G : Type} [Field k] [Group G] {H : Subgroup G} {τ τ' : G → k} {g g' : G} {α : k}

theorem inv_mul_mul_pow (γ g : G) (i : ℕ) : (γ⁻¹ * g * γ) ^ i = γ⁻¹ * g ^ i * γ := by
  simpa using conj_pow (i := i) (a := γ⁻¹) (b := g)

theorem eigenvalues_eq_of_forall (h : ∀ i : ℕ, τ (g ^ i) = τ' (g' ^ i)) : eigenvalues τ g = eigenvalues τ' g' := by
  simp only [eigenvalues, h]

variable [CharZero k] [IsAlgClosed k]

theorem IsTrace.cast_card_eigenvalues (h : IsTrace H τ) (hg : g ∈ H) : ((eigenvalues τ g).card : k) = τ 1 := by
  simpa using (h.apply_pow hg 0).symm

theorem IsTrace.sum_eigenvalues (h : IsTrace H τ) (hg : g ∈ H) : (eigenvalues τ g).sum = τ g := by
  simpa using (h.apply_pow hg 1).symm

theorem IsTrace.eigenvalues_of_pow (h : IsTrace H τ) (hg : g ∈ H) (m : ℕ) :
    eigenvalues τ (g ^ m) = (eigenvalues τ g).map (· ^ m) :=
  eigenvalues_eq fun i => by rw [← pow_mul, h.apply_pow hg]; simp [pow_mul]

theorem IsTrace.eigenvalues_of_add (h : IsTrace H τ) (h' : IsTrace H τ') (hg : g ∈ H) :
    eigenvalues (τ + τ') g = eigenvalues τ g + eigenvalues τ' g :=
  eigenvalues_eq fun i => by simp [h.apply_pow hg, h'.apply_pow hg]

theorem IsTrace.eigenvalues_of_mul (h : IsTrace H τ) (h' : IsTrace H τ') (hg : g ∈ H) :
    eigenvalues (τ * τ') g = (eigenvalues τ g).bind fun α => (eigenvalues τ' g).map (α * ·) :=
  eigenvalues_eq fun i => by
    simp [h.apply_pow hg, h'.apply_pow hg, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_right]

theorem IsTrace.eigenvalues_of_dual (h : IsTrace H τ) (χ : G →* k) (hg : g ∈ H) :
    eigenvalues (fun g => χ g * τ g⁻¹) g = (eigenvalues τ g).map (χ g / ·) :=
  eigenvalues_eq fun i => by
    have := h.apply_zpow hg (-i)
    simp only [zpow_neg, zpow_natCast] at this
    simp [this, div_eq_mul_inv, mul_pow, Multiset.sum_map_mul_left]

theorem IsTrace.exists_mem_eigenvalues_conj [H.FiniteIndex] (h : IsTrace H τ) (hg : ∀ γ, γ⁻¹ * g * γ ∈ H)
    (mem : α ∈ eigenvalues (ind H τ) g) : ∃ γ, α ∈ eigenvalues τ (γ⁻¹ * g * γ) := by
  let := Fintype.ofFinite (G ⧸ H)
  rw [eigenvalues_eq (Z := Finset.univ.val.bind fun x : G ⧸ H => eigenvalues τ (x.out⁻¹ * g * x.out))] at mem
  · obtain ⟨x, -, mem⟩ := Multiset.mem_bind.1 mem
    exact ⟨_, mem⟩
  · intro i
    simp only [Multiset.map_bind, Multiset.sum_bind, ← h.apply_pow (hg _), inv_mul_mul_pow]
    exact finsum_eq_sum_of_fintype _

theorem IsTrace.coeff_mem (h : IsTrace H τ) (hg : g ∈ H) (E : Subfield k) (mem : ∀ i : ℕ, τ (g ^ i) ∈ E) (n : ℕ) :
    ((eigenvalues τ g).map (X - C ·)).prod.coeff n ∈ E := by
  obtain ⟨z, eq⟩ := exists_enumeration (eigenvalues τ g) rfl
  simp only [h.apply_pow hg] at mem
  rw [eq] at mem ⊢
  simp only [Multiset.map_map] at mem ⊢
  exact coeff_prod_mem_of_powerSums ⟨E.toSubsemiring, fun r => by simpa using SubfieldClass.ratCast_mem E r⟩ z mem n

theorem IsTrace.sum_eval (h : IsTrace H τ) (hg : g ∈ H) (Q : k[X]) :
    ((eigenvalues τ g).map Q.eval).sum = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * τ (g ^ i) := by
  simp only [eval_eq_sum_range, Multiset.sum_map_sum, Multiset.sum_map_mul_left, h.apply_pow hg]

theorem IsTrace.apply_inv_mem (h : IsTrace H τ) (E : Subfield k) (mem : ∀ i : ℕ, τ (g ^ i) ∈ E) : τ g⁻¹ ∈ E := by
  by_cases hg : g ∈ H
  swap
  · exact h.zero g⁻¹ (by simpa) ▸ E.zero_mem
  have coeff := h.coeff_mem hg E mem
  set P := ((eigenvalues τ g).map (X - C ·)).prod
  have root (α) : P.eval α = 0 ↔ α ∈ eigenvalues τ g := by simp [P, eval_multiset_prod, sub_eq_zero]
  have ne : P.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero, Ne, root]; exact h.zero_notMem hg
  have inv (α) (hα : α ∈ eigenvalues τ g) : α ^ (-1 : ℤ) = (C (-(P.coeff 0)⁻¹) * P.divX).eval α := by
    have := congrArg (eval α) P.X_mul_divX_add
    simp only [(root α).2 hα, eval_add, eval_mul, eval_X, eval_C, zpow_neg_one] at this ⊢
    refine inv_eq_of_mul_eq_one_right ?_
    field_simp
    linear_combination -this
  rw [← zpow_neg_one, h.apply_zpow hg, Multiset.map_congr rfl inv, h.sum_eval hg]
  refine sum_mem fun i _ => mul_mem ?_ (mem i)
  rw [coeff_C_mul, coeff_divX]
  exact mul_mem (neg_mem (inv_mem (coeff _))) (coeff _)

end Algebra

theorem IsTrace.eventually_norm_sub_one_lt {k G : Type} [NormedField k] [CharZero k] [IsAlgClosed k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} {τ : G → k} (h : IsTrace H τ)
    (isOpen : IsOpen (H : Set G)) (hτ : Continuous τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 1, ∀ α ∈ eigenvalues τ g, ‖α - 1‖ < ε := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, τ 1 = n := ⟨_, (h.cast_card_eigenvalues H.one_mem).symm⟩
  choose z hz using fun g : H =>
    exists_enumeration _ (Nat.cast_injective ((h.cast_card_eigenvalues g.2).trans hn))
  let P (g : H) : k[X] := ∏ i, (X - C (z g i - 1))
  have cont (m : ℕ) : Continuous fun g => (P g).coeff m := by
    let A : Subalgebra ℚ (H → k) := ⟨(continuousSubring H k).toSubsemiring, fun _ => continuous_const⟩
    refine Continuous.congr (coeff_prod_mem_of_powerSums A (fun i g => z g i - 1) (fun j => ?_) m) fun g => ?_
    · have eq (g : H) := (h.sum_eval g.2 ((X - 1) ^ j)).symm
      refine (Continuous.congr (by fun_prop) eq).congr fun g => ?_
      simp [hz, List.sum_ofFn]
    · refine (coeff_map (p := ∏ i, (X - C fun g => z g i - 1)) (Pi.evalRingHom (fun _ : H => k) g) m).symm.trans ?_
      simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      rfl
  have one (i) : z 1 i = 1 := by
    have : eigenvalues τ (1 : H) = .replicate n 1 := eigenvalues_eq (by simpa)
    exact Multiset.eq_of_mem_replicate (this ▸ hz 1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have small : ∀ᶠ g in 𝓝 1, ∑ m ∈ Finset.range n, ‖(P g).coeff m‖ / ε ^ (n - m) < 1 := by
    refine (continuous_finset_sum _ fun m _ => (cont m).norm.div_const _).continuousAt.eventually_lt
      continuousAt_const ?_
    rw [Finset.sum_eq_zero fun m hm => by simp [P, one, (Finset.mem_range.1 hm).ne]]
    exact one_pos
  rw [← show map ((↑) : H → G) (𝓝 1) = 𝓝 1 from isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _, eventually_map]
  refine small.mono fun g small α mem => not_le.1 fun le => small.not_ge ?_
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (hz g ▸ mem)
  have root : (P g).eval (z g i - 1) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have monic : (P g).Monic := monic_prod_X_sub_C _ _
  have degree : (P g).natDegree = n := (natDegree_finset_prod_X_sub_C_eq_card _ _).trans (by simp)
  generalize z g i - 1 = β at le root
  have pos := hε.trans_le le
  rw [eval_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, degree, one_mul] at root
  refine le_of_mul_le_mul_right ?_ (pow_pos pos n)
  rw [one_mul, Finset.sum_mul]
  nth_rw 1 [← norm_pow, eq_neg_of_add_eq_zero_right root, norm_neg]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul, norm_pow, ← pow_sub_mul_pow ‖β‖ (Finset.mem_range.1 hm).le, ← mul_assoc]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  gcongr

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem isNeat_of_norm_sub_one_lt {Z : Multiset (PadicAlgCl ℓ)} (h : ∀ α ∈ Z, ‖α - 1‖ < ‖(ℓ : PadicAlgCl ℓ)‖) :
    IsNeat Z := by
  have le_one := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl ℓ) ℓ
  have pos : 0 < ‖(ℓ : PadicAlgCl ℓ)‖ := by simpa using hℓ.out.ne_zero
  let I := IsUltrametricDist.ball_openAddSubgroup (PadicAlgCl ℓ) pos
  have mem_I {x} : x ∈ I ↔ ‖x‖ < ‖(ℓ : PadicAlgCl ℓ)‖ := mem_ball_zero_iff
  let B : Submonoid (PadicAlgCl ℓ) :=
    { carrier := {x | x - 1 ∈ I}
      one_mem' := by simp
      mul_mem' {x y} hx hy := by
        have : (x - 1) * (y - 1) ∈ I := mem_I.2 (by grw [norm_mul, (mem_I.1 hx).le.trans le_one, one_mul]; exact mem_I.1 hy)
        show x * y - 1 ∈ I
        convert add_mem this (add_mem hx hy) using 1
        ring }
  suffices ∀ m > 0, ∀ α ∈ B, ∀ β ∈ B, α ^ m = β ^ m → α = β from
    fun α hα β hβ m hm => this m hm α (mem_I.2 (h α hα)) β (mem_I.2 (h β hβ))
  intro m
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q m hq ih =>
    intro hm α hα β hβ eq
    have eq := ih (Nat.pos_of_mul_pos_left hm) _ (pow_mem hα q) _ (pow_mem hβ q) (by simpa [pow_mul] using eq)
    have prod := geom_sum₂_mul α β q
    rw [eq, sub_self] at prod
    refine sub_eq_zero.1 ((mul_eq_zero.1 prod).resolve_left fun zero => ?_)
    have : ∑ i ∈ Finset.range q, (α ^ i * β ^ (q - 1 - i) - 1) ∈ I :=
      sum_mem fun i _ => B.mul_mem (pow_mem hα _) (pow_mem hβ _)
    have lt : ‖(q : PadicAlgCl ℓ)‖ < ‖(ℓ : PadicAlgCl ℓ)‖ := by simpa [zero] using mem_I.1 this
    have dvd : ℓ ∣ q := by
      rw [← Padic.norm_natCast_lt_one_iff, ← PadicAlgCl.norm_extends, map_natCast]
      exact lt.trans_le le_one
    exact lt.ne (by rw [← (Nat.prime_dvd_prime_iff_eq hℓ.out hq).1 dvd])

end FontaineMazurTheory.Character
