import Gln.Reciprocity.FontaineMazur.SatoTate.StatementRankTwo
import Gln.Reciprocity.FontaineMazur.Character.Means.Average

noncomputable section

open Polynomial Matrix Finset FontaineMazurTheory.Character Science.ChevalleyTensorSemisimple

namespace FontaineMazurTheory.SatoTate.RankTwo

section Ring

variable {R R' : Type} [CommRing R] [CommRing R'] (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R)

def monomials (i : Fin (n + 1)) : R := v 0 ^ (i : ℕ) * v 1 ^ (n - i)

def form (i j : ℕ) : R[X] := (C (g 0 0) * X + C (g 1 0)) ^ i * (C (g 0 1) * X + C (g 1 1)) ^ j

def symmetric : Matrix (Fin (n + 1)) (Fin (n + 1)) R := .of fun j i => (form g i (n - i)).coeff j

theorem map_symmetric (f : R →+* R') (i j) : f (symmetric n g i j) = symmetric n (g.map f) i j := by
  simp only [symmetric, of_apply, ← coeff_map]
  congr 1
  simp [form]

theorem monomials_smul (c : R) : monomials n (c • v) = c ^ n • monomials n v := by
  ext i
  simp only [monomials, Pi.smul_apply, smul_eq_mul, ← pow_mul_pow_sub c i.is_le]
  ring

theorem monomials_vecMul : monomials n (v ᵥ* g) = monomials n v ᵥ* symmetric n g := by
  have sum (q : R[X]) : (q.homogenize n).eval v = ∑ j, monomials n v j * q.coeff j := by
    simp [homogenize, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, MvPolynomial.eval_monomial, monomials, mul_comm]
  have power (a b : R) (i : ℕ) : (((C a * X + C b) ^ i).homogenize i).eval v = (v 0 * a + v 1 * b) ^ i := by
    rw [mul_comm (v 0), mul_comm (v 1)]
    simpa using congrArg (MvPolynomial.eval v)
      (homogenize_finsetProd (s := range i) (p := fun _ => C a * X + C b) (n := fun _ => 1) fun _ _ => natDegree_linear_le)
  have degree (a b : R) (i : ℕ) : ((C a * X + C b) ^ i).natDegree ≤ i :=
    (natDegree_pow_le_of_le i natDegree_linear_le).trans (mul_one i).le
  ext i
  have product := homogenize_mul _ _ (degree (g 0 0) (g 1 0) i) (degree (g 0 1) (g 1 1) (n - i))
  rw [Nat.add_sub_cancel' i.is_le] at product
  refine .trans ?_ (sum (form g i (n - i)))
  rw [form, product, _root_.map_mul, power, power]
  simp [monomials, vecMul, dotProduct]

theorem trace_symmetric : (symmetric n g).trace = ∑ p ∈ antidiagonal n, (form g p.1 p.2).coeff p.1 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  rfl

@[simp] theorem trace_symmetric_zero : (symmetric 0 g).trace = 1 := by simp [trace_symmetric, form]

@[simp] theorem trace_symmetric_one : (symmetric 1 g).trace = g.trace := by
  rw [trace_symmetric, Nat.sum_antidiagonal_succ]
  simp [form, trace_fin_two, add_comm]

theorem trace_symmetric_add_two :
    (symmetric (n + 2) g).trace = g.trace * (symmetric (n + 1) g).trace - g.det * (symmetric n g).trace := by
  have left (i : ℕ) : (form g i 0).coeff i = g 0 0 ^ i := by
    simpa [form] using coeff_pow_of_natDegree_le (m := i) (natDegree_linear_le (a := g 0 0) (b := g 1 0))
  have right (j : ℕ) : (form g 0 j).coeff 0 = g 1 1 ^ j := by simp [form, coeff_zero_eq_eval_zero]
  have step (i j : ℕ) : form g (i + 1) (j + 1) =
      C (g 0 0) * (X * form g i (j + 1)) + C (g 1 1) * form g (i + 1) j - C g.det * (X * form g i j) := by
    simp only [form, det_fin_two, C_sub, C_mul, pow_succ]
    generalize (C (g 0 0) * X + C (g 1 0)) ^ i = A
    generalize (C (g 0 1) * X + C (g 1 1)) ^ j = B
    ring
  have first := (trace_symmetric (n + 1) g).trans Nat.sum_antidiagonal_succ
  have last := (trace_symmetric (n + 1) g).trans Nat.sum_antidiagonal_succ'
  rw [trace_symmetric, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ', trace_symmetric n, trace_fin_two]
  simp only [left, right, step, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]
    at first last ⊢
  linear_combination -g 0 0 * last - g 1 1 * first

theorem exists_polynomial {n : ℕ} (u : Fin (n + 1) → R) :
    ∃ q : R[X], (∀ i : Fin (n + 1), q.coeff i = u i) ∧ ∀ x, q.eval x = monomials n ![x, 1] ⬝ᵥ u :=
  ⟨∑ i : Fin (n + 1), monomial i (u i), fun i => by simp [coeff_monomial, Fin.val_inj],
    fun x => by simp [eval_finsetSum, monomials, dotProduct, mul_comm]⟩

end Ring

variable {k G : Type} [Field k] [Group G] {n : ℕ} {u : Fin (n + 1) → k} {ρ : G →* GL (Fin 2) k}

theorem finite_roots (ne : u ≠ 0) : {x | monomials n ![x, 1] ⬝ᵥ u = 0}.Finite := by
  obtain ⟨q, coeff, eval⟩ := exists_polynomial u
  simpa [eval] using q.finite_setOf_isRoot fun zero => ne (funext fun i => by simp [← coeff, zero])

theorem exists_root [IsAlgClosed k] (ne : n ≠ 0) (u : Fin (n + 1) → k) : ∃ v ≠ 0, monomials n v ⬝ᵥ u = 0 := by
  by_cases last : u (Fin.last n) = 0
  · exact ⟨![1, 0], by simp, by simp [dotProduct, Fin.sum_univ_castSucc, last, monomials, Nat.sub_eq_zero_iff_le]⟩
  obtain ⟨q, coeff, eval⟩ := exists_polynomial u
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q fun zero => last (by
    rw [← coeff, eq_C_of_degree_eq_zero zero]; simp [coeff_C, ne])
  exact ⟨![x, 1], by simp, eval x ▸ hx⟩

theorem exists_keepsLine {v : Fin 2 → k} (ne : v ≠ 0) {T : Set (Fin 2 → k)} (finite : T.Finite)
    (h : ∀ g, ∃ z ∈ T, ∃ c : k, v ᵥ* (ρ g).val = c • z) : ∃ H, H.FiniteIndex ∧ KeepsLine ρ H := by
  have back {g z} {c : k} (eq : v ᵥ* (ρ g).val = c • z) : z ᵥ* (ρ g⁻¹).val = c⁻¹ • v := by
    have : c • z ᵥ* (ρ g⁻¹).val = v := by rw [← smul_vecMul, ← eq, vecMul_vecMul, map_inv, Units.mul_inv, vecMul_one]
    exact (eq_inv_smul_iff₀ (left_ne_zero_of_smul (this ▸ ne))).2 this
  have join {g g' z} {c c' : k} (eq : v ᵥ* (ρ g).val = c • z) (eq' : z ᵥ* (ρ g').val = c' • v) :
      v ᵥ* (ρ (g * g')).val = (c * c') • v := by
    rw [_root_.map_mul, Units.val_mul, ← vecMul_vecMul, eq, smul_vecMul, eq', smul_smul]
  let H : Subgroup G :=
    { carrier := {g | ∃ c : k, v ᵥ* (ρ g).val = c • v}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨_, eq⟩ ⟨_, eq'⟩ => ⟨_, join eq eq'⟩
      inv_mem' := fun ⟨_, eq⟩ => ⟨_, back eq⟩ }
  choose z mem c eq using fun x : G ⧸ H => h x.out⁻¹
  have := finite.to_subtype
  have : Finite (G ⧸ H) := .of_injective (fun x => (⟨z x, mem x⟩ : T)) fun x y same => by
    rw [← x.out_eq', ← y.out_eq']
    have := back (eq y)
    rw [inv_inv, ← Subtype.mk.inj same] at this
    exact QuotientGroup.eq.2 ⟨_, join (eq x) this⟩
  refine ⟨H, Subgroup.finiteIndex_of_finite_quotient, ![-v 1, v 0], fun zero => ne ?_, fun g ⟨c, eq⟩ => ⟨(ρ g).val.trace - c, ?_⟩⟩
  · simpa [funext_iff, and_comm] using zero
  · simp only [funext_iff, Fin.forall_fin_two, vecMul, mulVec, dotProduct, Fin.sum_univ_two, trace_fin_two, Pi.smul_apply,
      smul_eq_mul, cons_val_zero, cons_val_one] at eq ⊢
    exact ⟨by linear_combination eq.2, by linear_combination -eq.1⟩

theorem isSemisimple_of_not_keepsLine (h : ¬KeepsLine ρ ⊤) : (ofMatrix ((Units.coeHom _).comp ρ)).IsSemisimpleRepresentation := by
  refine semisimple_iff.2 fun W stable => ?_
  rcases eq_or_ne W ⊥ with rfl | bot
  · exact ⟨⊤, by simp, isCompl_bot_top⟩
  rcases eq_or_ne W ⊤ with rfl | top
  · exact ⟨⊥, by simp, isCompl_top_bot⟩
  obtain ⟨v, mem, ne⟩ := W.ne_bot_iff.1 bot
  obtain rfl : Submodule.span k {v} = W := Submodule.eq_of_le_of_finrank_le (by simpa) (by
    rw [finrank_span_singleton ne]; exact Nat.le_of_lt_succ (by simpa using Submodule.finrank_lt top))
  exact (h ⟨v, ne, fun g _ => (Submodule.mem_span_singleton.1 (stable g v mem)).imp fun _ => Eq.symm⟩).elim

variable [CharZero k]

theorem eq_of_monomials {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h : ∀ v, monomials n v ᵥ* A = monomials n v ᵥ* B) : A = B := by
  refine transpose_injective (funext fun j => by_contra fun ne => Set.infinite_univ
    ((finite_roots (sub_ne_zero.2 ne)).subset fun x _ => ?_))
  exact (dotProduct_sub ..).trans (sub_eq_zero.2 (congrFun (h _) j))

variable (n) in
def symmetricHom : Matrix (Fin 2) (Fin 2) k →* Matrix (Fin (n + 1)) (Fin (n + 1)) k where
  toFun := symmetric n
  map_one' := eq_of_monomials fun v => by simp [← monomials_vecMul]
  map_mul' _ _ := eq_of_monomials fun v => by simp only [← monomials_vecMul, ← vecMul_vecMul]

theorem isTrace_matrix {d : ℕ} (μ : G →* Matrix (Fin d) (Fin d) k) : IsTrace ⊤ fun g => (μ g).trace :=
  ⟨by simp, d, μ.comp (Subgroup.subtype _), fun _ => rfl⟩

variable [IsAlgClosed k]

theorem exists_eigenvector {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {π : Representation k G V}
    (hπ : π.IsSemisimpleRepresentation) {χ : G →* k} (h : IsSummand ⊤ ⇑χ π.character) : ∃ v ≠ 0, ∀ g, π g v = χ g • v := by
  have ne (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  let π' : Representation k G V :=
    { toFun g := (χ g)⁻¹ • π g
      map_one' := by simp
      map_mul' _ _ := by simp [smul_smul] }
  obtain ⟨I, _, c, g, one, eq⟩ := exists_sum_character_eq (ρ := π') (by
    simpa [semisimple_iff, π', Submodule.smul_mem_iff, ne] using hπ)
  obtain ⟨v, mem, hv⟩ := π'.invariants.ne_bot_iff.1 fun bot => by
    have : translates π.character ≤ LinearMap.ker (∑ i, (c i / χ (g i)) • LinearMap.proj (R := k) (φ := fun _ => k) (g i)) := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ?_)
      have zero := congrArg (χ x * ·) (eq x)
      rw [bot, finrank_bot, Nat.cast_zero, mul_zero, Finset.mul_sum] at zero
      refine (LinearMap.sum_apply ..).trans (.trans (sum_congr rfl fun i _ => ?_) zero)
      simp [Representation.character, π']
      field [ne x]
    simpa [ne, one] using this h.mem_translates
  exact ⟨v, hv, fun g => (inv_smul_eq_iff₀ (ne g)).1 (mem g)⟩

theorem not_isSummand_symmetric (h : ∀ H, H.FiniteIndex → ¬KeepsLine ρ H) (ne : n ≠ 0) (χ : G →* k) :
    ¬IsSummand ⊤ ⇑χ fun g => (symmetric n (ρ g).val).trace := by
  intro sum
  let μ := (Units.coeHom _).comp ρ
  have semisimple := semisimple_of_hasCoeffsIn (isSemisimple_of_not_keepsLine (h ⊤ inferInstance))
    (hasCoeffsIn_ofMatrix (σ := (symmetricHom n).comp μ) fun i j => by
      let M : Matrix (Fin 2) (Fin 2) (coeffAlgebra (ofMatrix μ)) := .of fun i j => ⟨_, entry_mem μ i j⟩
      convert (symmetric n M i j).2 with g
      exact (map_symmetric n M (evalAt (ofMatrix μ) g).toRingHom i j).symm)
  obtain ⟨u, hu, eigen⟩ := exists_eigenvector semisimple (χ := χ) (by
    convert sum with g
    exact Linear.character_onColumns _ g)
  obtain ⟨v, hv, root⟩ := exists_root ne u
  obtain ⟨H, finite, keeps⟩ := exists_keepsLine (ρ := ρ) hv (((finite_roots hu).image (![·, 1])).insert ![1, 0]) fun g => by
    have zero : monomials n (v ᵥ* (ρ g).val) ⬝ᵥ u = 0 := by
      rw [monomials_vecMul, ← dotProduct_mulVec, show symmetric n (ρ g).val *ᵥ u = _ from eigen g, dotProduct_smul, root, smul_zero]
    generalize v ᵥ* (ρ g).val = z at zero
    by_cases hz : z 1 = 0
    · exact ⟨_, .inl rfl, z 0, by simp [funext_iff, hz]⟩
    have eq : z = z 1 • ![z 0 / z 1, 1] := by simp [funext_iff, mul_div_cancel₀ _ hz]
    rw [eq, monomials_smul, smul_dotProduct] at zero
    exact ⟨_, .inr ⟨_, (smul_eq_zero_iff_right (pow_ne_zero n hz)).1 zero, rfl⟩, _, eq⟩
  exact h H finite keeps

end FontaineMazurTheory.SatoTate.RankTwo
