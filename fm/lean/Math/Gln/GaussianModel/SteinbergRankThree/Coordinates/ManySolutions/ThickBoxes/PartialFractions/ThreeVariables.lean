import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.ConvergentSeries
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Fractions
open Filter Maass Maass.Adic MvPowerSeries Finset Matrix
open scoped Kronecker

section
variable {R R' ι κ μ : Type} [CommRing R] [CommRing R'] {H T : ℕ}

def tripleKroneckerPower (T : ℕ) (M : Matrix κ ι R) : Matrix ((Fin 3 → κ) × Box T) ((Fin 3 → ι) × Box T) R := (of fun a u => ∏ j, M (a j) (u j)) ⊗ₖ 1

theorem tripleKroneckerPower_mul [Fintype κ] (A : Matrix μ κ R) (B : Matrix κ ι R) : tripleKroneckerPower T A * tripleKroneckerPower T B = tripleKroneckerPower T (A * B) := by
  rw [tripleKroneckerPower, tripleKroneckerPower, ← mul_kronecker_mul, one_mul]; congr 1; ext
  simp only [mul_apply, of_apply, Fintype.prod_sum, prod_mul_distrib]

theorem tripleKroneckerPower_one [DecidableEq ι] : tripleKroneckerPower T (1 : Matrix ι ι R) = 1 := by
  rw [tripleKroneckerPower, ← one_kronecker_one]; congr 1; ext
  simp [one_apply, prod_boole, funext_iff]

theorem cube_mul_tripleKroneckerPower [Fintype κ] (f : Fin 3 → κ → Series R) (M : Matrix κ ι R) :
    cube H T f * tripleKroneckerPower T M = cube H T fun j u => ∑ a, M a u • f j a := by
  ext r u
  simp only [cube, tripleKroneckerPower, mul_apply, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, Fintype.prod_sum, mul_sum, map_sum, prod_smul, mul_smul_comm, map_smul, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem cube_map (g : R →+* R') (f : Fin 3 → ι → Series R) : (cube H T f).map g = cube H T fun j u => (f j u).map g := by
  ext r u
  simp only [cube, map_apply, of_apply, ← coeff_map, map_mul, map_prod, map_pow, map_X]

theorem degree_exps (r : Box H × Box T) : (exps r).degree ≤ 3 * H + 3 * T := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp only [exps_inl, exps_inr, Fin.sum_univ_three]; omega

theorem exists_exps {r : Box H × Box T} {d} (h : d ≤ exps r) : ∃ s : Box H × Box T, exps s = d :=
  ⟨(fun j => ⟨_, (h (.inl j)).trans_lt (r.1 j).2⟩, fun j => ⟨_, (h (.inr j)).trans_lt (r.2 j).2⟩), by ext (j | j) <;> rfl⟩

end

variable {E : Type} [NormedField E] {σ : Scale} {ι κ : σ → Type} {H T : ℕ}

theorem bounded_tripleKroneckerPower {M : ∀ i, Matrix (κ i) (ι i) E} (h : Bounded M) (T : σ → ℕ) : Bounded fun i => tripleKroneckerPower (T i) (M i) := by
  refine .kronecker ((((h.kronecker h).kronecker h).submatrix (fun _ a => ((a 0, a 1), a 2)) fun _ a => ((a 0, a 1), a 2)).congr (.of_forall fun i => ?_)) .one
  ext; simp [Fin.prod_univ_three]

theorem Mild.box {f : ∀ i, ι i → Series E} (h : Mild f) (H T : ℕ) :
    Bounded fun i => of fun (r : Box (H * σ.N i) × Box (T * σ.N i)) u => coeff (exps r) (f i u) :=
  h.bounded (l := 3 * H + 3 * T) _ fun _ r => (degree_exps r).trans_eq (by ring)

variable [IsUltrametricDist E] {f : ∀ i, Fin 3 → ι i → Series E}

theorem bounded_cube (h : ∀ j, Mild fun i => f i j) : Bounded fun i => cube (H * σ.N i) (T * σ.N i) (f i) := by
  have a (j) := Mild.pow (converges_X (E := E) (ν := Fin 3 ⊕ Fin 3)) (fun _ _ => .inr j) (fun i (u : (Fin 3 → ι i) × Box (T * σ.N i)) => u.2 j) fun i u => (u.2 j).2.le
  have b (j) : Mild fun i (u : (Fin 3 → ι i) × Box (T * σ.N i)) => f i j (u.1 j) := let ⟨r, o, k, h⟩ := h j; ⟨r, o, k, fun i _ => h i _⟩
  exact ((Mild.prod a).mul (Mild.prod b)).box H T

theorem null_cube_mul [∀ i, Fintype (ι i)] {q : σ → Fin 3 → Series E} (h : ∀ j, Mild fun i (_ : Unit) => q i j) {x : ∀ _, _}
    (n : Null fun i => cube (H * σ.N i) (T * σ.N i) (f i) *ᵥ x i) : Null fun i => cube (H * σ.N i) (T * σ.N i) (fun j u => q i j * f i j u) *ᵥ x i := by
  obtain ⟨C, b⟩ := (Mild.prod h).box H T
  refine n.mono C (b.mono fun i b t p l r => ?_)
  let G : Series E := ∑ u, x i u • ((∏ k, X (.inr k) ^ (u.2 k).1) * ∏ j, f i j (u.1 j))
  have e (r) : (cube (H * σ.N i) (T * σ.N i) (f i) *ᵥ x i) r = coeff (exps r) G := by
    simp only [G, map_sum, map_smul]; exact dotProduct_comm ..
  have e' : (cube (H * σ.N i) (T * σ.N i) (fun j u => q i j * f i j u) *ᵥ x i) r = coeff (exps r) ((∏ j, q i j) * G) := by
    simp only [G, mul_sum, mul_smul_comm, map_sum, map_smul, mul_left_comm (∏ j, q i j), ← prod_mul_distrib (f := q i)]; exact dotProduct_comm ..
  rw [e', coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ⟨a, c⟩ m => ?_
  obtain ⟨a, rfl⟩ := exists_exps (d := a) (le_self_add.trans_eq (mem_antidiagonal.1 m))
  obtain ⟨c, rfl⟩ := exists_exps (d := c) (le_add_self.trans_eq (mem_antidiagonal.1 m))
  exact norm_mul_le_of_le (b a ()) (e c ▸ l c)

end SteinbergRankThree.Coordinates.Many.Thick.Fractions
