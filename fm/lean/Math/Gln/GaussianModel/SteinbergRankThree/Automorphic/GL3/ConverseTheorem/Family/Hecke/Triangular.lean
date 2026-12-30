import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.Hermite
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

open WithZero

local notation "𝕜" => v.adicCompletion k

theorem divides_zero {x : Adele k} : Divides v 0 x ↔ Valued.v (x.2 v) ≤ 1 := by simp [Divides]

variable (v j) in
theorem exists_res : ∃ C : Finset 𝕜, C.card = ResidueFieldSize v ^ j ∧ (∀ c ∈ C, Valued.v c ≤ 1) ∧
    (∀ x : 𝕜, Valued.v x ≤ 1 → ∃ c ∈ C, Valued.v (x - c) ≤ exp (-j : ℤ)) ∧
    ∀ c ∈ C, ∀ c' ∈ C, Valued.v (c - c') ≤ exp (-j : ℤ) → c = c' := by
  classical
  have card : Nat.card (𝓞 k ⧸ v.asIdeal ^ j) = ResidueFieldSize v ^ j := by
    rw [ResidueFieldSize, ← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 k ⧸ v.asIdeal ^ j) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact pow_ne_zero _ (by simpa [ResidueFieldSize, Ideal.absNorm_eq_zero_iff] using v.ne_bot))
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal ^ j)
  let f (a : 𝓞 k) : 𝕜 := (principal k a).2 v
  have key (a b : 𝓞 k) : Valued.v (f a - f b) ≤ exp (-j : ℤ) ↔
      Ideal.Quotient.mk (v.asIdeal ^ j) a = Ideal.Quotient.mk _ b := by
    rw [Ideal.Quotient.eq, ← divides_principal_iff]; simp [Divides, f]
  have inj (a b : 𝓞 k ⧸ v.asIdeal ^ j) (h : Valued.v (f a.out - f b.out) ≤ exp (-j : ℤ)) : a = b := by
    simpa using (key _ _).1 h
  refine ⟨Finset.univ.image fun a : 𝓞 k ⧸ v.asIdeal ^ j => f a.out, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun a b h => inj a b (by simp [show f a.out = f b.out from h]), ← card]; simp
  · simp only [Finset.forall_mem_image]
    exact fun a _ => isInt_principal_iff.2 ⟨_, rfl⟩ v
  · intro x hx
    obtain ⟨a, ha⟩ := exists_sub_divides (v := v) (x := singleAt v x) (by simpa [divides_zero]) j
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Ideal.Quotient.mk _ a)), ?_⟩
    rw [← sub_add_sub_cancel x (f a)]
    exact Valued.v.map_add_le (by simpa only [Divides, Prod.snd_sub, fin_sub_apply, singleAt_self] using ha) ((key _ _).2 (by simp))
  · simp only [Finset.forall_mem_image]
    exact fun a _ b _ h => by rw [inj a b h]

variable (v j) in
def res : Finset 𝕜 := (exists_res v j).choose

theorem card_res : (res v j).card = ResidueFieldSize v ^ j := (exists_res v j).choose_spec.1
theorem res_le {c : 𝕜} (h : c ∈ res v j) : Valued.v c ≤ 1 := (exists_res v j).choose_spec.2.1 c h
theorem res_surj {x : 𝕜} (h : Valued.v x ≤ 1) (j : ℕ) : ∃ c ∈ res v j, Valued.v (x - c) ≤ exp (-j : ℤ) :=
  (exists_res v j).choose_spec.2.2.1 x h
theorem res_inj {c c' : 𝕜} (h : c ∈ res v j) (h' : c' ∈ res v j) : Valued.v (c - c') ≤ exp (-j : ℤ) → c = c' :=
  (exists_res v j).choose_spec.2.2.2 c h c' h'

structure IsTri (d : Fin n → ℕ) (b : Matrix (Fin n) (Fin n) 𝕜) : Prop where
  int (i j) : Valued.v (b i j) ≤ 1
  tri : b.BlockTriangular id
  diag (i) : Valued.v (b i i) = exp (-d i : ℤ)

variable {d : Fin n → ℕ} {b : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {x y : Fin n → v.adicCompletion k}

theorem val_vecMul (hy : ∀ i, Valued.v (y i) ≤ 1) (hb : ∀ i j, Valued.v (b i j) ≤ 1) (j) : Valued.v ((y ᵥ* b) j) ≤ 1 := by
  rw [Matrix.vecMul, dotProduct]
  exact Valuation.map_sum_le (Valued.v (R := 𝕜)) fun i _ => by simpa using mul_le_one' (hy i) (hb i j)

theorem IsTri.ne_zero (hb : IsTri d b) (i) : b i i ≠ 0 := fun h => exp_ne_zero ((hb.diag i).symm.trans (by simp [h]))

theorem val_single {z : 𝕜} (h : Valued.v z ≤ 1) (i j : Fin n) : Valued.v ((Pi.single i z : Fin n → 𝕜) j) ≤ 1 := by
  rw [Pi.single_apply]; split_ifs <;> simp [h]

theorem IsTri.reduce (hb : IsTri d b) (hx : ∀ i, Valued.v (x i) ≤ 1) (m : ℕ) : ∃ y : Fin n → 𝕜, (∀ i, Valued.v (y i) ≤ 1) ∧
    (∀ i : Fin n, i < m → (y ᵥ* b) i = 0) ∧ ∀ i : Fin n, m ≤ i → x i - (y ᵥ* b) i ∈ res v (d i) := by
  suffices ∀ l : ℕ, ∃ y : Fin n → 𝕜, (∀ i, Valued.v (y i) ≤ 1) ∧ (∀ i : Fin n, i < m → (y ᵥ* b) i = 0) ∧
      ∀ i : Fin n, m ≤ i → i < l → x i - (y ᵥ* b) i ∈ res v (d i) by simpa using this n
  intro l
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨y, hy, h0, h⟩ := ih
    by_cases hl : m ≤ l ∧ l < n
    swap; exact ⟨y, hy, h0, fun i a c => h i a (by omega)⟩
    let p : Fin n := ⟨l, hl.2⟩
    obtain ⟨c, hc, le⟩ := res_surj (Valued.v.map_sub_le (hx p) (val_vecMul hy hb.int p)) (d p)
    have low (i : Fin n) (hi : i < l) : b p i = 0 := hb.tri (show i < p from hi)
    refine ⟨y + Pi.single p ((x p - (y ᵥ* b) p - c) / b p p), fun i => ?_,
      fun i hi => ?_, fun i a hi => ?_⟩
    · rw [Pi.add_apply]
      refine Valuation.map_add_le (Valued.v (R := 𝕜)) (hy i) (val_single ?_ _ _)
      rw [map_div₀, hb.diag]; exact div_le_one_of_le₀ le zero_le
    · simp [Matrix.add_vecMul, h0 i hi, low i (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · simpa [Matrix.add_vecMul, low i hi] using h i a hi
      · obtain rfl : i = p := Fin.ext hi
        convert hc using 1
        simp [Matrix.add_vecMul, hb.ne_zero]; ring

theorem IsTri.pivot (hb : IsTri d b) (hy : ∀ i, Valued.v (y i) ≤ 1) (m : Fin n)
    (h : ∀ i < m, Valued.v ((y ᵥ* b) i) ≤ exp (-d i : ℤ) → (y ᵥ* b) i = 0) : Valued.v ((y ᵥ* b) m) ≤ exp (-d m : ℤ) := by
  have eq (i) (h : ∀ l < i, y l = 0) : (y ᵥ* b) i = y i * b i i := by
    rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_eq_single i (fun l _ ne => by
      rcases ne.lt_or_gt with lt | lt
      · simp [h l lt]
      · simp [hb.tri lt]) (by simp)
  have le (i) (h : ∀ l < i, y l = 0) : Valued.v ((y ᵥ* b) i) ≤ exp (-d i : ℤ) := by
    rw [eq i h, map_mul, hb.diag]; exact mul_le_of_le_one_left' (hy i)
  refine le m fun i => ?_
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro hi
    have z (l) (hl : l < i) := ih l hl (hl.trans hi)
    simpa [eq i z, hb.ne_zero] using h i hi (le i z)

theorem IsTri.eq_zero (hb : IsTri d b) (hy : ∀ i, Valued.v (y i) ≤ 1)
    (h : ∀ i, Valued.v ((y ᵥ* b) i) ≤ exp (-d i : ℤ) → (y ᵥ* b) i = 0) : y ᵥ* b = 0 :=
  funext fun i => h i (hb.pivot hy i fun l _ => h l)

end AutomorphicGLn.Family.Hermite
