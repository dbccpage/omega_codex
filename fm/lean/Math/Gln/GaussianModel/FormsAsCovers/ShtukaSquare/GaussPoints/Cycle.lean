import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Generic

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations Maass Filter Finset 𝔸 Matrix NumberField
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators nonZeroDivisors

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {p : Nat.Primes} {𝕜 : Residue W p} {σ : Type} [Fintype σ] [DecidableEq σ] {ε ν : ℝ}

def chart {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] (r : Option σ → V) (x : σ → K) : V := r none + ∑ j, x j • r j

theorem exists_denominator {b j} (h : 𝕜.Has b j) : ∃ z, IsIntegral ℤ z ∧ IsIntegral ℤ (z * b) ∧ 𝕜.Has z 1 := by
  obtain ⟨k, m⟩ := Motives.Fields.exists_mem_layer (j.val - b)
  let K := Motives.Fields.layer k
  let I : FractionalIdeal (𝓞 K)⁰ K := 1 + .spanSingleton _ ⟨_, m⟩
  have ne : I ≠ 0 := by simp [I]
  have one : (1 : K) ∈ I⁻¹ + .spanSingleton _ ⟨_, m⟩ * I⁻¹ := by rw [← one_add_mul, mul_inv_cancel₀ ne]; exact FractionalIdeal.one_mem_one _
  obtain ⟨u, hu, _, hv, e⟩ := (FractionalIdeal.mem_add ..).1 one
  obtain ⟨v, mv, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hv
  have int {u} (h : u ∈ I⁻¹) {y} (k : y ∈ I) : IsIntegral ℤ (u * y : Qbar) := by
    obtain ⟨o, e⟩ := (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff ne).1 h _ k)
    exact (show IsIntegral ℤ (u * y) from e ▸ o.2).algebraMap (B := Qbar)
  have m1 : (1 : K) ∈ I := (le_self_add : 1 ≤ I) (FractionalIdeal.one_mem_one _)
  have iu : IsIntegral ℤ (u : Qbar) := by simpa using int hu m1
  have iv : IsIntegral ℤ (v : Qbar) := by simpa using int mv m1
  refine ⟨u, iu, ?_, ?_⟩
  · simpa [mul_sub, -ZMod.natCast_val] using (iu.mul (isIntegral_natCast j.val)).sub (int hu ((le_add_self : _ ≤ I) (FractionalIdeal.mem_spanSingleton_self ..)))
  rw [← Int.cast_one, has_iff, Int.cast_one, ← eq_sub_of_add_eq' (show (u + (j.val - b) * v : Qbar) = 1 from congrArg Subtype.val e), mul_comm, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right
    ((Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral (iv.map 𝕜.num.toIntAlgHom).tower_top) (norm_nonneg _) h

theorem independent_of_has {J : Type} [Fintype J] {b : J → Fin n → Qbar} {r : J → Fin n → ZMod p} (has : ∀ j i, 𝕜.Has (b j i) (r j i)) (h : LinearIndependent (ZMod p) r) :
    LinearIndependent Qbar b := Fintype.linearIndependent_iff.2 fun c z k => by
  classical
  obtain ⟨j, -, top⟩ := univ.exists_max_image (fun j => ‖𝕜.num (c j)‖) ⟨k, mem_univ _⟩
  by_contra ne
  have pos : 0 < ‖𝕜.num (c j)‖ := (top k (mem_univ _)).trans_lt' (by simpa)
  obtain ⟨f, e⟩ := (Fintype.linearCombination (ZMod p) r).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  let t i := f (Pi.single i 1) j
  have small k : ‖𝕜.num ((if k = j then 1 else 0 : ℤ) - ∑ i, b k i * integerLift t i)‖ < 1 := has_iff.1 <| by
    convert has_sum fun i => has_mul (has k i) (𝕜.has_int (integerLift t i))
    have := congr($e (Pi.single k 1) j)
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, pi_eq_sum_univ' (r k)] at this
    simpa [t, Pi.single_apply, eq_comm] using this
  have : c j = ∑ k, c k * ((if k = j then 1 else 0 : ℤ) - ∑ i, b k i * integerLift t i) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]; rw [sum_comm]
    simp [← sum_mul, show ∀ i, ∑ k, c k * b k i = 0 by simpa [funext_iff] using z]
  obtain ⟨k, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨k, mem_univ k⟩ fun k => 𝕜.num (c k * ((if k = j then 1 else 0 : ℤ) - ∑ i, b k i * integerLift t i))
  grw [← map_sum, ← this, map_mul, norm_mul, top k (mem_univ _)] at l
  exact (mul_lt_of_lt_one_right pos (small k)).not_ge l

variable [HasField n]

variable (𝕜 n σ) in
structure Cycle where
  g : GL (Fin n) 𝔸
  stable : IsStable g
  integral : finiteGL g ∈ integralGL _
  scale : ℝ
  pos : 0 < scale
  dir : Option σ → Fin n → Qbar
  red : Option σ → Fin n → ZMod p
  mem (j) : dir j ∈ linearAt g
  int (j i) : IsIntegral ℤ (dir j i)
  has (j i) : 𝕜.Has (dir j i) (red j i)
  indep : LinearIndependent (ZMod p) red

variable (𝕜) in
def linearResidues (g : GL (Fin n) 𝔸) : Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {a | ∃ b ∈ linearAt g, ∀ i, 𝕜.Has (b i) (a i)}
  zero_mem' := ⟨0, zero_mem _, by simp [Residue.Has]⟩
  add_mem' := fun ⟨_, m, h⟩ ⟨_, k, l⟩ => ⟨_, add_mem m k, fun i => has_add (h i) (l i)⟩
  smul_mem' := fun c _ ⟨_, m, h⟩ => ⟨_, Submodule.smul_mem _ (c.val : Qbar) m, fun i => has_mul (by simp [Residue.Has]) (h i)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem exists_cycle {g} (s : IsStable g) (i : finiteGL g ∈ integralGL _) {r : Option σ → Fin n → ZMod p} (m : ∀ j, r j ∈ linearResidues 𝕜 g) (h : LinearIndependent (ZMod p) r)
    {l : ℝ} (z : 0 < l) : ∃ Z : Cycle n 𝕜 σ, Z.g = g ∧ Z.red = r ∧ Z.scale = l := by
  choose b mem has using m
  choose d int mul one using fun j i => exists_denominator (has j i)
  refine ⟨⟨g, s, i, l, z, fun j => (∏ i, d j i) • b j, r, fun j => Submodule.smul_mem _ _ (mem j), fun j i => ?_, fun j i => ?_, h⟩, rfl, rfl, rfl⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← prod_erase_mul _ _ (mem_univ i), mul_assoc]; exact (IsIntegral.prod _ fun _ _ => int ..).mul (mul j i)
  · simpa using has_mul (prod_induction (s := univ) (d j) (𝕜.Has · 1) (fun _ _ a b => by simpa using has_mul a b) (by simpa using 𝕜.has_int 1) fun _ _ => one ..) (has j i)

omit [DecidableEq σ] in
theorem Cycle.span_eq (Z : Cycle n 𝕜 σ) (card : Fintype.card σ + 1 = frank n) : Submodule.span _ (.range Z.red) = linearResidues 𝕜 Z.g := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨_, Z.mem j, Z.has j⟩)) fun a ⟨b, m, has⟩ => by_contra fun out => ?_
  obtain ⟨B, -, span, -⟩ := exists_basis_linearAt Z.g
  have := independent_of_has (𝕜 := 𝕜) (b := fun o => o.casesOn' b Z.dir) (Option.rec has Z.has) (Z.indep.option out)
  choose c e using fun o : Option (Option σ) => span (o.casesOn' b Z.dir) (o.rec m Z.mem)
  have := (LinearIndependent.of_comp (v := c) (Fintype.linearCombination Qbar fun i => intDir (B i)) (by convert this; exact e _)).fintype_card_le_finrank
  simp at this; omega

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] {F : V → ℝ}

theorem le_two_mul {f : K → ℝ} {m : ℝ} (z : ∀ c, 0 ≤ f c) (h : ∀ c ≠ 0, f c = m) : m ≤ 2 * 𝔼 c, f c := by
  classical
  have two : (2 : ℝ) ≤ Fintype.card K := mod_cast Fintype.one_lt_card
  rw [Fintype.expect_eq_sum_div_card, ← add_sum_erase _ _ (mem_univ 0), sum_congr rfl fun c m => h c (ne_of_mem_erase m), ← mul_div_assoc, le_div_iff₀ (by linarith)]
  simp [Nat.cast_sub Fintype.card_pos]; nlinarith [z 0, h 1 one_ne_zero ▸ z 1]

variable (b : ∀ a, F a ∈ Set.Icc 0 1) (z : 0 ≤ ε) (few : ∀ a d, #{c : K | F a + ε < F (a + c • d)} ≤ ν)
include b z few

theorem sum_line_le (a d) (S : Finset K) : ∑ c ∈ S, F (a + c • d) ≤ #S * (F a + ε) + ν := by
  grw [sum_le_sum (g := fun c => F a + ε + if F a + ε < F (a + c • d) then 1 else 0) fun c _ => by split <;> linarith [(b a).1, (b (a + c • d)).2],
    sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, ← few a d, filter_subset_filter _ (subset_univ S)]

omit [DecidableEq σ] in
theorem onLines_chart {M : ℕ} (M0 : 0 < M) (r : Option σ → V) : OnLines K M (ε + ν / M) fun x : σ → K => F (chart r x) := by
  refine OnLines.comp ⟨b, fun a d S l => ?_⟩ (.const _ _ (r none) + (Fintype.linearCombination K fun j : σ => r j).toAffineMap)
  obtain ⟨k, -, low⟩ := exists_le_of_expect_le univ_nonempty (le_refl (𝔼 c : K, F (a + c • d)))
  have := sum_line_le b z few (a + k • d) d (S.map (Equiv.subRight k).toEmbedding)
  simp only [sum_map, card_map, Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_smul, add_add_sub_cancel] at this
  grw [this, mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (add_nonneg (b _).1 z), low]; exact le_of_eq (by field_simp; ring)

theorem expect_chart_le (inv : ∀ c : K, c ≠ 0 → ∀ a, F (c • a) = F a) {r : Option σ → V} {a} (m : a ∈ Submodule.span K (.range r)) :
    𝔼 x : σ → K, F (chart r x) ≤ 4 * (F a + ε + ν / Fintype.card K) := by
  rw [← Fintype.range_linearCombination] at m
  obtain ⟨w, rfl⟩ := m
  set R := Fintype.linearCombination K r
  have first := le_two_mul (f := fun c : K => 𝔼 v, F (R w + c • R v)) (m := 𝔼 v, F (R v)) (fun _ => (expect_mem fun _ => b _).1) fun c n =>
    Fintype.expect_equiv ((Equiv.smulRight n).trans (.addLeft w)) _ _ (by simp)
  have second := le_two_mul (f := fun c : K => 𝔼 x : σ → K, F (c • r none + ∑ j, x j • r j)) (m := 𝔼 x : σ → K, F (chart r x))
    (fun _ => (expect_mem fun _ => b _).1) fun c n => (Fintype.expect_equiv (Equiv.smulRight n) _ _ fun x => by rw [← inv c n]; simp [chart, smul_sum, mul_smul]).symm
  rw [← expect_product', univ_product_univ, ← Fintype.expect_equiv Equiv.piOptionEquivProd (F <| R ·) _ (by simp [R, Fintype.linearCombination_apply])] at second
  grw [expect_comm, expect_le univ_nonempty (a := F (R w) + ε + ν / Fintype.card K) (f := fun v => 𝔼 c : K, F (R w + c • R v)) fun v _ => ?_] at first
  · linarith
  grw [Fintype.expect_eq_sum_div_card, sum_line_le b z few]; simp [add_div]

end FormsAsCovers.Blur.Gauss
