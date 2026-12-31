import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.HallGeneralSection
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.ThirdDifferences

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations Maass Hodge Filter Finset Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {ι : Type} (L L' : ℕ → Sys Ω) (Q : ℕ → Pair Ω) (U : Set (ℕ × ℕ))

def twisted (p : ℕ × ℕ) : ℕ → Pair Ω := Q * twist (L ^ p.1 * L' ^ p.2)

theorem twisted_add (p e : ℕ × ℕ) : twisted L L' Q (p + e) = twisted L L' Q p * twist (L ^ e.1 * L' ^ e.2) := by
  simp only [twisted, Prod.fst_add, Prod.snd_add, pow_add, map_mul]; ac_rfl

def IsList (X : ι → ℕ → Sys Ω) : Prop := ∀ s : Finset (ℕ × ℕ), ∀ ε > 0, ∃ E : ι → ℕ → Pair Ω, (∀ i, IsCut 𝓕 (X i) (E i)) ∧
  ∀ p ∈ s, p ∈ U → ∀ (I : Finset ι), ∀ i ∉ I, loss 𝓕 (X i) (E i) (twisted L L' Q p * ∏ j ∈ I, E j) ≤ ε

variable {𝓕 L L' Q U} {X : ι → ℕ → Sys Ω} {N : ℕ → Sys Ω} {e p : ℕ × ℕ}

theorem IsMildOverVariety.mul_prod (q : IsMildOverVariety 𝓕 Q) {E : ι → ℕ → Pair Ω} (h : ∀ i, IsMildOverVariety 𝓕 (E i)) (I : Finset ι) : IsMildOverVariety 𝓕 (Q * ∏ i ∈ I, E i) :=
  I.cons_induction (by simpa) fun i _ _ r => by simpa only [prod_cons, mul_assoc, mul_comm (E i)] using r.mul (h i)

variable [Complete Ω] (inv : 𝓕.Inverse L L')

include inv

theorem fair_twist_pow_mul_pow (a b : ℕ) : IsMildOverVariety 𝓕 (twist (L ^ a * L' ^ b)) :=
  fair_twist_of_mild (fun n => ((inv.left n).pow a).mul ((inv.right n).pow b)) ((inv.mild.pow a).mul (inv.symm.mild.pow b))

theorem tendsto_dim (m : 𝓕.Modest N) {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) : Tendsto (fun n => t ^ n * 𝓕.dim (N * L' ^ n)) atTop (𝓝 0) := by
  obtain ⟨C, h⟩ := V.pad_width
  have := 𝓕.neBot_pads 𝓕.unit_pos
  obtain ⟨W, e, w⟩ := (inv.equivalent.and (𝓕.pads_of_eventually (.of_forall fun n => h _ (𝓕.unit_pos n)))).exists
  obtain ⟨c, k⟩ := m.le
  have z (k) := tendsto_pow_const_mul_const_pow_of_lt_one k t0 t1
  have y (n : ℕ) := (inv.symm.mild.pow n).out m
  refine squeeze_zero (g := fun n : ℕ => t ^ n * (c * (1 + n * C) ^ 2)) (fun n => mul_nonneg (pow_nonneg t0 n) (𝓕.dim_nonneg (y n).over.sourced))
    (fun n => mul_le_mul_of_nonneg_left (𝓕.dim_le fun Λ l => ?_) (pow_nonneg t0 n)) ?_
  · grw [𝓕.hull_le_mul (y n).over (inv.mild.pow n).over l, mul_assoc, ← mul_pow, mul_comm L', (e.pow (inv.mild.mul inv.symm.mild) n).hull_eq m l]
    exact k _ _ (w.mono fun _ w => mul_assoc (n : ℝ) .. ▸ V.width_pow w.1 n) Λ l
  · convert (((z 0).add ((z 1).const_mul (2 * C))).add ((z 2).const_mul (C ^ 2))).const_mul c using 2 <;> ring

variable [V.HasWidths] (q : IsMildOverVariety 𝓕 Q)

include q

theorem IsList.update [Finite ι] [DecidableEq ι] {i} (h : IsList 𝓕 L L' Q U X) (r : Region U) (x : 𝓕.Equivalent (X i) (L * L')) (m : e ∈ steps) :
    IsList 𝓕 L L' Q (inner U) (Function.update X i (L ^ e.1 * L' ^ e.2)) := by
  intro s ε z
  obtain ⟨Y', y, k⟩ : ∃ Y', 𝓕.Inverse (L ^ e.1 * L' ^ e.2) Y' ∧ L ^ e.1 * L' ^ e.2 * Y' = L * L' := by
    rcases m with rfl | rfl
    exacts [⟨L', by simpa⟩, ⟨L, by simpa [mul_comm] using inv.symm⟩]
  let N (a : s × Finset ι) := whole (twisted L L' Q a.1) * ∏ j ∈ a.2, X j
  have f (p) {E : ι → _} (c : ∀ j, IsCut 𝓕 (X j) (E j)) := IsMildOverVariety.mul_prod (Q := twisted L L' Q p) (q.mul (fair_twist_pow_mul_pow inv _ _)) fun j => (c j).fair
  have w {E : ι → _} (c : ∀ j, IsCut 𝓕 (X j) (E j)) (a) : whole (twisted L L' Q (Prod.fst a : s) * ∏ j ∈ a.2, E j) = N a := by simp [N, (c _).whole_eq]
  have mod (a) : 𝓕.Modest (N a) := let ⟨_, c, _⟩ := h s ε z; w c a ▸ (f _ c _).mild.modest
  have z' : 0 < ε / 9 := by positivity
  obtain ⟨t, a, t0, t1⟩ := (((eventually_all.2 fun a => ((by fun_prop : Continuous fun t => (1 - t) * 𝓕.dim (N a)).tendsto' 1 0 (by simp)).eventually_lt_const
    z').filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨n, b, n0⟩ := ((eventually_all.2 fun a => (tendsto_dim y (mod a) t0.le t1).eventually_lt_const z').and (eventually_gt_atTop 0)).exists
  obtain ⟨E, c, h⟩ := h (s ∪ s.image (· + e) ∪ image₂ (fun p (j : ℕ) => p + j) s (range n)) (ε / 9 / n) (by positivity)
  have le : ε / 9 / n ≤ ε / 9 := div_le_self z'.le (mod_cast n0)
  obtain ⟨F, d, g⟩ := exists_beats (fun a : s × Finset ι => f a.1 c a.2) (fair_twist_of_mild y.left y.mild) (fair_twist_of_mild y.right y.symm.mild) t0 t1.le
  have new {p I} (m : p ∈ s) (u : p ∈ U) (o : i ∉ I) : loss 𝓕 (L ^ e.1 * L' ^ e.2) F (twisted L L' Q p * ∏ j ∈ I, E j) ≤ ε / 3 := by
    have g := g (⟨p, m⟩, I) (k ▸ x) (c i) n
    grw [w c, sum_le_card_nsmul (range n) _ (ε / 9 / n) fun j l => ?_, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), a, b] at g
    · linarith
    simpa only [twisted_add, Prod.fst_natCast, Prod.snd_natCast, Nat.cast_id, k, ← mul_pow, mul_right_comm _ (twist _)] using
      h (p + j) (mem_union_right _ (mem_image₂_of_mem m l)) (r.add u j) I i o
  refine ⟨Function.update E i F, fun j => by obtain rfl | o := eq_or_ne j i <;> simp [*], fun p l u I j o => ?_⟩
  have old := h p (by simp [l]) u.1
  obtain rfl | ne := eq_or_ne j i
  · simpa only [Function.update_self, prod_update_of_notMem o] using (new l u.1 o).trans (by linarith)
  simp only [Function.update_of_ne ne]
  by_cases! v : i ∉ I
  · rw [prod_update_of_notMem v]; linarith [old I j o]
  have o' : j ∉ I \ {i} := by simp [o]
  have x₁ := new l u.1 (I := I \ {i}) (by simp)
  have x₂ := new l u.1 (I := insert j (I \ {i})) (by simp [ne.symm])
  have x₃ := h (p + e) (by simp [l]) (u.2 e m) _ j o'
  have x₄ := (c j).nonneg (f p c (I \ {i}))
  have x₅ := d.nonneg ((f p c (I \ {i})).mul (fair_twist_of_mild (c j).fair.over_whole (c j).fair.mild))
  simp only [loss, prod_update_of_mem v, prod_insert o', twisted_add, (c j).whole_eq] at x₁ x₂ x₃ x₄ x₅ ⊢
  generalize L ^ e.1 * L' ^ e.2 = Y at *
  simp only [mul_assoc, mul_comm, mul_left_comm] at x₁ x₂ x₃ x₄ x₅ ⊢
  linarith

theorem IsList.nonneg {X : Fin 3 → ℕ → Sys Ω} (h : IsList 𝓕 L L' Q U X) (e : Fin 3 → ℕ × ℕ) (x : ∀ i, 𝓕.Equivalent (X i) (L ^ (e i).1 * L' ^ (e i).2))
    (u₀ : p ∈ U) (u₁ : p + e 0 ∈ U) (u₂ : p + e 1 ∈ U) (u₃ : p + e 0 + e 1 ∈ U) :
    0 ≤ fwdDiff (e 0) (fwdDiff (e 1) (fwdDiff (e 2) fun p => mass 𝓕 (twisted L L' Q p))) p := le_of_forall_pos_le_add fun ε z => by
  obtain ⟨E, c, h⟩ := h {p, p + e 0, p + e 1, p + e 0 + e 1} (ε / 7) (by positivity)
  have f (p) := IsMildOverVariety.mul_prod (Q := twisted L L' Q p) (q.mul (fair_twist_pow_mul_pow inv _ _)) fun j => (c j).fair
  obtain ⟨g, d⟩ : ∃ g : Finset (Fin 3) → ℕ × ℕ → ℝ, ∀ I p, mass 𝓕 (twisted L L' Q p * ∏ j ∈ I, E j) = g I p := ⟨_, fun _ _ => rfl⟩
  have k {a} (u : a ∈ U) (I i) (m : i ∉ I ∧ a ∈ ({p, p + e 0, p + e 1, p + e 0 + e 1} : Finset _)) :
      g (insert i I) a - g I (a + e i) + g I a ∈ Set.Icc 0 (ε / 7) := by
    convert Set.mem_Icc.2 ⟨(c i).nonneg (f a I), h a m.2 u I i m.1⟩
    rw [loss, (f a I).mass_congr (x i), ← d, ← d, ← d, prod_insert m.1, twisted_add, mul_right_comm _ (twist _), mul_comm (E i), mul_assoc _ _ (E i)]
  have a₀ := k u₀ ∅ 2 (by simp); have a₁ := k u₁ ∅ 2 (by simp); have a₂ := k u₂ ∅ 2 (by simp); have a₃ := k u₃ ∅ 2 (by simp)
  simp only [fwdDiff, show ∀ p, mass 𝓕 (twisted L L' Q p) = g ∅ p from fun p => by simp [← d]]
  linarith [a₀.2, a₁.1, a₂.1, a₃.2, (k u₀ (insert 2 ∅) 1 (by simp)).1, (k u₁ (insert 2 ∅) 1 (by simp)).2, (k u₀ (insert 1 (insert 2 ∅)) 0 (by simp)).2,
    (f p (insert 0 (insert 1 (insert 2 ∅)))).mass_nonneg.trans_eq (d ..)]

end

end SteinbergRankThree.Picard.Modules.Count
