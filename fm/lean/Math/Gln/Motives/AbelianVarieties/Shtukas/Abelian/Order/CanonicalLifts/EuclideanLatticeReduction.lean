import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Module Submodule
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_short [FiniteDimensional ℝ V] {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : ∀ (U : Submodule ℝ V) (C : Submodule ℤ V),
    finrank ℝ U ≤ n → (∀ c ∈ C, c ∈ U) → (∃ ε > 0, ∀ c ∈ C, c ≠ 0 → ε ≤ ‖c‖) →
    (∀ w ∈ U, (∀ c ∈ C, ∃ k : ℤ, ⟪w, c⟫ = k) → w ≠ 0 → 1 ≤ M * ‖w‖) →
    ∃ b : Fin n → V, (∀ k, b k ∈ C ∧ ‖b k‖ ≤ 6 ^ n * M) ∧ C ≤ span ℤ (Set.range b) := by
  induction n with
  | zero =>
    intro U C hU hC _ _
    refine ⟨0, fun k => k.elim0, fun c hc => ?_⟩
    have : U = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hU)
    simp [show c = 0 by simpa [this] using hC c hc]
  | succ n ih =>
    rintro U C hU hC ⟨ε, hε, disc⟩ dual
    by_cases triv : ∀ c ∈ C, c = 0
    · exact ⟨0, fun k => ⟨C.zero_mem, by simp; positivity⟩, fun c hc => by simp [triv c hc]⟩
    push Not at triv
    obtain ⟨v, vC, v0, least⟩ : ∃ v ∈ C, v ≠ 0 ∧ ∀ c ∈ C, c ≠ 0 → 2 / 3 * ‖v‖ ≤ ‖c‖ := by
      let S := (‖·‖) '' {c | c ∈ C ∧ c ≠ 0}
      have ne : S.Nonempty := Set.Nonempty.image _ triv
      have lo : ∀ x ∈ S, ε ≤ x := by rintro _ ⟨c, h, rfl⟩; exact disc c h.1 h.2
      have := le_csInf ne lo
      obtain ⟨_, ⟨v, hv, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < 3 / 2 * sInf S by linarith)
      refine ⟨v, hv.1, hv.2, fun c a b => ?_⟩
      have : sInf S ≤ ‖c‖ := csInf_le ⟨ε, lo⟩ ⟨c, ⟨a, b⟩, rfl⟩
      linarith
    have vp : 0 < ‖v‖ := norm_pos_iff.2 v0
    let t (c : V) := ⟪v, c⟫ / ‖v‖ ^ 2
    let π : V →ₗ[ℤ] V := (AddMonoidHom.mk' (fun c => c - t c • v) fun a b => by
      simp only [t, inner_add_right, add_div, add_smul]; abel).toIntLinearMap
    have hπ (c) : π c = c - t c • v := rfl
    have πv : π v = 0 := by simp [hπ, t, v0]
    have lift (c) : ∃ k : ℤ, ‖c - k • v‖ ≤ ‖π c‖ + ‖v‖ / 2 := by
      refine ⟨round (t c), ?_⟩
      rw [show c - round (t c) • v = π c + (t c - round (t c)) • v by
        rw [hπ, sub_smul, Int.cast_smul_eq_zsmul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_sub_round (t c)]
    have alt (c) (hc : c ∈ C) : (∃ k : ℤ, c = k • v) ∨ ‖v‖ / 6 ≤ ‖π c‖ := by
      obtain ⟨k, le⟩ := lift c
      by_cases e : c - k • v = 0
      · exact .inl ⟨k, sub_eq_zero.1 e⟩
      · have := least _ (C.sub_mem hc (C.smul_mem k vC)) e
        exact .inr (by linarith)
    have ker (c) (hc : c ∈ C) (e : π c = 0) : ∃ k : ℤ, c = k • v :=
      (alt c hc).resolve_right (by rw [e, norm_zero]; linarith)
    have big (c) (hc : c ∈ C) (e : π c ≠ 0) : ‖v‖ / 6 ≤ ‖π c‖ :=
      (alt c hc).resolve_left (by rintro ⟨k, rfl⟩; simp [πv] at e)
    obtain ⟨b, hb, sp⟩ := ih (U ⊓ (ℝ ∙ v)ᗮ) (C.map π)
      (Nat.le_of_lt_succ <| (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun le =>
        v0 (inner_self_eq_zero.1 (mem_orthogonal_singleton_iff_inner_right.1 (le (hC v vC)))))).trans_le hU)
      (by
        rintro _ ⟨c, hc, rfl⟩
        refine ⟨U.sub_mem (hC c hc) (U.smul_mem _ (hC v vC)), mem_orthogonal_singleton_iff_inner_right.2 ?_⟩
        simp [hπ, t, inner_sub_right, inner_smul_right, v0])
      ⟨‖v‖ / 6, by positivity, by rintro _ ⟨c, hc, rfl⟩; exact big c hc⟩
      (fun w hw int => dual w hw.1 fun c hc => by
        have o : ⟪w, v⟫ = 0 := mem_orthogonal_singleton_iff_inner_left.1 hw.2
        simpa [hπ, inner_sub_right, inner_smul_right, o] using int _ ⟨c, hc, rfl⟩)
    have pre (k) : ∃ c ∈ C, π c = b k ∧ ‖c‖ ≤ 4 * ‖b k‖ := by
      by_cases z : b k = 0
      · exact ⟨0, C.zero_mem, by simp [z]⟩
      obtain ⟨c, hc, e⟩ := (hb k).1
      obtain ⟨j, le⟩ := lift c
      have := big c hc (e ▸ z)
      exact ⟨_, C.sub_mem hc (C.smul_mem j vC), by simp [πv, e], by rw [← e]; linarith⟩
    choose c cC πc le using pre
    have span' (u : V) (hu : ∀ x ∈ C, π x = 0 → ∃ k : ℤ, x = k • u) : C ≤ span ℤ (Set.range (Fin.cons u c)) := by
      intro x hx
      obtain ⟨a, e⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sp ⟨x, hx, rfl⟩)
      obtain ⟨k, e⟩ := hu (x - ∑ k, a k • c k) (C.sub_mem hx (C.sum_mem fun k _ => C.smul_mem _ (cC k)))
        (by simp [πc, e])
      exact (mem_span_range_iff_exists_fun ℤ).2 ⟨Fin.cons k a, by simp [Fin.sum_univ_succ, ← e]⟩
    refine ⟨Fin.cons v c, Fin.cases ⟨vC, ?_⟩ fun k => ⟨cC k, ?_⟩, span' v ker⟩
    · rw [Fin.cons_zero]
      by_cases z : ∀ k, b k = 0
      · have := dual ((‖v‖ ^ 2)⁻¹ • v) (U.smul_mem _ (hC v vC)) (fun x hx => by
          obtain ⟨a, e⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sp ⟨x, hx, rfl⟩)
          obtain ⟨k, rfl⟩ := ker x hx (by simpa [z] using e.symm)
          refine ⟨k, ?_⟩
          rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_smul_left]
          simp [v0]) (by simp [v0])
        rw [norm_smul, norm_inv, norm_pow, norm_norm] at this
        have : ‖v‖ ≤ M := by field_simp at this; exact this
        exact this.trans (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))
      · push Not at z
        obtain ⟨k, z⟩ := z
        have := big _ (cC k) (πc k ▸ z)
        rw [πc] at this
        rw [pow_succ]
        nlinarith [(hb k).2]
    · rw [Fin.cons_succ, pow_succ]
      nlinarith [(hb k).2, le k, norm_nonneg (b k)]

def detBound (n : ℕ) (B : ℝ) : ℝ := n.factorial * B ^ n

theorem abs_det_le {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {B : ℝ} (hn : Fintype.card ι ≤ n) (hB : 1 ≤ B)
    {G : Matrix ι ι ℤ} (h : ∀ i j, |(G i j : ℝ)| ≤ B) : |(G.det : ℝ)| ≤ detBound n B := by
  rw [Int.cast_det]
  refine (Matrix.det_le (abv := AbsoluteValue.abs) (x := B) h).trans ?_
  rw [nsmul_eq_mul, detBound]
  gcongr

theorem exists_denominator {κ : Type} [Fintype κ] {v : κ → V} {B : ℝ} (hB : 1 ≤ B) (int : ∀ k l, ∃ n : ℤ, ⟪v k, v l⟫ = n)
    (le : ∀ k, ‖v k‖ ≤ B) : ∃ d : ℤ, 0 < d ∧ d ≤ detBound (Fintype.card κ) (B ^ 2) ∧
      ∀ t ∈ span ℝ (Set.range v), (∀ k, ∃ n : ℤ, ⟪v k, t⟫ = n) →
        ∃ c : κ → ℤ, d • t = ∑ k, c k • v k ∧ (‖t‖ ≤ B → ∀ k, |(c k : ℝ)| ≤ detBound (Fintype.card κ) (B ^ 2)) := by
  classical
  obtain ⟨ι, a, inj, sp, ind⟩ := exists_linearIndependent' ℝ v
  have := Fintype.ofInjective a inj
  have card := Fintype.card_le_of_injective a inj
  choose G₀ hG using int
  let G : Matrix ι ι ℤ := .of fun i j => G₀ (a i) (a j)
  have bd {x y : V} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : |⟪x, y⟫| ≤ B ^ 2 :=
    (abs_real_inner_le_norm x y).trans (by rw [sq]; gcongr)
  have Gle (i j) : |(G i j : ℝ)| ≤ B ^ 2 := hG (a i) (a j) ▸ bd (le _) (le _)
  have B2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  refine ⟨G.det, ?_, (le_abs_self _).trans (abs_det_le card B2 Gle), fun t ht τ => ?_⟩
  · have := (Matrix.posDef_gram_of_linearIndependent ind).det_pos
    rw [show Matrix.gram ℝ (v ∘ a) = G.map Int.cast by ext; exact hG _ _, ← Int.cast_det] at this
    exact_mod_cast this
  choose τ hτ using τ
  obtain ⟨x, e⟩ := (mem_span_range_iff_exists_fun ℝ).1 (sp ▸ ht)
  have key (i) : (G.cramer (τ ∘ a) i : ℝ) = G.det * x i := by
    have e' : (Int.castRingHom ℝ) ∘ τ ∘ a = ((Int.castRingHom ℝ).mapMatrix G).mulVec x := by
      ext i
      simp [← hτ, ← e, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, G, hG, mul_comm]
    rw [Matrix.cramer_eq_adjugate_mulVec]
    refine ((Int.castRingHom ℝ).map_mulVec _ _ i).trans ?_
    rw [e', ← RingHom.mapMatrix_apply, RingHom.map_adjugate, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      ← RingHom.map_det, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  refine ⟨Function.extend a (G.cramer (τ ∘ a)) 0, ?_, fun tB k => ?_⟩
  · rw [← e, Finset.smul_sum]
    refine Fintype.sum_of_injective a inj _ _ (fun k hk => ?_) fun i => ?_
    · rw [Function.extend_apply' _ _ _ hk]; simp
    · rw [inj.extend_apply, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, key, mul_smul]; rfl
  by_cases hk : ∃ i, a i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [inj.extend_apply, Matrix.cramer_apply]
    refine abs_det_le card B2 fun k l => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hτ (a k) ▸ bd (le _) tB, Gle _ _]
  · rw [Function.extend_apply' _ _ _ hk]; simp [detBound]; positivity

theorem exists_small_combination {κ : Type} [Fintype κ] {v : κ → V} {B : ℝ} {t : V} (hB : 1 ≤ B)
    (int : ∀ k l, ∃ n : ℤ, ⟪v k, v l⟫ = n) (le : ∀ k, ‖v k‖ ≤ B) (ht : t ∈ span ℤ (Set.range v)) (tB : ‖t‖ ≤ B) :
    ∃ c : κ → ℤ, ∑ k, c k • v k = t ∧ ∀ k, |(c k : ℝ)| ≤ 2 * detBound (Fintype.card κ) ((B + Fintype.card κ * B) ^ 2) := by
  have BB : B ≤ B + Fintype.card κ * B := le_add_of_nonneg_right (by positivity)
  obtain ⟨d, pos, dle, H⟩ := exists_denominator (hB.trans BB) int fun k => (le k).trans BB
  obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun ℤ).1 ht
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast pos
  have rem (k) : |((c k % d : ℤ) : ℝ)| ≤ d := by
    rw [← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
    exact_mod_cast (Int.emod_lt_of_pos _ pos).le
  have key : d • ∑ k, (c k / d) • v k = t - ∑ k, (c k % d) • v k := by
    simp only [← e, Finset.smul_sum, ← Finset.sum_sub_distrib, ← sub_smul, smul_smul, Int.emod_def, sub_sub_cancel]
  choose G hG using int
  obtain ⟨c', e', small⟩ := H (∑ k, (c k / d) • v k) (sum_mem fun k _ => zsmul_mem (subset_span (Set.mem_range_self k)) _)
    fun k => ⟨∑ l, c l / d * G k l, by simp [inner_sum, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hG]⟩
  refine ⟨fun k => c' k + c k % d, by simp only [add_smul, Finset.sum_add_distrib, ← e', key, sub_add_cancel], fun k => ?_⟩
  have := small (by
    have h1 : ‖∑ k, (c k % d) • v k‖ ≤ ∑ _ : κ, d * B := norm_sum_le_of_le _ fun k _ => by
      rw [norm_zsmul ℝ]; exact mul_le_mul (rem k) (le k) (norm_nonneg _) (by positivity)
    have h2 := norm_sub_le t (∑ k, (c k % d) • v k)
    rw [← key, norm_zsmul ℝ, Real.norm_of_nonneg (by positivity)] at h2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact le_of_mul_le_mul_left (by nlinarith) (zero_lt_one.trans_le d1)) k
  rw [Int.cast_add]
  linarith [abs_add_le (c' k : ℝ) (c k % d : ℤ), rem k]

end ShtukaTheory.Abelian.Order.Lifts
