import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection
import Mathlib.LinearAlgebra.Vandermonde

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube

theorem eq_zero_of_moments {M α : Type} [AddCommGroup M] [IsAddTorsionFree M] {t : α → ℤ} (inj : Injective t) (s : Finset α) {v : α → M}
    (h : ∀ k < #s, ∑ a ∈ s, t a ^ k • v a = 0) : ∀ a ∈ s, v a = 0 := by
  induction s using Finset.cons_induction generalizing v with
  | empty => simp
  | cons b s n ih =>
    simp only [card_cons, sum_cons] at h
    have k (a) (m : a ∈ s) : v a = 0 := by
      have := ih (v := fun a => (t a - t b) • v a) (fun k l => by
        have a := h (k + 1) (by omega); have c := congrArg (t b • ·) (h k (by omega))
        simp only [smul_add, smul_sum, smul_smul, smul_zero, ← pow_succ'] at c
        simp only [smul_smul, mul_sub, sub_smul, smul_sub, sum_sub_distrib, ← pow_succ, mul_comm _ (t b)]
        exact sub_eq_zero.2 (add_left_cancel (a.trans c.symm))) a m
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (sub_ne_zero.2 (inj.ne (by grind)))).1 this
    simpa +contextual [k] using h 0 (by simp)

variable {Ω : Lin} {ι : Type} [Finite ι] {n : ℕ}

def checks (n c : ℕ) (q : ι → Prop) : Mat (Fin n × ι) (Fin c × ι) :=
  .of (fun v k => ∑ b : Fin n, (b : ℤ) ^ (k.1 : ℕ) • (mask q).app (fun a => v (b, a)) k.2) (by simp [Mat.app_natural])

theorem checks_app (c) (q : ι → Prop) (v : _ → Ω.M) (k) :
    (fun a => (checks n c q).app v (k, a)) = ∑ b : Fin n, (b : ℤ) ^ (k : ℕ) • (mask q).app fun a => v (b, a) := by
  ext; simp only [checks, Mat.of_app, Finset.sum_apply, Pi.smul_apply]

theorem mem_code {c} {q : ι → Prop} {v : _ → Ω.M} :
    v ∈ (ker (checks n c q) : Ω.Sub _) ↔ ∀ (k : Fin c) a, q a → ∑ b : Fin n, (b : ℤ) ^ (k : ℕ) • v (b, a) = 0 := by
  simp only [Lin.Sub.mem_comap, Lin.Sub.mem_bot, checks, Mat.of_app, funext_iff, Prod.forall]
  exact forall₂_congr fun k a => by by_cases h : q a <;> simp [h]

variable [Tensor Ω] {B : Ω.Sub Unit} {J : Fin n → Ω.Sub ι} {κ δ : ℝ}

theorem code_le [IsAddTorsionFree Ω.M] {G : Fin n → Ω.Sub Unit} (q : ι → Prop) (lo : 0 ≤ κ) (hi : κ ≤ 1) (pos : 0 < δ) (big : 1 + n ≤ (δ * n) ^ 2)
    (C : Fin n → Class Ω) (share : ∀ b (X : Ω.Sub (Fin n × ι)), C b X → rk (X ⊓ B.pow _ ⊓ (G b).pow _) = κ * rk (X ⊓ B.pow _))
    (off : Pairwise fun b c => C b (J c)) : rk (Lin.Sub.pi J ⊓ ker (checks n ⌊(1 - κ) * n⌋₊ q) ⊓ B.pow _) ≤
      ∑ b, rk (J b ⊓ ((G b).pow ι).comap (mask q) ⊓ B.pow ι) + δ * n * (Nat.card ι * rk B) := by
  classical
  have c₁ := Nat.floor_le (a := (1 - κ) * n) (by bound); have c₂ := Nat.lt_floor_add_one ((1 - κ) * n)
  generalize ⌊(1 - κ) * n⌋₊ = c at *
  have θ : 0 < δ * n := mul_pos pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at big)))
  let X (s u : Finset (Fin n)) : Ω.Sub (Fin n × ι) :=
    Lin.Sub.pi (fun b => if b ∈ s then J b else if b ∈ u then ⊥ else ker (mask (¬q ·))) ⊓ ker (checks n c q)
  have mem {s u v} : v ∈ X s u ↔ (∀ b ∈ s, (fun a => v (b, a)) ∈ J b) ∧ (∀ b ∉ s, ∀ a, b ∈ u ∨ ¬q a → v (b, a) = 0) ∧
      ∀ (k : Fin c) a, q a → ∑ b : Fin n, (b : ℤ) ^ (k : ℕ) • v (b, a) = 0 := by
    rw [Lin.Sub.mem_inf, mem_code, ← and_assoc, ← forall_and, Lin.Sub.mem_pi]
    refine and_congr_left' (forall_congr' fun b => ?_)
    split_ifs <;> simp [*, funext_iff]
  suffices ∀ s u, Disjoint s u → rk (X s u ⊓ B.pow _) ≤ ∑ b ∈ s, rk (J b ⊓ ((G b).pow ι).comap (mask q) ⊓ B.pow ι) +
      ((n - c - #u - κ * #s) ^ 2 + #s + (δ * n) ^ 2) / (2 * (δ * n)) * (Nat.card ι * rk B) by
    have k := this univ ∅ (by simp)
    simp only [X, mem_univ, ite_true, card_empty, card_univ, Fintype.card_fin, Nat.cast_zero] at k
    grw [k]; gcongr _ + ?_ * _
    · simp [mul_nonneg]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have z : 0 ≤ Nat.card ι * rk B := by simp [mul_nonneg]
  intro s
  induction s using Finset.induction with intro u d
  | empty =>
    obtain ⟨w, sub, e⟩ := exists_subset_card_eq (s := uᶜ) (Nat.sub_le _ c)
    rw [← rk_map_eq (f := .pull fun p : w × ι => (p.1.1, p.2)) fun v m h => ?_]
    · grw [map_le_iff.2 (inf_le_of_right_le (pow_le_comap B _)), rk_pow]
      simp only [Nat.card_prod, Nat.card_eq_finsetCard, Nat.cast_mul, mul_assoc, sum_empty, zero_add, card_empty, Nat.cast_zero]
      gcongr ?_ * _
      obtain l | l := le_total #uᶜ c
      · rw [e, Nat.sub_eq_zero_of_le l, Nat.cast_zero]; positivity
      rw [e, Nat.cast_sub l, card_compl, Nat.cast_sub u.card_le_univ, Fintype.card_fin, le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (n - #u - c - δ * n)]
    · obtain ⟨-, a, k⟩ := mem.1 m.1
      have out (b x) (o : b ∉ uᶜ \ w) : v (b, x) = 0 := by
        by_cases m : b ∈ w
        · simpa using congrFun h (⟨b, m⟩, x)
        · exact a b (by simp) x (.inl (by simpa [m] using o))
      ext ⟨b, x⟩
      by_contra ne
      refine ne (eq_zero_of_moments (t := fun b : Fin n => (b : ℤ)) (v := fun b => v (b, x)) (Nat.cast_injective.comp Fin.val_injective) (uᶜ \ w)
        (fun j l => ?_) b (not_imp_comm.1 (out b x) ne))
      rw [card_sdiff_of_subset sub] at l
      rw [sum_subset (subset_univ _) fun b _ o => by simp [out b x o]]
      exact k ⟨j, by omega⟩ x (by_contra fun o => ne (a b (by simp) x (.inr o)))
  | insert b s nb ih =>
    obtain ⟨nu, d⟩ := disjoint_insert_left.1 d
    have i₁ := ih u d; have i₂ := ih (insert b u) (disjoint_insert_right.2 ⟨nb, d⟩)
    have cl (u) : C b (X s u) := Class.inf _ (Class.pi _ fun e => by split_ifs; exacts [off (by grind), by in_class, by in_class]) (by in_class)
    let f : Mat (Fin n × ι) _ := mask fun p => p.1 = b → q p.2
    let Z := X (insert b s) u ⊓ B.pow _
    let Z' := Z ⊓ ((G b).pow _).comap f
    have e₁ : exc Z (((G b).pow _).comap f) ≤ exc (X s u ⊓ B.pow _) ((G b).pow _) := by
      refine (excess_mono₃ (fun v m => ⟨mem.2 ?_, pow_le_comap B f m.2⟩) le_rfl).trans (excess_comap_le₄ f ..)
      obtain ⟨j, a, k⟩ := mem.1 m.1
      refine ⟨fun e m => ?_, fun e o x h => ?_, fun l x h => by simpa [f, h] using k l x h⟩
      · simpa [f, show e ≠ b by grind] using j e (by simp [m])
      · simp only [f, mask_app]; grind
    have e₂ : Z' ⊓ ker (.pull (b, ·)) ≤ X s (insert b u) ⊓ B.pow _ ⊓ (G b).pow _ := fun v ⟨⟨m, g⟩, o⟩ => by
      obtain ⟨j, a, k⟩ := mem.1 m.1
      have o : ∀ x, v (b, x) = 0 := by simpa [funext_iff] using o
      refine ⟨⟨mem.2 ⟨by grind, by grind, k⟩, m.2⟩, Lin.Sub.mem_pow.2 fun ⟨e, x⟩ => ?_⟩
      by_cases h : e = b
      exacts [by simp [h, o], mem_comap_mask.1 g _ (absurd · h)]
    have e₃ : Z'.map (.pull (b, ·)) ≤ J b ⊓ ((G b).pow ι).comap (mask q) ⊓ B.pow ι := map_le_iff.2 fun v ⟨m, g⟩ =>
      ⟨⟨by simpa using (mem.1 m.1).1 b (by simp), mem_comap_mask.2 fun x h => by simpa using mem_comap_mask.1 g (b, x) fun _ => h⟩, pow_le_comap B _ m.2⟩
    replace e₂ := rk_mono e₂
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, share b _ (cl u)] at e₁
    rw [share b _ (cl _)] at e₂
    simp only [sum_insert nb, card_insert_of_notMem nb, card_insert_of_notMem nu, Nat.cast_succ] at i₂ ⊢
    have r : 0 ≤ (1 - κ + κ ^ 2) / (2 * (δ * n)) * (Nat.card ι * rk B) := by have := sub_nonneg.2 hi; positivity
    linear_combination e₁ + e₂ + rk_mono e₃ - rk_exact (.pull (b, ·)) Z' + mul_le_mul_of_nonneg_left i₁ (sub_nonneg.2 hi) + κ * i₂ + r

theorem le_code (c) (q : ι → Prop) (Z : Ω.Sub ι) :
    ∑ b, rk (J b ⊓ Z.comap (mask q) ⊓ B.pow ι) ≤ rk (Lin.Sub.pi J ⊓ ker (checks n c q) ⊓ B.pow _) + c * rk (Z ⊓ B.pow ι) := by
  rw [← rk_pi, ← rk_exact (checks n c q)]
  refine add_le_add (rk_mono fun v m => ?_) ((rk_mono (b := (Z ⊓ B.pow ι).right (Fin c)) (map_le_iff.2 fun v m => ?_)).trans (by simp))
  · have k := Lin.Sub.mem_pi.1 m.1
    exact ⟨⟨Lin.Sub.mem_pi.2 fun b => (k b).1.1, m.2⟩, Lin.Sub.mem_pow.2 fun p => Lin.Sub.mem_pow.1 (k p.1).2 p.2⟩
  · have k := Lin.Sub.mem_pi.1 m
    refine mem_right.2 fun l => checks_app c q v l ▸ _root_.sum_mem fun b _ => zsmul_mem ?_ _
    exact ⟨(k b).1.2, pow_le_comap B _ (k b).2⟩

end SteinbergForms.Scalar
