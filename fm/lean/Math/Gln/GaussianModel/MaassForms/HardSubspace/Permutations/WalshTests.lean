import Gln.GaussianModel.MaassForms.HardSubspace.Separating
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.ProjectionsAndSigns

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Lin.Sub Finset
open scoped BigOperators
variable {K : Lin} [Tensor K] {ι κ M : Type} [Fintype ι] [Fintype κ] [Fintype M] {X : K.Sub ι} {A : Set ι} {c ε : ℝ} {n : ℕ}

def rows (K : Lin) (A : Set ι) : K.Sub ι := ker (.pull ((↑) : ↥Aᶜ → ι))

def cut (A : Set ι) : Mat ι ι := .of (fun x => A.indicator x) fun g x k => by by_cases h : k ∈ A <;> simp [h]

omit [Tensor K] in
@[simp] theorem mem_rows {x} : x ∈ rows K A ↔ ∀ a ∉ A, x a = 0 := by simp [rows, funext_iff]

def CutBy (A : Set ι) (X : K.Sub ι) : Prop := ∀ x ∈ X, A.indicator x ∈ X

theorem exists_grades (X : K.Sub ι) (Y : K.Sub (κ × ι)) : ∃ Z : κ → K.Sub ι, ∑ b, dist X (Z b) ≤ dist (X.right κ) Y ∧
    ∀ A, CutBy A Y → ∀ b, CutBy {a | (b, a) ∈ A} (Z b) := by
  let _ : LinearOrder κ := .lift' _ (Fintype.equivFin κ).injective
  let gr (Y : K.Sub (κ × ι)) b := (Y ⊓ rows K {p | p.1 ≤ b}).map (.pull (b, ·))
  have r (Y : K.Sub (κ × ι)) (s : Finset κ) :
      ∑ b ∈ s, rk ((Y ⊓ rows K {p | p.1 ∈ s ∧ p.1 ≤ b}).map (.pull (b, ·))) = rk (Y ⊓ rows K {p | p.1 ∈ s}) := by
    induction s using Finset.induction_on_max with
    | empty => rw [sum_empty, eq_comm, rk_eq_zero, eq_bot_iff]; intro x; simp [funext_iff]
    | insert b s l ih =>
      rw [sum_insert fun m => (l b m).false, ← rk_exact (.pull (b, ·)) (Y ⊓ _), add_comm]; congr 1
      · convert ih using 2 with d m
        · congr 4; grind
        · ext x; simp [funext_iff]; grind
      · congr 4; grind
  have s Y : ∑ b, rk (gr Y b) = rk Y := by
    have : rows K (.univ : Set (κ × ι)) = ⊤ := by ext; simp
    simpa [this] using r Y univ
  have e b : X ≤ gr (X.right κ) b := fun x m =>
    ⟨fun p => if p.1 = b then x p.2 else 0, ⟨mem_right.2 fun k => by by_cases h : k = b <;> simp [h, m], mem_rows.2 (by grind)⟩, by simp⟩
  refine ⟨gr Y, ?_, fun A h b _ m => ?_⟩
  · have := sum_le_sum fun b (_ : b ∈ univ) => rk_mono (a := X ⊔ gr Y b) (b := gr (X.right κ ⊔ Y) b) <|
      sup_le ((e b).trans (map_mono _ (inf_le_inf_right _ le_sup_left))) (map_mono _ (inf_le_inf_right _ le_sup_right))
    simp only [dist_eq_two_mul_excess, exc, sum_sub_distrib, sum_add_distrib, ← mul_sum, s] at this ⊢; simpa using this
  · obtain ⟨x, ⟨y, z⟩, rfl⟩ := m
    exact ⟨_, ⟨h x y, mem_rows.2 fun p n => by simp [mem_rows.1 z p n]⟩, by simp; rfl⟩

theorem exists_message_test [Nonempty κ] [Nonempty M] (f : κ → ι → M) : ∃ g : Mat ((κ × M) × ι) ((κ × M) × ι), ∀ X : K.Sub ι,
    ∃ B : κ → K.Sub ι, (∀ k A, CutBy (f k ⁻¹' A) (B k)) ∧ (𝔼 k, dist X (B k)) / Nat.card ι ≤ 2 * moved X g := by
  let _ : AddCommGroup M := (Fintype.equivFin M).addCommGroup
  let e : (κ × M) × ι ≃ (κ × M) × ι := ⟨fun p => ((p.1.1, p.1.2 + f p.1.1 p.2), p.2), fun p => ((p.1.1, p.1.2 - f p.1.1 p.2), p.2),
    fun _ => by simp, fun _ => by simp⟩
  refine ⟨.pull e, fun X => ?_⟩
  obtain ⟨Z, d, s⟩ := exists_grades X ((X.right (κ × M)).map (.pull e))
  choose m h using fun k => Finite.exists_min fun m => dist X (Z (k, m))
  refine ⟨fun k => Z (k, m k), fun k A => s {p | (e p).1.2 - m k ∈ A} ?_ (k, m k) |> cast (by simp [e]; rfl), ?_⟩
  · rintro _ ⟨x, y, rfl⟩
    refine ⟨{p | p.1.2 - m k ∈ A}.indicator x, mem_right.2 fun b => ?_, by simp; rfl⟩
    by_cases n : b.2 - m k ∈ A <;> simp [n, mem_right.1 y b]
  have r : rk ((X.right (κ × M)).map (.pull e)) = rk (X.right (κ × M)) := by rw [← e.symm_symm, ← reindex_eq_map, rk_reindex]
  rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right] at d
  rw [moved, ← div_div, ← mul_div_assoc, ← mul_div_assoc]; gcongr
  calc _ ≤ 𝔼 k, 𝔼 m, dist X (Z (k, m)) := expect_le_expect fun k _ => le_expect univ_nonempty fun m _ => h k m
    _ ≤ _ := by rw [← expect_product (f := fun p => dist X (Z p)), univ_product_univ, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]; gcongr

def χ (a b : Fin n → Bool) : ℤˣ := ∏ i, if a i && b i then -1 else 1

theorem χ_comm (a b : Fin n → Bool) : χ a b = χ b a := by simp only [χ, Bool.and_comm]

theorem χ_add (a a' b : Fin n → Bool) : χ (a + a') b = χ a b * χ a' b := by
  have : ∀ a a' b : Bool, (if a + a' && b then -1 else 1 : ℤˣ) = (if a && b then -1 else 1) * if a' && b then -1 else 1 := by decide
  exact (prod_congr rfl fun i _ => this (a i) (a' i) (b i)).trans prod_mul_distrib

theorem sum_χ (a a' : Fin n → Bool) : ∑ b, (χ (a + a') b : ℤ) = if a = a' then 2 ^ n else 0 := by
  simp only [χ, Units.coe_prod]
  rw [← Fintype.prod_sum fun i b => ((if (a + a') i && b then -1 else 1 : ℤˣ) : ℤ),
    Fintype.prod_congr _ (fun i => if a i = a' i then 2 else 0) fun i => by rw [Pi.add_apply]; cases a i <;> cases a' i <;> rfl]
  simp [Fintype.prod_ite_zero, funext_iff]

def walshMatrix (n : ℕ) : Mat (Fin n → Bool) (Fin n → Bool) := .of (fun x a => ∑ b, (χ a b : ℤ) • x b) (by simp)

theorem walshMatrix_conj {V : Type} [AddCommGroup V] (x : (Fin n → Bool) → V) (r a) :
    (walshMatrix n).app (fun b => (χ r b : ℤ) • (walshMatrix n).app x b) a = (2 ^ n : ℤ) • x (a + r) := by
  have e b d : (χ a b : ℤ) * (χ r b * χ b d) = χ (a + r + d) b := by simp [χ_add, χ_comm b d, mul_assoc]
  simp only [walshMatrix, Mat.of_app, smul_sum, smul_smul, e]; rw [sum_comm]; simp [← sum_smul, sum_χ]

theorem exists_wide_cut (h : Halves K) (X : K.Sub (Fin n → Bool)) : ∃ A, moved X (.pull Prod.swap) ≤
    3 * ((rk X - rk (X ⊓ rows K A) - rk (X ⊓ rows K Aᶜ)) / 2 ^ n) + 2 * moved X ((walshMatrix n).right Unit) := by
  let ι := Fin n → Bool
  let E (g : Mat (ι × ι) (ι × ι)) := exc ((X.right ι).map g) (X.right ι)
  have comp (f g : Mat (ι × ι) (ι × ι)) : E (f.comp g) ≤ E f + E g := by
    simp only [E, ← Lin.Sub.map_map]
    linarith [excess_triangle₄ (((X.right ι).map g).map f) ((X.right ι).map f) (X.right ι), excess_map_le₃ f ((X.right ι).map g) (X.right ι)]
  have conj (f g k : Mat (ι × ι) (ι × ι)) (j : ℕ) (e : ∀ x : _ → K.M, f.app (g.app (f.app x)) = (2 ^ j : ℤ) • k.app x) :
      E k ≤ 2 * E f + E g := by
    refine le_trans (b := E (f.comp (g.comp f))) (excess_mono₃ (map_le_iff.2 fun x m => ?_) le_rfl) (by linarith [comp f (g.comp f), comp g f])
    have : (2 ^ j : ℤ) • k.app x ∈ (X.right ι).map (f.comp (g.comp f)) := ⟨x, m, by simp [e]⟩
    clear e; induction j with
    | zero => simpa only [pow_zero, one_smul] using! this
    | succ j ih => exact ih (h.mem (by rwa [← add_smul, ← mul_two]))
  obtain ⟨r, m⟩ := Finite.exists_max fun r => rk X - rk (X ⊓ rows K {a | χ r a = 1}) - rk (X ⊓ rows K {a | χ r a = 1}ᶜ)
  let S : Mat (ι × ι) (ι × ι) := .of fun x p => (χ p.1 p.2 : ℤ) • x p
  let s (r : ι) : Mat ι ι := .of fun x a => (χ r a : ℤ) • x a
  have w r : exc (X.map (s r)) X ≤ rk X - rk (X ⊓ rows K {a | χ r a = 1}) - rk (X ⊓ rows K {a | χ r a = 1}ᶜ) := by
    have d : X ⊓ rows K {a | χ r a = 1} ⊓ (X ⊓ rows K {a | χ r a = 1}ᶜ) = ⊥ := eq_bot_iff.2 fun x => by simp [funext_iff]; grind
    have l : X ⊓ rows K {a | χ r a = 1} ⊔ X ⊓ rows K {a | χ r a = 1}ᶜ ≤ X.map (s r) ⊓ X := by
      refine sup_le (fun x ⟨m, z⟩ => ⟨⟨x, m, funext fun a => ?_⟩, m⟩) fun x ⟨m, z⟩ => ⟨⟨-x, X.group.neg_mem m, funext fun a => ?_⟩, m⟩ <;>
        have := mem_rows.1 z a <;> rcases Int.units_eq_one_or (χ r a) with e | e <;> simp [e] at this <;> simp [s, *]
    have := rk_sup_add_inf (X ⊓ rows K {a | χ r a = 1}) (X ⊓ rows K {a | χ r a = 1}ᶜ)
    rw [d, rk_bot] at this; rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono l, rk_map_le (s r) X]
  have hS : E S ≤ ∑ r, exc (X.map (s r)) X := excess_pi₂ (fun r => X.map (s r)) _ ▸
    excess_mono₃ (map_le_iff.2 fun x m => mem_comap.2 <| Lin.Sub.mem_pi.2 fun r => ⟨_, mem_right.1 m r, by simp [s, S]⟩) le_rfl
  replace hS := hS.trans (sum_le_card_nsmul _ _ _ fun r _ => (w r).trans (m r))
  have h₁ : E ((walshMatrix n).left ι) = 0 := excess_eq_zero₂.2 <| map_le_iff.2 fun x m => mem_comap.2 <| mem_right.2 fun r => by
    convert sum_mem fun b (_ : b ∈ univ) => zsmul_mem (mem_right.1 m b) (χ r b); simp [walshMatrix]; rfl
  have h₂ : E ((walshMatrix n).right ι) = Nat.card ι * exc (X.map (walshMatrix n)) X := by simp only [E, ← right_map, excess_right₃]
  have a₁ := conj ((walshMatrix n).left ι) S (.pull fun p => (p.1 + p.2, p.2)) n fun x => funext fun p => by
    simpa [S, χ_comm p.2] using walshMatrix_conj (fun r => x (r, p.2)) p.2 p.1
  have a₂ := conj ((walshMatrix n).right ι) S (.pull fun p => (p.1, p.2 + p.1)) n fun x => funext fun p => by
    simpa [S] using walshMatrix_conj (fun a => x (p.1, a)) p.1 p.2
  have a := conj (.pull fun p => (p.1 + p.2, p.2)) (.pull fun p => (p.1, p.2 + p.1)) (.pull Prod.swap) 0 fun x => funext fun p => by
    simp only [Mat.pull_app, pow_zero, one_smul]; congr 1; ext i <;> simp only [ι, Pi.add_apply, Prod.swap] <;> cases p.1 i <;> cases p.2 i <;> rfl
  have D : (Nat.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, D] at hS; rw [D] at h₂
  refine ⟨{a | χ r a = 1}, ?_⟩
  rw [moved, moved, ← right_map, excess_right₃, D, Nat.card_unique (α := Unit), Nat.cast_one, one_mul, one_mul, ← div_div,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  gcongr; rw [div_le_iff₀ (by positivity)]; show E _ ≤ _; linarith

def Small (c ε : ℝ) (n N : ℕ) (d : ℝ) : Prop := ∀ k : ℕ, N ≤ 2 ^ k → c * d ≤ 4 * (ε + (k / n : ℝ) ^ c)

theorem Small.mono {N d d'} (h : Small c ε n N d) (p : 0 < c) (l : d' ≤ d) : Small c ε n N d' :=
  fun k m => le_trans (by gcongr) (h k m)

theorem exists_bits [Nonempty κ] [Nonempty ι] (p : 0 < c) (g : Mat (κ × ι) (κ × ι)) : ∃ t : Σ k, Mat ((Fin k → Bool) × ι) ((Fin k → Bool) × ι),
    ∀ X : K.Sub ι, c * moved X t.2 ≤ ε + (t.1 / n : ℝ) ^ c → Small c ε n (Fintype.card κ) (2 * moved X g) := by
  let k := Nat.clog 2 (Fintype.card κ)
  obtain ⟨e⟩ : Nonempty (κ ↪ (Fin k → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_pow_clog one_lt_two _)
  obtain ⟨r, i⟩ := e.injective.hasLeftInverse
  let g' := (Mat.pull (Prod.map r id)).comp (g.comp (.pull (Prod.map e id)))
  have b : 2 ^ k ≤ 2 * Fintype.card κ := by
    rcases h : k with _ | j
    · have := Fintype.card_pos (α := κ); omega
    · have := Nat.pow_lt_of_lt_clog (show j < k by omega); omega
  refine ⟨⟨k, g'⟩, fun X h j l => ?_⟩
  have : exc ((X.right κ).map g) (X.right κ) ≤ exc ((X.right _).map g') (X.right _) := by
    refine le_trans (excess_mono₃ (map_le_iff.2 fun x m => ?_) (map_le_iff.2 fun x m => ?_)) (excess_map_le₃ (.pull (Prod.map e id)) ..)
    · exact ⟨_, ⟨fun p => x (r p.1, p.2), mem_right.2 fun b => mem_right.1 m (r b), rfl⟩, by simp [g', i _, Prod.map]⟩
    · simpa using fun _ => mem_right.1 m _
  have m : moved X g ≤ 2 * moved X g' := by
    rw [moved, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), mul_div_assoc, ← mul_assoc, moved]
    simp only [Nat.card_eq_fintype_card]; gcongr
    exacts [exc_nonneg .., by simpa using (Nat.cast_le (α := ℝ)).2 b]
  have : (k / n : ℝ) ^ c ≤ (j / n : ℝ) ^ c := by gcongr; exact Nat.clog_le_of_le_pow l
  dsimp only at h; nlinarith

theorem exists_moved_swap_ge_and_small (h : Separating (⊤ : Class K)) : ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in .atTop,
    ∀ {κ₁ κ₂ κ₃ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Nonempty κ₁] [Nonempty κ₂] [Nonempty κ₃] (g₁ g₂ g₃),
      ∃ X : K.Sub (Fin n → Bool), c ≤ moved X (.pull Prod.swap) ∧ Small c ε n (Fintype.card κ₁) (2 * moved (κ := κ₁) X g₁) ∧
        Small c ε n (Fintype.card κ₂) (2 * moved (κ := κ₂) X g₂) ∧ Small c ε n (Fintype.card κ₃) (2 * moved (κ := κ₃) X g₃) := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun ε e => (h 3 ε e).mono fun n h _ _ _ _ _ _ _ _ _ g₁ g₂ g₃ => ?_⟩
  obtain ⟨t₁, h₁⟩ := exists_bits (K := K) (ε := ε) (n := n) p g₁
  obtain ⟨t₂, h₂⟩ := exists_bits (K := K) (ε := ε) (n := n) p g₂
  obtain ⟨t₃, h₃⟩ := exists_bits (K := K) (ε := ε) (n := n) p g₃
  obtain ⟨X, -, s, m⟩ := h _ fun j => (![t₁, t₂, t₃] j).2
  exact ⟨X, s, h₁ X (m 0), h₂ X (m 1), h₃ X (m 2)⟩

end Maass.HardSubspace₂.Permutations
