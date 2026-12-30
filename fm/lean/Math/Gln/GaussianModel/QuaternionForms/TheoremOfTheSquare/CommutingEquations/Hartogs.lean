import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Breaks
import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.ParallelogramModule

namespace QuaternionForms.Square
open Finset
open scoped Pointwise ENNReal

variable {R G : Type} [CommMonoid R] [Stage R] [Group G] [Fintype G] {A : Finset G} {P T Y : Sub R} {X Z U V : G → R} {w wx wz : R} {τ : G}
  {d : G → G → ℕ} {a b c i k l m n B K M S S' Λ β : ℕ} {δ : ℝ≥0∞}

theorem hartogs {Q : ℕ → Sub R} {s : ℕ → ℕ} (aQ : Antitone Q) (as : Antitone s) (hs : s 0 ≤ c) (z : Q 0 = ⊤) (hP : P ≤ Q n)
    (flat : ∀ j ≤ n, Flat (Q j) w c δ ∧ cl (Q j ⊔ ⟪w⟫) ≠ ∞) (l : ∀ j < n, Y ≤ Q (j + 1) ⊔ ⟪w ^ s j⟫) (last : Y ≤ P ⊔ ⟪w ^ s n⟫)
    (hT : P ⊔ ⟪w ^ c⟫ ≤ T) (t : ∀ j ≤ n, w ^ s j • Q j ≤ T) : gap R Y T ≤ (n + 1) * (c * δ) := by
  have := le_of_chains (A := Y) (n := n + 1) (J := fun j => if j ≤ n then Q j else P) (P := fun j => ⟪w ^ s j⟫)
    (T := (range (n + 1)).sup fun j => Q j ⊓ ⟪w ^ s j⟫)
    (fun i j o => by dsimp only; split_ifs <;> first | omega | exact aQ o | exact hP.trans (aQ ‹_›) | rfl) (fun _ _ o => im_pow_le (as o))
    (by simp [z]) (fun j o => by split_ifs; exacts [l j (by omega), by rwa [show j = n by omega]])
    fun j o => le_sup_of_le (mem_range.2 o) (by simp [Nat.le_of_lt_succ o])
  grw [this, Gauge.sup_le_add, Gauge.eq_zero _ (by simpa using le_sup_left.trans hT), zero_add, Gauge.finsetSup_le]
  refine (sum_le_card_nsmul _ _ (c * δ) fun j o => ?_).trans (by simp)
  rw [mem_range_succ_iff] at o
  exact (Gauge.anti_right _ (sup_le (t j o) (le_sup_right.trans hT))).trans ((flat j o).1.gap_le (flat j o).2 ((as j.zero_le).trans hs))

structure Sides (K B c : ℕ) (d : G → G → ℕ) (X Z U V : G → R) (w wx wz : R) : Prop where
  x : Sheets B d X w
  z : Sheets B d Z w
  u : Sheets B d U wz
  v : Sheets B d V wx
  seqU (A A' A'' : Finset G) : Seq w (∏ σ ∈ A, X σ) (∏ σ ∈ A', Z σ) (∏ σ ∈ A'', U σ)
  seqV (A A' A'' : Finset G) : Seq w (∏ σ ∈ A, X σ) (∏ σ ∈ A', Z σ) (∏ σ ∈ A'', V σ)
  tri {α ρ γ σ : G} : α * ρ = γ * σ → Tri B (U α) (X σ) (Z ρ) (V γ)
  le_firstSide {m : ℕ} : m ≤ B → ⟪w ^ (m + c)⟫ ≤ ⟪(∏ σ, X σ) ^ K⟫ ⊔ ⟪wx ^ m⟫
  le_secondSide {m : ℕ} : m ≤ B → ⟪w ^ (m + c)⟫ ≤ ⟪(∏ σ, Z σ) ^ K⟫ ⊔ ⟪wz ^ m⟫
  firstSide_le {m : ℕ} : m ≤ B → ⟪wx ^ m⟫ ≤ ⟪(∏ σ, X σ) ^ K⟫ ⊔ ⟪w ^ (m - c)⟫

structure Abelian (A : Finset G) (τ : G) : Prop where
  one : 1 ∈ A
  mem {σ ρ γ} : σ ∈ A → ρ ∈ A → γ ∈ A → γ * σ * ρ⁻¹ ∈ A
  comm {σ ρ} : σ ∈ A → ρ ∈ A → σ * ρ = ρ * σ
  conj (σ) : σ ∈ A ↔ τ * σ * τ⁻¹ ∈ A

omit [Group G] in
theorem prod_univ_le (A : Finset G) (X : G → R) (K : ℕ) : ⟪(∏ σ, X σ) ^ K⟫ ≤ ⟪(∏ σ ∈ A, X σ) ^ K⟫ :=
  im_le_of_dvd (pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _ _ A.subset_univ) _)

omit [Group G] [Fintype G] in
theorem prod_le_of_mem (o : τ ∈ A) (X : G → R) (l : a ≤ K) : ⟪(∏ σ ∈ A, X σ) ^ K⟫ ≤ ⟪X τ ^ a⟫ :=
  im_le_of_dvd (pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem _ o) l)

structure Proj (K m c S : ℕ) (A : Finset G) (X Z U V : G → R) (w : R) (Y : Sub R) : Prop where
  zero {σ α} : σ ∈ A → α ∈ A → α ≠ σ → Y ≤ ⟪(∏ σ, Z σ) ^ K⟫ ⊔ ⟪X σ ^ K⟫ ⊔ ⟪U α ^ (3 * K + 2)⟫
  one : ⟪w ^ m⟫ ≤ Y ⊔ (⟪(∏ σ, Z σ) ^ K⟫ ⊔ ⟪X 1 ^ K⟫ ⊔ ⟪U 1 ^ (3 * K + 2)⟫)
  fst {k : ℕ} : k ≤ K → Y ≤ ⟪(∏ σ, Z σ) ^ K⟫ ⊔ pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 k ⊔ ⟪w ^ (c - k * S)⟫
  snd {l : ℕ} : l ≤ K → Y ≤ ⟪(∏ σ ∈ A, X σ) ^ K⟫ ⊔ pw (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) 1 l ⊔ ⟪w ^ (c - l * S)⟫

namespace Sides
variable (p : Sides K B c d X Z U V w wx wz) (ab : Abelian A τ)
include p ab

theorem exists_proj (br : Break d A n S) (hB : 6 * K + 4 < B) (hS : (3 * K + 2 + n + 1) * S ≤ B) (hm : (K + (3 * K + 2) + 2 * n + 2) * S + c ≤ m) :
    ∃ Y, Proj K m (m - ((2 * n + 3) * S + c)) S A X Z U V w Y := by
  classical
  have p₁ : Two B c d ⟪(∏ σ, Z σ) ^ K⟫ X U w wz := ⟨p.x, p.u, fun A A' a b => by reorder (p.seqU A univ A').lat a K b, p.le_secondSide⟩
  have p₂ : Two B c d ⟪(∏ σ ∈ A, X σ) ^ K⟫ Z V w wx :=
    ⟨p.z, p.v, fun A' A'' => (p.seqV A A' A'').lat K, fun l => by grw [p.le_firstSide l, prod_univ_le A]⟩
  choose E e using fun x => p₁.interp br (by omega) (by omega) hS hm fun σ α => if α = σ then x else 0
  have le {T : Sub R} (h : ∀ x, E x ∈ T) : Submodule.span _ (Set.range E) ≤ T := Submodule.span_le.2 (Set.range_subset_iff.2 h)
  have split {L Y : Sub R} {X U w'} (q : Two B c d L X U w w') (r : ∀ m j, Reg (⟪w ^ m⟫ ⊔ L ⊔ ⟪(∏ σ ∈ A, X σ) ^ j⟫) (∏ σ ∈ A, U σ))
      (h : ∀ σ ∈ A, ∀ α ∈ A, Y ≤ L ⊔ ⟪X σ ^ K⟫ ⊔ ⟪U α ^ K⟫ ⊔ ⟪w ^ m⟫) {k} (l : k ≤ K) :
      Y ≤ L ⊔ pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 k ⊔ ⟪w ^ (m - ((2 * n + 3) * S + c) - k * S)⟫ := by
    have : ⟪(∏ σ ∈ A, X σ) ^ k⟫ ≤ pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 k := le_weightedPow_left (by omega)
    refine (le_sup_weightedPow (n := k) (i := 1) (c := k) (r (m - ((2 * n + 3) * S + c) - k * S)) fun j _ => ?_).trans (by sups)
    grw [q.bound (Y := Y) (m := m) (a := j + 1) (b := k - j) br (by omega) (by omega) (le_trans (by gcongr; omega) hS)
      fun σ hσ α hα => (h σ hσ α hα).trans (by sups)]
    rw [show j + 1 + (k - j) + 2 * n + 2 = 2 * n + 3 + k by omega, add_mul _ k]; sups
  refine ⟨Submodule.span _ (Set.range E), fun hσ hα o => le fun x => by simpa [o] using e x _ hσ _ hα, fun u h => ?_,
    split p₁ (fun m j => by reorder (p.seqU A univ A).v m j K) fun σ hσ α hα => (le fun x => mem_sup_im.2 ⟨_, e x σ hσ α hα⟩).trans (by sups),
    split p₂ (fun m => (p.seqV A A A).v m K) fun ρ hρ γ hγ => le fun x => mem_sup_im.2 ⟨if γ = ρ then x else 0, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := mem_im.1 h
    simpa using Submodule.sub_mem_sup (Submodule.subset_span (R := Stage.Λ R) (Set.mem_range_self (f := E) x)) (e x 1 ab.one 1 ab.one)
  rw [sup_assoc, sup_comm]
  refine p.x.sep (fun σ j => by have := (p.seqV {σ} {ρ} {γ}).lat j K K; simp only [prod_singleton] at this; reorder this) (by omega) fun σ hσ => ?_
  have h := e x σ hσ _ (ab.mem hσ hρ hγ)
  simp only [mul_inv_eq_iff_eq_mul, ab.comm hσ hρ, mul_left_inj] at h
  have := prod_le_of_mem (mem_univ ρ) Z (le_refl K)
  exact SetLike.le_def.1 (by grw [p.tri (inv_mul_cancel_right (γ * σ) ρ) K K K _ (by omega) (by omega)]; sups) h

theorem fst_le (hB : k ≤ B) : pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 k ≤ ⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪(∏ σ ∈ A, X σ) ^ (k - (2 * β + 2))⟫ :=
  weightedPow_le fun a b _ => by
    have h (σ) : ⟪U (τ * σ * τ⁻¹) ^ b⟫ ≤ ⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪X σ ^ (b - (2 * β + 2))⟫ := by
      obtain l | l := le_total b (2 * β + 2)
      · simp [l]
      · exact (p.tri (inv_mul_cancel_right (τ * σ) τ) (b - (2 * β + 2)) β β _ (by omega) (by omega)).trans (by sups)
    replace h := prod_le_sup (t := A) fun σ _ => h σ
    rw [prod_pow, prod_pow, prod_equiv (g := U) (MulAut.conj τ).toEquiv ab.conj (by simp)] at h
    grw [mul_le_sup le_sup_right h, ← pow_add]; sups

omit ab in
theorem snd_le (hΛ : Λ ≤ ∑ σ ∈ A, d σ τ) (hB : l ≤ B) (hB' : l * Λ ≤ B) : pw (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) 1 l ≤
    ⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪(∏ σ ∈ A, X σ) ^ K⟫ ⊔ ⟪w ^ (l * Λ - 2 * ((β + 1) * Λ) - c)⟫ := weightedPow_le fun a b e => by
  have h {Z w} (q : Sheets (R := R) B d Z w) {a} (o : a ≤ B) : ⟪(∏ σ ∈ A, Z σ) ^ a⟫ ≤ ⟪Z τ ^ β⟫ ⊔ ⟪w ^ (a * Λ - (β + 1) * Λ)⟫ := by
    grw [← prod_pow, prod_le_sup fun σ _ => (q.near σ τ).sub β o, prod_pow, prod_pow_eq_pow_sum, ← pow_mul]
    exact sup_le_sup_left (im_pow_le (by rw [← Nat.sub_mul, mul_comm, Nat.sub_sub]; gcongr)) _
  subst e; rw [add_mul a] at hB' ⊢
  refine (mul_le_sup (r := w ^ (a * Λ - (β + 1) * Λ)) (s := w ^ (b * Λ - (β + 1) * Λ - c)) ?_ ?_).trans (sup_le_sup_left (by rw [← pow_add]; sups) _)
  · grw [h p.z (by omega)]; sups
  · grw [h p.v (by omega), p.firstSide_le (by omega), prod_univ_le A]; sups

theorem gap_le {c₁ c₂} (q : Proj K m c₁ (S' + Λ) A X Z U V w Y) (hΛ : Λ ≤ ∑ σ ∈ A, d σ τ) (hB : K ≤ B) (hB' : K * Λ ≤ B) (hk : (k + 1) * β ≤ K)
    (hc : c₂ + c + 3 * ((β + 1) * Λ) ≤ c₁) (flat : ∀ k ≤ K, ∀ l ≤ K, 
      let Q := pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 k ⊔ pw (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) 1 l; Flat Q w c₁ δ ∧ cl (Q ⊔ ⟪w⟫) ≠ ∞) :
    gap R Y (⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪(∏ σ ∈ A, X σ) ^ ((k + 1) * β - (2 * β + 2))⟫ ⊔ ⟪w ^ (c₂ - (k + 1) * β * S')⟫) ≤ (k + 1) * (c₁ * δ) := by
  have le {j} (o : j ≤ k + 1) : j * β ≤ K := le_trans (by gcongr) hk
  have x : ⟪(∏ σ ∈ A, X σ) ^ K⟫ ≤ pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 ((k + 1) * β) := le_weightedPow_left (by omega)
  have z : _ ≤ pw (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) 1 (k * β) := (prod_univ_le A Z K).trans (le_weightedPow_left (by simpa using le k.le_succ))
  have fst := p.fst_le (β := β) ab (hk.trans hB)
  refine hartogs (s := fun j => c₁ - (j + 1) * β * (S' + Λ)) (fun _ _ _ => sup_le_sup_left (weightedPow_anti (by gcongr)) _)
    (Q := fun j => pw (∏ σ ∈ A, X σ) (∏ σ ∈ A, U σ) 1 ((k + 1) * β) ⊔ pw (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) 1 (j * β))
    (fun _ _ _ => by dsimp only; gcongr) (Nat.sub_le ..) (top_unique (le_sup_of_le_right (le_trans (by simp) (le_weightedPow_right (m := 0) (by simp)))))
    (by sups) (fun j o => flat _ hk _ (le (by omega))) (fun j o => (q.snd (le (j := j + 1) (by omega))).trans (by sups)) (q.fst hk) ?_ fun j o => ?_
  · have := prod_le_of_mem (mem_univ τ) Z (show β ≤ K by simpa using le (j := 1) (by omega))
    grw [fst]; sups
  have : c₂ - (k + 1) * β * S' ≤ c₁ - (j + 1) * β * (S' + Λ) + (j * β * Λ - 2 * ((β + 1) * Λ) - c) := by
    have : (j + 1) * β * (S' + Λ) ≤ (k + 1) * β * S' + j * β * Λ + (β + 1) * Λ := by
      linarith only [Nat.mul_le_mul_right (β * S') o, Λ.zero_le]
    omega
  grw [fst, p.snd_le (β := β) hΛ ((le (by omega)).trans hB) (le_trans (by grw [le (by omega)]) hB'), smul_sup, smul_le_self, smul_sup, smul_le_self,
    smul_im, ← pow_add]; sups

theorem mult_le {σ : G} {c₁ c₂ g ε} (q : Proj K m c₁ S A X Z U V w Y) (hσ : σ ∈ A) (nc : τ * σ * τ⁻¹ ≠ σ) (hS : S' ≤ ∑ ρ ∈ A, min i (d ρ σ))
    (hd : i + g ≤ d σ 1) (hg : 0 < g) (hM : 0 < M) (hβ : 2 ≤ β) (hK : K = M * β + 3 * β) (hB : 3 * K + m + 2 ≤ B)
    (hm : m + K + (β + 1) * (i + g) + 2 * S' + 4 * β * S' ≤ c₂ + M * β * g) (h : ∀ j < M, gap R Y (⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔
      ⟪(∏ σ ∈ A, X σ) ^ ((j + 3 + 1) * β - (2 * β + 2))⟫ ⊔ ⟪w ^ (c₂ - (j + 3 + 1) * β * S')⟫) ≤ ε) :
    K * β * β * β * mult w (X 1) (Z τ) (V τ) ≤ M * ε := by
  have s : Seq w (X 1) (Z τ) (V τ) := by simpa using p.seqV {1} {τ} {τ}
  have z := prod_le_of_mem (mem_univ τ) Z (show β ≤ K by omega)
  have u (σ) := p.tri (inv_mul_cancel_right (τ * σ) τ) K β β (3 * K + 2) (by omega) (by omega)
  replace h := (Gauge.finsetInf_le _ (range M) _ _).trans (sum_le_card_nsmul _ _ _ fun j o => h j (mem_range.1 o))
  rw [← Gauge.self_inf, card_range, nsmul_eq_mul] at h
  generalize e : Y ⊓ _ = Y' at h
  have small : Y' ≤ ⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪X 1 ^ β⟫ ⊔ ⟪w ^ (m + K)⟫ := by
    subst e
    refine p.x.small (c := c₂ - 4 * β * S') hσ ab.one (fun A j => ?_) hS hd hg hM (by omega) (by omega) (inf_le_left.trans ?_)
      fun j o => inf_le_right.trans ((inf_le (mem_range.2 o)).trans ?_)
    · have := ((p.seqV A {τ} {τ}).lat j β β).reg; simp only [prod_singleton] at this; reorder this
    · grw [q.zero hσ ((ab.conj σ).1 hσ) nc, u]; sups
    · simp only [add_assoc j 3, add_mul j, add_mul (j * β), Nat.reduceAdd]; sups
  have one : ⟪w ^ m⟫ ≤ Y ⊔ (⟪Z τ ^ β⟫ ⊔ ⟪V τ ^ β⟫ ⊔ ⟪X 1 ^ β⟫ ⊔ ⟪w ^ (m + K)⟫) := by
    have := u 1; rw [mul_one, mul_inv_cancel] at this; grw [q.one, this]; sups
  refine le_trans ?_ ((Gauge.anti_right _ small).trans h)
  grw [← Gauge.sup_self, ← one, gap_im, Reg.col_pow (by reorder (s.lat β β β).reg), ← s.mult_pow]
  exact cl_anti (by sups)

end Sides

theorem exists_mesh (M₀ C : ℕ) : ∃ M β t : ℕ, M₀ ≤ M ∧ 2 ≤ β ∧ 6 ≤ t ∧ t ^ 4 = M * β + 3 * β ∧ M * (M + 3) * C * t ^ 11 < β ^ 3 := by
  obtain ⟨M, h, k⟩ := exists_ge_ge (M₀ + 3) C
  refine ⟨M, (M + 3) ^ 23, (M + 3) ^ 6, by omega, le_trans (by omega) (Nat.le_self_pow (by simp) _),
    le_trans (by omega) (Nat.le_self_pow (by simp) _), by rw [← add_mul, ← pow_mul, ← pow_succ'], ?_⟩
  calc _ < (M + 3) * (M + 3) * (M + 3) * ((M + 3) ^ 6) ^ 11 := by gcongr <;> omega
    _ = _ := by generalize M + 3 = N; ring

theorem square (n S₀ : ℕ) : ∃ t B, 6 ≤ t ∧ ∀ {R G : Type} [CommMonoid R] [Stage R] [Group G] [Fintype G] {A : Finset G} {X Z U V : G → R}
    {w wx wz : R} {σ τ : G} {d : G → G → ℕ} {i r S : ℕ}, Sides (t ^ 4) B ((n + 1) * t ^ 4) d X Z U V w wx wz → Abelian A τ → Break d A n S → S ≤ S₀ →
    Witness t r w (∏ σ ∈ A, X σ) (∏ σ ∈ A, Z σ) (∏ σ ∈ A, U σ) (∏ σ ∈ A, V σ) → B ≤ r →
    Tri (t ^ 4) (∏ σ ∈ A, V σ) (∏ σ ∈ A, X σ) (∏ σ ∈ A, Z σ) (∏ σ ∈ A, U σ) → mult w (X 1) (Z τ) (V τ) ≠ 0 →
    mult w (∏ σ ∈ A, X σ) (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ) ≤ (4 * n) ^ 3 * mult w (X 1) (Z τ) (V τ) → σ ∈ A → i + (2 * n + 5) ≤ d σ 1 →
    S ≤ ∑ ρ ∈ A, min i (d ρ σ) + ∑ ρ ∈ A, d ρ τ → τ * σ * τ⁻¹ = σ := by
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * S₀ + 2 * n + 3 := ⟨_, rfl⟩
  obtain ⟨M, β, t, hM₁, hβ, ht, hK, fine⟩ := exists_mesh ((2 * n + 20) * S₀ + 10 * n + 25) (160 * C * (4 * n) ^ 3)
  generalize eK : t ^ 4 = K at hK
  refine ⟨t, C * K + 6 * K + 5, ht, @fun R G _ _ _ _ A X Z U V w wx wz σ τ d i r S p ab br hS W hr tri pos le hσ hd sum => by_contra fun nc => ?_⟩
  rw [eK] at p
  have hi : i ≤ S₀ := by have := (single_le_sum (f := fun σ => d σ 1 + 2) (by simp) hσ).trans (br.sum ab.one); omega
  obtain ⟨S', Λ, rfl, hS', hΛ⟩ : ∃ S' Λ, S = S' + Λ ∧ S' ≤ ∑ ρ ∈ A, min i (d ρ σ) ∧ Λ ≤ ∑ ρ ∈ A, d ρ τ :=
    ⟨S - ∑ ρ ∈ A, d ρ τ, min S (∑ ρ ∈ A, d ρ τ), by omega⟩
  have err : (2 * n + 4) * (S' + Λ) + 3 * ((β + 1) * Λ) + (β + 1) * (i + (2 * n + 5)) + 2 * S' + 4 * β * S' + 3 * β * (2 * n + 5) ≤ K := by
    grw [hS, show Λ ≤ S₀ by omega, show S' ≤ S₀ by omega, hi, hK, ← hM₁]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hβ
    clear * -; ring_nf; omega
  have room : 4 * K * (S' + Λ) + 2 * ((n + 1) * K) + K ≤ C * K := by grw [hS, hC]; exact le_of_eq (by ring)
  obtain ⟨Y, q⟩ := p.exists_proj (m := C * K) ab br (by omega) (by clear * - err room; ring_nf at *; omega) (by clear * - err room; ring_nf at *; omega)
  have := Nat.mul_le_mul_right (S' + Λ) (show 2 * n + 3 ≤ 2 * n + 4 by omega)
  have := congrArg (· * (2 * n + 5)) hK; simp only [add_mul (M * β)] at this
  have : K * (2 * n + 5) = 2 * ((n + 1) * K) + 3 * K := by ring
  have fin := (p.seqV A A A).fin
  have hKΛ : K * Λ ≤ C * K + 6 * K + 5 := by clear * - room; ring_nf at *; omega
  have h := p.mult_le ab (M := M) (c₂ := C * K - ((2 * n + 3) * (S' + Λ) + 2 * ((n + 1) * K) + 3 * ((β + 1) * Λ)))
    (ε := (M + 3 : ℕ) * ((C * K : ℕ) * (160 * t ^ 11 * mult w (∏ σ ∈ A, X σ) (∏ σ ∈ A, Z σ) (∏ σ ∈ A, V σ))))
    q hσ nc hS' hd (by omega) (by omega) hβ hK (by omega) (by omega) fun j o => by
      refine (p.gap_le ab q hΛ (by omega) hKΛ (by rw [hK, ← add_mul]; exact Nat.mul_le_mul_right _ (by omega)) (by omega) fun k hk l hl =>
        ⟨(W.flat tri (p.seqU A A A) ht le_rfl (eK ▸ hk) (eK ▸ hl)).mono (le_trans (by omega) (Nat.le_mul_of_pos_right r (by positivity))),
        ne_top_of_le_ne_top (by finiteness) (tri.cl_le (p.seqU A A A) eK.ge hl)⟩).trans ?_
      exact mul_le_mul' (by norm_cast; omega) (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le ..)) le_rfl)
  grw [le] at h; simp only [← mul_assoc] at h
  rw [ENNReal.mul_le_mul_iff_left pos (by simpa using (p.seqV {1} {τ} {τ}).fin)] at h; norm_cast at h
  linarith only [h, Nat.mul_lt_mul_of_pos_left fine (show 0 < K by omega)]

end QuaternionForms.Square
