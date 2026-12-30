import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Length

noncomputable section
namespace QuaternionForms.Square
open Finset
open scoped Pointwise ENNReal

variable {R ι : Type} [CommMonoid R] [Stage R] {T : Sub R} {a b d e j k l m t B K : ℕ}

section
variable {w X Z U V : R}

theorem Tri.pow_mul_pow_le_sup_weightedPow (p : Tri B V X Z U) (s : Seq w X Z U) (o : b ≤ B) (m : ℕ) (l : k ≤ b - 4 + a) :
    ⟪V ^ b * X ^ a⟫ ≤ ⟪w ^ m⟫ ⊔ ⟪Z⟫ ⊔ pw X U 1 k := by
  have : ⟪X ^ b⟫ ≤ pw X U 1 (b - 4) := le_weightedPow_left (by omega)
  refine smul_im (r := V ^ b) ▸ smul_le_sup_weightedPow ?_ (le_sup_of_le_right (le_weightedPow_left (by omega))) l
  exact (le_sup_weightedPow (L := ⟪w ^ m⟫ ⊔ ⟪Z⟫) (f := X) (w := U) (n := b) (i := 1) (c := b - 4) (fun j => by reorder s.v m j 1)
    fun j _ => (p.sub (j + 1) 1 o).trans (by sups)).trans (by sups)

theorem Tri.cl_le (p : Tri B V X Z U) (s : Seq w X Z U) (o : K ≤ B) (hl : l ≤ K) :
    cl (pw X U 1 k ⊔ pw Z V 1 l ⊔ ⟪w⟫) ≤ (∑ b ∈ range K, (l - b) * (k - b + 4) : ℕ) * mult w X Z V := by
  rw [cl_eq_sum_lead (Z := Z) (V := V) (by sups) hl, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun b m => (sum_le_card_nsmul _ _ ((k - b + 4 : ℕ) * mult w X Z V) fun j _ => ?_).trans (by simp [mul_assoc])
  rw [mult, show ⟪w⟫ ⊔ ⟪X⟫ ⊔ ⟪Z⟫ ⊔ ⟪V⟫ = ⟪Z⟫ ⊔ ⟪V⟫ ⊔ ⟪w⟫ ⊔ ⟪X⟫ by ac_rfl]
  exact le_trans (cl_anti (sup_le (sup_le sup_le_lead (le_lead (by sups)))
    (le_lead ((p.pow_mul_pow_le_sup_weightedPow (k := k) s (by grind) 1 (by omega)).trans (by sups))))) cl_pow_le

def tube (w X U : R) (k : ℕ) : Sub R := ⨆ m : ℕ, w ^ m • pw X U 1 (k - m)

theorem le_tube (l : k ≤ m + a) : w ^ m • pw X U 1 a ≤ tube w X U k := le_iSup_of_le m (smul_mono (weightedPow_anti (by omega)))
theorem pw_one_le_tube : pw X U 1 k ≤ tube w X U k := by simpa using le_tube (w := w) (X := X) (U := U) (k := k) (m := 0) (a := k) (by omega)

theorem im_le_tube : ⟪w ^ k⟫ ≤ tube w X U k :=
  le_trans (smul_mono (by simpa using le_weightedPow_right (f := X) (w := U) (i := 1) (le_refl 0))) (le_tube (a := 0) le_rfl)

theorem tube_le_col : tube w X U (k - m) ≤ col (tube w X U k) (w ^ m) :=
  iSup_le fun _ => by rw [← smul_le_iff, smul_smul, ← pow_add]; exact le_tube (by omega)

theorem Tri.cl_tube_le (p : Tri B V X Z U) (s : Seq w X Z U) (s' : Seq w X Z V) (o : K ≤ B) (hl : l ≤ K) :
    cl (tube w X U k ⊔ pw Z V 1 l) ≤ (∑ b ∈ range K, (l - b) * tri (k - b + 4) : ℕ) * mult w X Z V := by
  rw [cl_eq_sum_lead le_sup_right hl, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun b m => (sum_le_card_nsmul _ _ (tri (k - b + 4) * mult w X Z V) fun j _ => ?_).trans (by simp [mul_assoc])
  refine s'.cl_sup_weightedPow_eq_mult _ ▸ cl_anti (sup_le sup_le_lead (weightedPow_le fun a m e => le_lead ?_))
  have := im_le_tube (w := w) (X := X) (U := U) (k := k)
  have : w ^ m • pw X U 1 (b - 4 + a) ≤ tube w X U k := le_tube (by omega)
  grw [← mul_assoc, mul_comm, ← smul_im, p.pow_mul_pow_le_sup_weightedPow s (by grind) k le_rfl, smul_sup, smul_le_self]; sups

end

structure Tube (K : ℕ) (o : ι) (w : R) (X : ι → R) (Z : R) (U : ι → R) (V : R) : Prop where
  simplex : Simplex (2 * K) X w
  seqU (σ) : Seq w (X σ) Z (U σ)
  seqV (σ) : Seq w (X σ) Z V
  triU (σ) : Tri (2 * K) (U σ) (X σ) Z V
  triV (σ) : Tri (2 * K) V (X σ) Z (U σ)
  near (σ a) {c} : c ≤ K → ⟪U o ^ c⟫ ≤ ⟪Z ^ K⟫ ⊔ ⟪U σ ^ a⟫ ⊔ ⟪w ^ (c - a - 2)⟫

namespace Tube
variable {o : ι} {w Z V : R} {X U : ι → R}

theorem lead_le (p : Tube K o w X Z U V) (σ : ι) (hk : k ≤ K) (hl : l ≤ K) (hj : j + b + 2 * e + 7 ≤ l) :
    lead (tube w (X o) (U o) k ⊔ pw Z V 1 l) Z V j b ≤ ⟪w ^ (k - b - 2 * e - 7)⟫ ⊔ ⟪X σ ^ e⟫ ⊔ ⟪Z ^ 1⟫ ⊔ ⟪V⟫ := by
  set m := k - b - 2 * e - 7 with hm
  refine ((p.seqV σ).v m e 1).layer_le ((((p.seqU σ).z m e (e + b + 4)).layer_le (sup_le (iSup_le fun c => ?_) (weightedPow_le fun i c _ => ?_))).trans ?_)
  · refine smul_le_iff.2 (weightedPow_le fun a a' _ => im_le_col.2 ?_)
    have := mul_le_sup (L := ⟪X σ ^ e⟫ ⊔ ⟪U σ ^ (e + b + 4)⟫ ⊔ ⟪Z ^ K⟫) (f := w ^ c) le_sup_right <|
      mul_le_sup (r := w ^ (a - e - 1)) (s := w ^ (a' - (e + b + 4) - 2)) (((p.simplex.near o σ).sub (c := a) e (by omega)).trans (by sups))
        ((p.near σ (e + b + 4) (c := a') (by omega)).trans (by sups))
    grw [this, ← pow_add, ← pow_add]; sups
  · obtain h | h := lt_or_ge j i
    · exact im_mul_le_left.trans (by sups)
    grw [← smul_im, p.triV σ e (j + 1 - i) (e + b + 4) c (by omega) (by omega), smul_sup, smul_sup, smul_im (s := Z ^ _), ← pow_add]; sups
  · grw [p.triU σ e 1 (b + 1) (e + b + 4) (by omega) (by omega)]; sups; simp [le_sup_of_le_left]

theorem le_cl [Fintype ι] (p : Tube (t ^ 4) o w X Z U V) (big : 6 ≤ t) (card : t ^ 2 ≤ Fintype.card ι) (hk : k ≤ t ^ 4) (hl : l ≤ t ^ 4) :
    (∑ b ∈ range (t ^ 4), (l - b - 13 * t ^ 2) * tri (k - b - 13 * t ^ 2) : ℕ) * mult w (X o) Z V ≤ cl (tube w (X o) (U o) k ⊔ pw Z V 1 l) := by
  rw [cl_eq_sum_lead le_sup_right hl, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun b _ => le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.sub_le _ (13 * t ^ 2))))
  refine le_trans (by simp [mul_assoc]) (card_nsmul_le_sum _ _ (tri (k - b - 13 * t ^ 2) * mult w (X o) Z V) fun j hj => ?_)
  obtain z | z := eq_or_ne (k - b - 13 * t ^ 2) 0
  · simp [z, tri]
  have : 6 ^ 2 ≤ t ^ 2 := by gcongr
  rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring] at *
  generalize t ^ 2 = e at *
  obtain ⟨n, h₁, h₂⟩ : ∃ n, (n + 1) * (e + 8) ≤ k - b - 2 * (e + 2) - 7 ∧ k - b - 2 * (e + 2) - 7 < (n + 2) * (e + 8) := by
    obtain ⟨n, h⟩ := Nat.exists_eq_add_one.2 (Nat.div_pos (show e + 8 ≤ k - b - 2 * (e + 2) - 7 by omega) (by omega))
    exact ⟨n, h ▸ Nat.div_mul_le_self .., (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)⟩
  have hn : n ≤ e := by have : (n + 1) * (e + 8) ≤ e * e := (by omega); nlinarith only [this]
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := univ) (hn.trans card)
  refine (p.seqV o).cl_sup_weightedPow_eq_mult _ ▸ cl_anti ((p.simplex.schwarz (S := S) (e := e) (fun σ j => by reorder (p.seqV σ).lat j 1 1) o (by omega)
    fun σ _ => ?_).trans (sup_le_sup_left (weightedPow_anti (by simp only [add_mul, mul_add] at h₂; omega)) _))
  have := le_weightedPow_right (f := X o) (w := w) (i := 1) h₁
  exact (p.lead_le (e := e + 2) σ hk hl (by rw [mem_range] at hj; omega)).trans (by sups)

theorem count {p q : ℕ} (big : 1 ≤ t) (hp : p ≤ t ^ 4) (hq : q ≤ t ^ 4) : t ^ 3 * (p * (q + 4)) + (p - 4 * t ^ 3) * tri (q - 4 * t ^ 3 - t ^ 3 + 4) ≤
    (p - 4 * t ^ 3 - 13 * t ^ 2) * tri (q - 4 * t ^ 3 - 13 * t ^ 2) + 154 * t ^ 10 := by
  have mono {a b : ℕ} (l : a ≤ b) : t ^ a ≤ t ^ b := Nat.pow_le_pow_right big l
  set x := q - 4 * t ^ 3 - t ^ 3; set y := q - 4 * t ^ 3 - 13 * t ^ 2; set r := p - 4 * t ^ 3
  have hy : y ≤ t ^ 4 := by omega
  have h₁ : tri (x + 4) + t ^ 3 * (q + 4) ≤ tri y + 121 * t ^ 6 := by
    have h : x * x + 2 * x * t ^ 3 ≤ (y + 13 * t ^ 2) ^ 2 := by
      obtain z | z : x = 0 ∨ x + t ^ 3 ≤ y + 13 * t ^ 2 := by omega
      · simp [z]
      · linarith only [Nat.pow_le_pow_left z 2, (t ^ 6).zero_le]
    linarith only [h, two_mul_tri (x + 4), two_mul_tri y, Nat.mul_le_mul_left (t ^ 3) (show q ≤ x + 5 * t ^ 3 by omega), show x ≤ t ^ 4 by omega,
      Nat.mul_le_mul_left (t ^ 2) hy, @mono 4 6 (by simp), @mono 3 6 (by simp), @mono 0 6 (by simp), y.zero_le]
  have h₂ : tri y ≤ t ^ 8 := by linarith only [two_mul_tri y, Nat.mul_le_mul hy hy, hy, @mono 4 8 (by simp)]
  have h₃ : q + 4 ≤ 5 * t ^ 4 := by linarith only [hq, @mono 0 4 (by simp)]
  linarith only [Nat.mul_le_mul_left r h₁, Nat.mul_le_mul_left (t ^ 2) h₂, Nat.mul_le_mul_left (t ^ 6) h₃,
    Nat.mul_le_mul_left (t ^ 3 * (q + 4)) (show p ≤ r + 4 * t ^ 3 by omega), Nat.mul_le_mul_left (t ^ 6) (show r ≤ t ^ 4 by omega),
    Nat.mul_le_mul_left (tri y) (show r ≤ r - 13 * t ^ 2 + 13 * t ^ 2 by omega)]

theorem le_cl_sup [Fintype ι] (p : Tube (t ^ 4) o w X Z U V) (big : 6 ≤ t) (card : t ^ 2 ≤ Fintype.card ι) (hk : k ≤ t ^ 4) (hl : l ≤ t ^ 4) :
    (t ^ 3 * (∑ b ∈ range (t ^ 4), (l - b) * (k - b + 4) - 154 * t ^ 11) : ℕ) * mult w (X o) Z V ≤
      cl (tube w (X o) (U o) (k - 4 * t ^ 3) ⊔ pw Z V 1 (l - 4 * t ^ 3) ⊔ ⟪w ^ t ^ 3⟫) := by
  have h₁ := p.le_cl (k := k - 4 * t ^ 3) (l := l - 4 * t ^ 3) big card (by omega) (by omega)
  have h₂ := (p.triV o).cl_tube_le (k := k - 4 * t ^ 3 - t ^ 3) (l := l - 4 * t ^ 3) (K := t ^ 4) (p.seqU o) (p.seqV o) (by omega) (by omega)
  have h₃ := sum_le_sum fun b (_ : b ∈ range (t ^ 4)) => count (t := t) (p := l - b) (q := k - b) (by omega) (by omega) (by omega)
  replace h₂ := (cl_anti (L := col (tube w (X o) (U o) (k - 4 * t ^ 3) ⊔ pw Z V 1 (l - 4 * t ^ 3)) (w ^ t ^ 3))
    (sup_le (tube_le_col.trans (col_mono le_sup_left)) (le_sup_right.trans le_col))).trans h₂
  grw [← cl_add_col _ (w ^ t ^ 3), h₂, ← tsub_le_iff_right, ← ENNReal.sub_mul fun _ _ => (p.seqV o).fin, ← ENNReal.natCast_sub] at h₁
  refine le_trans ?_ h₁; gcongr 2
  have e (n b) : n - b - 4 * t ^ 3 = n - 4 * t ^ 3 - b := by omega
  have e' (n b) : n - 4 * t ^ 3 - b - t ^ 3 = n - 4 * t ^ 3 - t ^ 3 - b := by omega
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, e l, e k, e' k, ← pow_add] at h₃
  rw [Nat.mul_sub, mul_left_comm, ← pow_add]; simp only [Nat.reduceAdd] at *; omega

end Tube

def Witness (t d : ℕ) (w X Z U V : R) : Prop := ∃ (ι : Type) (_ : Fintype ι) (o : ι) (X' U' : ι → R) (Z' V' : R),
  t ^ 2 ≤ Fintype.card ι ∧ Tube (t ^ 4) o (w ^ d) X' Z' U' V' ∧ t * (d * mult w X Z V) ≤ (t + 1) * mult (w ^ d) (X' o) Z' V' ∧
  ∀ f ∈ [(X, X' o), (Z, Z'), (U, U' o), (V, V')], ∀ a ≤ t ^ 4,
    ⟪f.1 ^ a⟫ ≤ ⟪(w ^ d) ^ t ^ 3⟫ ⊔ ⟪X' o ^ t ^ 4⟫ ⊔ ⟪Z' ^ t ^ 4⟫ ⊔ ⟪f.2 ^ (a - 2 * t ^ 3)⟫

theorem Witness.flat {w X Z U V : R} (W : Witness t d w X Z U V) (p : Tri B V X Z U) (s : Seq w X Z U) (big : 6 ≤ t) (hB : t ^ 4 ≤ B)
    (hk : k ≤ t ^ 4) (hl : l ≤ t ^ 4) : Flat (pw X U 1 k ⊔ pw Z V 1 l) w (d * t ^ 3) (160 * t ^ 11 * mult w X Z V) := by
  obtain ⟨ι, _, o, X', U', Z', V', card, T, le, near⟩ := W
  simp only [List.forall_mem_cons] at near
  have x : ⟪X' o ^ t ^ 4⟫ ≤ tube (w ^ d) (X' o) (U' o) (k - 4 * t ^ 3) := (le_weightedPow_left (by omega)).trans pw_one_le_tube
  have z : ⟪Z' ^ t ^ 4⟫ ≤ pw Z' V' 1 (l - 4 * t ^ 3) := le_weightedPow_left (by omega)
  have h := (T.le_cl_sup big card hk hl).trans <| cl_anti (A := pw X U 1 k ⊔ pw Z V 1 l ⊔ ⟪(w ^ d) ^ t ^ 3⟫) <| by
    sups <;> refine weightedPow_le fun a b _ => ?_
    · exact (mul_le_sup (near.1 a (by omega)) (near.2.2.1 b (by omega))).trans
        (sup_le (by sups) (le_sup_of_le_left (le_sup_of_le_left ((monomial_le_weightedPow (by omega)).trans pw_one_le_tube))))
    · exact (mul_le_sup (near.2.1 a (by omega)) (near.2.2.2.1 b (by omega))).trans
        (sup_le (by sups) (le_sup_of_le_left (le_sup_of_le_right (monomial_le_weightedPow (by omega)))))
  have bound : ∑ b ∈ range (t ^ 4), (l - b) * (k - b + 4) ≤ 5 * t ^ 12 := by
    have : 0 < t ^ 4 := by positivity
    exact (sum_le_card_nsmul _ _ (t ^ 4 * (5 * t ^ 4)) fun b _ => Nat.mul_le_mul (by omega) (by omega)).trans (le_of_eq (by simp; ring))
  rw [Flat, pow_mul w d]; grw [p.cl_le s hB hl, ← h]
  generalize ∑ b ∈ range (t ^ 4), (l - b) * (k - b + 4) = n at bound
  obtain ⟨r, h₁, h₂⟩ : ∃ r, n ≤ r + 160 * t ^ 11 ∧ r * (t + 1) ≤ t * (n - 154 * t ^ 11) := by
    obtain l | l := le_total n (160 * t ^ 11)
    · exact ⟨0, by simpa⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' l
    refine ⟨r, le_rfl, ?_⟩
    rw [show r + 160 * t ^ 11 - 154 * t ^ 11 = r + 6 * t ^ 11 by omega]; linarith only [bound, (t ^ 11).zero_le, (t ^ 12).zero_le]
  generalize n - 154 * t ^ 11 = q at h₂
  have : r * (d * mult w X Z V) ≤ q * mult (w ^ d) (X' o) Z' V' := by
    rw [← ENNReal.mul_le_mul_iff_right (a := t) (by simp; omega) (by simp), mul_left_comm]
    grw [le, ← mul_assoc, ← mul_assoc]; gcongr ?_ * _; exact_mod_cast h₂
  grw [h₁]; push_cast; grw [mul_assoc _ (q : ℝ≥0∞), ← this]; exact le_of_eq (by ring)

end QuaternionForms.Square
