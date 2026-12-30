import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main

noncomputable section
namespace QuaternionForms.DiscSeries
open Function PowerSeries Series Matrix

variable {B κ : Type} [Ring B] [Fintype κ] {K : RIdeal B⟦X⟧} {e : κ → B} {b : κ → B⟦X⟧} (h : IsBasisMod C K e b)

theorem rem_X_mul (f) : h.rem (X * f) = h.matrix X *ᵥ h.rem f := h.rem_stab X_mem_stab f
theorem rem_C (a i) : h.rem (C a) i = h.rem 1 i * a := by rw [← h.rem_mul, one_mul]

theorem rem_tail (f n i) : h.rem (tail n f) i = h.rem 1 i * coeff n f + (h.matrix X *ᵥ h.rem (tail (n + 1) f)) i := by
  rw [tail_eq, map_add, rem_X_mul, Pi.add_apply, rem_C]

theorem rem_sum (r : κ → B) (i) : h.rem (∑ i, b i * C (r i)) i = e i * r i := h.rem_eq (by simp) i
theorem matrix_idem (a i j) : h.matrix a i j * e j = h.matrix a i j := by rw [h.matrix_apply, ← h.rem_mul, mul_assoc, h.mul]

theorem idem_mulVec (a) (r : κ → B) (i) : e i * (h.matrix a *ᵥ r) i = (h.matrix a *ᵥ r) i := by
  simp [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, h.matrix_apply, h.idem_rem]

def pencil (A : Matrix κ κ B) (g : κ → B⟦X⟧) (i : κ) : B⟦X⟧ := ∑ j, C (A i j) * g j - X * g i

theorem coeff_pencil_zero (A : Matrix κ κ B) (g i) : coeff 0 (pencil A g i) = (A *ᵥ fun j => coeff 0 (g j)) i := by simp [pencil, mulVec, dotProduct]

theorem coeff_pencil_succ (A : Matrix κ κ B) (g i n) : coeff (n + 1) (pencil A g i) = (A *ᵥ fun j => coeff (n + 1) (g j)) i - coeff n (g i) := by
  simp [pencil, mulVec, dotProduct]

theorem pencil_mul (A : Matrix κ κ B) (g : κ → B⟦X⟧) (f i) : pencil A (g · * f) i = pencil A g i * f := by simp [pencil, sub_mul, Finset.sum_mul, mul_assoc]

theorem sum_pencil (A : Matrix κ κ B) (g) : ∑ i, b i * pencil A g i = -∑ j, (X * b j - ∑ i, b i * C (A i j)) * g j := by
  simp only [pencil, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, neg_sub, ← mul_assoc, (commute_X _).eq]
  rw [Finset.sum_comm]

theorem sum_pencil_mem (g) : ∑ i, b i * pencil (h.matrix X) g i ∈ K := by
  rw [sum_pencil]; exact neg_mem (sum_mem fun j _ => RIdeal.mul_mem (h.sub_rem _) _)

def tails (f : B⟦X⟧) (i : κ) : B⟦X⟧ := mk fun n => h.rem (tail (n + 1) f) i

theorem pencil_tails (f i) : pencil (h.matrix X) (tails h f) i = C (h.rem f i) - C (h.rem 1 i) * f := by
  ext (_ | n)
  · rw [coeff_pencil_zero]; simpa [tails, eq_sub_iff_add_eq'] using (rem_tail h f 0 i).symm
  · simp [coeff_pencil_succ, tails, rem_tail h f (n + 1) i]

theorem sub_rem_eq (f) : f - ∑ i, b i * C (h.rem f i) =
    (1 - ∑ i, b i * C (h.rem 1 i)) * f + ∑ j, (X * b j - ∑ i, b i * C (h.rem (X * b j) i)) * tails h f j := by
  have := neg_eq_iff_eq_neg.2 (sum_pencil (b := b) (h.matrix X) (tails h f))
  simp only [h.matrix_apply] at this
  rw [← this]; simp [pencil_tails, mul_sub, sub_mul, Finset.sum_mul, mul_assoc]

theorem orbit_eq_zero {x : ℕ → κ → B} (k : ∀ n, h.matrix X *ᵥ x (n + 1) = x n) : x 0 = 0 := by
  have p (i) : pencil (h.matrix X) (fun j => mk fun n => x (n + 1) j) i = C (x 0 i) := by
    ext (_ | n)
    · rw [coeff_pencil_zero]; simp [k]
    · simp [coeff_pencil_succ, k]
  have := sum_pencil_mem h fun j => mk fun n => x (n + 1) j
  simp only [p] at this
  ext i; have := h.free _ this i
  rwa [← k, idem_mulVec, k] at this

variable [DecidableEq κ]

def padded : Matrix κ κ B := h.matrix X + diagonal (1 - e ·)

theorem padded_mulVec (r : κ → B) (i) : (padded h *ᵥ r) i = (h.matrix X *ᵥ r) i + (1 - e i) * r i := by simp [padded, add_mulVec, mulVec_diagonal]

theorem pencil_padded (g i) : pencil (padded h) g i = pencil (h.matrix X) g i + C (1 - e i) * g i := by
  ext (_ | n) <;> simp only [map_add, coeff_pencil_zero, coeff_pencil_succ, padded_mulVec, coeff_C_mul]; abel

theorem mulVec_idem (a) (r : κ → B) : (h.matrix a *ᵥ fun j => e j * r j) = h.matrix a *ᵥ r := by ext; simp [mulVec, dotProduct, ← mul_assoc, matrix_idem]

theorem mem_iff_pencil {f} : f ∈ K ↔ ∃ g, ∀ i, pencil (padded h) g i = C (h.rem 1 i) * f := by
  refine ⟨fun m => ⟨tails h (-f), fun i => ?_⟩, fun ⟨g, k⟩ => ?_⟩
  · have : C (1 - e i) * tails h (-f) i = 0 := by ext; simp [tails, sub_mul, h.idem_rem]
    rw [pencil_padded, this]; simp [pencil_tails, h.rem_eq_zero.2 m]
  · have := add_mem (RIdeal.mul_mem (h.sub_rem 1) f) (sum_pencil_mem h g)
    simp only [sub_mul, Finset.sum_mul, mul_assoc, ← k, pencil_padded] at this
    simpa [mul_add, ← mul_assoc, mul_sub, h.mul] using this

theorem eq_zero_of_pencil {g} (k : ∀ i, pencil (padded h) g i = 0) (i) : g i = 0 := by
  have s (n i) := (coeff_pencil_succ (padded h) g i n).symm
  have o (i) := (coeff_pencil_zero (padded h) g i).symm
  simp only [k, map_zero, sub_eq_zero, padded_mulVec] at s o
  have z (m) : (fun j => e j * coeff m (g j)) = 0 := orbit_eq_zero h (x := fun n j => e j * coeff (m + n) (g j)) fun n => funext fun i => by
    rw [← s (m + n) i]; simp [mulVec_idem, mul_add, idem_mulVec, ← mul_assoc, mul_sub, h.idem, add_assoc]
  have y (m j) : e j * coeff m (g j) = 0 := congrFun (z m) j
  have w (m) : (h.matrix X *ᵥ fun j => coeff m (g j)) = 0 := by rw [← mulVec_idem, z, mulVec_zero]
  simp only [w, sub_mul, y, Pi.zero_apply, zero_add, sub_zero, one_mul] at s o
  ext n; induction n with
  | zero => exact o i
  | succ n k => exact (s n i).trans k

theorem exists_padded_add (y : κ → B) : ∃ r a, ∀ i, (padded h *ᵥ r) i + h.rem 1 i * a = y i := by
  refine ⟨h.rem (tail 1 (∑ i, b i * C (y i))) + (y - fun j => e j * y j), coeff 0 (∑ i, b i * C (y i)), fun i => ?_⟩
  have := rem_tail h (∑ i, b i * C (y i)) 0 i
  rw [Series.tail_zero, rem_sum, ← sub_eq_iff_eq_add] at this
  rw [← this]
  simp only [padded_mulVec, mulVec_add (h.matrix X), mulVec_sub, mulVec_idem, Pi.add_apply, Pi.sub_apply, sub_mul, mul_add, mul_sub, h.idem_rem,
    ← mul_assoc, h.idem, one_mul, zero_add]
  abel

def generator (W : Matrix κ κ B) (γ : κ → B) : B⟦X⟧ := 1 - ∑ i, C (γ i) * mk fun n => (W ^ (n + 1) *ᵥ h.rem 1) i

theorem generator_spec {W : Matrix κ κ B} {γ : κ → B} (l : W * (padded h + vecMulVec (h.rem 1) γ) = 1) (r : (padded h + vecMulVec (h.rem 1) γ) * W = 1) :
    img (generator h W γ) = K ∧ Division (generator h W γ) e b := by
  set U := padded h + vecMulVec (h.rem 1) γ
  let w (i) : B⟦X⟧ := mk fun n => (W ^ (n + 1) *ᵥ h.rem 1) i
  have pen (g i) : pencil U g i = pencil (padded h) g i + C (h.rem 1 i) * ∑ j, C (γ j) * g j := by
    simp [U, pencil, add_mul, Finset.sum_add_distrib, vecMulVec_apply, Finset.mul_sum, mul_assoc, add_sub_right_comm]
  have one (i) : pencil U w i = C (h.rem 1 i) := by
    have (n : ℕ) : U *ᵥ W ^ (n + 1) *ᵥ h.rem 1 = W ^ n *ᵥ h.rem 1 := by rw [mulVec_mulVec, pow_succ', ← mul_assoc, r, one_mul]
    ext (_ | n) <;> simp only [coeff_pencil_zero, coeff_pencil_succ, w, coeff_mk, this] <;> simp
  have inj {g g'} (k : ∀ i, pencil U g i = pencil U g' i) : g = g' := by
    have c : Injective U.mulVec := fun x y k => by simpa [l] using congrArg W.mulVec k
    suffices ∀ n, (fun j => coeff n (g j)) = fun j => coeff n (g' j) by ext j n; exact congrFun (this n) j
    intro n; induction n with
    | zero => exact c (funext fun i => by rw [← coeff_pencil_zero, ← coeff_pencil_zero, k])
    | succ n s => exact c (funext fun i => by simpa [coeff_pencil_succ, congrFun s i] using congrArg (coeff (n + 1)) (k i))
  have gen (i) : pencil (padded h) w i = C (h.rem 1 i) * generator h W γ := by rw [generator, mul_sub, mul_one, eq_sub_iff_add_eq, ← pen w, one]
  have mul (q) : generator h W γ * q = q - ∑ j, C (γ j) * (w j * q) := by simp [generator, sub_mul, Finset.sum_mul, mul_assoc, w]
  have eq : img (generator h W γ) = K := by
    refine (img_le.2 ((mem_iff_pencil h).2 ⟨w, gen⟩)).antisymm fun f m => ?_
    obtain ⟨g, k⟩ := (mem_iff_pencil h).1 m
    have : (w · * (f + ∑ j, C (γ j) * g j)) = g := inj fun i => by rw [pencil_mul, one, pen, k, mul_add]
    exact mem_img.2 ⟨f + ∑ j, C (γ j) * g j, by simp [mul, congrFun this]⟩
  refine ⟨eq, by rwa [eq], fun {q} z => ?_⟩
  have := eq_zero_of_pencil h (g := (w · * q)) fun i => by rw [pencil_mul, gen, mul_assoc, z, mul_zero]
  simpa [mul, this] using z

end QuaternionForms.DiscSeries
