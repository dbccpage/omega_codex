import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.MatrixEquation
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.PoleLength

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open Fintype (card)

variable {α β γ A A' : Type} {m n k c c' v v' w w' u q : ℕ} {φ : ℤ → ℤ}

section
variable [Fintype β] [Fintype γ] {a b : Matrix α β Fld}

theorem rank_add_le (a b : Matrix α β Fld) : (a + b).rank ≤ a.rank + b.rank :=
  (Submodule.finrank_mono (Matrix.mulVecLin_add a b ▸ LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)

theorem rank_triangle (a b c : Matrix α β Fld) : (a - c).rank ≤ (a - b).rank + (b - c).rank := by simpa using rank_add_le (a - b) (b - c)

theorem rank_sum_le (s : Finset A) (a : A → Matrix α β Fld) : (∑ k ∈ s, a k).rank ≤ ∑ k ∈ s, (a k).rank := le_sum_of_subadditive Matrix.rank (by simp) rank_add_le s a

theorem rank_le_of_sum (π : β → γ) (f : α → γ → ℕ → Fld) (g : β → ℕ → Fld) (h : ∀ u v, a u v = ∑ k ∈ range m, f u (π v) k * g v k) : a.rank ≤ card γ * m := by
  classical
  convert (Matrix.rank_mul_le_left (.of fun u (p : γ × Fin m) => f u p.1 p.2) (.of fun p v => if π v = p.1 then g v p.2 else 0)).trans (Matrix.rank_le_card_width _)
  · ext; simp [h, Matrix.mul_apply, Fintype.sum_prod_type, sum_range]
  · simp

theorem rank_diagonal_le [Fintype α] [DecidableEq γ] (a : γ → Matrix α β Fld) : (Matrix.comp _ _ _ _ Fld (.diagonal a)).rank ≤ ∑ c, (a c).rank := by
  classical
  refine le_trans ?_ ((rank_sum_le univ fun c => (1 : Matrix (γ × α) (γ × α) Fld).submatrix id (c, ·) * a c * (1 : Matrix (γ × β) (γ × β) Fld).submatrix (c, ·) id).trans
    (sum_le_sum fun c _ => (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)))
  refine le_of_eq (congrArg _ ?_)
  ext ⟨c, u⟩ ⟨d, v⟩; obtain rfl | n := eq_or_ne c d <;> simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ite_and, *]

end

theorem subst_map {F : Type} [Semiring A] [Semiring A'] [FunLike F A A'] [RingHomClass F A A'] (f : F) (x : A) : (subst m x).map f = subst m (f x) := by
  ext; simp [subst]

theorem subst_of_lt [Semiring A] (x : A) {k l : Fin m} (h : l < k) : subst m x k l = 0 := by simp [subst, Nat.choose_eq_zero_of_lt h]

theorem subst_mem {S : Type} [Semiring A] [SetLike S A] [SubsemiringClass S A] {s : S} {x : A} (h : x ∈ s) (k l) : subst m x k l ∈ s := nsmul_mem (pow_mem h _) _

variable [CommRing A]

def ofCols (m n : ℕ) (p : ℕ → A[X]) : Matrix (Fin m) (Fin n) A := .of fun u v => (p v).coeff u

theorem ofCols_mul (T : A[X] →ₗ[A] A[X]) {p : ℕ → A[X]} (h : ∀ v < n, (p v).degree < k) :
    ofCols m k (fun v => T (X ^ v)) * ofCols k n p = ofCols m n fun v => T (p v) := by
  ext u v
  have := (sum_fin (fun k a => monomial k a) (by simp) (h v v.2)).trans (sum_monomial_eq _)
  conv_rhs => rw [ofCols, Matrix.of_apply, ← this]
  simp [ofCols, Matrix.mul_apply, ← smul_X_eq_monomial, mul_comm]

theorem subst_eq (x : A) : subst m x = ofCols m m fun v => taylor x (X ^ v) := by ext; simp [subst, ofCols, coeff_X_add_C_pow, mul_comm]

theorem subst_mul_ofCols (x : A) {p : ℕ → A[X]} (h : ∀ v < n, (p v).degree < m) : subst m x * ofCols m n p = ofCols m n fun v => taylor x (p v) := by
  rw [subst_eq, ofCols_mul _ h]

theorem subst_mul (x y : A) : subst m x * subst m y = subst m (x + y) := by
  rw [subst_eq y, subst_mul_ofCols _ fun v l => (degree_taylor ..).trans_lt ((degree_X_pow_le _).trans_lt (mod_cast l)), subst_eq]; simp only [taylor_taylor]

@[simp] theorem subst_zero : subst m (0 : A) = 1 := by ext; simp [subst_eq, ofCols, Matrix.one_apply, Fin.val_inj]

variable {f g h : Fld[X]}

theorem degree_mod_lt (o : f.Monic) (l : f.natDegree ≤ n) (g : Fld[X]) : (g %ₘ f).degree < n := (degree_modByMonic_lt _ o).trans_le (degree_le_of_natDegree_le l)

theorem mulMod_eq : mulMod n f g = ofCols n n fun v => g * X ^ v %ₘ f := rfl

theorem mulMod_mul_ofCols {p : ℕ → Fld[X]} (h : ∀ v < k, (p v).degree < n) : mulMod n f g * ofCols n k p = ofCols n k fun v => g * p v %ₘ f :=
  ofCols_mul (modByMonicHom f ∘ₗ .mulLeft Fld g) h

theorem mul_mod_mod (o : f.Monic) : g * (h %ₘ f) %ₘ f = g * h %ₘ f :=
  modByMonic_eq_of_dvd_sub o ⟨-g * (h /ₘ f), by rw [modByMonic_eq_sub_mul_div]; ring⟩

theorem mulMod_mul (o : f.Monic) (l : f.natDegree ≤ n) : mulMod n f g * mulMod n f h = mulMod n f (g * h) := by
  rw [mulMod_eq (g := h), mulMod_mul_ofCols fun _ _ => degree_mod_lt o l _]; simp only [mul_mod_mod o, mulMod_eq, mul_assoc]

@[simps] def mulModLin (n : ℕ) (f : Fld[X]) : Fld[X] →ₗ[Fld] Matrix (Fin n) (Fin n) Fld :=
  ⟨⟨mulMod n f, fun _ _ => by ext; simp [mulMod, add_mul, add_modByMonic]⟩, fun _ _ => by ext; simp [mulMod, smul_modByMonic]⟩

@[simp] theorem mulMod_zero : mulMod n f 0 = 0 := (mulModLin n f).map_zero

theorem mulMod_of_dvd (o : f.Monic) (d : f ∣ g) : mulMod n f g = 0 := by ext; simp [mulMod, (modByMonic_eq_zero_iff_dvd o).2 (d.mul_right _)]

theorem mulMod_taylor (o : f.Monic) (l : g.natDegree + f.natDegree ≤ n) (b : Fld) :
    mulMod n f (taylor (-b) g) = mulMod n f 1 * subst n (-b) * ofCols n n (g * X ^ ·) * (subst n b * mulMod n f 1) := by
  have d := degree_mod_lt o (le_add_self.trans l)
  have e (p) : (g * taylor b (p %ₘ f)).degree < n := (degree_mul_le ..).trans_lt <| lt_of_lt_of_le
    ((add_le_add_left degree_le_natDegree _).trans_lt (WithBot.add_lt_add_left (by simp) ((degree_taylor ..).trans_lt (degree_mod_lt o le_rfl p)))) (mod_cast l)
  nth_rw 3 [mulMod_eq]
  rw [subst_mul_ofCols _ fun _ _ => d _, mul_assoc, mul_assoc]
  erw [ofCols_mul (.mulLeft Fld g) fun _ _ => (degree_taylor ..).trans_lt (d _)]
  simp only [LinearMap.mulLeft_apply]
  rw [subst_mul_ofCols _ fun _ _ => e _, mulMod_mul_ofCols fun _ _ => (degree_taylor ..).trans_lt (e _)]
  simp [taylor_taylor, mul_mod_mod o, mulMod_eq]

def cut (n c : ℕ) : Matrix (Fin n) (Fin n) Fld := .diagonal fun u => if u < c then 1 else 0

def window (n c w : ℕ) : Matrix (Fin n) (Fin n) Fld := .diagonal fun u => if u / c = w then 1 else 0

theorem window_eq (p : 0 < c) : window n c w = cut n ((w + 1) * c) - cut n (w * c) := by
  simp only [window, cut, Matrix.diagonal_sub, ← Nat.div_lt_iff_lt_mul p]; congr 1; grind

@[simp] theorem cut_mul_cut : cut n c * cut n c' = cut n (min c c') := by simp only [cut, Matrix.diagonal_mul_diagonal]; congr 1; grind

theorem cut_of_le (l : n ≤ c) : cut n c = 1 := by simp [cut, (Fin.is_lt _).trans_le l]

theorem cut_mul {a : Matrix (Fin n) α Fld} (h : ∀ (u : Fin n) v, c ≤ u → a u v = 0) : cut n c * a = a := by ext u v; simpa [cut, eq_comm] using h u v

theorem cut_subst (b : Fld) : cut n c * (subst n b * cut n c) = subst n b * cut n c :=
  cut_mul fun u v l => by simpa [cut] using fun h : v < c => subst_of_lt b (h.trans_le l)

theorem mulMod_one (a : Fld) (l : c ≤ n) : mulMod n ((X - C a) ^ c) 1 = subst n (-a) * cut n c * subst n a := by
  have o := (monic_X_sub_C a).pow c
  suffices subst n a * mulMod n ((X - C a) ^ c) 1 = cut n c * subst n a by rw [mul_assoc, ← this, ← mul_assoc, subst_mul]; simp
  rw [mulMod_eq, subst_mul_ofCols _ fun _ _ => degree_mod_lt o (by simpa) _, subst_eq]
  ext u v; simp only [cut, ofCols, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h
  · simp [modByMonic_eq_sub_mul_div, coeff_X_pow_mul', h.not_ge]
  · simpa using coeff_eq_zero_of_degree_lt ((degree_taylor ..).trans_lt (degree_mod_lt o (by simpa using h) _))

def shiftedLagrangePoly (v c u : ℕ) (x : ℤ) : ℤ := if v ≤ u then lag c (u - v) (x - v) else 0

@[simp] theorem shiftedLagrangePoly_zero : shiftedLagrangePoly 0 = lag := by ext; simp [shiftedLagrangePoly]

theorem isDeg_shiftedLagrangePoly (v c u) : IsDeg c (shiftedLagrangePoly v c u) := by unfold shiftedLagrangePoly; split_ifs; exacts [(isDeg_lagrangeBasis ..).comp (· - v), .zero]

theorem shiftedLagrangePoly_eq_zero (h : u < v ∨ v + c ≤ u) (x) : shiftedLagrangePoly v c u x = 0 := ite_eq_right_iff.2 fun _ => lagrangeBasis_eq_zero_of_le (by omega) _

theorem shiftedLagrangePoly_of_mem {x : ℤ} (a : v ≤ x) (b : x < v + c) : shiftedLagrangePoly v c u x = if u = x then 1 else 0 := by
  rw [shiftedLagrangePoly, lagrangeBasis_of_nonneg_of_lt (by omega) (by omega)]; grind

theorem IsDeg.sum_shiftedLagrangePoly (h : IsDeg c φ) (l : v + c ≤ n) (x) : ∑ u : Fin n, (φ u * shiftedLagrangePoly v c u x : Fld) = φ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  norm_cast
  rw [← sum_range fun u => φ u * shiftedLagrangePoly v c u x, sum_range_add, sum_range_add,
    sum_eq_zero (s := range v) fun u m => by simp [shiftedLagrangePoly_eq_zero (.inl (mem_range.1 m))]]
  simpa [shiftedLagrangePoly, add_assoc, lagrangeBasis_eq_zero_of_le] using (h.comp (v + ·)).sum_mul_truncatedBinomialCoeff_lagrange (x - v)

theorem IsDeg.eq_sum (h : IsDeg (c + k) φ) (z : ∀ d < c, φ d = 0) (x) : (φ x : Fld) = ∑ d ∈ range k, (φ (c + d) * lag (c + k) (c + d) x : Fld) := by
  rw [← h.sum_mul_truncatedBinomialCoeff_lagrange x, sum_range_add, sum_eq_zero fun d m => by simp [z d (mem_range.1 m)]]; simp

def proj (m n v c : ℕ) : Matrix (Fin m) (Fin n) Fld := .of fun u l => shiftedLagrangePoly v c u l

def projAt (n : ℕ) (b : Fld) (v c : ℕ) := subst n (-b) * proj n n v c * subst n b

theorem cut_proj (l : v + c ≤ k) : cut m k * proj m n v c = proj m n v c := cut_mul fun u _ h => by simp [proj, shiftedLagrangePoly_eq_zero (.inr (l.trans h))]

theorem jet_proj (l : v + c ≤ n) : cut n c * subst n 1 * proj n n v c = cut n c * subst n 1 := by
  rw [mul_assoc]; ext u x; simp only [cut, Matrix.diagonal_mul]
  split_ifs with h; swap; · simp
  simpa [Matrix.mul_apply, subst, proj, Ring.choose_natCast] using ((IsDeg.choose u).mono h).sum_shiftedLagrangePoly l x

theorem projAt_zero (b : Fld) (l : c ≤ n) : projAt n (b - 1) 0 c = subst n (-b) * cut n c * subst n b := by
  have : subst n 1 * proj n n 0 c = cut n c * subst n 1 := by
    rw [← jet_proj (v := 0) (by simpa), ← cut_proj (zero_add c).le, ← mul_assoc, ← cut_subst]; simp only [mul_assoc]
  rw [projAt, show -(b - 1) = -b + 1 by ring, ← subst_mul, mul_assoc _ (subst n 1), this]; simp [mul_assoc, subst_mul]

theorem rank_proj_sub (l : v' ≤ v) : (proj m n v c - proj m n v' c).rank ≤ v - v' := by
  refine (rank_le_of_sum (fun _ : Fin n => ()) (fun (u : Fin m) _ d => (shiftedLagrangePoly v c u (v + ((c - (v - v') : ℕ) + d)) - shiftedLagrangePoly v' c u (v + ((c - (v - v') : ℕ) + d)) : ℤ))
    (fun x d => lag (c - (v - v') + (v - v')) (c - (v - v') + d) (x - v)) (m := v - v') fun u x => ?_).trans (by simp)
  simpa [proj] using ((((isDeg_shiftedLagrangePoly v c u).sub (isDeg_shiftedLagrangePoly v' c u)).comp (v + ·)).mono (le_tsub_add (a := v - v'))).eq_sum
    (fun d h => by rw [shiftedLagrangePoly_of_mem, shiftedLagrangePoly_of_mem, sub_self] <;> omega) (x - v)

def pad (m n : ℕ) : Matrix (Fin m) (Fin n) Fld := .of fun u v => if u.1 = v then 1 else 0

theorem mul_pad (l : n ≤ m) (a : Matrix α (Fin m) Fld) : a * pad m n = a.submatrix id (Fin.castLE l) := by
  ext u v; simpa [pad, Matrix.mul_apply] using Fintype.sum_eq_single (f := fun k => a u k * pad m n k v) (v.castLE l) fun k e => by simp [pad, show k.1 ≠ v from Fin.val_ne_iff.2 e]

theorem pad_mul (l : m ≤ n) (a : Matrix (Fin n) α Fld) : pad m n * a = a.submatrix (Fin.castLE l) id := by
  ext u v; simpa [pad, Matrix.mul_apply, eq_comm (a := u.1)] using congrFun₂ (mul_pad l a.transpose) v u

def into (n c w : ℕ) := proj n c (w * c) c

@[inherit_doc into] def outOf (n c w : ℕ) := proj c n 0 c * window n c w

theorem window_into : window n c w * into n c w' = if w = w' then into n c w' else 0 := by
  ext u l
  obtain rfl | h := eq_or_ne (u / c) w'
  · split_ifs with e <;> simp [window, eq_comm (b := w), e]
  · have : into n c w' u l = 0 := by simp [into, proj, shiftedLagrangePoly_eq_zero (u := u) (v := w' * c) (c := c) (by rw [Ne, Nat.div_eq_iff l.pos] at h; omega)]
    split_ifs <;> simp [window, this]

theorem outOf_into (l : (w' + 1) * c ≤ n) : outOf n c w * into n c w' = if w = w' then 1 else 0 := by
  rw [outOf, Matrix.mul_assoc, window_into]; split_ifs; swap; · simp
  ext u x
  simp [Matrix.mul_apply, proj, into, (isDeg_lagrangeBasis c u).sum_shiftedLagrangePoly (add_one_mul w' c ▸ l), lagrangeBasis_natCast, Matrix.one_apply, Fin.val_inj]

theorem into_outOf (p : 0 < c) : into n c w * outOf n c w = window n c w := by
  have : into n c w * proj c n 0 c = proj n n (w * c) c := Matrix.ext fun u x => (isDeg_shiftedLagrangePoly ..).sum_shiftedLagrangePoly (zero_add c).le _
  rw [outOf, ← Matrix.mul_assoc, this]; nth_rw 2 [← one_mul (window n c w)]
  ext u x; simp only [window, Matrix.mul_diagonal]
  split_ifs with h; swap; · simp
  rw [Nat.div_eq_iff p] at h
  rw [proj, Matrix.of_apply, shiftedLagrangePoly_of_mem (by omega) (by omega)]; simp [Matrix.one_apply, Fin.val_inj]

theorem sum_into_outOf : ∑ w ∈ range k, into n c w * outOf n c w = cut n (k * c) := by
  obtain rfl | p := c.eq_zero_or_pos; · simp [cut]
  simp only [into_outOf p, window_eq p, sum_range_sub fun w => cut n (w * c)]; simp [cut]

theorem pad_pad : pad n c * pad c n = cut n c := by
  ext u v
  refine (sum_range fun k => (if u.1 = k then (1 : Fld) else 0) * if k = v then 1 else 0).symm.trans ?_
  simp [cut, Matrix.diagonal_apply]; grind

theorem proj_pad (l : k ≤ n) : proj m n v c * pad n k = proj m k v c := mul_pad l _

theorem into_pad (l : c ≤ n) : into n c w * pad c n = proj n n (w * c) c * cut n c := by rw [into, ← proj_pad l, Matrix.mul_assoc, pad_pad]

theorem pad_outOf (l : c ≤ n) : pad n c * outOf n c w = proj n n 0 c * window n c w := by
  rw [outOf, ← Matrix.mul_assoc, ← cut_proj (m := n) (zero_add c).le, ← pad_pad, Matrix.mul_assoc _ (pad c n), pad_mul l]; rfl

theorem rank_cut_sub (l : v ≤ u) : (cut n u - cut n v).rank ≤ u - v := by
  classical
  rw [cut, cut, Matrix.diagonal_sub, Matrix.rank_diagonal, Fintype.card_subtype, ← Nat.card_Ico]
  exact card_le_card_of_injOn Fin.val (fun _ => by simp; grind) Fin.val_injective.injOn

variable [Above q]

variable (q) in
def intPolys : Subring Fld[X] := liftsRing (integralSubring₃ q).subtype

theorem mem_intPolys : f ∈ intPolys q ↔ ∀ n, f.coeff n ∈ integralSubring₃ q := by simp [intPolys, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]

theorem X_mem : X ∈ intPolys q := ⟨X, by simp⟩

theorem C_mem {a : Fld} (h : a ∈ integralSubring₃ q) : C a ∈ intPolys q := ⟨C ⟨a, h⟩, by simp⟩

namespace Integral

theorem cut : Integral q (cut n c) := fun _ _ => by simp [Frobenius.cut, Matrix.diagonal_apply, ite_mem]
theorem proj : Integral q (proj m n v c) := fun _ _ => intCast_mem ..
theorem pad : Integral q (pad m n) := fun _ _ => by simp [Frobenius.pad, ite_mem]
theorem outOf : Integral q (outOf n c w) := proj.mul fun _ _ => by simp [window, Matrix.diagonal_apply, ite_mem]

theorem mulMod (o : f.Monic) (h : f ∈ intPolys q) (k : g ∈ intPolys q) : Integral q (mulMod n f g) := fun u v => by
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro h k
  exact mem_intPolys.1 ⟨g * X ^ v.1 %ₘ f, by simp [map_modByMonic _ (monic_of_injective (f := (integralSubring₃ q).subtype) Subtype.val_injective o)]⟩ u

end Integral
end RankTwoForms.Integers.Frobenius
