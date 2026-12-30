import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.DivisionModuloPower

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open scoped Kronecker Matrix
open Fintype (card)

variable {α β γ : Type} {d q m n k w w' h r c θ : ℕ} {a : Fld}

theorem blow_mul_blow {A μ : Type} [Fintype β] [Fintype μ] [DecidableEq μ] (φ : A → Matrix μ μ Fld) (a : Matrix α β (Matrix μ μ Fld)) (b : Matrix β γ A) :
    blow id a * blow φ b = blow id (a * b.map φ) := (blow_mul (.id Fld _) a (b.map φ)).symm

def slot (m n w : ℕ) : Matrix (Fin m) (Fin n) Fld := .of fun u v => if u = w * n + v then 1 else 0

theorem slot_slot (l : (w' + 1) * n ≤ m) : (slot m n w)ᵀ * slot m n w' = if w = w' then 1 else 0 := by
  ext u v
  have b : w' * n + v < m := by rw [add_one_mul] at l; omega
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨_, b⟩ fun x e => by simp [slot, Fin.val_ne_iff.2 e]]
  split_ifs with e; · simp [slot, e, Matrix.one_apply, Fin.val_inj, eq_comm]
  simpa [slot] using fun _ => e (by have := u.2; have := v.2; apply le_antisymm <;> nlinarith)

theorem exists_tame [prime : Above q] (int : a ∈ integralSubring₃ q) (l : c + θ ≤ n) :
    ∃ G H, Tame q n G ∧ (X - C (C a)) ^ n = (q : Fld) ^ θ • G + (X - C a) ^ (q * c) • H := by
  obtain ⟨Z, t, e⟩ : ∃ Z, Tame q 1 Z ∧ X - C (C a) = (q : Fld) • Z + C ((X - C a) ^ q) := by
    have o : (q : Fld) / q ∈ integralSubring₃ q := by simp [cast_prime_ne]
    refine ⟨_, (Tame.zeta o).add (.C (neg_mem (fermat_mem o int))), ?_⟩
    rw [smul_add, smul_zeta, smul_C, fermat, ← smul_eq_C_mul, smul_neg, smul_inv_smul₀ cast_prime_ne]; simp; ring
  rw [e, add_pow]
  refine sum_induction _ (fun F => ∃ G H, Tame q n G ∧ F = (q : Fld) ^ θ • G + (X - C a) ^ (q * c) • H) ?_ ⟨0, 0, ⟨0, by simp⟩, by simp⟩ fun k m => ?_
  · rintro _ _ ⟨G, H, t, rfl⟩ ⟨G', H', t', rfl⟩; exact ⟨_, H + H', t.add t', by simp only [smul_add]; abel⟩
  obtain b | b := le_total θ k
  · refine ⟨_, 0, ((((t.pow k).mul (.C (K := 0) (pow_mem (pow_mem (sub_mem X_mem (C_mem int)) q) (n - k)))).smul
      (natCast_mem _ (n.choose k))).smul (pow_mem (natCast_mem _ q) (k - θ))).mono (mem_range_succ_iff.1 m), ?_⟩
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' b]; simp [Algebra.smul_def]; ring
  · obtain ⟨s, e⟩ := Nat.exists_eq_add_of_le (show c ≤ n - k by omega)
    exact ⟨0, ((q : Fld) • Z) ^ k * C ((X - C a) ^ q) ^ s * (n.choose k : Fld[X][X]), ⟨0, by simp⟩, by rw [e, smul_zero, smul_eq_C_mul, pow_mul, C_pow (n := c)]; ring⟩

namespace Band
variable (B : Band) (R : Room (q * B.e) d)

def tens (A : Matrix α β Fld) (T : Matrix (Fin d) (Fin d) Fld) := A ⊗ₖ (1 : Matrix (Fin B.e) (Fin B.e) Fld) ⊗ₖ ((1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ T)

variable {S T S' : Matrix (Fin d) (Fin d) Fld}

@[simp] theorem tens_mul [Fintype β] (A : Matrix α β Fld) (A' : Matrix β γ Fld) : B.tens A S * B.tens A' T = B.tens (A * A') (S * T) := by
  simp only [tens, ← Matrix.mul_kronecker_mul, one_mul]

@[simp] theorem tens_mul_assoc {δ : Type} [Fintype β] [Fintype γ] (A : Matrix α β Fld) (A' : Matrix β γ Fld) (U : Matrix ((γ × Fin B.e) × Two d) δ Fld) :
    B.tens A S * (B.tens A' T * U) = B.tens (A * A') (S * T) * U := by rw [← Matrix.mul_assoc, tens_mul]

theorem tens_one [DecidableEq α] : B.tens (d := d) (1 : Matrix α α Fld) 1 = 1 := by simp [tens]

theorem cut_one_sub (l : c ≤ h) : B.tens (d := d) (cut m h) 1 * ((1 - B.tens (d := d) (subst m (-a) * cut m c * subst m a) 1) * B.tens (d := d) (cut m h) 1) =
    B.tens (d := d) (subst m (-a) * (1 - cut m c)) 1 * B.tens (d := d) (subst m a * cut m h) 1 := by
  have s (A : Matrix (Fin m) (Fin m) Fld) : 1 - B.tens (d := d) A 1 = B.tens (1 - A) 1 := by rw [← B.tens_one]; ext; simp only [tens, Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]
  have : cut m h * subst m (-a) * cut m c = subst m (-a) * cut m c := by rw [mul_assoc, ← cut_subst, ← mul_assoc, cut_mul_cut, min_eq_right l]
  simp only [s, tens_mul]; simp [sub_mul, mul_sub, ← mul_assoc, this, subst_mul]

theorem diagonal_tens [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α β Fld) (f : α × Fin B.e → Matrix (Fin d) (Fin d) Fld)
    (g : β × Fin B.e → Matrix (Fin d) (Fin d) Fld) : Matrix.comp _ _ _ _ Fld (.diagonal fun u => (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ f u) * B.tens (d := d) A 1 *
      Matrix.comp _ _ _ _ Fld (.diagonal fun u => (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ g u) =
      blow id (.of fun u v => (A ⊗ₖ 1) u v • (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ (f u * g v)) := by
  change blow (NonUnitalAlgHom.id Fld _) (.diagonal fun u => (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ f u) *
    blow (NonUnitalAlgHom.id Fld _) (.of fun u v => (A ⊗ₖ (1 : Matrix (Fin B.e) (Fin B.e) Fld)) u v • (1 ⊗ₖ 1 : Matrix (Two d) (Two d) Fld)) *
    blow (NonUnitalAlgHom.id Fld _) (.diagonal fun u => (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ g u) = _
  rw [← blow_mul, ← blow_mul]; exact congrArg _ (Matrix.ext fun _ _ => by simp [← Matrix.mul_kronecker_mul])

theorem blow_mul_tens [Fintype β] {A : Type} (φ : A → Matrix (Two d) (Two d) Fld) (U : Matrix α (β × Fin B.e) A) (V : Matrix β γ Fld) :
    blow φ U * B.tens V T = blow id (.of fun u v => ∑ x, V x v.1 • (φ (U u (x, v.2)) * 1 ⊗ₖ T)) := by
  rw [tens]; generalize (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ T = T
  ext; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, mul_sum, mul_left_comm]

def core (F : β → Fld[X][X]) := blow R.hom (.of fun (u : Fin B.n × Fin B.e) (v : β × Fin B.e) => B.res q u.1 (F v.1) u.2 v.2)

def inner (d q : ℕ) := cut d (q * (B.L - 6 * B.e)) * (1 - cut d (q * B.e))

def flip (m k : ℕ) [Fintype β] [DecidableEq β] (F : β → Fld[X][X]) :=
  ∑ w ∈ range k, B.tens (d := d) (slot m B.n w) 1 * (B.core R F * B.tens (1 : Matrix β β Fld) (B.inner d q * (pad d (q * B.n) * outOf d (q * B.n) w)))

def backCore (m : ℕ) := blow id (.of fun (u : Fin m × Fin B.e) (v : Fin B.n × Fin B.e) =>
  if u.2 = v.2 then (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ backLine d q B.e (B.L - 6 * B.e) R.k u.1 v.1 else 0)

def back (m k : ℕ) :=
  ∑ w ∈ range k, B.tens (1 : Matrix (Fin m) (Fin m) Fld) (into d (q * B.n) w * pad (q * B.n) d) * B.backCore R m * B.tens (d := d) (slot m B.n w)ᵀ 1

def innerDegreeSum (d q k : ℕ) := ∑ w ∈ range k, into d (q * B.n) w * pad (q * B.n) d * B.inner d q * (pad d (q * B.n) * outOf d (q * B.n) w)

theorem rank_innerDegreeSum (l : q * B.n ≤ d) (le : k * (q * B.n) ≤ d) : (1 - B.innerDegreeSum d q k).rank ≤ d - k * (q * B.n) + k * (q * (B.γ + 8 * B.e)) := by
  grw [rank_triangle _ (cut d (k * (q * B.n))), ← cut_of_le le_rfl, rank_cut_sub le, ← sum_into_outOf, innerDegreeSum, ← sum_sub_distrib, rank_sum_le,
    sum_le_card_nsmul _ _ (q * (B.γ + 8 * B.e)) fun w _ => ?_]; · simp
  have p : pad (q * B.n) d * pad d (q * B.n) = 1 := by rw [mul_pad l]; ext; simp [pad, Matrix.one_apply, Fin.val_inj]
  have : into d (q * B.n) w * outOf d (q * B.n) w = into d (q * B.n) w * pad (q * B.n) d * cut d (q * B.n) * (pad d (q * B.n) * outOf d (q * B.n) w) := by
    simp [← pad_pad, Matrix.mul_assoc, ← Matrix.mul_assoc (pad (q * B.n) d), p]
  grw [this, ← sub_mul, ← mul_sub, Matrix.rank_mul_le_left, Matrix.rank_mul_le_right, inner, mul_one_sub, ← sub_add, rank_add_le,
    rank_cut_sub (by rw [n_eq]; gcongr; omega), Matrix.rank_mul_le_right, ← pad_pad, Matrix.rank_mul_le_left, Matrix.rank_le_width, ← Nat.mul_sub, ← mul_add]
  gcongr q * ?_; rw [n_eq]; omega

def Fits (q h r : ℕ) : Prop := ∀ v < h, ∀ i j' j s' s, (rem B.n (B.eqn q) i v j' j s' s).natDegree + q * (B.L - 6 * B.e) ≤ r

abbrev monomials (m : ℕ) (v : Fin m) : Fld[X][X] := X ^ v.1

theorem flip_congr {R' : Room (q * B.e) d} (e : R.k = R'.k) (deg : B.Fits q h r)
    (same : ∀ g : Fld[X], g.natDegree + q * (B.L - 6 * B.e) ≤ r → S * R.line g * cut d (q * (B.L - 6 * B.e)) = S' * R'.line g * cut d (q * (B.L - 6 * B.e))) :
    B.tens 1 S * B.flip R m k (monomials m) * B.tens (cut m h) 1 = B.tens 1 S' * B.flip R' m k (monomials m) * B.tens (cut m h) 1 := by
  let U (S : Matrix (Fin d) (Fin d) Fld) (R : Room (q * B.e) d) : Matrix ((Fin B.n × Fin B.e) × Two d) ((Fin m × Fin B.e) × Two d) Fld :=
    B.tens (1 : Matrix (Fin B.n) (Fin B.n) Fld) S * B.core (q := q) (d := d) R (monomials m) *
    B.tens (1 : Matrix (Fin m) (Fin m) Fld) (cut d (q * (B.L - 6 * B.e))) * B.tens (d := d) (cut m h) 1
  have a (S R) : B.tens 1 S * B.flip R m k (monomials m) * B.tens (cut m h) 1 = ∑ w ∈ range k,
      B.tens (d := d) (slot m B.n w) 1 * U S R * B.tens (1 : Matrix (Fin m) (Fin m) Fld) ((1 - cut d (q * B.e)) * (pad d (q * B.n) * outOf d (q * B.n) w)) := by
    simp [flip, U, inner, mul_sum, sum_mul, Matrix.mul_assoc]
  suffices U S R = U S' R' by rw [a, a, this]
  simp only [U, tens.eq_1 B 1, Matrix.one_kronecker_one, core, mul_blow_mul, blow_mul_tens]
  congr 2; funext u v; refine sum_congr rfl fun x _ => ?_
  by_cases l : x < h; swap; · simp [cut, Matrix.diagonal_apply, l]
  rw [R.hom_congr e fun _ _ => same _ (by simpa using deg x l ..)]

variable [prime : Above q] {R}

theorem integral_tens {A : Matrix α β Fld} (h : Integral q A) (k : Integral q T) : Integral q (B.tens A T) :=
  (h.kronecker (Integral.one (α := Fin B.e))).kronecker ((Integral.one (α := Fin d)).kronecker k)

theorem integral_slot : Integral q (slot m n w) := fun _ _ => by simp [slot, ite_mem]

theorem integral_inner [DecidableEq β] : Integral q (B.tens (1 : Matrix β β Fld) (B.inner d q * (pad d c * outOf d c w))) :=
  B.integral_tens .one (.mul (.mul .cut (.sub .one .cut)) (.mul .pad .outOf))

theorem integral_flip (g : R.Good q) : Integral q (B.flip R m k (monomials m)) := .sum fun _ _ =>
  (B.integral_tens integral_slot .one).mul (.mul (fun _ _ => g.hom (by simpa using! B.rem_mem _ _ _ _) _ _) B.integral_inner)

theorem integral_back : Integral q (B.back R m k) := .sum fun _ _ => ((B.integral_tens .one (.mul .proj .pad)).mul fun u v => by
  by_cases u.1.2 = v.1.2 <;> simp [backCore, backLine, Matrix.one_apply, ite_mem, *]).mul (B.integral_tens (fun _ _ => integral_slot _ _) .one)

theorem back_flip (hb : R.b = 0) (hf : R.f = X ^ r) (thin : 6 * B.e ≤ B.L) (big : B.L + h ≤ B.e * R.k) (le : k * B.n ≤ m) (deg : B.Fits q h r) :
    Integral q <| ((q : Fld) ^ B.e)⁻¹ •
      ((1 ⊗ₖ (cut d (R.k * (q * B.e)) ⊗ₖ (B.innerDegreeSum d q k)) - B.back R m k * B.flip R m k (monomials m)) * B.tens (cut m h) 1) := by
  let U := ((1 : Matrix (Fin m × Fin B.e) (Fin m × Fin B.e) Fld) ⊗ₖ R.hom 1 - B.backCore R m * B.core R (monomials m)) * B.tens (cut m h) (B.inner d q)
  have fit : r ≤ d := by simpa [hf] using R.degree
  have int : Integral q (((q : Fld) ^ B.e)⁻¹ • U) := by
    have : (1 : Matrix (Fin m × Fin B.e) _ Fld) ⊗ₖ R.hom 1 - B.backCore R m * B.core R (monomials m) = blow id (.of fun u v : Fin m × Fin B.e =>
        (if u.1.1 = v.1 ∧ u.2 = v.2 then 1 else 0 : Fld) • R.hom 1 -
          ∑ i ∈ range B.n, 1 ⊗ₖ backLine d q B.e (B.L - 6 * B.e) R.k u.1 i * R.hom (rem B.n (B.eqn q) i v.1 u.2 v.2)) := by
      rw [backCore, core, blow_mul_blow]
      ext u v; simp only [Matrix.sub_apply, blow_apply, id, Matrix.of_apply]; congr 1
      · simp [Matrix.one_apply, Prod.ext_iff, Fin.val_inj, -ite_smul]
      · simp [Matrix.mul_apply (i := u.1), Fintype.sum_prod_type, sum_range]
    intro u v
    simp only [U, this, blow_mul_tens, Matrix.smul_apply, blow_apply, id, Matrix.of_apply]
    rw [Fintype.sum_eq_single v.1.1 fun _ n => by simp [cut, n], cut, Matrix.diagonal_apply_eq]
    split; swap; · simp
    rw [one_smul]; exact B.back_hom (by omega) (by omega) fit (deg _ ‹_›) hb hf _ _ _ _
  convert Integral.sum (s := range k) fun w _ => ((B.integral_tens .one (.mul (b := pad (q * B.n) d) (.proj (v := w * (q * B.n)) (c := q * B.n)) .pad)).mul int).mul
    (B.integral_tens .one (.mul (b := outOf d (q * B.n) w) .pad .outOf))
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sum, U, sub_mul, mul_sub, sum_sub_distrib]; congr 2
  · obtain rfl | p := h.eq_zero_or_pos; · simp [cut, tens]
    obtain z | z := B.e.eq_zero_or_pos; · ext u; exact absurd u.1.2.pos (by omega)
    have l := deg 0 p 0 ⟨0, z⟩ ⟨0, z⟩ ⟨0, Nat.mul_pos prime.1.pos z⟩ ⟨0, Nat.mul_pos prime.1.pos z⟩
    have : R.line 1 * B.inner d q = B.inner d q := by
      have := mulMod_one 0 fit
      simp only [map_zero, sub_zero] at this
      simp [Room.line, hf, this, inner, ← mul_assoc, min_eq_right (le_add_self.trans l)]
    erw [R.hom_scalar 1]
    simp only [tens, ← Matrix.mul_kronecker_mul, this, one_mul, mul_one]
    ext; simp only [innerDegreeSum, into, Matrix.kroneckerMap_apply, Matrix.sum_apply, mul_sum]
  · rw [back, flip, sum_mul_sum, sum_mul]; refine sum_congr rfl fun w a => ?_
    have s {w'} (b : w' ∈ range k) := slot_slot (w := w) ((Nat.mul_le_mul_right _ (mem_range.1 b)).trans le)
    rw [sum_eq_single_of_mem w a fun w' b n => by rw [Matrix.mul_assoc, tens_mul_assoc, s b, ite_eq_right n.symm]; simp [tens]]
    simp [Matrix.mul_assoc, s a, into, tens_one]

theorem poles_flip (int : a ∈ integralSubring₃ q) (hb : R.b = 0) (hf : R.f = (X - C a) ^ r) (le : r ≤ q * c) :
    ∃ U, B.flip R m k (monomials m) * B.tens (subst m (-a) * (1 - cut m (c + θ))) 1 = (q : Fld) ^ θ • U ∧ Integral q ((q : Fld) ^ m • U) ∧
      Poles q U (k * (card (Fin B.e × Two d) * (B.n * B.n + (m + 1) * B.loss))) := by
  have g : R.Good q := ⟨hb ▸ zero_mem _, hf ▸ pow_mem (sub_mem X_mem (C_mem int)) _⟩
  have ex (v : Fin m) : ∃ G H, Tame q m G ∧ ∑ x, (subst m (-a) * (1 - cut m (c + θ))) x v • monomials m x = (q : Fld) ^ θ • G + (X - C a) ^ (q * c) • H := by
    simp only [cut, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.mul_diagonal]
    split; · exact ⟨0, 0, ⟨0, by simp⟩, by simp⟩
    obtain ⟨G, H, t, e⟩ := exists_tame int (not_lt.1 ‹_›)
    refine ⟨G, H, t.mono v.2.le, .trans ?_ e⟩
    rw [sub_eq_add_neg X, add_pow, sum_subset (range_mono v.2) fun k _ h => by simp [Nat.choose_eq_zero_of_lt (by simpa using h : v < k)], sum_range]
    exact sum_congr rfl fun _ _ => by simp [subst, Algebra.smul_def, monomials]; ring
  choose G H t e using ex
  have key : B.core R (monomials m) * B.tens (d := d) (subst m (-a) * (1 - cut m (c + θ))) 1 = (q : Fld) ^ θ • B.core R G := by
    have z (b) : R.hom ((X - C a) ^ (q * c) • b) = 0 := by
      rw [Matrix.smul_eq_diagonal_mul, map_mul, R.hom_scalar, Room.line, mulMod_of_dvd R.monic (by simpa [hb, hf] using pow_dvd_pow _ le)]; simp
    rw [core, blow_mul_tens]; ext u v
    simpa [core, z, Matrix.sum_apply] using congrArg (fun F => R.hom (B.res q u.1.1 F u.1.2 v.1.2) u.2 v.2) (e v.1.1)
  refine ⟨B.flip R m k G, ?_, ?_, ?_⟩
  · simp only [flip, sum_mul, smul_sum]; refine sum_congr rfl fun _ _ => ?_
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← key]; simp [Matrix.mul_assoc]
  · rw [flip, smul_sum]; refine .sum fun _ _ => ?_
    rw [← Matrix.mul_smul, ← Matrix.smul_mul]
    exact (B.integral_tens integral_slot .one).mul (.mul (fun u => B.integral_mat g (F := .of fun _ : Unit => G) (fun _ => t) ((((), u.1.1), u.1.2), u.2)) B.integral_inner)
  · nth_rw 2 [← card_range k]
    exact .sum fun _ _ => (((B.poles_mat g (F := .of fun _ : Unit => G) (K := m) fun _ v => (t v).mono le_self_add).submatrix
      fun u : (Fin B.n × Fin B.e) × Two d => ((((), u.1.1), u.1.2), u.2)).mono (one_mul _).le |>.mul_right B.integral_inner).mul_left (B.integral_tens integral_slot .one)

end Band
end RankTwoForms.Integers.Frobenius
