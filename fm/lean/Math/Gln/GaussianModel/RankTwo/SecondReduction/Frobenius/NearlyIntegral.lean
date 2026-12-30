import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.FrobeniusLift

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open Fintype (card)

variable {d q K K' : ℕ} [prime : Above q] {F G : Fld[X][X]} {t : Fld}

variable (q) in
def Tame (K : ℕ) (F : Fld[X][X]) : Prop := ∃ G : (intPolys q)[X], G.natDegree ≤ K ∧ G.eval₂ (C.comp (intPolys q).subtype) (zeta q q) = F

theorem cast_prime_ne : (q : Fld) ≠ 0 := mod_cast prime.1.ne_zero

theorem smul_zeta : (q : Fld) • zeta q q = X - C (X ^ q) := smul_inv_smul₀ cast_prime_ne _

namespace Tame

theorem mono : Tame q K F → K ≤ K' → Tame q K' F | ⟨G, d, e⟩, l => ⟨G, d.trans l, e⟩
theorem C {g} (h : g ∈ intPolys q) : Tame q K (C g) := ⟨.C ⟨g, h⟩, by simp⟩
theorem add : Tame q K F → Tame q K G → Tame q K (F + G) | ⟨F, d, e⟩, ⟨G, d', e'⟩ => ⟨F + G, natDegree_add_le_of_degree_le d d', by simp [e, e']⟩
theorem mul : Tame q K F → Tame q K' G → Tame q (K + K') (F * G) | ⟨F, d, e⟩, ⟨G, d', e'⟩ => ⟨F * G, natDegree_mul_le_of_le d d', by simp [e, e']⟩
theorem pow (s : ℕ) : Tame q 1 F → Tame q s (F ^ s) | ⟨F, d, e⟩ => ⟨F ^ s, (natDegree_pow_le_of_le s d).trans (mul_one s).le, by rw [eval₂_pow, e]⟩
theorem smul (h : Tame q K F) (m : t ∈ integralSubring₃ q) : Tame q K (t • F) := by simpa [Algebra.smul_def] using (C (K := 0) (C_mem m)).mul h

theorem zeta (h : q / t ∈ integralSubring₃ q) : Tame q 1 (zeta q t) := by
  convert smul (K := 1) ⟨X, natDegree_X_le, eval₂_X ..⟩ h
  rw [div_eq_inv_mul, mul_smul, smul_zeta]; rfl

theorem X : Tame q 1 X := by
  simpa [smul_zeta] using (smul (K := 1) ⟨.X, natDegree_X_le, eval₂_X ..⟩ (natCast_mem (integralSubring₃ q) q)).add (C (pow_mem X_mem q))

theorem subst (h : Tame q 1 F) {m} (k l) : Tame q m (subst m F k l) := by
  rw [Frobenius.subst, Matrix.of_apply, ← Nat.cast_smul_eq_nsmul Fld]; exact ((h.pow _).smul (natCast_mem ..)).mono (by omega)

end Tame

theorem Poles.submatrix {α β γ : Type} [Fintype α] {a : Matrix α β Fld} (h : Poles q a K) (e : γ → α) : Poles q (a.submatrix e id) K := by
  classical
  rw [show a.submatrix e id = (1 : Matrix α α Fld).submatrix e id * a by ext; simp [Matrix.mul_apply, Matrix.one_apply]]
  exact h.mul_left fun u v => Integral.one (e u) v

theorem Poles.mono {α β : Type} {a : Matrix α β Fld} : Poles q a K → K ≤ K' → Poles q a K' | ⟨Λ, e, m⟩, l => ⟨Λ, ⟨e.1, e.2.trans (pow_dvd_pow _ l)⟩, m⟩

theorem fermat_mem {a : Fld} (h : q / t ∈ integralSubring₃ q) (k : a ∈ integralSubring₃ q) : fermat q t a ∈ intPolys q := by
  obtain ⟨z, m, e⟩ : ∃ z ∈ integralSubring₃ q, a - a ^ q = q * z := by
    obtain ⟨n, y, m, e⟩ := exists_nat_add k 1
    obtain ⟨x, hx⟩ : (q : ℤ) ∣ n ^ q - n := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp)
    obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (⟨a, k⟩ : integralSubring₃ q) n q
    replace hw := congrArg Subtype.val hw; replace hx := congrArg (Int.cast : ℤ → Fld) hx; push_cast at hw hx
    exact ⟨y - y * w - x, sub_mem (sub_mem m (mul_mem m w.2)) (intCast_mem ..), by linear_combination (1 - w.1) * e - hw - hx⟩
  obtain ⟨u, p⟩ := exists_sub_pow prime.1 (⟨X, X_mem⟩ : intPolys q) ⟨_, C_mem k⟩
  replace p := congrArg Subtype.val p; replace e := congrArg C e
  convert mul_mem (C_mem h) (sub_mem (C_mem m) u.2)
  rw [C_mul, C_sub, C_pow, map_natCast] at e; push_cast at p
  rw [fermat, div_eq_mul_inv, C_mul, map_natCast]; linear_combination C t⁻¹ * (e - p)

theorem map_mem_intPolys (g : ℤ[X]) : g.map (Int.castRingHom Fld) ∈ intPolys q := by simp [mem_intPolys]

namespace Band
variable (B : Band) {R : Room (q * B.e) d}

variable (q) in
def intBlocks : Subring (B.Block q) := (intPolys q).matrix.matrix

theorem smul_mem_intBlocks {g : Fld[X]} {b} (h : g ∈ intPolys q) (k : b ∈ B.intBlocks q) : g • b ∈ B.intBlocks q := fun _ _ _ _ => (intPolys q).mul_mem h (k _ _ _ _)

theorem rem_mem (i k) : rem B.n (B.eqn q) i k ∈ B.intBlocks q := rem_graded (P := fun _ b => b ∈ B.intBlocks q) _ _ _ (fun _ => zero_mem _)
  (fun _ _ _ => add_mem) (one_mem _) (fun _ _ _ _ h => mul_mem h fun _ _ _ _ => map_mem_intPolys _) k

theorem res_mem (i s) : B.res q i ((X - C (X ^ q)) ^ s) ∈ B.intBlocks q := Subring.sum_mem _ fun k _ => B.smul_mem_intBlocks (by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]; exact mul_mem (pow_mem (neg_mem (pow_mem X_mem _)) _) (natCast_mem ..)) (B.rem_mem i k)

def loss := B.γ + 5 * B.e + 2

theorem taylor_mem (k : ℕ) : (q ^ (B.loss + k) / q ^ B.n : Fld) • (((X ^ q : Fld[X]) ^ (B.n - k) * B.n.choose k) • 1 -
    ∑ I ∈ range B.n, ((X ^ q : Fld[X]) ^ (I - k) * I.choose k) • B.eqn q I) ∈ B.intBlocks q := by
  obtain l | l := le_or_gt B.n (B.loss + k)
  · rw [div_eq_mul_inv, ← pow_sub₀ _ cast_prime_ne l, ← algebraMap_smul Fld[X]]
    have y (I : ℕ) : (X ^ q : Fld[X]) ^ (I - k) * I.choose k ∈ intPolys q := mul_mem (pow_mem (pow_mem X_mem _) _) (natCast_mem ..)
    exact B.smul_mem_intBlocks (C_mem (pow_mem (natCast_mem ..) _)) (sub_mem (B.smul_mem_intBlocks (y _) (one_mem _))
      (Subring.sum_mem _ fun _ _ => B.smul_mem_intBlocks (y _) fun _ _ _ _ => map_mem_intPolys _))
  obtain ⟨θ, e⟩ := Nat.exists_eq_add_of_le l.le
  intro j' j l' l
  obtain ⟨G, g⟩ := B.dvd_tail (θ := θ) (c' := 1) prime.1 (.choose k) ((IsDeg.const 1).mono (by simpa using prime.1.one_le)) (by rw [n_eq, loss] at e; omega) j' j l' l
  have y (I : ℕ) : (monomial (q * I) (Ring.choose (I : ℤ) k * 1)).map (Int.castRingHom Fld) = X ^ (q * k) * ((X ^ q) ^ (I - k) * (I.choose k : Fld[X])) := by
    obtain a | a := lt_or_ge I k; · simp [Ring.choose_natCast, Nat.choose_eq_zero_of_lt a]
    obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Ring.choose_natCast]; simp [← C_mul_X_pow_eq_monomial]; ring
  refine mem_intPolys.2 fun u => ?_
  replace g := congrArg (fun g => (g.map (Int.castRingHom Fld)).coeff (u + q * k)) g
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, y, mul_assoc (X ^ (q * k)), ← mul_sum, ← mul_sub, coeff_X_pow_mul, map_C, coeff_C_mul] at g
  rw [show Polynomial.map _ ((1 : Matrix (Fin B.e) (Fin B.e) (B.Coef q ℤ[X])) j' j l' l) = (1 : B.Block q) j' j l' l from
    congrArg (· j' j l' l) (mapRingHom (Int.castRingHom Fld)).mapMatrix.mapMatrix.map_one] at g
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, coeff_smul, smul_eq_mul, eqn_apply, g]
  convert intCast_mem (integralSubring₃ q) (G.coeff (u + q * k))
  have := cast_prime_ne (q := q)
  simp [e, pow_add]; field_simp

theorem col_eq {α : Type} {s : Finset α} {G : α → Fld[X][X]} {b : α → B.Block q} (h : ∀ i, B.res q i F = ∑ k ∈ s, B.res q i (G k) * b k) :
    B.col R F = ∑ k ∈ s, B.col R (G k) * blowHom _ R.hom (b k) := by
  ext; simp only [col, Matrix.of_apply, h, map_sum, map_mul, Matrix.sum_apply]; rfl

theorem col_smul : B.col R (t • F) = t • B.col R F := by ext; simp [col, -blowHom_apply]

theorem integral_hom (g : R.Good q) {b} (h : b ∈ B.intBlocks q) : Integral q (blowHom _ R.hom b) := fun _ _ => g.hom (h _ _) _ _

theorem col_tame (g : R.Good q) (h : Tame q K F) : ∃ b : ℕ → Matrix _ _ Fld, (∀ k, Integral q (b k)) ∧
    B.col R F = ∑ k ∈ range (K + 1), B.col R (zeta q q ^ k) * (b k : Matrix (Fin B.e × Two d) (Fin B.e × Two d) Fld) := by
  obtain ⟨G, l, rfl⟩ := h
  refine ⟨_, fun k => B.integral_hom g (B.smul_mem_intBlocks (G.coeff k).2 (one_mem _)), B.col_eq fun i => ?_⟩
  simp [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le l), ← smul_eq_C_mul]

theorem integral_col (g : R.Good q) (h : Tame q K F) : Integral q ((q : Fld) ^ K • B.col R F) := by
  obtain ⟨b, i, e⟩ := B.col_tame g h
  rw [e, smul_sum]
  refine .sum fun k m => ?_
  rw [← Matrix.smul_mul, ← Nat.sub_add_cancel (mem_range_succ_iff.1 m), pow_add, mul_smul, ← col_smul (t := q ^ k), ← _root_.smul_pow, smul_zeta]
  exact .mul (.smul (fun _ _ => B.integral_hom g (B.res_mem _ k) _ _) (pow_mem (natCast_mem ..) _)) (i k)

theorem exists_lattice (g : R.Good q) (K : ℕ) :
    ∃ Λ, Exceeds q Λ (card (Fin B.e × Two d) * (B.n * B.n + (K + 1) * B.loss)) ∧ ∀ F, Tame q (K + B.n) F → B.col R F ∈ cols Λ := by
  obtain ⟨Λ, e, m⟩ := exists_exceeds (q := q) (fun k => B.col R (zeta q q ^ k)) (fun k => if k < B.n then B.n else B.loss) (fun k Λ le ih => by
    split_ifs with l; · exact (B.integral_col g (((Tame.zeta (by simp [cast_prime_ne])).pow k).mono l.le)).mem_cols le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
    convert AddSubgroup.sum_mem (cols Λ) (t := range B.n) fun I m => (B.integral_hom g (neg_mem (B.taylor_mem I))).mul_mem_cols le (ih (k + I) (by simpa using m))
    rw [← col_smul]
    refine B.col_eq fun i => ?_
    have := congrArg ((q ^ B.loss / q ^ B.n : Fld) • ·) (res_taylor B.n (B.eqn q) i (zeta q q ^ k) (X ^ q))
    simp only [← smul_zeta, _root_.smul_pow, mul_smul_comm ((q : Fld) ^ _), LinearMap.map_smul_of_tower, smul_mul_assoc, smul_neg, smul_sum, smul_smul, ← pow_add] at this
    rw [div_mul_cancel₀ _ (pow_ne_zero _ cast_prime_ne)] at this
    simp only [LinearMap.map_smul_of_tower, this, mul_neg, sum_neg_distrib, mul_smul_comm, div_mul_eq_mul_div, ← pow_add]) (B.n + (K + 1))
  refine ⟨Λ, ?_, fun F h => ?_⟩
  · convert e; rw [sum_range_add, sum_ite_of_true (by simp)]; simp
  obtain ⟨b, i, k⟩ := B.col_tame g h
  exact k ▸ AddSubgroup.sum_mem _ fun k l => (i k).mul_mem_cols e.le (m k (by have := mem_range.1 l; omega))

theorem poles_mat {α β : Type} [Fintype α] (g : R.Good q) {F : Matrix α β Fld[X][X]} (h : ∀ u v, Tame q (K + B.n) (F u v)) :
    Poles q (blow R.hom (B.mat q F)) (card α * (card (Fin B.e × Two d) * (B.n * B.n + (K + 1) * B.loss))) := by
  classical
  obtain ⟨Λ, e, m⟩ := B.exists_lattice g K
  exact (Poles.of_rows (a := .of fun (u : α × _) (v : (β × _) × _) => B.col R (F u.1 v.1.1) u.2 (v.1.2, v.2)) fun c => ⟨Λ, e, fun v => m _ (h c v.1.1) _⟩).submatrix
    fun u : ((α × _) × _) × _ => (u.1.1.1, u.1.1.2, u.1.2, u.2)

theorem integral_mat {α β : Type} (g : R.Good q) {F : Matrix α β Fld[X][X]} (h : ∀ u v, Tame q K (F u v)) : Integral q ((q : Fld) ^ K • blow R.hom (B.mat q F)) :=
  fun u v => B.integral_col g (h u.1.1.1 v.1.1) (u.1.1.2, u.1.2, u.2) (v.1.2, v.2)

end Band
end RankTwoForms.Integers.Frobenius
