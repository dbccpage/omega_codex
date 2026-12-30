import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent

set_option autoImplicit false

noncomputable section

open Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring.WeilMatrix

variable {p : ℕ} [Fact p.Prime]

theorem add_lt {a b : Qp p} (c : ‖a‖ < 1) (d : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)

theorem near_trans {a b c : Qp p} (h : ‖a - b‖ < 1) (k : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by simpa using add_lt h k

theorem near_symm {a b : Qp p} (h : ‖a - b‖ < 1) : ‖b - a‖ < 1 := by rwa [norm_sub_rev]

theorem pow_le {a : Qp p} (h : ‖a‖ ≤ 1) (k : ℕ) : ‖a ^ k‖ ≤ 1 := norm_pow a k ▸ pow_le_one₀ (norm_nonneg a) h

theorem near_pow {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ p ^ k - b ^ p ^ k‖ < 1 ↔ ‖a - b‖ < 1 := by
  have hp : p.Prime := Fact.out
  let x : OE (⊤ : PadicCoeffField p) := ⟨a, trivial, ha⟩
  let y : OE (⊤ : PadicCoeffField p) := ⟨b, trivial, hb⟩
  obtain ⟨r, hr⟩ : ∃ r : OE (⊤ : PadicCoeffField p), x ^ p ^ k = (x - y) ^ p ^ k + y ^ p ^ k + p * r := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (x - y) y k
    rw [sub_add_cancel] at hr
    exact ⟨_, by rw [hr]; simp only [mul_assoc]; rfl⟩
  have e : a ^ p ^ k = (a - b) ^ p ^ k + b ^ p ^ k + p * r.val := congrArg Subtype.val hr
  have s : ‖(p : Qp p) * r.val‖ < 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) r.2.2).trans_lt ?_
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p))]
    exact (PadicAlgCl.norm_extends p _).trans_lt Padic.norm_p_lt_one
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg (a - b)) (pow_ne_zero k hp.ne_zero), ← norm_pow]
  constructor <;> intro h
  · have := add_lt h ((norm_neg _).trans_lt s)
    rwa [show a ^ p ^ k - b ^ p ^ k + -(p * r.val) = (a - b) ^ p ^ k by rw [e]; ring] at this
  · have := add_lt h s
    rwa [show (a - b) ^ p ^ k + p * r.val = a ^ p ^ k - b ^ p ^ k by rw [e]; ring] at this

section
variable {g h : Γ p} {a b c d : ℕ}

theorem deg_mul (x : HasDegree g a b) (y : HasDegree h c d) : HasDegree (g * h) (a + c) (b + d) := fun z hz => by
  have hh := (norm_gal h z).trans_le hz
  have hg := (norm_gal g (h z)).trans_le hh
  have one := (near_pow (pow_le hg _) (pow_le hh _) d).2 (x _ hh)
  have two := (near_pow (pow_le hh _) (pow_le hz _) a).2 (y _ hz)
  simp only [← pow_mul, ← pow_add] at one two
  rw [add_comm d a, add_comm c a] at two
  exact near_trans one two

theorem deg_one : HasDegree (1 : Γ p) a a := fun z _ => by simp

theorem deg_add (x : HasDegree g a b) (c : ℕ) : HasDegree g (a + c) (b + c) := mul_one g ▸ deg_mul x deg_one

theorem deg_pow (x : HasDegree g 1 0) (k : ℕ) : HasDegree (g ^ k) k 0 := by
  induction k with
  | zero => exact deg_one
  | succ k ih => rw [pow_succ]; exact deg_mul (b := 0) (d := 0) ih x

theorem deg_div (x : HasDegree g a b) (y : HasDegree h a b) : HasDegree (g⁻¹ * h) 0 0 := fun z hz => by
  have := (near_pow ((norm_gal h z).trans_le hz) ((norm_gal g z).trans_le hz) b).1 (near_trans (y z hz) (near_symm (x z hz)))
  rw [← norm_gal g⁻¹] at this
  simpa using this

open Polynomial in
theorem deg_le (x : HasDegree g a b) (y : HasDegree g c b) : c ≤ a := by
  by_contra! lt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have q : 1 < p ^ (k + 1) := Nat.one_lt_pow k.succ_ne_zero (Fact.out : p.Prime).one_lt
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ p ^ (k + 1) - (X + C 1) : (Qp p)[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow, degree_X_add_C]; exact_mod_cast q), degree_X_pow]
    exact_mod_cast (zero_lt_one.trans q).ne')
  have e : z ^ p ^ (k + 1) = z + 1 := sub_eq_zero.1 (by simpa using hz)
  have le : ‖z‖ ≤ 1 := by
    by_contra! gt
    have := IsUltrametricDist.norm_add_le_max z 1
    rw [← e, norm_one, max_eq_left gt.le, norm_pow] at this
    exact this.not_gt (lt_self_pow₀ gt q)
  have := near_trans (near_symm (y z le)) (x z le)
  rw [add_assoc, add_comm a, pow_add, pow_mul, near_pow (pow_le le _) le, e] at this
  simp at this

theorem deg_unique (x : HasDegree g a b) (y : HasDegree g c d) : a + d = c + b :=
  le_antisymm (deg_le (deg_add y b) (add_comm b d ▸ deg_add x d)) (deg_le (deg_add x d) (add_comm d b ▸ deg_add y b))

end

variable {T : Type} [CommRing T] [Algebra (Qp p) T] {n : ℕ} {m : Type}

variable (T) in
def up {l : Type} (M : Matrix l m (Qp p)) : Matrix l m T := M.map (algebraMap _ _)

variable (σ : Γ p → T →ₐ[Qp p] T) (φ : T →ₐ[Qp p] T) (D : T →ₗ[Qp p] T) (ρ : Γ p → GL (Fin n) (Qp p)) (K L : PadicCoeffField p)

def ac (g : Γ p) (B : Matrix (Fin n) m T) : Matrix (Fin n) m T := up T (ρ g).val * B.map (σ g)

def Fixed (c : T) : Prop := ∀ g ∈ L.fixingSubgroup, σ g c = c

def IsInvariantMatrix (B : Matrix (Fin n) m T) : Prop := ∀ g ∈ L.fixingSubgroup, ac σ ρ g B = B

structure Setup : Prop where
  nontrivial : Nontrivial T
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  σφ : ∀ g x, σ g (φ x) = φ (σ g x)
  σD : ∀ g x, σ g (D x) = D (σ g x)
  Dφ : ∀ x, D (φ x) = p * φ (D x)
  inj : Function.Injective φ
  lin : ∀ L : PadicCoeffField p, FiniteDimensional ℚ_[p] L → ∀ c, Fixed σ L c → ∀ x, D (x * c) = D x * c
  frob : ∀ L : PadicCoeffField p, FiniteDimensional ℚ_[p] L → ∀ c, Fixed σ L c → ∀ g i j, HasDegree g i j → (φ ^ j) (σ g c) = (φ ^ i) c

structure IsPrimitiveInvariantIdempotent (e : T) : Prop where
  finite : FiniteDimensional ℚ_[p] L
  fixed : Fixed σ L e
  prim : ∀ x, Fixed σ L x → ∃ a : Qp p, e * x = e * algebraMap _ _ a
  sum : ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ), CompleteOrthogonalIdempotents fun i => (φ ^ k i) e
  period : ∃ f, (φ ^ (f + 1)) e = e

structure IsWeilDeligneMatrix (B : Matrix (Fin n) (Fin n) T) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (N : Matrix (Fin n) (Fin n) (Qp p)) : Prop where
  mono : B.map D = B * up T N
  weil : ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → (ac σ ρ g B).map (φ ^ j :) = B.map (φ ^ i :) * up T (r g)

variable {σ φ D ρ K L} {e : T} {B : Matrix (Fin n) (Fin n) T} {r r' : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
  {N N' X : Matrix (Fin n) (Fin n) (Qp p)} {V W : GL (Fin n) T}

theorem up_mul {l : Type} (M : Matrix l (Fin n) (Qp p)) (M' : Matrix (Fin n) m (Qp p)) : up T (M * M') = up T M * up T M' := Matrix.map_mul
theorem up_one : up T (1 : Matrix (Fin n) (Fin n) (Qp p)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem up_smul (a : Qp p) (M : Matrix (Fin n) m (Qp p)) : up T (a • M) = a • up T M :=
  Matrix.ext fun _ _ => by simp [up, Algebra.smul_def]
theorem up_map (f : T →ₐ[Qp p] T) (M : Matrix (Fin n) m (Qp p)) : (up T M).map f = up T M := Matrix.ext fun _ _ => f.commutes _
theorem smul_map (f : T →ₐ[Qp p] T) (c : T) (M : Matrix (Fin n) m T) : (c • M).map f = f c • M.map f := Matrix.ext fun _ _ => map_mul f _ _
theorem pow_map (i j : ℕ) (M : Matrix (Fin n) m T) : (M.map (φ ^ i :)).map (φ ^ j :) = M.map (φ ^ (j + i) :) := by
  rw [pow_add]; rfl
theorem map_zero_pow (M : Matrix (Fin n) m T) : M.map (φ ^ 0 :) = M := rfl
theorem mul_up_map (f : T →ₐ[Qp p] T) (B : Matrix (Fin n) (Fin n) T) (M : Matrix (Fin n) m (Qp p)) :
    (B * up T M).map f = B.map f * up T M := by rw [Matrix.map_mul, up_map]
theorem mul_up_D (B : Matrix (Fin n) (Fin n) T) (M : Matrix (Fin n) m (Qp p)) : (B * up T M).map D = B.map D * up T M :=
  Matrix.ext fun i j => by simp [up, mul_apply, mul_comm _ (algebraMap (Qp p) T _), ← Algebra.smul_def]
theorem up_mul_D (M : Matrix (Fin n) (Fin n) (Qp p)) (B : Matrix (Fin n) m T) : (up T M * B).map D = up T M * B.map D :=
  Matrix.ext fun i j => by simp [up, mul_apply, ← Algebra.smul_def]
theorem ac_mul (g : Γ p) (B : Matrix (Fin n) (Fin n) T) (C : Matrix (Fin n) m T) : ac σ ρ g (B * C) = ac σ ρ g B * C.map (σ g) := by
  rw [ac, ac, Matrix.map_mul, Matrix.mul_assoc]
theorem ac_smul (g : Γ p) (c : T) (B : Matrix (Fin n) m T) : ac σ ρ g (c • B) = σ g c • ac σ ρ g B := by
  rw [ac, ac, smul_map, Matrix.mul_smul]
theorem ac_sum {ι : Type} [Fintype ι] (g : Γ p) (B : ι → Matrix (Fin n) (Fin n) T) : ac σ ρ g (∑ i, B i) = ∑ i, ac σ ρ g (B i) := by
  simp only [ac, ← Finset.mul_sum]
  exact congrArg _ (map_sum (σ g).mapMatrix B _)

theorem IsInvariantMatrix.mono {B : Matrix (Fin n) m T} (h : IsInvariantMatrix σ ρ K B) (le : K ≤ L) : IsInvariantMatrix σ ρ L B :=
  fun g hg => h g (IntermediateField.fixingSubgroup_antitone le hg)
theorem IsInvariantMatrix.mul_up (h : IsInvariantMatrix σ ρ L B) (M : Matrix (Fin n) m (Qp p)) : IsInvariantMatrix σ ρ L (B * up T M) := fun g hg => by rw [ac_mul, h g hg, up_map]
theorem IsInvariantMatrix.smul {B : Matrix (Fin n) m T} (h : IsInvariantMatrix σ ρ L B) (k : Fixed σ L e) : IsInvariantMatrix σ ρ L (e • B) := fun g hg => by rw [ac_smul, h g hg, k g hg]

theorem IsInvariantMatrix.quot {B : Matrix (Fin n) m T} (h : IsInvariantMatrix σ ρ L W.val) (k : IsInvariantMatrix σ ρ L B) :
    ∃ C : Matrix (Fin n) m T, B = W.val * C ∧ ∀ i j, Fixed σ L (C i j) := by
  have e : B = W.val * (W⁻¹.val * B) := by rw [← Matrix.mul_assoc, W.mul_inv, Matrix.one_mul]
  refine ⟨_, e, fun i j g hg => ?_⟩
  have := k g hg
  rw [e, ac_mul, h g hg, ← e] at this
  have := congrArg (W⁻¹.val * ·) this
  simp only [← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul] at this
  exact congrFun₂ this i j

theorem IsPrimitiveInvariantIdempotent.quot {B : Matrix (Fin n) m T} (he : IsPrimitiveInvariantIdempotent σ φ L e) (h : IsInvariantMatrix σ ρ L W.val) (k : IsInvariantMatrix σ ρ L B) :
    ∃ M : Matrix (Fin n) m (Qp p), e • B = e • W.val * up T M := by
  obtain ⟨C, rfl, fix⟩ := h.quot k
  choose M hM using fun i j => he.prim _ (fix i j)
  have : e • C = e • up T (.of M) := Matrix.ext hM
  exact ⟨.of M, by rw [← Matrix.mul_smul, this, Matrix.mul_smul, Matrix.smul_mul]⟩

theorem cancel (ne : e ≠ 0) {M M' : Matrix (Fin n) m (Qp p)} (h : e • W.val * up T M = e • W.val * up T M') : M = M' := by
  have := congrArg (W⁻¹.val * ·) h
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul] at this
  refine Matrix.ext fun i j => smul_left_injective (Qp p) ne ?_
  simpa [up, Algebra.smul_def, mul_comm] using congrFun₂ this i j

def mapBasisMatrix (f : T →ₐ[Qp p] T) (W : GL (Fin n) T) : GL (Fin n) T := GeneralLinearGroup.map f.toRingHom W
def constantBasisChange (X : GL (Fin n) (Qp p)) : GL (Fin n) T := GeneralLinearGroup.map (algebraMap (Qp p) T) X

theorem IsWeilDeligneMatrix.conj (h : IsWeilDeligneMatrix σ φ D ρ K B r N) (a : N * X = X * N')
    (b : ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → r g * X = X * r' g) : IsWeilDeligneMatrix σ φ D ρ K (B * up T X) r' N' where
  mono := by rw [mul_up_D, h.mono, mul_assoc, mul_assoc, ← up_mul, ← up_mul, a]
  weil g hg i j d := by
    rw [ac_mul, up_map, mul_up_map, mul_up_map, h.weil g hg i j d, mul_assoc, mul_assoc, ← up_mul, ← up_mul, b g hg i j d]

theorem IsWeilDeligneMatrix.sum {ι : Type} [Fintype ι] {B : ι → Matrix (Fin n) (Fin n) T} (h : ∀ i, IsWeilDeligneMatrix σ φ D ρ K (B i) r N) : IsWeilDeligneMatrix σ φ D ρ K (∑ i, B i) r N where
  mono := by
    rw [Finset.sum_mul]
    exact (map_sum D.mapMatrix B _).trans (Finset.sum_congr rfl fun i _ => (h i).mono)
  weil g hg i j d := by
    rw [ac_sum, show (∑ k, B k).map (φ ^ i :) = ∑ k, (B k).map (φ ^ i :) from map_sum (φ ^ i).mapMatrix B _, Finset.sum_mul]
    exact (map_sum (φ ^ j).mapMatrix _ _).trans (Finset.sum_congr rfl fun k _ => (h k).weil g hg i j d)

theorem glue {ι : Type} [Fintype ι] {ε : ι → T} (h : CompleteOrthogonalIdempotents ε) (V : ι → GL (Fin n) T) :
    IsUnit (∑ i, ε i • (V i).val) := by
  classical
  refine IsUnit.of_mul_eq_one (∑ i, ε i • (V i)⁻¹.val) ?_
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, h.mul_eq, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Units.mul_inv]
  rw [← Finset.sum_smul, h.complete, one_smul]

variable (S : Setup σ φ D)
include S

theorem Setup.pow_inj (i : ℕ) : Function.Injective (φ ^ i :) := by rw [AlgHom.coe_pow]; exact S.inj.iterate i

theorem Setup.ac_pow (g : Γ p) (k : ℕ) (B : Matrix (Fin n) m T) : ac σ ρ g (B.map (φ ^ k :)) = (ac σ ρ g B).map (φ ^ k :) := by
  have : Commute (σ g) φ := AlgHom.ext (S.σφ g)
  rw [ac, ac, Matrix.map_mul, up_map]
  exact congrArg _ (Matrix.ext fun i j => AlgHom.congr_fun (this.pow_right k) _)

theorem Setup.ac_D (g : Γ p) (B : Matrix (Fin n) m T) : ac σ ρ g (B.map D) = (ac σ ρ g B).map D := by
  rw [ac, ac, up_mul_D]
  exact congrArg _ (Matrix.ext fun i j => S.σD g _)

theorem Setup.ac_ac {g h : Γ p} (e : ρ (g * h) = ρ g * ρ h) (B : Matrix (Fin n) m T) : ac σ ρ (g * h) B = ac σ ρ g (ac σ ρ h B) := by
  rw [ac, ac, ac, Matrix.map_mul, up_map, e, Units.val_mul, up_mul, Matrix.mul_assoc]
  exact congrArg _ (congrArg _ (Matrix.ext fun i j => S.mul g h _))

theorem Setup.D_pow (k : ℕ) (B : Matrix (Fin n) m T) : (B.map (φ ^ k :)).map D = (p : Qp p) ^ k • (B.map D).map (φ ^ k :) := by
  refine Matrix.ext fun i j => ?_
  change D ((φ ^ k) (B i j)) = (p : Qp p) ^ k • (φ ^ k) (D (B i j))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' φ, AlgHom.mul_apply, AlgHom.mul_apply, S.Dφ, ih, map_smul, pow_succ', mul_smul, Algebra.smul_def (p : Qp p), map_natCast]

theorem Setup.mul_D (fin : FiniteDimensional ℚ_[p] L) (B : Matrix (Fin n) (Fin n) T) {C : Matrix (Fin n) m T}
    (fix : ∀ i j, Fixed σ L (C i j)) : (B * C).map D = B.map D * C :=
  Matrix.ext fun i j => by simp [mul_apply, S.lin L fin _ (fix _ j)]

theorem Setup.inv_pow {B : Matrix (Fin n) m T} (h : IsInvariantMatrix σ ρ L B) (k : ℕ) : IsInvariantMatrix σ ρ L (B.map (φ ^ k :)) := fun g hg => by rw [S.ac_pow, h g hg]

theorem Setup.cancel (ne : e ≠ 0) (i : ℕ) {M M' : Matrix (Fin n) m (Qp p)}
    (h : (e • W.val).map (φ ^ i :) * up T M = (e • W.val).map (φ ^ i :) * up T M') : M = M' := by
  rw [← mul_up_map, ← mul_up_map] at h
  exact WeilMatrix.cancel ne (map_injective (S.pow_inj i) h)

theorem Setup.ne (he : IsPrimitiveInvariantIdempotent σ φ L e) : e ≠ 0 := by
  rintro rfl
  obtain ⟨ι, _, k, h⟩ := he.sum
  have := S.nontrivial
  simpa using h.complete

theorem Setup.quot (he : IsPrimitiveInvariantIdempotent σ φ L e) (h : IsInvariantMatrix σ ρ L W.val) (k : IsInvariantMatrix σ ρ L V.val) :
    ∃ M : GL (Fin n) (Qp p), e • V.val = e • W.val * up T M.val := by
  obtain ⟨M, hM⟩ := he.quot h k
  obtain ⟨M', hM'⟩ := he.quot k h
  have : M * M' = 1 := WeilMatrix.cancel (W := W) (S.ne he) (by rw [up_mul, ← mul_assoc, ← hM, ← hM', up_one, mul_one])
  exact ⟨(IsUnit.of_mul_eq_one _ this).unit, hM⟩

theorem Setup.smul (fin : FiniteDimensional ℚ_[p] L) (fix : Fixed σ L e) (h : IsWeilDeligneMatrix σ φ D ρ K B r N) : IsWeilDeligneMatrix σ φ D ρ K (e • B) r N where
  mono := by
    rw [Matrix.smul_mul, ← h.mono]
    exact Matrix.ext fun i j => by simp [mul_comm e, S.lin L fin e fix]
  weil g hg i j d := by rw [ac_smul, smul_map, smul_map, h.weil g hg i j d, S.frob L fin e fix g i j d, Matrix.smul_mul]

theorem Setup.twist (h : IsWeilDeligneMatrix σ φ D ρ K B r N) (k : ℕ) : IsWeilDeligneMatrix σ φ D ρ K (B.map (φ ^ k :)) r ((p : Qp p) ^ k • N) where
  mono := by rw [S.D_pow, h.mono, mul_up_map, up_smul, Matrix.mul_smul]
  weil g hg i j d := by rw [S.ac_pow, pow_map, pow_map, h.weil g hg _ _ (deg_add d k)]

theorem Setup.intertwine (ne : e ≠ 0) (h : IsWeilDeligneMatrix σ φ D ρ K (e • W.val) r N) (k : IsWeilDeligneMatrix σ φ D ρ K (e • W.val * up T X) r' N') :
    N * X = X * N' ∧ ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → r g * X = X * r' g := by
  refine ⟨WeilMatrix.cancel (W := W) ne ?_, fun g hg i j d => S.cancel (W := W) ne i ?_⟩
  · rw [up_mul, up_mul, ← mul_assoc, ← mul_assoc, ← h.mono, ← k.mono, mul_up_D]
  · rw [up_mul, up_mul, ← mul_assoc, ← mul_assoc, ← h.weil g hg i j d, ← mul_up_map _ _ X, ← mul_up_map _ _ X, ← k.weil g hg i j d, ac_mul, up_map]

theorem Setup.spread (he : IsPrimitiveInvariantIdempotent σ φ L e) (inv : IsInvariantMatrix σ ρ L V.val) (h : IsWeilDeligneMatrix σ φ D ρ K (e • V.val) r N) :
    ∃ W : GL (Fin n) T, IsInvariantMatrix σ ρ L W.val ∧ IsWeilDeligneMatrix σ φ D ρ K W.val r N := by
  obtain ⟨f, hf⟩ := he.period
  obtain ⟨ι, _, k, hk⟩ := he.sum
  obtain ⟨Z, hZ⟩ := S.quot (V := mapBasisMatrix (φ ^ (f + 1)) V) he inv (S.inv_pow inv _)
  have tw := S.twist h (f + 1)
  rw [smul_map, hf, show e • V.val.map (φ ^ (f + 1) :) = _ from hZ] at tw
  obtain ⟨a, b⟩ := S.intertwine (S.ne he) h tw
  have p0 : (p : Qp p) ≠ 0 := NeZero.ne _
  have scale (c : ℕ) := WeilDeligneTheory.scale_Mat (Z := Z.val) (N := N) Z.isUnit (Units.mk0 _ (pow_ne_zero (f + 1) p0))⁻¹ (Units.mk0 _ (pow_ne_zero c p0))
    (fun z hz => by
      have := congrArg Units.val hz
      rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, _root_.inv_zpow, inv_eq_one] at this
      have this : (((p : ℚ) ^ (f + 1)) ^ z) = 1 := Rat.cast_injective (α := Qp p) (by push_cast; exact this)
      have q : (1 : ℚ) < p ^ (f + 1) := one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) f.succ_ne_zero
      exact (zpow_eq_one_iff_right₀ (zero_le_one.trans q.le) q.ne').1 this)
    (by rw [a, Matrix.mul_smul, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (pow_ne_zero _ p0), one_smul])
  choose Y hN hr using scale
  have eq (i) : (φ ^ k i) e • (mapBasisMatrix (φ ^ k i) V * constantBasisChange (Y (k i))).val = (e • V.val).map (φ ^ k i :) * up T (Y (k i)).val := by
    rw [smul_map, Matrix.smul_mul]; rfl
  obtain ⟨W, hW⟩ := glue hk fun i => mapBasisMatrix (φ ^ k i) V * constantBasisChange (Y (k i))
  simp only [eq] at hW
  refine ⟨W, fun g hg => ?_, ?_⟩ <;> rw [hW]
  · rw [ac_sum]
    exact Finset.sum_congr rfl fun i _ => (S.inv_pow (inv.smul he.fixed) _).mul_up _ g hg
  · exact .sum fun i => (S.twist h _).conj (by rw [hN, Matrix.smul_mul]; rfl) fun g hg a c d => (hr _ _ (b g hg a c d).symm).symm

theorem Setup.unique (he : IsPrimitiveInvariantIdempotent σ φ L e) (iV : IsInvariantMatrix σ ρ L V.val) (iW : IsInvariantMatrix σ ρ L W.val) (hV : IsWeilDeligneMatrix σ φ D ρ K V.val r' N')
    (hW : IsWeilDeligneMatrix σ φ D ρ K W.val r N) : ∃ X : GL (Fin n) (Qp p), N * X.val = X.val * N' ∧
      ∀ g ∈ K.fixingSubgroup, ∀ i j, HasDegree g i j → r g * X.val = X.val * r' g := by
  obtain ⟨X, hX⟩ := S.quot he iW iV
  exact ⟨X, S.intertwine (S.ne he) (S.smul he.finite he.fixed hW) (hX ▸ S.smul he.finite he.fixed hV)⟩

theorem Setup.exists (he : IsPrimitiveInvariantIdempotent σ φ L e) (rep : IsRep K ρ) (le : K ≤ L) (normal : ∀ g ∈ K.fixingSubgroup, ∀ a ∈ L, g a ∈ L)
    (inv : IsInvariantMatrix σ ρ L V.val) : ∃ r N, IsWeilDeligneMatrix σ φ D ρ K (e • V.val) r N := by
  obtain ⟨N, hN⟩ := he.quot inv (B := V.val.map D) fun g hg => by rw [S.ac_D, inv g hg]
  have key (g) : ∃ M : Matrix (Fin n) (Fin n) (Qp p), g ∈ K.fixingSubgroup → ∀ i j, HasDegree g i j →
      (ac σ ρ g (e • V.val)).map (φ ^ j :) = (e • V.val).map (φ ^ i :) * up T M := by
    by_cases h : g ∈ K.fixingSubgroup ∧ ∃ i j, HasDegree g i j
    swap
    · exact ⟨0, fun a i j d => (h ⟨a, i, j, d⟩).elim⟩
    obtain ⟨hg, i, j, d⟩ := h
    obtain ⟨f, hf⟩ := he.period
    obtain ⟨a, b, d, ha⟩ : ∃ a b, HasDegree g a b ∧ (φ ^ a) e = e := ⟨_, _, deg_add d (f * i), by
      rw [show i + f * i = (f + 1) * i by ring, pow_mul, AlgHom.coe_pow]
      exact Function.iterate_fixed hf i⟩
    have ig : IsInvariantMatrix σ ρ L (ac σ ρ g V.val) := fun h hh => by
      have mem : g⁻¹ * h * g ∈ L.fixingSubgroup := (L.mem_fixingSubgroup_iff _).2 fun x hx => by
        simp [(L.mem_fixingSubgroup_iff _).1 hh _ (normal g hg x hx)]
      have up := IntermediateField.fixingSubgroup_antitone le
      rw [← S.ac_ac (rep.mul _ (up hh) _ hg), show h * g = g * (g⁻¹ * h * g) by group, S.ac_ac (rep.mul _ hg _ (up mem)), inv _ mem]
    obtain ⟨M, hM⟩ := he.quot (W := mapBasisMatrix (φ ^ a) V) (S.inv_pow inv a) (S.inv_pow ig b)
    have base : (ac σ ρ g (e • V.val)).map (φ ^ b :) = (e • V.val).map (φ ^ a :) * up T M := by
      rw [ac_smul, smul_map, smul_map, S.frob L he.finite e he.fixed g a b d, ha]
      exact hM
    refine ⟨M, fun _ i j d' => map_injective (S.pow_inj b) ?_⟩
    change Matrix.map _ _ = Matrix.map _ _
    rw [pow_map, add_comm, ← pow_map, base, mul_up_map, mul_up_map, pow_map, pow_map, add_comm j, deg_unique d d', add_comm]
  choose r hr using key
  refine ⟨r, N, ?_, hr⟩
  rw [← hN]
  exact Matrix.ext fun i j => by simp [mul_comm e, S.lin L he.finite e he.fixed]

theorem Setup.cancel' (i : ℕ) {M M' : Matrix (Fin n) m (Qp p)} (h : W.val.map (φ ^ i :) * up T M = W.val.map (φ ^ i :) * up T M') : M = M' :=
  have := S.nontrivial
  S.cancel (W := W) one_ne_zero i (by rwa [one_smul])

theorem Setup.inertia (h : IsWeilDeligneMatrix σ φ D ρ K W.val r N) {g} (hg : g ∈ K.fixingSubgroup) (d : HasDegree g 0 0) :
    r g = 1 ↔ ac σ ρ g W.val = W.val := by
  have := h.weil g hg 0 0 d
  rw [map_zero_pow] at this
  exact ⟨fun e => by rw [this, e, up_one, mul_one, map_zero_pow], fun e => S.cancel' (W := W) 0 (by rw [← this, e, up_one, mul_one, map_zero_pow])⟩

theorem Setup.laws (rep : IsRep K ρ) (h : IsWeilDeligneMatrix σ φ D ρ K W.val r N) (g) (hg : g ∈ K.fixingSubgroup) (i j) (d : HasDegree g i j) :
    (p : Qp p) ^ i • (N * r g) = (p : Qp p) ^ j • (r g * N) ∧ ∀ h ∈ K.fixingSubgroup, ∀ k l, HasDegree h k l → r (g * h) = r g * r h := by
  refine ⟨S.cancel' (W := W) i ?_, fun g' hg' k l d' => S.cancel' (W := W) (i + k) ?_⟩
  · have := congrArg (Matrix.map · D) (h.weil g hg i j d)
    beta_reduce at this
    rw [mul_up_D, S.D_pow, S.D_pow, ← S.ac_D, h.mono, ac_mul, up_map, mul_up_map, mul_up_map, h.weil g hg i j d] at this
    rw [up_smul, up_smul, up_mul, up_mul, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, this, Matrix.smul_mul]
  · rw [← h.weil _ (mul_mem hg hg') _ _ (deg_mul d d'), S.ac_ac (rep.mul _ hg _ hg'), ← pow_map, ← S.ac_pow, h.weil g' hg' k l d', ac_mul, up_map,
      mul_up_map, S.ac_pow, pow_map, h.weil g hg _ _ (deg_add d k), up_mul, mul_assoc]

end MainClauses.ArithmeticGeometry.Ring.WeilMatrix
