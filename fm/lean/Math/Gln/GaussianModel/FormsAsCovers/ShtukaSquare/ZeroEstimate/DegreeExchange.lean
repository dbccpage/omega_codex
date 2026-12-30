import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset QuaternionForms Matrix GaussianFoundations.Laurent
open scoped Kronecker ENNReal

variable {A A' E I J H : Type} [Ring A] [Ring A'] [VField E] {t : ℕ}

def kron (x : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := .of fun a b => (List.ofFn fun i => x i (a i) (b i)).prod

theorem kron_succ (x : Fin (t + 1) → Matrix I J A) :
    kron x = (x 0 ⊗ₖ kron (x ·.succ)).submatrix (Fin.consEquiv fun _ => I).symm (Fin.consEquiv fun _ => J).symm := by
  ext a b; simp [kron, Fin.tail]

theorem kron_add (x y : Fin t → Matrix I J A) : kron (x + y) = ∑ S : Finset (Fin t), kron (S.piecewise x y) := by
  ext a b
  rw [Matrix.sum_apply]
  refine ((MultilinearMap.mkPiAlgebraFin ℤ t A).map_add_univ (fun i => x i (a i) (b i)) fun i => y i (a i) (b i)).trans (sum_congr rfl fun S _ => ?_)
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => by by_cases m : i ∈ S <;> simp [m])

def low (n : ℝ) (X Y : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := ∑ S : Finset (Fin t) with #S ≤ n, kron (S.piecewise (X - Y) Y)

theorem map_low (φ : A →+* A') (n : ℝ) (X Y : Fin t → Matrix I J A) : (low n X Y).map φ = low n (fun i => (X i).map φ) fun i => (Y i).map φ := by
  ext a b
  simp only [low, map_apply, Matrix.sum_apply, map_sum, kron, of_apply, map_list_prod, List.map_ofFn]
  exact sum_congr rfl fun S _ => congrArg (fun f => (List.ofFn f).prod) (funext fun i => by by_cases m : i ∈ S <;> simp [m])

theorem low_mem {Γ : ℝ → AddSubgroup A} [SetLike.GradedMonoid Γ] (mono : Monotone Γ) {X Y : Fin t → Matrix I J A} {c d : ℝ} (c0 : 0 ≤ c)
    (x : ∀ i a b, X i a b ∈ Γ (c + d)) (y : ∀ i a b, Y i a b ∈ Γ d) (n : ℝ) (a b) : low n X Y a b ∈ Γ (n * c + t * d) := by
  rw [low, Matrix.sum_apply]
  refine sum_mem fun S m => mono ?_ (SetLike.list_prod_ofFn_mem_graded (fun i => (if i ∈ S then c else 0) + d) _ fun i => ?_)
  · simpa [List.sum_ofFn, sum_add_distrib] using mul_le_mul_of_nonneg_right (mem_filter.1 m).2 c0
  · by_cases m : i ∈ S
    · simpa [m] using sub_mem (x i _ _) (mono (by linarith) (y i _ _))
    · simp [m, y]

variable [Fintype I] [Fintype J] [Fintype H] {θ ε : ℝ} {β : Type*} [MulAction 𝔖 β] [Nominal β] {z : β}

theorem matrix_apart {x : Matrix I J E} : x ⫫ z ↔ ∀ a b, x a b ⫫ z := (pi_apart (x := (x : I → J → E))).trans (forall_congr' fun _ => pi_apart)

theorem kron_apart {x : Fin t → Matrix I J E} (h : ∀ i, x i ⫫ z) : kron x ⫫ z :=
  matrix_apart.2 fun _ _ => List.prod_induction (· ⫫ z) (fun _ _ => Apart.mul) Apart.one (List.forall_mem_ofFn_iff.2 fun i => matrix_apart.1 (h i) ..)

theorem kron_mul {x : Fin t → Matrix H I E} {y : Fin t → Matrix I J E} (h : Pairwise fun i j => x i ⫫ y j) : kron x * kron y = kron fun i => x i * y i := by
  induction t with
  | zero => ext; simp [kron, Matrix.mul_apply]
  | succ t ih =>
    simp only [kron_succ (t := t), submatrix_mul_equiv, ← ih (x := (x ·.succ)) (y := (y ·.succ)) fun i j n => h (by simpa)]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Commute.mul_mul_mul_comm
      (matrix_apart.1 (matrix_apart.1 (kron_apart fun i => h (Fin.succ_ne_zero i)).symm ..).symm ..).commute ..

omit [Fintype I] [Fintype J] in
theorem kron_int {x : Fin t → Matrix I J E} (h : ∀ i, 0 ≤ Mx.v (x i)) : 0 ≤ Mx.v (kron x) :=
  Mx.le_v.2 fun _ _ => (integers E).list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => Mx.le_v.1 (h i) ..)

theorem rks_tensor_le {a b : E} (h : a ⫫ b) (int : 0 ≤ v a) (θ r : ℝ) : rks r (a * b) ≤ rks θ a * rks r b + rks (r - θ) b := by
  obtain ⟨c, s, k⟩ := exists_splits_apart θ h
  rw [show a * b = a * c * b * a + (a - a * c * a) * b by rw [mul_assoc _ b, ← h.commute.eq]; noncomm_ring, ← s.rank_left,
    ← rks_idem_mul (h.mul k) s.idem_left s.left]
  exact (rks_add_le ..).trans (add_le_add (rks_mul_int_le int ..) (rks_mul_le_of_left s.rest ..))

theorem rks_kron_le {x : Fin t → Matrix Unit J E} (h : Pairwise fun i j => x i ⫫ x j) (int : ∀ i, 0 ≤ Mx.v (x i)) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (r : ℝ) : Mx.rks r (kron x) ≤ (∏ i, (Mx.rks θ (x i) + ε)) * ε ^ (-(r / θ)) := by
  induction t generalizing r with
  | zero =>
    rw [Fin.prod_univ_zero, one_mul]
    obtain l | l := lt_or_ge r 0
    · rw [Mx.rks_eq_zero ((EReal.coe_lt_coe l).trans_le (kron_int int))]; positivity
    · exact (Mx.rks_le_rows ..).trans (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos ε0 ε1 (neg_nonpos.2 (div_nonneg l θ0.le)))
  | succ t ih =>
    have p := (kron_apart fun i => h (Fin.succ_ne_zero i)).symm
    obtain ⟨a, b, q, la, lb, va, -⟩ := Mx.exists_like_pair p
    have ih := ih (x := (x ·.succ)) (fun i j n => h (by simpa)) fun _ => int _
    rw [kron_succ, Mx.rks_submatrix, (la.kronecker lb p q).rks, Fin.prod_univ_succ, la.rks]
    simp only [lb.rks, Fintype.card_prod, Fintype.card_unique, Nat.cast_one, one_mul] at ih ⊢
    refine (rks_tensor_le q (va ▸ int 0) θ r).trans ((add_le_add (mul_le_mul_of_nonneg_left (ih r) (rks_nonneg ..)) (ih _)).trans_eq ?_)
    rw [show -((r - θ) / θ) = -(r / θ) + 1 by field_simp; ring, Real.rpow_add_one ε0.ne']
    ring

variable {N : Fin t → Matrix Unit I E} {X Y : Fin t → Matrix I J E} (apart : Pairwise fun i j => (N i, X i, Y i) ⫫ (N j, X j, Y j))
  (near : ∀ i, Mx.rks θ (N i * (X i - Y i)) ≤ ε) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
include apart near θ0 ε0 ε1

theorem trade (x : ∀ i, 0 ≤ Mx.v (N i * X i)) (y : ∀ i, 0 ≤ Mx.v (N i * Y i)) (n r : ℝ) :
    Mx.rks r (kron N * (kron X - low n X Y)) ≤ 4 ^ t * ε ^ (n - r / θ) := by
  have : kron X - low n X Y = ∑ S : Finset (Fin t) with ¬#S ≤ n, kron (S.piecewise (X - Y) Y) := by
    rw [sub_eq_iff_eq_add', low, sum_filter_add_sum_filter_not, ← kron_add, sub_add_cancel]
  rw [this, Matrix.mul_sum]
  refine (Mx.rks_sum_le ..).trans ((sum_le_card_nsmul _ _ (2 ^ t * ε ^ n * ε ^ (-(r / θ))) fun S m => ?_).trans ?_)
  · have fix (i) (g : 𝔖) (e : g • (N i, X i, Y i) = (N i, X i, Y i)) :
        g • N i = N i ∧ g • S.piecewise (X - Y) Y i = S.piecewise (X - Y) Y i ∧ g • (N i * S.piecewise (X - Y) Y i) = N i * S.piecewise (X - Y) Y i := by
      simp only [Prod.smul_mk, Prod.mk.injEq] at e
      have k : g • S.piecewise (X - Y) Y i = S.piecewise (X - Y) Y i := by by_cases m : i ∈ S <;> simp [m, smul_sub, e]
      refine ⟨e.1, k, ?_⟩
      conv_rhs => rw [← e.1, ← k]
      ext; simp [Matrix.mul_apply, smul_sum]
    rw [kron_mul fun i j n => (((apart n).of fun g e => (fix i g e).1).symm.of fun g e => (fix j g e).2.1).symm]
    refine (rks_kron_le (fun i j n => (((apart n).of fun g e => (fix i g e).2.2).symm.of fun g e => (fix j g e).2.2).symm) (fun i => ?_) θ0 ε0 ε1 r).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · by_cases m : i ∈ S
      · simpa only [piecewise_eq_of_mem _ _ _ m, Pi.sub_apply, Matrix.mul_sub] using Mx.le_v_sub (x i) (y i)
      · simpa only [piecewise_eq_of_notMem _ _ _ m] using y i
    calc _ ≤ ∏ i, 2 * if i ∈ S then ε else 1 := by
          gcongr with i
          · exact fun _ _ => add_nonneg (Mx.rks_nonneg ..) ε0.le
          split_ifs with m
          · simpa [m, two_mul] using near i
          · exact (add_le_add (Mx.rks_le_rows ..) ε1).trans (by norm_num)
      _ ≤ _ := by
          rw [prod_mul_distrib]
          simpa using Real.rpow_le_rpow_of_exponent_ge ε0 ε1 (not_le.1 (mem_filter.1 m).2).le
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ε0, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    simp [mul_assoc]

theorem trade_of_poles {P h : ℝ} (P0 : 0 ≤ P) (h0 : 0 < h) (poles : ∑ i, (Mx.pole (N i * X i) + Mx.pole (N i * Y i)) ≤ .ofReal P) (n r : ℝ) :
    Mx.rks (r - h) (kron N * (kron X - low n X Y)) ≤ 4 ^ t * ε ^ (n - r / θ) + P / h := by
  classical
  let Good (i) (d : Matrix Unit Unit E) := 0 ≤ Mx.v d ∧ 0 ≤ Mx.v (d * N i * X i) ∧ 0 ≤ Mx.v (d * N i * Y i) ∧
    Mx.len d ≤ Mx.pole (N i * X i) + Mx.pole (N i * Y i)
  have hom {I J H : Type} [Fintype I] (g : 𝔖) (a : Matrix H I E) (b : Matrix I J E) : g • (a * b) = g • a * g • b := by ext; simp [Matrix.mul_apply, smul_sum]
  have ex (S : Finset (Fin t)) : ∃ d : Fin t → Matrix Unit Unit E, (∀ i ∈ S, Good i (d i)) ∧ Pairwise fun i j => (d i, N i, X i, Y i) ⫫ (d j, N j, X j, Y j) := by
    induction S using Finset.induction with
    | empty => exact ⟨1, by simp, fun i j n => Mx.MatrixLaw.one_apart.prod (Mx.MatrixLaw.one_apart.prod (apart n.symm)).symm⟩
    | insert i S no ih =>
      obtain ⟨d, good, ap⟩ := ih
      obtain ⟨c, -, vc, vm, lc, -⟩ := Mx.exists_fraction_left (fromCols (N i * X i) (N i * Y i))
      have gc : Good i c := ⟨vc, Mx.le_v.2 fun a b => by simpa [Matrix.mul_assoc] using Mx.le_v.1 vm a (.inl b),
        Mx.le_v.2 fun a b => by simpa [Matrix.mul_assoc] using Mx.le_v.1 vm a (.inr b), lc.trans_le (Mx.poleAt_fromCols_le ..)⟩
      have far (j : {j // j ≠ i}) := (prod_apart.1 (ap j.2.symm)).2
      obtain ⟨g, e, k⟩ := (pi_apart.2 fun j => (far j).symm).symm.exists_copy c
      have new (j) (n : j ≠ i) := (k.symm.apply ⟨j, n⟩).symm.prod (far ⟨j, n⟩)
      simp only [Prod.smul_mk, Prod.mk.injEq] at e
      refine ⟨Function.update d i (g • c), forall_mem_insert .. |>.2 ⟨?_, fun j m => by simpa [ne_of_mem_of_not_mem m no] using good j m⟩, fun j l n => ?_⟩
      · rw [Function.update_self]
        exact ⟨by rwa [Mx.v_copy], by simpa only [hom, e] using gc.2.1.trans (Mx.v_copy g).ge, by simpa only [hom, e] using gc.2.2.1.trans (Mx.v_copy g).ge,
          (Mx.len_copy g).trans_le gc.2.2.2⟩
      obtain rfl | a := eq_or_ne j i
      · simpa only [Function.update_self, Function.update_of_ne n.symm] using new l n.symm
      obtain rfl | b := eq_or_ne l i
      · simpa only [Function.update_self, Function.update_of_ne a] using (new j a).symm
      · simpa only [Function.update_of_ne a, Function.update_of_ne b] using ap n
  obtain ⟨d, good, ap⟩ := ex univ
  replace good (i) := good i (mem_univ i)
  have main := trade (N := fun i => d i * N i) (X := X) (Y := Y)
    (fun i j n => (((ap n).of (y := (d i * N i, X i, Y i)) fun g => by simp +contextual only [Prod.smul_mk, Prod.mk.injEq, hom, and_self, implies_true]).symm.of
      fun g => by simp +contextual only [Prod.smul_mk, Prod.mk.injEq, hom, and_self, implies_true]).symm)
    (fun i => by rw [Matrix.mul_assoc]; exact (Mx.rks_int_mul_le (good i).1 ..).trans (near i)) θ0 ε0 ε1 (fun i => (good i).2.1) (fun i => (good i).2.2.1) n r
  rw [← kron_mul fun i j n => (apart_prod.1 (apart_prod.1 (prod_apart.1 (ap n)).1).2).1, Matrix.mul_assoc] at main
  have syl := Mx.rks_sylvester h (r - h) (kron d) (kron N * (kron X - low n X Y))
  have len {t} (d : Fin t → Matrix Unit Unit E) (ap : Pairwise fun i j => d i ⫫ d j) (int : ∀ i, 0 ≤ Mx.v (d i)) : Mx.len (kron d) = ∑ i, Mx.len (d i) := by
    induction t with
    | zero => rw [show kron d = 1 by ext a b; rw [Subsingleton.elim a b, one_apply_eq]; rfl]; simp
    | succ t ih =>
      rw [kron_succ, Mx.len_submatrix, Mx.len_kronecker (kron_apart fun i => ap (Fin.succ_ne_zero i)).symm (int 0) (kron_int fun _ => int _),
        ih _ (fun i j n => ap (by simpa)) fun _ => int _]
      simp [Fin.sum_univ_succ]
  have short := (ENNReal.ofReal_le_ofReal_iff P0).1 ((Mx.lenTo_le_len h (kron d)).trans
    ((len d (fun i j n => (apart_prod.1 (prod_apart.1 (ap n)).1).1) fun i => (good i).1).trans_le ((sum_le_sum fun i _ => (good i).2.2.2).trans poles)))
  have markov := Mx.le_lenTo_sub le_rfl h0.le (kron d)
  simp only [add_sub_cancel, Fintype.card_unique, Nat.cast_one, Mx.lenTo_of_nonpos le_rfl, sub_zero] at syl markov
  linarith [(le_div_iff₀' h0).2 (markov.trans short)]

end FormsAsCovers.Blur.Zero
