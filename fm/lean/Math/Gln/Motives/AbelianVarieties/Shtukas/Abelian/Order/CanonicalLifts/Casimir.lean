import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.HilbertSchmidtNorm
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.LatticeGeneration

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial WeilPolynomialFrames

variable {h : ℕ} {c₀ : ℝ} {w : Weil h c₀} {S S' N : Type} [Ring S] [Ring S'] [AddCommGroup N]

abbrev Ind (h : ℕ) := Bool × Σ k : Fin h, Fin (k + 1)

def ca (w : Weil h c₀) (F V : S) (j : Ind h) : S :=
  (cond j.1 1 (-1) * w.P.coeff (h + j.2.1 + 1)) • cond j.1 F V ^ (j.2.2 + cond j.1 0 1 : ℕ)

def cb (F V : S) (j : Ind h) : S := cond j.1 F V ^ (j.2.1 - j.2.2 + cond j.1 1 0 : ℕ)

variable {F V : S} {F' V' : S'}

theorem map_casimirLeft (f : S →+* S') (j) : ca w (f F) (f V) j = f (ca w F V j) := by
  rw [ca, ca, map_zsmul, map_pow, Bool.apply_cond f]

theorem map_casimirRight (f : S →+* S') (j : Ind h) : cb (f F) (f V) j = f (cb F V j) := by rw [cb, cb, map_pow, Bool.apply_cond f]

theorem casimir_eq {F V F' V' : S} (c : Commute F F') : casimir w F V F' V' = ∑ j, ca w F V j * cb F' V' j := by
  simp only [casimir, divDiff, Finset.sum_range, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma, Finset.mul_sum,
    Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ca, cb, cond, mul_smul_comm, smul_mul_assoc, one_mul, neg_mul,
    neg_smul, add_zero, pow_succ', ← mul_assoc, (c.pow_left _).eq]

theorem commute_cond (r : Rel w F V) (b) : Commute F (cond b F V) := by cases b; exacts [r.commute, rfl]

theorem commute_casimirLeft (r : Rel w F V) (j) : Commute F (ca w F V j) := ((commute_cond r _).pow_right _).smul_right _

theorem commute_casimirRight (r : Rel w F V) (j : Ind h) : Commute F (cb F V j) := (commute_cond r _).pow_right _

theorem slide (r : Rel w F V) (r' : Rel w F' V') (t : Bool) (n : ℕ) (b : S → S' → N)
    (hl : ∀ x x' y, b (x + x') y = b x y + b x' y) (hr : ∀ x y y', b x (y + y') = b x y + b x y') :
    ∑ j, b (cond t F V ^ n * ca w F V j) (cb F' V' j) = ∑ j, b (ca w F V j) (cond t F' V' ^ n * cb F' V' j) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have := ih (fun x y => b (cond t F V * x) y) (by simp [mul_add, hl]) (by simp [hr])
    simp only [pow_succ' (cond t F V), mul_assoc, this, pow_succ (cond t F' V')]
    let L : S →+* AddMonoid.End (S →+ S' →+ N) :=
      { toFun s := AddMonoidHom.mk' (fun b => b.comp (.mulRight s)) fun _ _ => rfl
        map_one' := AddMonoidHom.ext fun b => AddMonoidHom.ext fun x => congrArg b (mul_one x)
        map_mul' s t := AddMonoidHom.ext fun b => AddMonoidHom.ext fun x => congrArg b (mul_assoc x s t).symm
        map_zero' := AddMonoidHom.ext fun b => AddMonoidHom.ext fun x => (congrArg b (mul_zero x)).trans b.map_zero
        map_add' s t := AddMonoidHom.ext fun b => AddMonoidHom.ext fun x => (congrArg b (mul_add x s t)).trans (b.map_add _ _) }
    let R : S' →+* AddMonoid.End (S →+ S' →+ N) :=
      { toFun s := AddMonoidHom.mk' (fun b => (b.flip.comp (.mulRight s)).flip) fun _ _ => rfl
        map_one' := AddMonoidHom.ext fun b => by ext x y; exact congrArg (b x) (mul_one y)
        map_mul' s t := AddMonoidHom.ext fun b => by ext x y; exact congrArg (b x) (mul_assoc y s t).symm
        map_zero' := AddMonoidHom.ext fun b => by ext x y; exact (congrArg (b x) (mul_zero y)).trans (b x).map_zero
        map_add' s t := AddMonoidHom.ext fun b => by ext x y; exact (congrArg (b x) (mul_add y s t)).trans ((b x).map_add _ _) }
    have P : Pair w (L F) (L V) (R F') (R V') := ⟨r.map L, r'.map R, rfl, rfl, rfl, rfl⟩
    have e : L (cond t F V) * casimir w (L F) (L V) (R F') (R V') = R (cond t F' V') * casimir w (L F) (L V) (R F') (R V') := by
      cases t; exacts [P.mul_eq', P.mul_eq]
    let ev : AddMonoid.End (S →+ S' →+ N) →+ N := .mk' (fun T =>
      T (.mk' (fun x => .mk' (fun y => b x (cond t F' V' ^ n * y)) (by simp [mul_add, hr])) fun _ _ => by ext; exact hl ..) 1 1)
      fun _ _ => rfl
    have ev' (x y) : ev (L x * R y) = b x (cond t F' V' ^ n * y) := show b (1 * x) (_ * (1 * y)) = _ by rw [one_mul, one_mul]
    have c (x y) : R y * L x = L x * R y := rfl
    have := congrArg ev e
    simp only [casimir_eq P.FF, map_casimirLeft, map_casimirRight, Finset.mul_sum, map_sum, ← mul_assoc, c, ← map_mul] at this
    simpa only [mul_assoc, ← map_mul, ev'] using this

variable {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]

structure IsCasimirElement (F : Matrix ι ι ℤ) (F' : Matrix κ κ ℤ) (α : J → Matrix ι ι ℤ) (β : J → Matrix κ κ ℤ) : Prop where
  comm (j) : F * α j = α j * F
  lin (z : Matrix κ ι ℤ) : F' * ∑ j, β j * z * α j = (∑ j, β j * z * α j) * F
  lin' (z : Matrix ι κ ℤ) : F * ∑ j, α j * z * β j = (∑ j, α j * z * β j) * F'
  unit : ∃ u, ∑ j, (u * α j).trace • β j = 1

theorem averagingOperator_apply₂ {O : Type} [Ring O] [Algebra ℤ_[2] O] (Ψ Ψ' : Matrix ι ι ℤ) (F V : O) (x) : av 2 w Ψ Ψ' F V x =
    ∑ i, ∑ j, intMat O (ca w Ψ Ψ' i) * (scalar ι (cb F V j) * x * intMat O (ca w Ψ Ψ' j) * scalar ι (cb F V i)) := by
  have l (a b y : Matrix ι ι O) (j : Ind h) : ca w (LinearMap.mulLeft ℤ_[2] a) (.mulLeft _ b) j y = ca w a b j * y ∧
      cb (LinearMap.mulLeft ℤ_[2] a) (.mulLeft _ b) j y = cb a b j * y ∧
      ca w (LinearMap.mulRight ℤ_[2] a) (.mulRight _ b) j y = y * ca w a b j ∧
      cb (LinearMap.mulRight ℤ_[2] a) (.mulRight _ b) j y = y * cb a b j := by
    obtain ⟨_ | _, j⟩ := j <;>
      simp only [ca, cb, cond, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.smul_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, and_self]
  have m (j) : ca w (intMat O Ψ) (intMat O Ψ') j = intMat O (ca w Ψ Ψ' j) := 
    map_casimirLeft (F := Ψ) (V := Ψ') ((Int.castRingHom O).mapMatrix (m := ι)) j
  rw [av, casimir_eq (LinearMap.commute_mulLeft_right _ _), casimir_eq (LinearMap.commute_mulLeft_right _ _).symm, Finset.sum_mul_sum]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, l, m, map_casimirRight]

theorem rel_of {F V : Matrix ι ι ℤ} (root : aeval F w.P = 0) (e : F * V = w.p) : Rel w F V := by
  obtain ⟨O, _, _, j, inj, r⟩ := Ops.exists_overring (h := h) (c₀ := c₀) ι
  exact .of_map (.of_isRoot (r _ _ _ root e)) inj

theorem cas (H : Frames h c₀) {F V : Matrix κ κ ℤ} (root : aeval F w.P = 0) (e : F * V = w.p) :
    IsCasimirElement (H.D w).F F (ca w (H.D w).F (H.V w)) (cb F V) := by
  have r := rel_of (H.D w).root (H.mul_V w)
  have r' := rel_of root e
  refine ⟨commute_casimirLeft r, fun z => ?_, fun z => ?_, ∑ i, H.u w 2 * ca w (H.D w).F (H.V w) i * H.u w 3 * cb (H.D w).F (H.V w) i, ?_⟩
  · have := slide r r' true 1 (fun x y => y * z * x) (fun _ _ _ => Matrix.mul_add ..) (by simp [Matrix.add_mul])
    simpa only [cond, pow_one, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, (commute_casimirLeft r _).eq] using this.symm
  · have := slide r r' true 1 (fun x y => x * z * y) (by simp [Matrix.add_mul]) fun _ _ _ => Matrix.mul_add ..
    simpa only [cond, pow_one, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, (commute_casimirRight r' _).eq] using this
  obtain ⟨O, _, _, φ, inj, isRoot⟩ := Ops.exists_overring (h := h) (c₀ := c₀) κ
  have := H.averageEntry (ℓ := 2) 1 (isRoot _ _ _ root e)
  rw [averagingOperator_apply₂, map_one, mul_one] at this
  refine inj (.trans ?_ (this.trans (map_one φ).symm))
  simp only [Finset.sum_mul, trace_sum, Finset.sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc _ (cb _ _ i)]
  rw [show cb (H.D w).F (H.V w) i = _ ^ _ from rfl, slide r r' _ _ (fun x y => (H.u w 2 * ca w (H.D w).F (H.V w) i * H.u w 3 * x).trace • y)
    (fun _ _ _ => by rw [mul_add, trace_add, add_smul]) fun _ _ _ => smul_add .., map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have c : Commute (cb F V i) (cb F V j) := .pow_pow (by
    cases i.1 <;> cases j.1; exacts [rfl, r'.commute.symm, r'.commute, rfl]) _ _
  have s (A : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ) (x : O) (y : Matrix _ (HomologyBasisIndex (8 * h)) O) :
      scalar _ x * (intMat O A * y) = intMat O A * (scalar _ x * y) := by
    rw [← mul_assoc, ← mul_assoc]; congr 1; ext; simp [Int.cast_comm]
  simp only [map_casimirRight, mul_assoc, s, ← map_mul]
  simp only [← mul_assoc, ← int_mul]
  rw [← cb, c, map_zsmul, zsmul_eq_mul, int_trace]
  simp [trace, Finset.sum_mul, add_mul]

theorem exists_retraction {M V : Type} [AddCommGroup M] [Module.Finite ℤ M] [AddCommGroup V] [Module ℝ V] (φ : M →+ V) :
    ∃ π : M →+ M, (∀ x, φ (π x) = 0) ∧ ∀ x, φ x = 0 → π x = x := by
  have := IsAddTorsionFree.of_isTorsionFree ℝ V
  obtain ⟨s, e⟩ := φ.toIntLinearMap.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  refine ⟨(LinearMap.id - s ∘ₗ φ.toIntLinearMap.rangeRestrict).toAddMonoidHom, fun x => ?_, fun x z => ?_⟩
  · exact (φ.map_sub _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (φ.toIntLinearMap.rangeRestrict x))).symm)
  · exact sub_eq_self.2 ((congrArg s (Subtype.ext z : φ.toIntLinearMap.rangeRestrict x = 0)).trans s.map_zero)

theorem Pol.exists_retraction (A : Pol ι) (B : Pol κ) : ∃ π : Matrix κ ι ℤ →+ Matrix κ ι ℤ,
    (∀ x, A.Hom B (intMat ℝ (π x))) ∧ ∀ x, A.Hom B (intMat ℝ x) → π x = x := by
  simpa only [AddMonoidHom.mk'_apply, sub_eq_zero, Hom] using
    Lifts.exists_retraction (.mk' (fun x : Matrix κ ι ℤ => B.J * intMat ℝ x - intMat ℝ x * A.J) fun _ _ => by
      simp only [int_add, Matrix.mul_add, Matrix.add_mul]; abel)

theorem expand (π : Matrix κ ι ℤ →+ N) (x) : ∑ k : κ × ι, x k.1 k.2 • π (single k.1 k.2 1) = π x := by
  conv_rhs => rw [matrix_eq_sum_single x]
  simp [Fintype.sum_prod_type, ← map_zsmul]

def IsPair {K : Type} [Fintype K] (α : J → Matrix ι ι ℤ) (β : J → Matrix κ κ ℤ) (f : K → Matrix κ ι ℤ) (g : K → Matrix ι κ ℤ) : Prop :=
  ∀ a b c d, ∑ k, f k c b * g k a d = ∑ j, α j a b * β j c d

theorem IsPair.symm {K : Type} [Fintype K] {α : J → Matrix ι ι ℤ} {β : J → Matrix κ κ ℤ} {f : K → _} {g} (P : IsPair α β f g) :
    IsPair β α g f := fun a b c d => by simpa only [mul_comm] using P c d a b

def gens (α : J → Matrix ι ι ℤ) (β : J → Matrix κ κ ℤ) (k : ι × κ) : Matrix κ ι ℤ := ∑ j, β j * single k.2 k.1 (1 : ℤ) * α j

theorem gens_apply (α : J → Matrix ι ι ℤ) (β : J → Matrix κ κ ℤ) (k c b) : gens α β k c b = ∑ j, α j k.1 b * β j c k.2 := by
  simp [gens, Matrix.sum_apply, mul_apply, single_apply, ite_and, mul_comm]

theorem isPair (α : J → Matrix ι ι ℤ) (β : J → Matrix κ κ ℤ) (π : Matrix ι κ ℤ →+ Matrix ι κ ℤ)
    (e : ∀ k, π (gens β α k) = gens β α k) : IsPair α β (gens α β) fun k => π (single k.1 k.2 1) := fun a b c d => by
  have := congrFun₂ ((expand π _).trans (e (c, b))) a d
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gens_apply, mul_comm (β _ _ _)] using this

theorem IsPair.sum {K R : Type} [Fintype K] [CommRing R] {α : J → Matrix ι ι ℤ} {β : J → Matrix κ κ ℤ} {f : K → _} {g}
    (P : IsPair α β f g) (u : Matrix ι ι R) : ∑ k, intMat R (f k) * u * intMat R (g k) = ∑ j, (u * intMat R (α j)).trace • intMat R (β j) := by
  induction u using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => simp [Matrix.mul_add, Matrix.add_mul, add_smul, Finset.sum_add_distrib, a, b]
  | h_std_basis b a x =>
    ext c d
    have := congrArg (fun n : ℤ => x * n) (P a b c d)
    simp only [trace_single_mul]
    simpa [Matrix.sum_apply, mul_apply, single_apply, ite_and, Finset.mul_sum, mul_assoc, mul_left_comm] using this

theorem exists_trace {R : Type} [CommRing R] (A : Pol ι) (U : Matrix ι ι R)
    (int : ∀ k, A.Hom A (intMat ℝ k) → ∃ n : ℤ, (U * intMat R k).trace = n) :
    ∃ u, ∀ k, A.Hom A (intMat ℝ k) → (intMat R u * intMat R k).trace = (U * intMat R k).trace := by
  obtain ⟨π, hom, id⟩ := A.exists_retraction A
  choose n hn using fun b a => int _ (hom (single a b 1))
  refine ⟨.of n, fun k hk => ?_⟩
  have := expand (.mk' (fun k => (U * intMat R (π k)).trace) fun _ _ => by simp only [map_add, int_add, mul_add, trace_add]) k
  simp only [AddMonoidHom.mk'_apply, hn, id k hk] at this
  rw [← this, trace_mul_comm]
  simp [trace, mul_apply, Fintype.sum_prod_type]

end ShtukaTheory.Abelian.Order.Lifts
