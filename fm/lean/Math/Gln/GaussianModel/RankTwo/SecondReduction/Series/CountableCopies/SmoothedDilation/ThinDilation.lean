import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.DiagonalBlocks
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.EulerOperators

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Gauss Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} {κ : Type} [Finite κ] {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L}

def blocks (f : κ → L.Map Unit Unit) : L.Map κ κ := (Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.pi f).comp (.ofMat (.pull Prod.fst)))

theorem blocks_apply (f : κ → L.Map Unit Unit) (x) : blocks f x = fun k => f k (fun _ => x k) () := by ext; simp [blocks]

theorem hasMap_blocks {P : Class L} {f : κ → L.Map Unit Unit} (h : ∀ k, P.HasMap (f k)) : P.HasMap (blocks f) := .comp (.ofMat _) (.comp (.pi h) (.ofMat _))

variable (Q) in
abbrev degrees (k : κ) (i : τ) (l : ℕ) : ℕ := l + Q i * Finite.equivFin κ k

variable (Q Q') in
def swap (i : τ) : Fin (Q.mul Q' i) ≃ Fin (Q'.mul Q i) := (Q.split Q' i).trans ((Equiv.prodComm ..).trans (Q'.split Q i).symm)

variable (𝒥) in
def transpose : Acts (Q'.mul Q) R L where
  act a := 𝒥.act fun i => (a i).submatrix (swap Q Q' i) (swap Q Q' i)
  act_one := by simp only [Matrix.submatrix_one_equiv, 𝒥.act_one]
  act_congr h e := 𝒥.act_congr (h.submatrix ..) (e.mono fun _ e => by rw [e])
  act_add h k := 𝒥.act_add (h.submatrix ..) (k.submatrix ..)
  act_mul h k := by rw [← 𝒥.act_mul (h.submatrix ..) (k.submatrix ..)]; simp only [Matrix.submatrix_mul_equiv]

variable [PolyClosed R]

theorem Kron.widens (j : Kron 𝒜 ℬ 𝒥) : ℬ.Widens (transpose 𝒥) := fun a h => by
  rw [← one_mul (ℬ.act a), ← 𝒜.act_one, ← j.kronecker .one h]
  refine congrArg 𝒥.act ?_
  have e (i p) : finProdFinEquiv.symm (swap Q Q' i p) = (Q.split Q' i p).swap := finProdFinEquiv.symm_apply_apply _
  ext i p q
  exact (congrArg₂ (Matrix.kronecker (a i) 1) (e i p) (e i q)).trans (mul_comm ..)

variable (𝒜) in
theorem op_eq_blocks {ι : τ → Type} [∀ i, Fintype (ι i)] (A : Space Q ι κ) (e : ∀ i, Function.Bijective (A.emb i)) {a} {b : κ → ∀ i, Matrix _ _ _} [DecidableEq κ]
    (h : ∀ i u v, a i u v = if (A.emb i u).1 = (A.emb i v).1 then b (A.emb i u).1 i (A.emb i u).2 (A.emb i v).2 else 0) :
    𝒜.op A A a = blocks fun k => 𝒜.act (b k) := by
  classical
  have := Fintype.ofFinite κ
  have p (k' k) : A.part A a k' k = if k' = k then b k' else fun _ => 0 := by
    ext i u v
    obtain ⟨⟨x, m⟩, y, n⟩ := And.intro ((e i).2 (k', u)) ((e i).2 (k, v))
    trans a i x y
    · simp [Space.part_eq, Matrix.mul_apply, Space.mat, ← m, ← n, (e i).1.eq_iff]
    · rw [h, m, n]; split <;> simp [*]
  ext x k'
  rw [Acts.op_apply, Fintype.sum_eq_single k' fun _ n => by simp [p, n.symm]]; simp [p, blocks_apply]

theorem monomials_val (i) (u : Fin (Nat.card κ * Q i)) : degrees Q ((Space.monomials Q κ).emb i u).1 i ((Space.monomials Q κ).emb i u).2 = u := by
  simp [Space.monomials, degrees, Nat.mod_add_div]

theorem bijective_monomials (i) : Function.Bijective ((Space.monomials Q κ).emb i) := Equiv.bijective _

theorem dilate_eq_blocks (t) : dilate κ 𝒜 t = blocks fun k => weight 𝒜 fun i l => t i ^ degrees Q k i l := by
  classical
  refine op_eq_blocks 𝒜 _ bijective_monomials fun i u v => ?_
  simp only [Matrix.diagonal_apply, ← ite_and, ← Prod.ext_iff, (bijective_monomials i).1.eq_iff, monomials_val]
  simp only [operMatrix, Matrix.of_apply, comp_C_mul_X_coeff, coeff_X_pow]; grind

variable [Q'.Linear]

theorem thin_mem (j : Kron 𝒜 ℬ 𝒥) {k : ℕ} {a} (m : a ∈ integralFunctions₂ R) {ε δ : ℝ} (l : ∀ i u v, Block Q k i u v → Q'.len ε i + (u - v) ≤ Q'.len δ i) {x}
    (h : x ∈ kernelAt κ ℬ a δ) : (blocks fun b => thin 𝒥 (degrees Q' b) k) x ∈ kernelAt κ ℬ a ε := by
  classical
  let s (i) (j : ℕ × ℕ) : Qbar[X] := if Block Q k i j.1 j.2 then C ((j.1 - j.2).factorial : Qbar)⁻¹ * descPochhammer _ (j.1 - j.2) else 0
  have eval (i j) (n : ℕ) : (s i j).eval (n : Qbar) = if Block Q k i j.1 j.2 then (n.choose (j.1 - j.2) : Qbar) else 0 := by
    unfold s; split <;> simp [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_ne_zero]
  have o : Acts.IsOpers R fun i j => euler (s i j) := fun j => .of_monomials (fun _ => LinearMap.isLinear _) fun n h => by
    simp only [euler_X_pow, eval]
    exact .mul (.const (SumClosed.ite (fun _ => PolyClosed.choose h _) fun _ => SumClosed.zero)) (.X_pow h)
  have e : ((transpose 𝒥).opers κ κ fun i j => euler (s i j)) = blocks fun b => (transpose 𝒥).act fun i =>
      (thinMatrix Q Q' (degrees Q' b) k i).submatrix (finProdFinEquiv.symm · |>.swap) (finProdFinEquiv.symm · |>.swap) := by
    refine op_eq_blocks _ _ (fun i => ((Equiv.prodAssoc ..).trans (.prodCongr (.refl κ) finProdFinEquiv)).bijective.comp
      ((bijective_monomials i).prodMap Function.bijective_id)) fun i u v => ?_
    refine .trans ?_ (congrArg (ite _ · 0) (congrArg₂ (fun p q => thinMatrix Q Q' _ k i (Prod.swap p) (Prod.swap q))
      (finProdFinEquiv.symm_apply_apply _).symm (finProdFinEquiv.symm_apply_apply _).symm))
    simp only [Space.widen, thinMatrix, Matrix.of_apply, Prod.swap_prod_mk, monomials_val, ← ite_and, ← and_assoc, ← Prod.ext_iff, (bijective_monomials i).1.eq_iff]
    simp only [Acts.opersMatrix, Matrix.of_apply, coeff_euler, eval, coeff_X_pow]; grind
  have e' : ((transpose 𝒥).opers κ κ fun i j => euler (s i j)) = blocks fun b => thin 𝒥 (degrees Q' b) k := by
    have k (i p) : (finProdFinEquiv.symm (swap Q Q' i p)).swap = Q.split Q' i p := congrArg Prod.swap (finProdFinEquiv.symm_apply_apply _)
    exact e.trans (congrArg blocks (funext fun b => congrArg 𝒥.act (by ext i p q; exact congrArg₂ (thinMatrix Q Q' _ _ i) (k i p) (k i q))))
  rw [← e', kernelAt, mem_ker, j.widens.rem_opers o (isMonic_at m ε) (isMonic_at m δ) (.of_forall fun i u p d v => ?_), mem_ker.1 h, map_zero, map_zero]
  rw [cut_eq_self (by rw [degree_lt_iff_coeff_zero] at d ⊢; simp +contextual [coeff_euler, d])]
  unfold s; split
  · exact dvd_euler ((natDegree_C_mul_le ..).trans (descPochhammer_natDegree ..).le) ((pow_dvd_pow _ (l _ _ _ ‹_›)).trans v)
  · simp

end RankTwoForms.Integers.Series.Smooth
