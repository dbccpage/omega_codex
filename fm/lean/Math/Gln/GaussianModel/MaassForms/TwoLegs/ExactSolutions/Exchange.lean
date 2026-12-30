import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Rank
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.DifferentialOperators

noncomputable section
namespace Maass.Legs.Exact
open GaussianFoundations Polynomial Finset Filter Topology
open Blocks.Jet (Short Tame TamePoly dvd_hasseDeriv)
open scoped Classical Kronecker
variable {τ : Scale} {F : Type} [Field F]

def taylorAt (a : F) (k l : ℕ) (f : F[X]) : F[X] := ∑ j ∈ range k, (C a - X) ^ j * hasseDeriv j (hasseDeriv l f)

theorem linear_taylorAt (a : F) (k l) : IsLinearMap F (taylorAt a k l) := by constructor <;> simp [taylorAt, mul_add, sum_add_distrib, Finset.smul_sum]

theorem dvd_taylorAt_sub (a : F) (k l f) : (X - C a) ^ k ∣ taylorAt a k l f - C ((taylor a f).coeff l) := by
  rw [taylorAt, taylor_coeff]
  induction hasseDeriv l f using Polynomial.induction_on' with
  | add p q h h' => simpa [mul_add, sum_add_distrib, add_sub_add_comm] using h.add h'
  | monomial n c =>
    have e : C (eval a (monomial n c)) = ∑ j ∈ range (k + (n + 1)), (C a - X) ^ j * hasseDeriv j (monomial n c) := by
      rw [eventually_constant_sum (N := n + 1) (fun j l => by simp [Nat.choose_eq_zero_of_lt l]) (by simp), eval_monomial, C_mul, C_pow]
      nth_rw 1 [← sub_add_cancel (C a) X]
      rw [add_pow, mul_sum]; congr! 1; rw [hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial]; simp; ring
    rw [e, sum_range_add, sub_add_cancel_left, dvd_neg]
    exact dvd_sum fun j _ => (pow_dvd_pow_of_dvd_of_le (dvd_sub_comm.1 dvd_rfl) (by simp)).mul_right _

theorem natDegree_taylorAt (a : F) (k l f) : (taylorAt a k l f).natDegree ≤ f.natDegree := natDegree_sum_le_of_forall_le _ _ fun j _ => by
  obtain h | h := lt_or_ge (hasseDeriv l f).natDegree j
  · simp [hasseDeriv_eq_zero_of_lt_natDegree _ _ h]
  have := natDegree_hasseDeriv_le f l
  exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le j (m := 1) (by compute_degree)) (natDegree_hasseDeriv_le ..)).trans (by omega)

variable [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (T T' : Polys 𝓜) (a : F) {k : τ → ℕ}
  {A A' : τ → F[X] → F[X]} {B B' : τ → ℕ → F[X] → F[X] → F[X]} {x : Unit → L.M} {Y : L.Sub Unit}

theorem dvd_taylorAt {G f : F[X]} {m k k' l : ℕ} (h : G ^ m ∣ f) (le : l ≤ k) : G ^ m ∣ G ^ (k + k') * taylorAt a k' l f := by
  refine Dvd.dvd.trans ?_ (mul_dvd_mul_left _ (dvd_sum (a := G ^ (m - (k + k'))) fun j n =>
    ((pow_dvd_pow _ (by simp at n; omega)).trans (dvd_hasseDeriv (dvd_hasseDeriv h l) j)).mul_left _))
  rw [← pow_add]; exact pow_dvd_pow _ (by omega)

def IsPairing (B : τ → ℕ → F[X] → F[X] → F[X]) : Prop := ∀ ⦃σ : Type⦄ (e : σ → τ) ⦃l f φ⦄, Short (fun s => τ.N (e s)) l → TamePoly (fun s => τ.N (e s)) f →
  TamePoly (fun s => τ.N (e s)) φ → TamePoly (fun s => τ.N (e s)) fun s => B (e s) (l s) (f s) (φ s)

variable (k B) in
def pairMat (i) : Matrix (T'.ι i × T.ι i) (T'.ι i × T.ι i) F :=
  .of fun u v => ∑ l ∈ range (k i), T'.coord i u.1 (B i l (T.poly i v.2) (T'.poly i v.1)) * T.coord i u.2 ((X - C a) ^ l)

theorem admissible_pairMat (s : Short τ.N k) (h : IsPairing B) : Adic.Admissible (pairMat T T' a k B) := by
  obtain ⟨⟨_, m, t⟩, _, m', t'⟩ := And.intro T.exists_tame T'.exists_tame
  refine admissible_of_tame (m.and m') fun _ e g u v => ?_
  simp only [pairMat, Matrix.of_apply]
  refine .sum (s.comp e) fun f l s => ?_
  replace t := t (fun s => e (f s)) fun _ => (g _).1
  replace t' := t' (fun s => e (f s)) fun _ => (g _).2
  exact ((t' _).2 (h _ s (t _).1 (t' _).1)).mul ((t _).2 (.pow _ s))

section
variable (d : Disjoint T'.chart.sites T.chart.sites) (s : Short τ.N k) (b : IsPairing B)

variable (k B) in
def pairOp : L.Map Unit Unit := op 𝓜 (T'.chart.tens T.chart d) (pairMat T T' a k B)

theorem op_tens {ι κ : τ → Type} (R : Chart ι) (R' : Chart κ) (d) {a b} (h : Adic.Admissible a) (h' : Adic.Admissible b) (x) :
    op 𝓜 (R.tens R' d) (fun i => a i ⊗ₖ b i) x = op 𝓜 R a (op 𝓜 R' b x) := congr($(𝓜.act_tens R R' d h h') x)

include s b

theorem op_pairOp (h : IsOp A) (e : ∀ᶠ i in τ.𝒰, ∀ l < k i, ∀ f φ, (B i l f φ).natDegree < T'.len i ∧ A i (B i l f φ) = B' i l f φ) (x) :
    T'.op A (pairOp T T' a k B d x) = pairOp T T' a k B' d x := by
  have m := admissible_pairMat T T' a s b
  have n := T'.admissible_mat h
  have r := n.kronecker (.one (ι := T.ι))
  have one := op_tens (𝓜 := 𝓜) _ _ d .one .one (pairOp T T' a k B d x)
  simp only [Matrix.one_kronecker_one, pairOp, op_op _ _ .one m, one_mul] at one
  rw [pairOp, one, Polys.op, op_op _ _ n .one]; simp only [mul_one]
  rw [← op_tens _ _ d n .one, op_op _ _ r m, op_congr (b := pairMat T T' a k B') _ _ ?_ (r.mul m (by simpa using T'.len_poly.mul T.len_poly)), pairOp]
  filter_upwards [e, T'.expand] with i e k
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq,
    mem_univ, ite_true]
  simp only [pairMat, Matrix.of_apply, mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]; refine sum_congr rfl fun l m => ?_
  obtain ⟨lt, e⟩ := e l (mem_range.1 m) (T.poly i v.2) (T'.poly i v.1)
  rw [← sum_mul, ← e]; congr 1
  conv_rhs => rw [← k _ lt]
  exact T'.mat_mul (h.1 i) (fun w _ => T'.coord i w _) u.1 u.1

theorem pairOp_mem (h : IsOp A) (lin : ∀ i l φ, IsLinearMap F (B i l · φ)) (le : ∀ i f, (A i f).natDegree ≤ f.natDegree) (o : On T.sitesᶜ Y)
    (o' : On T'.sitesᶜ Y) (y : T.op A x ∈ Y) : pairOp T T' a k (fun i l f => B i l (A i f)) d x ∈ Y := by
  have m := admissible_pairMat T T' a s b
  have n := T.admissible_mat h
  have r := (Adic.Admissible.one (ι := T'.ι)).kronecker n
  have := op_mem 𝓜 (T'.chart.tens T.chart d) m (by simpa using! On.inter o' o) (op_mem 𝓜 T'.chart .one o' y)
  rwa [Polys.op, ← op_tens _ _ d .one n, op_op _ _ m r,
    op_congr (b := pairMat T T' a k fun i l f => B i l (A i f)) _ _ ?_ (m.mul r (by simpa using T'.len_poly.mul T.len_poly))] at this
  filter_upwards [T.expand] with i e
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, one_mul, mul_zero, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  simp only [pairMat, Matrix.of_apply, sum_mul]
  rw [Finset.sum_comm]; refine sum_congr rfl fun l _ => ?_
  rw [← e _ ((le i _).trans_lt (T.degree_lt i v.2)), ← (lin i l _).mk'_apply, map_sum, map_sum, sum_mul]
  congr! 1; simp [Polys.mat]; ring

end

def _root_.Maass.Legs.Polys.jets (X : Marked F L) (s : ℝ) (a : F) (η D : ℝ) : L.Sub Unit := (T.cut a η).image (T.sols X s ⊓ T.low D)

variable {a} in
theorem exchange {M : Marked F L} {s η η' D D' : ℝ} (d : Disjoint T'.sites T.sites) (o : ∀ b, On T.sitesᶜ (M b)) (o' : ∀ b, On T'.sitesᶜ (M b)) (top : M a = ⊤)
    (p : 0 ≤ η) (p' : 0 ≤ η') (q : 0 ≤ D) (lt : D + #M.support * (η + η') + η' < D') (le : D' ≤ T'.width) :
    T.jets M s a η D ⊓ T'.low η' ≤ T'.jets M s a η' D' := by
  intro y m
  obtain ⟨⟨x, ⟨sol, low⟩, rfl⟩, m⟩ := (Lin.Sub.mem_inf.1 m).imp_left Lin.Map.mem_image.1
  replace d := disjoint_coe.1 d
  have h := IsLen.floor (τ := τ) p
  have h' := IsLen.floor (τ := τ) p'
  let G := ∏ b ∈ M.support, (X - C b)
  obtain ⟨U, V, u, -, e⟩ := coprime_pow (G := G) (.prod_left fun b m => isCoprime_of_ne (b := a) fun e => M.mem_support.1 m (e ▸ top)) (h.add h').1 h'.1
  let B (i : τ) l f φ := (U i * φ) %ₘ (X - C a) ^ ⌊η' * τ.N i⌋₊ * (G ^ (⌊η * τ.N i⌋₊ + ⌊η' * τ.N i⌋₊) * taylorAt a ⌊η' * τ.N i⌋₊ l f)
  have b : IsPairing B := fun _ e _ _ _ l f φ => ((modulus a η').op.2 e ((u.comp e).mul φ)).mul <| (TamePoly.pow _ ((h.add h').1.comp e)).mul <|
    .sum (h'.1.comp e) fun e _ j => (TamePoly.pow _ j).mul (((f.deriv l).comp e).deriv j)
  have lin i l φ : IsLinearMap F (B i l · φ) := by constructor <;> simp [B, (linear_taylorAt ..).1, (linear_taylorAt ..).2, mul_add]
  have r := modulus (τ := τ) (0 : F) D
  let B' i l f := B i l (f %ₘ (X - C 0) ^ ⌊D * τ.N i⌋₊)
  have b' : IsPairing B' := fun _ e _ _ _ l f => b e l (r.op.2 e f)
  have deg {n : τ → ℕ} {w} (t : Tendsto (fun i => (n i / τ.N i : ℝ)) τ.𝒰 (𝓝 w)) (le : D' ≤ w) : ∀ᶠ i in τ.𝒰, ∀ l f φ, (B' i l f φ).natDegree < n i :=
    (eventually_lt (h'.add (((h.add h').mul #M.support).add (.floor q))).2 t (by linarith)).mono fun i lt l f φ => lt.trans_le' <|
      natDegree_mul_le_of_le ((natDegree_modByMonic_le _ ((modulus a η').1 i)).trans (by simp)) <| natDegree_mul_le_of_le (by simp [G, mul_comm]) <|
        (natDegree_taylorAt ..).trans ((natDegree_modByMonic_le _ (r.1 i)).trans (by simp))
  have cut (c : F) (t : ℝ) {E : τ → ℕ → F[X] → F[X] → F[X]} (e : ∀ᶠ i in τ.𝒰, ∀ l < ⌊η * τ.N i⌋₊, ∀ f φ, B' i l f φ %ₘ (X - C c) ^ ⌊t * τ.N i⌋₊ = E i l f φ) :
      T'.cut c t (pairOp T T' a (⌊η * τ.N ·⌋₊) B' d x) = pairOp T T' a (⌊η * τ.N ·⌋₊) E d x :=
    op_pairOp T T' a d h.1 b' (modulus c t).op (by filter_upwards [e, deg T'.tendsto le] with i e k l m f φ using ⟨k .., e l m ..⟩) x
  have low' : pairOp T T' a (⌊η * τ.N ·⌋₊) B' d x ∈ T'.low D' := by
    refine Lin.Map.mem_image.2 ⟨_, trivial, cut _ _ ((deg (IsLen.floor' D').2 (le_max_left ..)).mono fun i k l _ f φ => ?_)⟩
    exact (modByMonic_eq_self_iff ((modulus 0 D').1 i)).2 (degree_lt_degree (by simpa using k ..))
  refine Lin.Map.mem_image.2 ⟨_, ⟨(T'.mem_sols o').2 ⟨T'.low_le_whole _ low', fun c => ?_⟩, low'⟩, ?_⟩
  · by_cases n : M c = ⊤; simp [n]
    have q := modulus (τ := τ) c s
    refine (cut c s (.of_forall fun i l lt f φ => ?_)).symm ▸ pairOp_mem T T' a d h.1 (B := fun i l f φ => B i l f φ %ₘ (X - C c) ^ ⌊s * τ.N i⌋₊)
      (fun _ e _ _ _ l f φ => q.op.2 e (b e l f φ)) (q.op.comp r.op) (fun i l φ => ((q.op.1 i).mk' ∘ₗ (lin i l φ).mk').isLinear)
      (fun _ _ => natDegree_modByMonic_le_left.trans natDegree_modByMonic_le_left) (o c) (o' c) ?_
    · refine (modByMonic_eq_of_dvd_sub (q.1 i) ?_).symm
      rw [← (lin i l φ).map_sub]
      exact ((dvd_taylorAt a (dvd_modByMonic_sub ..) lt.le).trans
        (mul_dvd_mul_right (pow_dvd_pow_of_dvd (dvd_prod_of_mem (X - C ·) (M.mem_support.2 n)) _) _)).mul_left _
    · rw [← T.op_rem q.op r (.of_forall fun _ _ => rfl), ← Polys.cut, T.cut_of_mem 0 low]; exact ((T.mem_sols o).1 sol).2 c
  have q := modulus (τ := τ) a η
  rw [cut a η' (E := fun i l f φ => (taylor a (f %ₘ (X - C 0) ^ ⌊D * τ.N i⌋₊)).coeff l • (φ %ₘ (X - C a) ^ ⌊η' * τ.N i⌋₊)) (.of_forall fun i l _ f φ => ?_)]
  · conv_rhs => rw [← T'.cut_of_mem a m, ← T.cut_of_mem 0 low]
    refine Eq.trans ?_ (congrArg _ (T.op_rem q.op r (.of_forall fun _ _ => rfl) x).symm)
    refine Eq.trans ?_ (op_tens _ _ d (T'.admissible_mat (modulus a η').op) (T.admissible_mat (q.op.comp r.op)) x)
    refine congrArg (op 𝓜 _ · x) ?_
    ext i u v
    simp only [pairMat, Polys.mat, Matrix.kroneckerMap_apply, Matrix.of_apply, (div_mod_pow _ a ⌊η * τ.N i⌋₊).2, map_sum, C_mul', map_smul, smul_eq_mul, mul_sum]
    congr! 1; ring
  rw [← smul_modByMonic]; refine modByMonic_eq_of_dvd_sub ((modulus a η').1 i) (AdjoinRoot.mk_eq_mk.1 ?_)
  simp only [B', B, map_mul, AdjoinRoot.mk_eq_mk.2 (dvd_taylorAt_sub ..), AdjoinRoot.mk_eq_mk.2 (dvd_modByMonic_sub ..), ← C_mul']
  generalize (taylor a _).coeff l = c
  simp only [← map_mul]; exact AdjoinRoot.mk_eq_mk.2 ⟨-V i * C c * φ, by linear_combination C c * φ * e i⟩

end Maass.Legs.Exact
