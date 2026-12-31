import Gln.GaussianModel.SteinbergForms.Deformation.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Length
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open Fintype (card)
open Maass.Adic (incl)

attribute [-instance] NumberField.IsCMField.starRing

variable {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {a : Bop K} {I J M N X : K.Mod Unit} {β : Type}

theorem act_finsetSup (a : K.Map Unit Unit) (s : Finset β) (M : β → K.Mod Unit) : a.act (s.sup M) = s.sup fun j => a.act (M j) :=
  Finset.apply_sup_eq_sup_comp _ (act_sup a) (act_bot a)

theorem act_eq_mul (h : a.On S) (m : Lies Sᶜ M) : a.val.act M = a.lattice * M := by
  have := act_smul (a := a.val) (M := ball 0) m (by simpa [Bop.On] using h) (by simp)
  rw [← mul_eq_smul, ← mul_eq_smul, mul_ball_eq, twist_zero] at this
  exact this.trans (mul_comm ..)

theorem len_act_of_on (h : a.On S) (m : Lies Sᶜ M) (n : Lies Sᶜ N) (w : M ≲ N) : len (a.val.act M) (a.val.act N) = a.rank * len M N := by
  rw [act_eq_mul h m, act_eq_mul h n, len_mul_right _ _ _ w ⟨S, h.lattice, m⟩ ⟨S, h.lattice, n⟩, fibreRank_eq₂ _ a.lattice_within, Bop.span_lattice]; rfl

theorem len_le_of_act (u : K.Map Unit Unit) (w : I ≲ J) (h : u.act J ≤ N) (k : M ≤ u.act I ⊔ N) : len M N ≤ len I J := by
  have x := (w.act u).mono le_rfl h
  exact (len_mono_left k N (by within)).trans ((len_sup ..).trans_le ((len_mono_right _ h (w.act u)).trans (len_act_le u _ _ w)))

variable [SteinbergRankThree.Datum]

theorem len_sup_le_mul_gens (c : S.Countable) (i : Lies S I) (j : Lies S J) (x : Lies Sᶜ X) (w : I ≲ J) (l : I ≤ ball 0) (b : X ≤ ball 0) :
    len I (J ⊔ X) ≤ len I J * gens (ball 0) X := by
  obtain ⟨Q, q, s, e⟩ := exists_generators (ball 0) X
  obtain ⟨x', o, rfl⟩ := Bop.exists_lattice_off c x (.of_le b)
  obtain ⟨y, rfl⟩ := Bop.exists_lattice Q (.of_le q)
  obtain ⟨g, f, h⟩ := Bop.exists_perm_off c (fun _ : Unit => x') (fun _ => o) fun _ : Unit => y
  have h := (h ()).lattice
  have q : (g • y).lattice ≤ ball 0 := by simpa using (move g).mono q
  have s : ball 0 ≤ x'.lattice ⊔ (g • y).lattice := by rw [← f ()]; simpa using (move g).mono s
  have k : I ≤ I * (g • y).lattice ⊔ x'.lattice := calc
    I = I * ball 0 := by simp
    _ ≤ I * (x'.lattice ⊔ (g • y).lattice) := by gcongr
    _ ≤ _ := by rw [mul_sup_eq, sup_comm]; exact sup_le_sup_left (smul_le_self l) _
  have n : J * (g • y).lattice ≤ J := (mul_comm ..).trans_le (smul_le_self q)
  have v : I * (g • y).lattice ≲ J * (g • y).lattice := w.mul (.refl _)
  calc _ ≤ len (I * (g • y).lattice ⊔ x'.lattice) (J * (g • y).lattice ⊔ x'.lattice) := len_mono k (sup_le_sup_right n _) (by within)
    _ ≤ _ := len_sup_right _ _ _ v
    _ = _ := by rw [len_mul_left _ _ _ w, fibreRank_eq₂ _ (.of_le q), ← e, Bop.span_lattice, Bop.span_lattice]; exact congrArg _ (y.rank_perm g)

variable {σ : Scale} {ι κ μ ν : σ → Type} {𝕜 : Coef}

namespace IsInt
variable {a b : ∀ i, Matrix (ι i) (κ i) Cl}

theorem eventually (h : IsInt a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, Entries 𝕜.int (a i) :=
  let ⟨𝕜, h⟩ := h; (eventually_ge_atTop 𝕜).mono fun _ l => h.mono fun _ h u v => ⟨l (h u v).1, (h u v).2⟩

theorem ordinary (h : IsInt a) : Ordinary a := h.elim fun _ h => (OrdOver.of_int h).ordinary

theorem and {c : ∀ i, Matrix (μ i) (ν i) Cl} (h : IsInt a) (k : IsInt c) : ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, Entries 𝕜.int (a i) ∧ Entries 𝕜.int (c i) :=
  (h.eventually.and k.eventually).exists.imp fun _ h => h.1.and h.2

theorem one [∀ i, DecidableEq (ι i)] : IsInt fun i => (1 : Matrix (ι i) (ι i) Cl) := ⟨⊥, .of_forall fun _ => .one⟩

theorem zero : IsInt fun i => (0 : Matrix (ι i) (κ i) Cl) := ⟨⊥, .of_forall fun _ => .zero⟩

theorem add (h : IsInt a) (k : IsInt b) : IsInt fun i => a i + b i := (h.and k).imp fun _ h => h.mono fun _ h => h.1.add h.2

theorem mul [∀ i, Fintype (κ i)] {c : ∀ i, Matrix (κ i) (μ i) Cl} (h : IsInt a) (k : IsInt c) : IsInt fun i => a i * c i :=
  (h.and k).imp fun _ h => h.mono fun _ h => h.1.mul h.2

open scoped Kronecker in
theorem kronecker {c : ∀ i, Matrix (μ i) (ν i) Cl} (h : IsInt a) (k : IsInt c) : IsInt fun i => a i ⊗ₖ c i :=
  (h.and k).imp fun _ h => h.mono fun _ h _ _ => mul_mem (h.1 ..) (h.2 ..)

theorem submatrix (h : IsInt a) (e : ∀ i, μ i → ι i) (f : ∀ i, ν i → κ i) : IsInt fun i => (a i).submatrix (e i) (f i) :=
  h.imp fun _ h => h.mono fun _ h _ _ => h ..

theorem transpose (h : IsInt a) : IsInt fun i => (a i)ᵀ := h.imp fun _ h => h.mono fun _ h => h.transpose

protected theorem incl [∀ i, DecidableEq (ι i)] (e : ∀ i, κ i ↪ ι i) : IsInt fun i => incl Cl (e i) := one.submatrix _ _

theorem norm_le [AdicField σ K] {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : IsInt a) (R : Chart ι) : ‖ordOp K R a‖ ≤ 1 :=
  h.elim fun _ h => norm_ordOp_le_one R (h.mono fun _ h => h.norm_le)

end IsInt

theorem exists_sum_of_columns_le {l m n : Type} [Fintype β] [Fintype n] {a : Matrix m l Cl} {b : β → Matrix m n Cl}
    (h : 𝕜.columns a ≤ ⨆ j, 𝕜.columns (b j)) : ∃ v : β → Matrix n l Cl, (∀ j, Entries 𝕜.int (v j)) ∧ a = ∑ j, b j * v j := by
  classical
  have k (w) : a.col w ∈ ⨆ j ∈ Finset.univ, 𝕜.columns (b j) := by simpa using h (col_mem a w)
  choose x e using fun w => (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (k w)
  choose v i f using fun w j => mem_columns.1 (x w j).2
  refine ⟨fun j => .of fun u w => v w j u, fun _ _ _ => i .., ?_⟩
  ext u w
  have := congrFun (e w) u
  simp only [← f, Finset.sum_apply] at this
  simpa [Matrix.sum_apply, mul_apply, mulVec, dotProduct] using this.symm

variable [AdicField σ K] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (R : Chart ι)

section
variable [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] (e : ∀ i, κ i ↪ ι i) (f : ∀ i, μ i ↪ ι i) (g : ∀ i, ν i ↪ ι i)
  {a : ∀ i, Matrix (κ i) (μ i) Cl}

variable (K) in
def cross (a : ∀ i, Matrix (κ i) (μ i) Cl) : Bop K := ordOp K R fun i => (incl Cl (e i) * a i * (incl Cl (f i))ᵀ :)

theorem norm_cross (h : IsInt a) : ‖cross K R e f a‖ ≤ 1 := (((IsInt.incl e).mul h).mul (IsInt.incl f).transpose).norm_le R

theorem cross_self {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a) : ordOp K (R.comap e) a = cross K R e e a := ordOp_comap R e h

theorem cross_mul {b : ∀ i, Matrix (μ i) (ν i) Cl} (h : Ordinary a) (k : Ordinary b) :
    cross K R e f a * cross K R f g b = cross K R e g fun i => a i * b i := by
  classical
  have x (i) : (incl Cl (f i))ᵀ * incl Cl (f i) = 1 := by ext u v; simp [incl, mul_apply, one_apply]
  rw [cross, cross, cross, ← ordOp_mul R]
  congr 1; ext1 i; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (incl Cl (f i))ᵀ, x, Matrix.one_mul]

theorem lattice_cross_le [Fintype β] {b : β → ∀ i, Matrix (κ i) (κ i) Cl} (o : ∀ j, Ordinary (b j))
    (h : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ ⨆ j, 𝕜.columns (b j i)) :
    (cross K R e f a).lattice ≤ Finset.univ.sup fun j => (ordOp K (R.comap e) (b j)).lattice := by
  obtain ⟨v, h⟩ := skolem.1 (h.mono fun _ => exists_sum_of_columns_le)
  have i (j) : IsInt (v · j) := ⟨𝕜, h.mono fun _ h => h.1 j⟩
  refine Bop.lattice_le_sup_iff.2 ⟨fun j => cross K R e f (v · j), fun j => norm_cross R e f (i j), ?_⟩
  have k (j) := (i j).ordinary
  simp only [cross_self R e (o _), cross_mul R e e f (o _) (k _)]
  simp only [cross]; rw [← ordOp_sum R]
  exact ordOp_congr R (h.mono fun i h => by simp only [h.2, Matrix.mul_sum, Matrix.sum_mul])

end

theorem lattice_ordOp_le [Fintype β] {a} {b : β → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ j, Ordinary (b j))
    (h : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ ⨆ j, 𝕜.columns (b j i)) : (ordOp K R a).lattice ≤ Finset.univ.sup fun j => (ordOp K R (b j)).lattice := by
  obtain ⟨v, h⟩ := skolem.1 (h.mono fun _ => exists_sum_of_columns_le)
  have i (j) : IsInt (v · j) := ⟨𝕜, h.mono fun _ h => h.1 j⟩
  refine Bop.lattice_le_sup_iff.2 ⟨fun j => ordOp K R (v · j), fun j => (i j).norm_le R, ?_⟩
  have k (j) := (i j).ordinary
  simp only [← ordOp_mul R (o _) (k _)]
  rw [← ordOp_sum R]; exact ordOp_congr R (h.mono fun _ h => h.2)

theorem len_diagonal_pow_le (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {δ : ℝ} (p : 0 < δ) (k : ℕ) {e : ∀ i, ι i → ℕ} {r : ℝ}
    (h : ∀ᶠ i in σ.𝒰, (∀ u, e i u ≤ k) ∧ ∑ u, (e i u : ℝ) ≤ r * card (ι i)) :
    len (ordOp K R fun _ => 1).lattice (ordOp K R fun i => diagonal fun u => ellPow δ i ^ e i u).lattice ≤ (ordOp K R fun _ => 1).rank * δ * r ∧
      (ordOp K R fun _ => 1).lattice ≲ (ordOp K R fun i => diagonal fun u => ellPow δ i ^ e i u).lattice := by
  have o := (ordOp K R fun _ => 1).rank_nonneg
  induction k generalizing e r with
  | zero =>
    obtain ⟨i, _, -, l⟩ := (n.and h).exists
    have : 0 ≤ r := nonneg_of_mul_nonneg_left (l.trans' (by positivity)) (by exact_mod_cast Fintype.card_pos)
    rw [ordOp_congr R (a := fun i => diagonal _) (b := fun _ => 1) (h.mono fun i h => by simp [fun u => Nat.le_zero.1 (h.1 u)]), len_self]
    exact ⟨by positivity, .refl _⟩
  | succ k ih =>
    have int {d : ∀ i, ι i → Cl} (h : ∀ i u, d i u ∈ (⊥ : Coef).int) : IsInt fun i => diagonal (d i) := ⟨⊥, .of_forall fun i => .diagonal (h i)⟩
    have c (i : σ) : ellPow δ i ∈ (⊥ : Coef).int := by
      rw [ellPow, ← Int.toNat_of_nonneg (Int.floor_nonneg.2 (by positivity : 0 ≤ δ * σ.N i)), zpow_natCast]; exact pow_mem (natCast_mem ..) _
    have d (e : ∀ i, ι i → ℕ) := int fun i u => pow_mem (c i) (e i u)
    let P (i) : Matrix (ι i) (ι i) Cl := diagonal fun u => if e i u = 0 then 0 else 1
    let Q (i) : Matrix (ι i) (ι i) Cl := diagonal fun u => if e i u = 0 then 1 else 0
    have iP : IsInt P := int fun _ _ => by split_ifs <;> simp
    have iQ : IsInt Q := int fun _ _ => by split_ifs <;> simp
    have l {η : ℝ} (q : 0 < η) := @ih (fun i u => e i u - 1) (r - ordRank P + η) <| by
      have : ∀ᶠ i in σ.𝒰, (ordRank P - η) * card (ι i) ≤ (P i).rank := by
        by_contra x
        have := ordRank_le_of_rank (a := P) (r := ordRank P - η) n fun s l => (Ultrafilter.eventually_not.2 x).mono fun i x => by grw [not_le.1 x, l]
        linarith
      filter_upwards [h, this] with i h x
      refine ⟨fun u => by have := h.1 u; omega, ?_⟩
      have : (P i).rank + ∑ u, (e i u - 1) = ∑ u, e i u := by
        classical
        rw [rank_diagonal, Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by by_cases z : e i u = 0 <;> simp [z]; omega
      have := congrArg (Nat.cast (R := ℝ)) this
      push_cast at this; linarith [h.2]
    set D := ordOp K R fun i => diagonal fun u => ellPow δ i ^ e i u
    set D' := ordOp K R fun i => diagonal fun u => ellPow δ i ^ (e i u - 1)
    have x : D' = D' * ordOp K R P + D * ordOp K R Q := by
      rw [← ordOp_mul R (d _).ordinary iP.ordinary, ← ordOp_mul R (d _).ordinary iQ.ordinary, ← ordOp_add R ((d _).mul iP).ordinary ((d _).mul iQ).ordinary]
      refine congrArg (ordOp K R) (funext fun i => ?_); simp only [P, Q, diagonal_mul_diagonal, diagonal_add]; congr 1; ext u; split_ifs with z <;> simp [z]
    have y : scalarOp K (ellPow δ) * (D' * ordOp K R P) = D * ordOp K R P := by
      rw [← ordOp_mul R (d _).ordinary iP.ordinary, ← ordOp_mul R (d _).ordinary iP.ordinary, ← ordOp_smul R (.ellPow δ) ((d _).mul iP).ordinary]
      refine congrArg _ (funext fun i => ?_); simp only [P, diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext u
      by_cases z : e i u = 0 <;> simp [z, mul_pow_sub_one]
    have y : twist δ (D' * ordOp K R P).lattice ≤ D.lattice := by
      rw [← act_ellPow, ← Bop.lattice_mul, y]; exact Bop.lattice_mul_le D (iP.norm_le R)
    have x : D'.lattice ≤ (D' * ordOp K R P).lattice ⊔ D.lattice := by
      conv_lhs => rw [x]
      exact (Bop.lattice_add_le ..).trans (sup_le_sup_left (Bop.lattice_mul_le D (iQ.norm_le R)) _)
    have v : (D' * ordOp K R P).lattice ≲ D.lattice := ⟨δ, y⟩
    have w : D'.lattice ≲ D.lattice := Within.mono (by within) x le_rfl
    have z : len D'.lattice D.lattice ≤ δ * ((ordOp K R fun _ => 1).rank * ordRank P) := by
      grw [len_mono_left x _ (by within), len_sup, len_le_mul_rk p.le y, ← rank_ordOp R iP.ordinary, Bop.span_lattice]
      exact mul_le_mul_of_nonneg_left (Bop.rank_mul_le_right ..) p.le
    refine ⟨ge_of_tendsto (x := 𝓝[>] 0) (f := fun η => (ordOp K R fun _ => 1).rank * δ * (r + η))
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun η q => ?_), (l one_pos).2.trans w⟩
    linarith [len_triangle _ _ _ (l q).2 w, (l q).1]

theorem len_lattice_le (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {a b : ∀ i, Matrix (ι i) (ι i) Cl} (o : Ordinary b) {θ ε : ℝ}
    (h : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (a i) ∧ 𝕜.cube _ (ellPow θ i) ≤ 𝕜.columns (b i) ∧
      ordLen (𝕜.columns (a i)) (𝕜.columns (b i)) ≤ ε * σ.N i * card (ι i)) :
    len (ordOp K R a).lattice (ordOp K R b).lattice ≤ (ordOp K R fun _ => 1).rank * (2 * ε) := by
  choose y d e s using fun i => exists_smith (a i) (𝕜.columns (b i))
  have iy : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (y i) := h.mono fun i h => by
    have := (columns_le_cube' (a := a i) (one_mem 𝕜) one_ne_zero).2 (by simpa using h.1)
    simpa using (columns_le_cube' (one_mem 𝕜) one_ne_zero).1 ((e i).trans_le this)
  have oy : Ordinary y := IsInt.ordinary ⟨𝕜, iy⟩
  have le {a b} (o : Ordinary b) (h : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ 𝕜.columns (b i)) : (ordOp K R a).lattice ≤ (ordOp K R b).lattice := by
    simpa using lattice_ordOp_le (K := K) (𝕜 := 𝕜) (a := a) R (fun _ : Unit => o) (by simpa using h)
  have L : (1 : ℝ) < SteinbergRankThree.Datum.ℓ := one_lt_ell
  obtain ⟨C, l⟩ := exists_nat_ge θ
  have dv : ∀ᶠ i in σ.𝒰, ∀ u, d i u ∣ SteinbergRankThree.Datum.ℓ ^ (C * σ.N i) := by
    filter_upwards [h, iy] with i h iy
    refine (s i fun _ => _).1 (h.2.1 fun u => ⟨iy.coef.mulVec (fun _ => (Subtype.property _ : _ ∈ 𝕜.int).1) u, ?_⟩)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun v _ => ?_
    grw [norm_mul, iy.norm_le, one_mul]; push_cast
    rw [← ellPow_natCast, ellPow, ellPow, norm_zpow, norm_zpow, norm_ell]
    exact zpow_le_zpow_right_of_le_one₀ (by positivity) (inv_le_one_of_one_le₀ L.le) (by gcongr)
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => (ordOp K R fun _ => 1).rank * (2 * ε + δ))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) => ?_)
  let v (i u) := -Real.logb SteinbergRankThree.Datum.ℓ ‖(d i u).1‖
  have z : ∀ᶠ i in σ.𝒰, ∀ u, d i u ≠ 0 := dv.mono fun i h u => ne_zero_of_dvd_ne_zero (by simp [(Fact.out : SteinbergRankThree.Datum.ℓ.Prime).ne_zero]) (h u)
  have N (i) : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  obtain ⟨x, w⟩ := len_diagonal_pow_le (K := K) R n p ⌈2 * C / δ⌉₊ (e := fun i u => ⌈2 * (v i u / σ.N i) / δ⌉₊) (r := 2 * ε / δ + 1) <| by
    filter_upwards [h, dv, z] with i h dv z
    have := N i
    constructor
    · intro u; gcongr
      obtain ⟨c, e⟩ := dv u
      have l : ‖(SteinbergRankThree.Datum.ℓ : Cl) ^ (C * σ.N i)‖ ≤ ‖(d i u).1‖ := by
        rw [show (SteinbergRankThree.Datum.ℓ : Cl) ^ (C * σ.N i) = d i u * c from mod_cast e, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) c.2.2
      rw [norm_pow, norm_ell] at l
      have := Real.logb_le_logb_of_le L (by positivity) l
      rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one L] at this
      push_cast at this; rw [div_le_iff₀ (N i)]; simp only [v]; linarith
    · have q (u) : 0 ≤ v i u := neg_nonneg.2 (Real.logb_nonpos L (norm_nonneg _) (d i u).2.2)
      have k : ∑ u, v i u ≤ _ := (ordLen_smith (s i) z).ge.trans (e i ▸ h.2.2)
      refine (Finset.sum_le_sum fun u _ => (Nat.ceil_lt_add_one (by have := q u; positivity)).le).trans ?_
      grw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, k]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact le_of_eq (by field_simp)
  have c (i : σ) : ellPow δ i ∈ 𝕜.int := by
    rw [ellPow, ← Int.toNat_of_nonneg (Int.floor_nonneg.2 (by positivity : 0 ≤ δ * σ.N i)), zpow_natCast]; exact pow_mem (natCast_mem ..) _
  refine (len_le_of_act (ordOp K R y).val w ?_ (le_sup_of_le_left ?_)).trans (x.trans_eq (by field_simp))
  · rw [← Bop.lattice_mul, ← ordOp_mul R oy (IsInt.ordinary ⟨𝕜, .of_forall fun i => .diagonal fun _ => pow_mem (c i) _⟩)]
    refine le o ?_
    filter_upwards [z, (σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 2] with i z t
    refine (columns_mul_le_of (𝕜 := 𝕜) (s i) (fun u => ⟨_, pow_mem (c i) ⌈2 * (v i u / σ.N i) / δ⌉₊⟩) fun u => ?_)
    have z : (d i u).1 ≠ 0 := by simpa using z u
    refine ⟨⟨_, (inv_mul_mem_int (d i u).2.1 z).2 ⟨(pow_mem (c i) ⌈2 * (v i u / σ.N i) / δ⌉₊).1, ?_⟩⟩, Subtype.ext (mul_inv_cancel_left₀ z _).symm⟩
    rw [norm_pow, ellPow, norm_zpow, norm_ell, ← Real.logb_le_logb L (by positivity) (norm_pos_iff.2 z), Real.logb_pow, ← Real.rpow_intCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_inv,
      Real.logb_self_eq_one L]
    have k := Nat.le_ceil (2 * (v i u / σ.N i) / δ)
    generalize ⌈2 * (v i u / σ.N i) / δ⌉₊ = j at k
    rw [div_le_iff₀ p, ← mul_div_assoc, div_le_iff₀ (N i)] at k
    have := Int.lt_floor_add_one (δ * σ.N i)
    simp only [v] at k; nlinarith [j.cast_nonneg (α := ℝ)]
  · rw [← Bop.lattice_mul, ordOp_mul_one]; exact le oy (.of_forall fun i => (e i).ge)
where
  columns_mul_le_of {𝕜 : Coef} {n : Type} [Fintype n] [DecidableEq n] {y : Matrix n n Cl} {d : n → 𝕜.int} {Z : Submodule 𝕜.int (n → Cl)}
      (s : ∀ x : n → 𝕜.int, (y *ᵥ fun u => x u) ∈ Z ↔ ∀ u, d u ∣ x u) (x : n → 𝕜.int) (h : ∀ u, d u ∣ x u) :
      𝕜.columns (y * diagonal fun u => (x u).1) ≤ Z := columns_le.2 fun w => by
    convert (s (Pi.single w (x w))).2 fun u => by by_cases e : u = w <;> simp [e, h]
    ext u; simp [mulVec, dotProduct, Pi.single_apply, apply_ite Subtype.val]

end SteinbergForms.Deform
