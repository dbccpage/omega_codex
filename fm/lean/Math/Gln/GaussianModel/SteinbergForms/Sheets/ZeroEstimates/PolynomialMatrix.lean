import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackMatrices
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.GeneralPoints

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Matrix Polynomial Stack
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V α β γ : Type} [Fintype V] [DecidableEq V] {𝕜 : Coef}
  {f : Cl[X]} {r s : ℝ} {W W' U : Matrix V V Cl}

theorem int_mono {𝕜' : Coef} (l : 𝕜 ≤ 𝕜') : 𝕜.int ≤ 𝕜'.int := fun _ h => ⟨l h.1, h.2⟩

theorem norm_coeff_le (h : ∀ w, ‖w‖ ≤ 1 → ‖f.eval w‖ ≤ r) (n) : ‖f.coeff n‖ ≤ r := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_coeff_le f 1).exists
  obtain ⟨t, g⟩ := 𝕜.exists_general
  exact le_trans (show ‖f.coeff n‖₊ ≤ ‖f.eval t‖₊ by simpa using k t g n) (h t g.nnnorm.le)

theorem comp_mem {g : Cl[X]} (h : ∀ n, f.coeff n ∈ 𝕜) (k : ∀ n, g.coeff n ∈ 𝕜) (n) : (f.comp g).coeff n ∈ 𝕜 := by
  have L {f : Cl[X]} (h : ∀ n, f.coeff n ∈ 𝕜) : f ∈ lifts (algebraMap 𝕜.field Cl) := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (L h) (L k)
  rw [coe_mapRingHom, ← Polynomial.map_comp, coeff_map]; exact Subtype.prop _

theorem linear_mem {a b : Cl} (h : a ∈ 𝕜) (k : b ∈ 𝕜) (n) : (C a + C b * X).coeff n ∈ 𝕜 := by
  obtain _ | _ | n := n <;> simp [h, k, coeff_X]

theorem norm_mul_apply_le [Fintype β] {a : Matrix α β Cl} {b : Matrix β γ Cl} (p : 0 ≤ r) (q : 0 ≤ s) (h : ∀ u v, ‖a u v‖ ≤ r)
    (k : ∀ u v, ‖b u v‖ ≤ s) (u v) : ‖(a * b) u v‖ ≤ r * s := Adic.norm_dotProduct_le p q (h u) (k · v)

theorem aeval_entry (h : ∀ n, f.coeff n ∈ 𝕜 ∧ ‖f.coeff n‖ ≤ r) (w : W ∈ 𝕜.int.matrix) (u v) : aeval W f u v ∈ 𝕜 ∧ ‖aeval W f u v‖ ≤ r := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact ⟨sum_mem fun n _ => mul_mem (h n).1 (pow_mem w n u v).1, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0).2)
    fun n _ => (norm_mul_le_of_le (h n).2 (r₂ := 1) (pow_mem w n u v).2).trans (mul_one _).le⟩

theorem aeval_natural (h : ∀ n, ‖f.coeff n‖ ≤ 1) (w : W ∈ 𝕜.int.matrix) (w' : W' ∈ 𝕜.int.matrix) (l : ∀ u v, ‖(W * U - U * W') u v‖ ≤ r) (u v) :
    ‖(aeval W f * U - U * aeval W' f) u v‖ ≤ r := by
  have p := (norm_nonneg _).trans (l u v)
  have H (n : ℕ) (u v) : ‖(W ^ n * U - U * W' ^ n) u v‖ ≤ r := by
    induction n generalizing u v with
    | zero => simpa
    | succ n ih =>
      rw [show W ^ (n + 1) * U - U * W' ^ (n + 1) = W ^ n * (W * U - U * W') + (W ^ n * U - U * W' ^ n) * W' by simp only [pow_succ]; noncomm_ring]
      exact add_le ((norm_mul_apply_le zero_le_one p (pow_mem w n · · |>.2) l ..).trans (one_mul _).le)
        ((norm_mul_apply_le p zero_le_one ih (w' · · |>.2) ..).trans (mul_one _).le)
  simp only [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun n _ => (norm_mul_le_of_le (h n) (H n u v)).trans (one_mul _).le

def lift (W : Matrix V V Cl) (m : Matrix α β Cl[X]) : Matrix (V × α) (V × β) Cl := .of fun p q => aeval W (m p.2 q.2) p.1 q.1

theorem lift_C (m : Matrix α β Cl) : lift W (m.map C) = 1 ⊗ₖ m := by ext; simp [lift, algebraMap_matrix_apply, one_apply]
theorem lift_sub (m m' : Matrix α β Cl[X]) : lift W (m - m') = lift W m - lift W m' := by ext; simp [lift]
theorem lift_mul [Fintype β] (m : Matrix α β Cl[X]) (m' : Matrix β γ Cl[X]) : lift W (m * m') = lift W m * lift W m' := by
  ext; simp [lift, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem aeval_jordan {o} (f : Cl[X]) (d e) : aeval (jordan Cl o) f d e = (f * X ^ e.1).coeff d := by
  induction f using Polynomial.induction_on generalizing d with
  | C a => simp [algebraMap_matrix_apply, Fin.val_inj]
  | add f g a b => simp [add_mul, a, b]
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul, aeval_X, mul_assoc, ← sum_jordan]; simp only [Matrix.mul_apply, ih]

theorem aeval_thin (P : Stack σ) (w : Cl) (f : Cl[X]) (i) : aeval (P.thin (fun _ => w) i) f = 1 ⊗ₖ aeval (jordan Cl _) (Polynomial.taylor w f) := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, kronecker_smul]
  | add f g a b => simp [kronecker_add, a, b]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, taylor_mul _ _ X, map_mul _ (Polynomial.taylor _ _), ← one_mul (1 : Matrix (Fin P.n) _ Cl), mul_kronecker_mul]
    simp [Stack.thin, Algebra.algebraMap_eq_smul_one, kronecker_smul, kronecker_add, ← smul_one_eq_diagonal, add_comm]

variable {κ : σ → Type} {R : Chart κ} {m : ∀ i, Matrix (κ i) (κ i) Cl[X]}

def IntPoly (m : ∀ i, Matrix (κ i) (κ i) Cl[X]) : Prop := ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ u v n, (m i u v).coeff n ∈ 𝕜.int

theorem IntPoly.lift {P : Stack σ} {W : P.Mat} : IntPoly m → IsInt W → ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ u v, lift (W i) (m i) u v ∈ 𝕜 ∧ ‖lift (W i) (m i) u v‖ ≤ 1
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a ⊔ b, h.mono fun i h _ _ =>
    aeval_entry (fun n => int_mono le_sup_left (h _ _ n)) (fun u v => int_mono le_sup_right (k i u v)) ..⟩

theorem IntPoly.ordinary {P : Stack σ} {W : P.Mat} (h : IntPoly m) (k : IsInt W) : Ordinary fun i => Zeros.lift (W i) (m i) :=
  let ⟨𝕜, l⟩ := h.lift k; .of_le (r := 1) 𝕜 (by simpa only [one_pow])

variable (K R m) in
def liftOp (P : Stack σ) (W : P.Mat) : Bop K :=
  if d : Disjoint P.chart.sites R.sites then ordOp K (P.chart.tens R d) fun i => lift (W i) (m i) else 0

theorem Stack.Fits.disjoint {P : Stack σ} (f : P.Fits K R.sites) : Disjoint P.chart.sites R.sites := Finset.disjoint_coe.1 f.off.symm

variable (K R) in
theorem IntPoly.isNatural [∀ i, Fintype (κ i)] (h : IntPoly m) : IsNatural R.sites (liftOp K R m) where
  «on» P W := by unfold liftOp; split; exacts [(on_ordOp ..).mono (by simp), .zero]
  norm_le f w := by
    obtain ⟨_, l⟩ := h.lift w
    rw [liftOp, dite_eq_left f.disjoint]; exact norm_ordOp_le_one _ (l.mono fun _ l u v => (l u v).2)
  natural {P W W' U r} C f w w' o p l := by
    classical
    have a := h.ordinary w
    have b := h.ordinary w'
    have e := ordOp_kronecker (K := K) P.chart R f.disjoint o .one
    have o := o.kronecker (.one (ι := κ))
    have one : ordOp K R (fun _ => 1) = ordOp K (P.chart.tens R f.disjoint) fun _ => 1 := by
      simpa using (ordOp_one_kronecker (R := R) (a := fun _ => 1) f.one f.disjoint).symm
    simp only [liftOp, dite_eq_left f.disjoint]
    rw [← ordOp_mul_one _ fun i => Zeros.lift (W i) _, ← ordOp_one_mul _ fun i => Zeros.lift (W' i) _, ← one, mul_assoc,
      ← (commute_ordOp _ _ f.disjoint ..).eq, ← mul_assoc (ordOp K P.chart U), ← e, ← ordOp_mul _ a o, ← ordOp_mul _ o b, ← ordOp_sub _ (a.mul o) (o.mul b)]
    obtain ⟨⟨_, h⟩, ⟨x, w⟩, y, w'⟩ := And.intro h (And.intro w w')
    refine norm_ordOp_le_of_mul _ p C (h.mono fun i h u v => le_of_eq_of_le ?_ (aeval_natural (𝕜 := x ⊔ y) (h u.2 v.2 · |>.2)
      (fun u v => int_mono le_sup_left (w i u v)) (fun u v => int_mono le_sup_right (w' i u v)) (l i) u.1 v.1))
    simp [Zeros.lift, Matrix.mul_apply, Fintype.sum_prod_type, one_apply]

end SteinbergForms.Sheets.Zeros
