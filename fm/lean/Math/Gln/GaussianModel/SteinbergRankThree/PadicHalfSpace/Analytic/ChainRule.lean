import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.TaylorSeries
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section
namespace SteinbergRankThree.Half
open Function Finset

open MvPowerSeries (coeff rename)

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Leaf (A i)] {𝕜 : Coef} {f : P → Cl} {g : Q → Cl}
  {φ : Q → P}

def taylorMap (y : Q) (φ : Q → P) (i : Var P) : MvPowerSeries (Var Q) Cl := taylor y (fun x => coord (φ x) i) - .C (coord (φ y) i)

namespace IsFn

theorem constantCoeff_taylorMap (b : IsFn 𝕜 φ) (y i) : (taylorMap y φ i).constantCoeff = 0 := by
  simp [taylorMap, ((isFn_iff.1 b).1 i).constantCoeff_taylor]

theorem hasSubst (b : IsFn 𝕜 φ) (y) : MvPowerSeries.HasSubst (taylorMap y φ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (b.constantCoeff_taylorMap y)

theorem map_taylor (a : IsFn 𝕜 f) (b : IsFn 𝕜 φ) {y : Q} (Φ : MvPowerSeries (Var P) Cl →ₐ[Cl] MvPowerSeries (Var Q) Cl)
    (h : ∀ i, Φ (.X i) = taylorMap y φ i) : taylor y (fun x => f (φ x)) = Φ (taylor (φ y) f) := by
  have c (c : Cl) : Φ (.C c) = .C c := Φ.commutes c
  have t (p) : HasTaylor y (fun x => MvPolynomial.eval (coord (φ x)) p) (Φ (expandAt (coord (φ y)) p)) := by
    unfold expandAt
    induction p using MvPolynomial.induction_on with
    | C d => simpa [MvPowerSeries.algebraMap_apply, c] using hasTaylor_const y d
    | add p q a b => simpa using a.add b
    | mul_X p i a => simpa [c, h, taylorMap] using a.mul (((isFn_iff.1 b).1 i).hasTaylor y)
  obtain ⟨p, q, n, e, k⟩ := a.hasTaylor (φ y)
  refine (MvPowerSeries.isUnit_iff_constantCoeff.2 ((t q).constantCoeff.trans_ne n).isUnit).mul_right_cancel ?_
  rw [← map_mul, k, ← (t p).eq, ← (((a.comp b).hasTaylor y).mul (t q)).eq]; simp only [e]

theorem taylor_comp (a : IsFn 𝕜 f) (b : IsFn 𝕜 φ) (y) : taylor y (fun x => f (φ x)) = (taylor (φ y) f).subst (taylorMap y φ) :=
  (a.map_taylor b _ (MvPowerSeries.substAlgHom_X (b.hasSubst y))).trans (MvPowerSeries.substAlgHom_apply ..)

theorem coeff_taylorMap_pow (b : IsFn 𝕜 φ) (y) {α : Var P →₀ ℕ} {β : Var Q →₀ ℕ} (h : β.degree < α.degree) :
    coeff β (∏ i, taylorMap y φ i ^ α i) = 0 := by
  refine MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 h).trans_le (le_trans ?_ (MvPowerSeries.le_order_prod ..)))
  rw [α.degree_eq_sum, Nat.cast_sum]
  exact sum_le_sum fun i _ => MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (b.constantCoeff_taylorMap y i)

theorem coeff_taylor_comp (a : IsFn 𝕜 f) (b : IsFn 𝕜 φ) (y) {β : Var Q →₀ ℕ} {s : Finset (Var P →₀ ℕ)} (h : ∀ α, α.degree ≤ β.degree → α ∈ s) :
    coeff β (taylor y fun x => f (φ x)) = ∑ α ∈ s, coeff α (taylor (φ y) f) * coeff β (∏ i, taylorMap y φ i ^ α i) := by
  simp only [a.taylor_comp b, MvPowerSeries.coeff_subst (b.hasSubst y), Finsupp.prod_pow, smul_eq_mul]
  exact finsum_eq_sum_of_support_subset _ fun α n => h α (not_lt.1 fun l => n (mul_eq_zero_of_right _ (b.coeff_taylorMap_pow y l)))

theorem coeff_taylor_comp_eq_zero (a : IsFn 𝕜 f) (b : IsFn 𝕜 φ) {y} {n : ℕ} (h : ∀ α : Var P →₀ ℕ, α.degree < n → coeff α (taylor (φ y) f) = 0)
    (β : Var Q →₀ ℕ) (l : β.degree < n) : coeff β (taylor y fun x => f (φ x)) = 0 := by
  rw [a.coeff_taylor_comp b y (s := (Finsupp.finite_of_degree_le β.degree).toFinset) (by simp)]
  exact sum_eq_zero fun α m => mul_eq_zero_of_left (h α (l.trans_le' (by simpa using m))) _

theorem taylor_rename (a : IsFn 𝕜 f) (b : IsFn 𝕜 φ) (e : Var P → Var Q) (h : ∀ x i, coord (φ x) i = coord x (e i)) (y) :
    taylor y (fun x => f (φ x)) = rename e (taylor (φ y) f) := a.map_taylor b _ (by simp [taylorMap, h])

theorem taylor_fst (a : IsFn 𝕜 f) (z : P × Q) : taylor z (fun x => f x.1) = rename Sum.inl (taylor z.1 f) :=
  a.taylor_rename isFn_fst Sum.inl (fun _ _ => rfl) z
theorem taylor_snd (a : IsFn 𝕜 g) (z : P × Q) : taylor z (fun x => g x.2) = rename Sum.inr (taylor z.2 g) :=
  a.taylor_rename isFn_snd Sum.inr (fun _ _ => rfl) z
theorem taylor_apply {i} {f : A i → Cl} (a : IsFn 𝕜 f) (z : ∀ i, A i) :
    taylor z (fun x => f (x i)) = rename (Sigma.mk (β := fun i => Var (A i)) i) (taylor (z i) f) :=
  a.taylor_rename (φ := fun x : ∀ i, A i => x i) (isFn_apply i) (Sigma.mk (β := fun i => Var (A i)) i) (fun _ _ => rfl) z

theorem coeff_taylor_prod (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z : P × Q) (α : Var P →₀ ℕ) (β : Var Q →₀ ℕ) :
    coeff (α.sumElim β) (taylor z fun x => f x.1 * g x.2) = coeff α (taylor z.1 f) * coeff β (taylor z.2 g) := by
  classical
  rw [(a.comp isFn_fst).taylor_fun_mul (b.comp isFn_snd), a.taylor_fst, b.taylor_snd, MvPowerSeries.coeff_mul,
    sum_eq_single_of_mem (α.embDomain .inl, β.embDomain .inr) (by simp [Finsupp.embDomain_eq_mapDomain, Finsupp.sumElim_eq_add])]
  · exact congrArg₂ _ (MvPowerSeries.coeff_embDomain_rename .inl ..) (MvPowerSeries.coeff_embDomain_rename .inr ..)
  rintro ⟨u, v⟩ m n
  contrapose! n
  obtain ⟨u, rfl⟩ := not_imp_comm.1 (MvPowerSeries.coeff_rename_eq_zero _ _) (left_ne_zero_of_mul n)
  obtain ⟨v, rfl⟩ := not_imp_comm.1 (MvPowerSeries.coeff_rename_eq_zero _ _) (right_ne_zero_of_mul n)
  rw [HasAntidiagonal.mem_antidiagonal, ← Finsupp.sumElim_eq_add] at m
  obtain rfl : u = α := Finsupp.ext fun i => DFunLike.congr_fun m (.inl i)
  obtain rfl : v = β := Finsupp.ext fun i => DFunLike.congr_fun m (.inr i)
  simp only [Finsupp.embDomain_eq_mapDomain]; rfl

theorem coeff_taylor_pi {f : ∀ i, A i → Cl} (a : ∀ i, IsFn 𝕜 (f i)) (z : ∀ i, A i) (α : (Σ i, Var (A i)) →₀ ℕ) :
    coeff α (taylor z fun x => ∏ i, f i (x i)) = ∏ i, coeff (α.split i) (taylor (z i) (f i)) := by
  classical
  have e (u : ∀ i, Var (A i) →₀ ℕ) (i j) : (∑ k, (u k).mapDomain (Sigma.mk (β := fun i => Var (A i)) k)) ⟨i, j⟩ = u i j := by
    rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single i fun k n => Finsupp.mapDomain_of_notMem_range _ _ (by simp [n.symm])]
    exact Finsupp.mapDomain_apply_of_injective sigma_mk_injective ..
  rw [taylor_prod fun i _ => (a i).comp (isFn_apply i)]
  simp only [fun i => (a i).taylor_apply z]
  rw [MvPowerSeries.coeff_prod, sum_eq_single_of_mem (Finsupp.equivFunOnFinite.symm fun i => (α.split i).mapDomain (Sigma.mk i))
    (mem_finsuppAntidiag.2 ⟨Finsupp.ext fun ⟨i, j⟩ => (e α.split i j).trans (α.split_apply i j), subset_univ _⟩)]
  · refine prod_congr rfl fun i _ => .trans ?_ (MvPowerSeries.coeff_embDomain_rename (.sigmaMk (β := fun i => Var (A i)) i) ..)
    rw [Finsupp.embDomain_eq_mapDomain]; rfl
  intro l m n
  contrapose! n
  choose u h using fun i => not_imp_comm.1 (MvPowerSeries.coeff_rename_eq_zero _ _) (prod_ne_zero_iff.1 n i (mem_univ i))
  refine Finsupp.ext fun i => (h i).symm.trans (congrArg _ (Finsupp.ext fun j => ?_))
  rw [← e u, α.split_apply, ← (mem_finsuppAntidiag.1 m).1]; simp only [h]

end IsFn
end SteinbergRankThree.Half
