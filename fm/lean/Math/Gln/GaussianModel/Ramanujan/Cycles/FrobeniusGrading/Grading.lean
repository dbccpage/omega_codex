import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.LeadingTerm
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {p : ℕ} [CharP k p] [Fact p.Prime]
  {i j : ℕ} {t : C.Test ρ} {x : X.Point}

def Point.order (x y : X.Point) (a : X.A) : ℕ :=
  (Module.length y.Ring (y.Ring ⧸ (x.ideal ⊔ .span {a}).map (algebraMap X.A y.Ring))).toNat

omit [X.Projective] in
theorem Point.order_eq_mult (x y : X.Point) (a : X.A) : x.order y a = y.mult (X.A ⧸ (x.ideal ⊔ .span {a})) := by
  rw [mult, length_quot, order]

def Point.cokerMul (x : X.Point) (s : X.Form) : (X.A ⧸ (x.ideal ⊔ .span {s.val})) ≃ₗ[X.A] Mod.coker (x.sheaf.mul s) :=
  (Submodule.quotientQuotientEquivQuotientSup x.ideal (Ideal.span {s.val})).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ (by
    ext v
    change (∃ a ∈ Ideal.span {s.val}, _) ↔ ∃ a : X.A ⧸ x.ideal, s.val • a = v
    simp only [Ideal.mem_span_singleton, (Submodule.mkQ_surjective x.ideal).exists, ← map_smul]
    exact ⟨fun ⟨_, ⟨a, e⟩, h⟩ => ⟨a, by rwa [e] at h⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h⟩⟩)

namespace Covering

variable (C ρ) in
def codim (j : ℕ) : Submodule ℂ (C.Test ρ) := Module.End.eigenspace (C.frobenius (p := p)).pull (p ^ j : ℂ)

variable (C ρ) in
def cyc (x : X.Point) : M →ₗ[ℂ] C.Test ρ :=
  Polynomial.aeval (C.frobenius (p := p)).pull (Lagrange.basis (.range (X.dim + 1)) (fun j : ℕ => (p ^ j : ℂ)) (X.dim - x.dim)) ∘ₗ C.gen ρ x

omit [X.Projective] in
theorem mem_codim : t ∈ C.codim ρ j ↔ C.frobenius.pull t = (p ^ j : ℂ) • t := Module.End.mem_eigenspace_iff

omit [X.Projective] in
theorem cyc_of_notMem (h : x ∉ C.Z) (m : M) : C.cyc ρ x m = 0 := by simp [cyc, gen_of_notMem h]

variable (p) in
private theorem pow_injective : Injective fun j : ℕ => (p ^ j : ℂ) := fun i j e =>
  Nat.pow_right_injective (Fact.out : p.Prime).two_le (by beta_reduce at e ⊢; exact_mod_cast e)

variable [C.Smooth]

theorem chern_mem_codim (g : X.G) (h : t ∈ C.codim ρ j) : chern g t ∈ C.codim ρ (j + 1) := by
  rw [mem_codim, Hom.pull_chern, mem_codim.1 h]
  simp [frobenius, chern_nsmul, smul_smul, pow_succ]

theorem prod_chern_mem_codim (l : List X.G) (h : t ∈ C.codim ρ j) : (l.map chern).prod t ∈ C.codim ρ (j + l.length) := by
  induction l with
  | nil => exact h
  | cons g l ih => exact chern_mem_codim g ih

theorem Hom.pull_mem_codim [D.Smooth] (f : D.Hom C) (h : t ∈ C.codim ρ j) : f.pull t ∈ D.codim ρ j := by
  rw [mem_codim, ← pull_comp, ← show C.frobenius.comp f = f.comp D.frobenius by
    have e := f.frobenius_comm p 1; exact Hom.ext congr(($e).ring) congr(($e).deg), pull_comp, mem_codim.1 h, map_smul]

variable [X.Integral]

theorem frobenius_mem_below (h : t ∈ C.below ρ i) : C.frobenius.pull t ∈ C.below ρ i :=
  below_le (H := (C.below ρ i).comap C.frobenius.pull) (fun x _ d m => by
    simpa using add_mem (below_mono d.le (frobenius_gen_sub x m)) ((C.below ρ i).smul_mem (p ^ (X.dim - x.dim)) (gen_mem_below d m))) h

theorem frobenius_sub_mem (h : t ∈ C.below ρ (i + 1)) : C.frobenius.pull t - (p ^ (X.dim - i) : ℂ) • t ∈ C.below ρ i := by
  refine below_le (H := (C.below ρ i).comap (C.frobenius.pull - (p ^ (X.dim - i) : ℂ) • LinearMap.id)) (fun x _ d m => ?_) h
  obtain d | rfl := Nat.lt_succ_iff_lt_or_eq.1 d
  exacts [sub_mem (frobenius_mem_below (gen_mem_below d m)) (Submodule.smul_mem _ _ (gen_mem_below d m)), frobenius_gen_sub x m]

open Polynomial in
private theorem aeval_sub_mem (q : Polynomial ℂ) (h : t ∈ C.below ρ (i + 1)) :
    aeval C.frobenius.pull q t - q.eval (p ^ (X.dim - i) : ℂ) • t ∈ C.below ρ i := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add q r a b => simpa [add_smul, add_sub_add_comm] using add_mem a b
  | monomial n a ih =>
    convert add_mem (frobenius_mem_below ih) (Submodule.smul_mem _ (a * (p ^ (X.dim - i)) ^ n) (frobenius_sub_mem h)) using 1
    simp [pow_succ']
    module

open Polynomial in
private theorem aeval_eq_zero (l : i ≤ X.dim + 1) {q : Polynomial ℂ} (z : ∀ j < i, q.eval (p ^ (X.dim - j) : ℂ) = 0) (h : t ∈ C.below ρ i) :
    aeval C.frobenius.pull q t = 0 := by
  induction i generalizing q t with
  | zero => simp_all
  | succ i ih =>
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (z i i.lt_succ_self)
    rw [mul_comm, map_mul, map_sub, aeval_X, aeval_C]
    refine ih (by omega) (fun j hj => ?_) (frobenius_sub_mem h)
    have e := z j (by omega)
    rw [eval_mul, eval_sub, eval_X, eval_C] at e
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 ((pow_injective p).ne (by omega)))

theorem cyc_mem_codim (e : x.dim + j = X.dim) (m : M) : C.cyc ρ x m ∈ C.codim ρ j := by
  obtain rfl : j = X.dim - x.dim := by omega
  have z := aeval_eq_zero (C := C) (t := C.gen ρ x m) le_rfl
    (q := (.X - .C (p ^ (X.dim - x.dim) : ℂ)) * Lagrange.basis (.range (X.dim + 1)) (fun j : ℕ => (p ^ j : ℂ)) (X.dim - x.dim)) (fun j _ => by
      by_cases e : X.dim - x.dim = X.dim - j
      · simp [e]
      · rw [Polynomial.eval_mul, Lagrange.eval_basis_of_ne (v := fun j : ℕ => (p ^ j : ℂ)) e (by simp), mul_zero])
    (gen_mem_below (Nat.lt_succ_of_le x.dim_le) m)
  rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at z
  exact mem_codim.2 (sub_eq_zero.1 z)

theorem gen_sub_cyc (x : X.Point) (m : M) : C.gen ρ x m - C.cyc ρ x m ∈ C.below ρ x.dim := by
  have e := neg_mem <| aeval_sub_mem (C := C) (ρ := ρ) (Lagrange.basis (.range (X.dim + 1)) (fun j : ℕ => (p ^ j : ℂ)) (X.dim - x.dim))
    (gen_mem_below x.dim.lt_succ_self m)
  rwa [Lagrange.eval_basis_self (pow_injective p).injOn (by simp), one_smul, neg_sub] at e

theorem cyc_mem_below (h : x.dim < i) (m : M) : C.cyc ρ x m ∈ C.below ρ i := by
  simpa using sub_mem (gen_mem_below h m) (below_mono h.le (C.gen_sub_cyc (ρ := ρ) x m))

theorem cyc_of_isMax (h : IsMax x) : C.cyc ρ x = C.gen ρ x :=
  LinearMap.ext fun m => .symm (by simpa [Point.dim_eq_zero.2 h, sub_eq_zero] using C.gen_sub_cyc (ρ := ρ) x m)

theorem below_le_of_cyc {H : Submodule ℂ (C.Test ρ)} (h : ∀ x ∈ C.Z, x.dim < i → ∀ m, C.cyc ρ x m ∈ H) : C.below ρ i ≤ H := by
  induction i using Nat.strong_induction_on with | _ i ih
  exact below_le fun x z d m => by simpa using add_mem (ih _ d (fun y z l => h y z (l.trans d)) (gen_sub_cyc x m)) (h x z d m)

theorem codim_le {H : Submodule ℂ (C.Test ρ)} (h : ∀ x ∈ C.Z, x.dim + j = X.dim → ∀ m, C.cyc ρ x m ∈ H) : C.codim ρ j ≤ H := by
  let P := Polynomial.aeval (C.frobenius.pull (ρ := ρ)) (Lagrange.basis (.range (X.dim + j + 1)) (fun j : ℕ => (p ^ j : ℂ)) j)
  have self {t} (ht : t ∈ C.codim ρ j) : P t = t := by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (mem_codim.1 ht), Lagrange.eval_basis_self (pow_injective p).injOn (by simp), one_smul]
  intro t ht
  rw [← self ht]
  refine below_le_of_cyc (H := H.comap P) (fun x z _ m => ?_) ((below_eq_top X.dim.lt_succ_self).ge Submodule.mem_top)
  obtain ⟨i, e⟩ := Nat.le.dest x.dim_le
  obtain rfl | n := eq_or_ne j i
  · rw [Submodule.mem_comap, self (cyc_mem_codim e m)]; exact h x z e m
  · rw [Submodule.mem_comap, Module.End.aeval_apply_of_mem_apply_eq_smul (mem_codim.1 (cyc_mem_codim e m)),
      Lagrange.eval_basis_of_ne (v := fun j : ℕ => (p ^ j : ℂ)) n (by simp; omega), zero_smul]
    exact zero_mem _

theorem codim_le_below (h : X.dim < i + j) : C.codim ρ j ≤ C.below ρ i := codim_le fun _ _ _ => cyc_mem_below (by omega)

theorem below_eq_iSup (i : ℕ) : C.below ρ i = ⨆ j, ⨆ _ : X.dim < i + j, C.codim ρ j :=
  le_antisymm (below_le_of_cyc fun x _ d m =>
    have ⟨j, e⟩ := Nat.le.dest x.dim_le
    Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (by omega) (cyc_mem_codim e m))) (iSup₂_le fun _ => codim_le_below)

theorem eq_zero_of_codim (h : t ∈ C.codim ρ j) (b : t ∈ C.below ρ i) (l : i + j ≤ X.dim) : t = 0 := by
  induction i with
  | zero => simpa using b
  | succ i ih =>
    have e := frobenius_sub_mem b
    rw [mem_codim.1 h, ← sub_smul, Submodule.smul_mem_iff _ (sub_ne_zero.2 ((pow_injective p).ne (by omega)))] at e
    exact ih e (by omega)

include p in
theorem Hom.pull_mem_below [D.Smooth] [Y.Integral] (f : D.Hom C) (h : t ∈ C.below ρ i) (l : i + Y.dim ≤ j + X.dim) : f.pull t ∈ D.below ρ j :=
  below_le_of_cyc (H := (D.below ρ j).comap f.pull) (fun x _ d m =>
    have ⟨_, e⟩ := Nat.le.dest x.dim_le
    codim_le_below (by omega) (f.pull_mem_codim (cyc_mem_codim e m))) h

theorem eq_sum_cyc {ι : Type*} {s : Finset ι} {n : ι → ℕ} {x : ι → X.Point} {m : ι → M} (h : t ∈ C.codim ρ j) (e : i + j = X.dim)
    (d : ∀ a ∈ s, (x a).dim = i) (b : t - ∑ a ∈ s, n a • C.gen ρ (x a) (m a) ∈ C.below ρ i) : t = ∑ a ∈ s, n a • C.cyc ρ (x a) (m a) := by
  refine sub_eq_zero.1 (eq_zero_of_codim (sub_mem h (sum_mem fun a ha => nsmul_mem (cyc_mem_codim (by rw [d a ha, e]) _) _)) ?_ e.le)
  simpa [smul_sub] using add_mem b (sum_mem fun a ha => nsmul_mem (below_mono (d a ha).le (gen_sub_cyc (x a) (m a))) (n a))

theorem chern_cyc (h : x ∈ C.Z) (s : X.Form) (n : s.val ∉ x.ideal) (m : M) :
    chern s.deg (C.cyc ρ x m) = ∑ᶠ (y) (_ : x ⋖ y), x.order y s.val • C.cyc ρ y (C.spread ρ x m y) := by
  obtain d | ⟨i, d⟩ : x.dim = 0 ∨ ∃ i, x.dim = i + 1 := by cases x.dim <;> simp
  · have : ∀ y, ¬ x ⋖ y := fun y c => (Point.dim_eq_zero.1 d).not_lt c.1
    simpa [this] using chern_mem_below (j := 0) s.deg (C.cyc_mem_below (ρ := ρ) (x := x) (by omega) m)
  obtain ⟨j, e⟩ := Nat.le.dest x.dim_le
  let Z := X.zeros (x.ideal ⊔ .span {s.val})
  have lt (y) (hy : y ∈ Z) : x < y :=
    lt_of_le_of_ne (fun _ m => hy (Ideal.mem_sup_left m)) fun e => n (e ▸ hy (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have le (y) (hy : y ∈ Z) : y.dim ≤ i := by have := Point.dim_lt (lt y hy); omega
  have F := finite_top_dim (isClosed_zeros _) le
  rw [finsum_cond_eq_sum_of_cond_iff (t := F.toFinset) _ fun {y} n => by
    have z : y ∈ Z := by_contra fun h => n (by rw [Point.order_eq_mult, Point.mult_of_notMem (by rwa [supp_quot_ring]), zero_smul])
    rw [F.mem_toFinset]
    exact ⟨fun c => ⟨z, by have := Point.dim_covBy c; omega⟩,
      fun ⟨_, _⟩ => ⟨lt y z, fun w a b => by have := Point.dim_lt a; have := Point.dim_lt b; omega⟩⟩]
  refine eq_sum_cyc (i := i) (chern_mem_codim _ (cyc_mem_codim e m)) (by omega) (fun y hy => (F.mem_toFinset.1 hy).2) ?_
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) h m)
  have S : X.supp (Mod.coker (x.sheaf.mul s)) = Z := (supp_congr (x.cokerMul s)).symm.trans supp_quot_ring
  have a := of_sub_sum (V := Mod.coker (x.sheaf.mul s)) ((o.twist _).quot _) F.toFinset (fun y hy => (F.mem_toFinset.1 hy).2)
    fun y hy n => (le y (S.le hy)).lt_of_ne fun e => n (F.mem_toFinset.2 ⟨S.le hy, e⟩)
  have K : X.Null (Mod.ker (x.sheaf.mul s)) := null_submodule.2 fun v hv => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ((x.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 hv : s.val * a ∈ _)).resolve_left n)]
    exact zero_mem _
  have b := chern_sub_mem (C := C) (ρ := ρ) (j := i) s.deg (gen_mem_below (x := x) (by omega) m)
  have c := chern_mem_below (C := C) (ρ := ρ) s.deg (d ▸ gen_sub_cyc x m)
  have k := twist_sub_of o s
  rw [of_null K, sub_zero, ← gen_eq_of h] at k
  convert sub_mem (add_mem a b) c using 1
  simp only [Point.order_eq_mult, Point.mult_congr (x.cokerMul s), k, map_sub]
  abel

theorem Hom.pull_cyc_of_flat [D.Smooth] [Y.Integral] (f : D.Hom C) (s : Finset Y.Point) (flat : f.FlatOn (s ∩ D.Z))
    (hs : ∀ y ∈ s, f.pt y = x ∧ y.dim = j) (d : ∀ y, x ≤ f.pt y → y ∉ s → y.dim < j) (e : x.dim + Y.dim = j + X.dim) (m : M) :
    f.pull (C.cyc ρ x m) = ∑ y ∈ s, f.index y • D.cyc ρ y m :=
  have ⟨_, c⟩ := Nat.le.dest x.dim_le
  eq_sum_cyc (f.pull_mem_codim (cyc_mem_codim c m)) (by omega) (fun y hy => (hs y hy).2) <| by
    simpa using sub_mem (f.pull_gen_sub (ρ := ρ) s flat hs d m) (f.pull_mem_below (gen_sub_cyc x m) e.le)

theorem Hom.pull_cyc [D.Smooth] [Y.Integral] (f : D.Hom C) {y : Y.Point} (h : f.pt y = x) (I : y.ideal = x.ideal.map f.ring)
    (e : x.dim + Y.dim = y.dim + X.dim) (m : M) : f.pull (C.cyc ρ x m) = D.cyc ρ y m := by
  subst h
  have le {z} (l : f.pt y ≤ f.pt z) : y ≤ z := I.le.trans (f.le_pt.1 l)
  rw [f.pull_cyc_of_flat {y} ?_ (by simp) (fun z l n => Point.dim_lt ((le l).lt_of_ne (Ne.symm (by simpa using n)))) e,
    Finset.sum_singleton, f.index_eq_one I.symm, one_smul]
  refine f.flatOn_of_height (fun z h => Smooth.regularAlong z h.2) (fun z h => Smooth.regularAlong _ (f.mem_Z.1 h.2)) fun z h w l q => ?_
  obtain rfl : z = y := by simpa using h.1
  obtain rfl := l.antisymm (le q.ge)
  rw [Point.height_eq, Point.height_eq]
  exact_mod_cast by omega

end Covering
end RamanujanBound.Variety
