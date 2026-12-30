import Gln.Results.Clauses.Motives.ChowCohomology.CupProductRing
import Gln.Results.Clauses.Motives.ChowCohomology.CupProductSupports

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace CupLeaf

section fold

variable {A : ℕ → Type} {V : Type} (μ : ∀ d, A d → V → A (d + 1)) (P : ∀ d, (Fin d → V) → A d)
  (hP : ∀ d z, P (d + 1) z = μ d (P d (Fin.init z)) (z (Fin.last d))) (hc : ∀ d a x y, μ (d + 1) (μ d a x) y = μ (d + 1) (μ d a y) x)

def step (a : Σ d, A d) (x : V) : Σ d, A d := ⟨a.1 + 1, μ a.1 a.2 x⟩

include hP in
theorem eq_fold : ∀ (d : ℕ) (z : Fin d → V), (⟨d, P d z⟩ : Σ d, A d) = (List.ofFn z).foldl (step μ) ⟨0, P 0 Fin.elim0⟩
  | 0, z => by rw [List.ofFn_zero, Subsingleton.elim z Fin.elim0]; rfl
  | d + 1, z => by rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, ← eq_fold d, hP]; rfl

include hc in
theorem step_comm : RightCommutative (step μ) := ⟨fun a x y => congrArg (Sigma.mk (a.1 + 1 + 1)) (hc a.1 a.2 x y)⟩

include hP hc

theorem fold_symm {d : ℕ} (z : Fin d → V) (σ : Equiv.Perm (Fin d)) : P d (z ∘ σ) = P d z :=
  haveI := step_comm μ hc
  eq_of_heq (Sigma.mk.inj ((eq_fold μ P hP d _).trans (((σ.ofFn_comp_perm z).foldl_eq _).trans (eq_fold μ P hP d z).symm))).2

theorem fold_pair (Z : ∀ d, A d → Prop) (hZ : ∀ d a x, Z d a → Z (d + 1) (μ d a x)) {d : ℕ} (z : Fin d → V) (i j : Fin d) (hij : i ≠ j)
    (h : ∀ e a, Z (e + 1 + 1) (μ (e + 1) (μ e a (z i)) (z j))) : Z d (P d z) := by
  have := step_comm μ hc
  have p := ((List.perm_cons_erase (List.mem_finRange i)).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hij.symm).2 (List.mem_finRange j))).cons i)).map z
  rw [← List.ofFn_eq_map] at p
  have key : ∀ s : Σ d, A d, ⟨d, P d z⟩ = s → Z s.1 s.2 → Z d (P d z) := by rintro _ rfl h; exact h
  have go : ∀ (l : List V) (a : Σ d, A d), Z a.1 a.2 → Z (l.foldl (step μ) a).1 (l.foldl (step μ) a).2 := fun l => by
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun a h => ih _ (hZ _ _ x h)
  exact key _ ((eq_fold μ P hP d z).trans (p.foldl_eq _)) (go _ (step μ (step μ ⟨0, P 0 Fin.elim0⟩ (z i)) (z j)) (h 0 _))

end fold

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}}

def mul (d : ℕ) (a : H ℓ X (2 * d)) (x : H ℓ X 2) : H ℓ X (2 * (d + 1)) := adicCupProduct (2 * (d + 1)) (by omega) a x

theorem prod_succ (d : ℕ) (z : Fin (d + 1) → H ℓ X 2) : prod (d + 1) z = mul d (prod d (Fin.init z)) (z (Fin.last d)) := by
  rw [prod, mul]

theorem mul_mul (d : ℕ) (a : H ℓ X (2 * d)) (x y : H ℓ X 2) :
    mul (d + 1) (mul d a x) y = adicCupProduct (2 * (d + 1 + 1)) (by omega) a (adicCupProduct 4 rfl x y) := by
  rw [mul, mul, assoc (b := 4) _ rfl _ (by omega)]

theorem mul_swap (d : ℕ) (a : H ℓ X (2 * d)) (x y : H ℓ X 2) : mul (d + 1) (mul d a x) y = mul (d + 1) (mul d a y) x := by
  rw [mul_mul, mul_mul, comm (k := 4) rfl rfl x y, show (-1 : ℚ_[ℓ]) ^ (2 * 2) = 1 by norm_num, one_smul]

theorem symm {d : ℕ} (z : Fin d → H ℓ X 2) (σ : Equiv.Perm (Fin d)) : prod d (z ∘ σ) = prod d z :=
  fold_symm (A := fun d => H ℓ X (2 * d)) mul prod prod_succ mul_swap z σ

theorem zero_mul' (d : ℕ) (a : H ℓ X (2 * d)) (x : H ℓ X 2) (h : a = 0) : mul d a x = 0 := by
  rw [mul, h, map_zero, LinearMap.zero_apply]

theorem prod_zero {d : ℕ} (z : Fin d → H ℓ X 2) (i j : Fin d) (hij : i ≠ j) (h : adicCupProduct 4 rfl (z i) (z j) = 0) : prod d z = 0 :=
  fold_pair (A := fun d => H ℓ X (2 * d)) mul prod prod_succ mul_swap (fun _ a => a = 0) zero_mul' z i j hij fun e a =>
    (mul_mul e a _ _).trans (by rw [h, map_zero])

end CupLeaf

open CupLeaf in
theorem st_cup : Cup := fun ℓ _ =>
  { ext := ext, level_add := level_add, level_smul := level_smul, level_pull := level_pull, level_cup := level_cup
    level_one := fun _ => level_one, rat_add := rat_add, rat_smul := rat_smul, rat_pull := rat_pull, rat_cup := rat_cup
    rat_surj := rat_surj, rat_eq := rat_eq, pull_cup := pull_cup, pull_one := pull_one, one_cup := one_cup
    comm := CupLeaf.comm, assoc := CupLeaf.assoc, pull_prod := pull_prod, multilinear := fun _ => multilinear, symm := CupLeaf.symm
    prod_zero := CupLeaf.prod_zero
    empty := fun _ _ _ => subsingleton_of_levels fun _ => EtaleCohomologyTheory.subsingleton_HH_of_isEmpty _ _
    point := fun κ _ _ => ⟨point_one, fun v => by
      obtain ⟨c, x, -, rfl⟩ := exists_rat v
      obtain ⟨r, rfl⟩ := point_span x
      exact ⟨c * r, by rw [rat_smul, smul_smul]; rfl⟩,
      fun i hi => subsingleton_of_levels fun _ => EtaleCohomologyTheory.wt_hhΩ_sub _ (by omega)⟩ }

end MainClauses.ArithmeticGeometry.Chow
