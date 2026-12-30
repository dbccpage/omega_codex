import Mathlib.NumberTheory.Padics.Complex
import Gln.ForMathlib.Compatibility.Statements
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Multiset.Sort
import Mathlib
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sym
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
section
open scoped Topology Classical
open Polynomial Filter
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def weightPolynomial (p : ℕ) [Fact p.Prime] {N : ℕ} (w : Fin N → ℤ) : (PadicAlgCl p)[X] := ∏ i, (X - C (w i : PadicAlgCl p))
def lowS (M : Multiset ℤ) (i : ℕ) : ℤ := ((M.sort (· ≤ ·)).take i).sum
def IsSeparatedMultiset (M : Multiset ℤ) : Prop := M.Nodup ∧ ∀ A B, A ≤ M → B ≤ M → A.card = B.card → A.sum = B.sum → A = B
def IsSidon {N : ℕ} (x : Fin N → ℝ) : Prop := ∀ m : Fin N → ℕ, ∑ j, m j = N → ∑ j, (m j : ℝ) * x j = ∑ j, x j → ∀ j, m j = 1
structure Fam (p n : ℕ) [Fact p.Prime] (X E T : Type) [Fintype E] where
  pl : E → T
  H : X → E → Fin (n + 1) → ℤ
  sl : X → T → Fin (n + 1) → ℝ
  sen : X → E → (PadicAlgCl p)[X]
  near : X → X → ℝ → Prop
namespace Fam
variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)
def val (x : X) (w : T) (j : Fin (n + 1)) : ℝ := F.sl x w j + ∑ τ with F.pl τ = w, (F.H x τ j.rev : ℝ)
def Gap (x : X) (w : T) (g : ℕ) : Prop := ∃ τ, F.pl τ = w ∧ ∀ i j, i < j → F.H x τ j + g ≤ F.H x τ i
structure Ok : Prop where
  anti : ∀ x τ, StrictAnti (F.H x τ)
  mv : ∀ τ₀, ∃ Q : ℕ, 0 < Q ∧ ∀ x (ε : ℝ), 0 < ε → ∃ M : ℕ, ∀ h : Fin (n + 1) → ℤ, StrictAnti h →
    (∀ i, ((Q * p ^ M : ℕ) : ℤ) ∣ h i - F.H x τ₀ i) → ∃ y, F.H y = Function.update (F.H x) τ₀ h ∧ F.sl y = F.sl x ∧ F.near y x ε
  lim : ∀ x (y : ℕ → X) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) → (∀ m, F.near (y m) x (ε m)) →
    ∀ τ i, Tendsto (fun m => (F.sen (y m) τ).coeff i) atTop (𝓝 ((F.sen x τ).coeff i))
  good : ∀ s, ∃ g : ℕ, ∀ x w, F.sl x = s → F.Gap x w g → IsSidon (F.val x w) → ∃ W : E → Fin (n + 1) → ℤ,
    (∀ τ, F.pl τ = w → F.sen x τ = weightPolynomial p (W τ) ∧ (∀ i, F.H x τ (Fin.last n) ≤ W τ i ∧ W τ i ≤ F.H x τ 0) ∧
      ∑ i, W τ i = ∑ i, F.H x τ i) ∧
    ∀ J : Finset (Fin (n + 1)), (∑ τ with F.pl τ = w, (lowS (Finset.univ.val.map (W τ)) J.card : ℝ)) ≤ ∑ j ∈ J, F.val x w j
  fin : ∀ s, ∃ g : ℕ, ∀ x (W : E → Fin (n + 1) → ℤ), F.sl x = s → (∀ τ, F.Gap x (F.pl τ) g) →
    (∀ τ, F.sen x τ = weightPolynomial p (W τ) ∧ IsSeparatedMultiset (Finset.univ.val.map (W τ))) → ∀ τ, F.sen x τ = weightPolynomial p (F.H x τ)
end Fam
def Sep : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X E T : Type) [Fintype E] (F : Fam p n X E T), F.Ok → ∀ x τ, F.sen x τ = weightPolynomial p (F.H x τ)
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace DeterminantBound

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem sum_le (hv : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → K) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, v (f i) ≤ r) : v (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem det_le (hv : IsNonarchimedean v) {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (r : n → ℝ) (hr : ∀ a, 0 ≤ r a) (h : ∀ a k, v (A a k) ≤ r a) : v A.det ≤ ∏ a, r a := by
  rw [Matrix.det_apply]
  refine sum_le hv _ _ _ (Finset.prod_nonneg fun a _ => hr a) fun s _ => ?_
  have h1 : v (∏ i, A (s i) i) ≤ ∏ a, r a := by
    rw [map_prod, ← Equiv.prod_comp s r]
    exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> rw [hs]
  · simpa using h1
  · simpa [Units.neg_smul] using h1

theorem adj_le (hv : IsNonarchimedean v) {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (r : n → ℝ) (hr : ∀ a, 0 ≤ r a) (h : ∀ a k, v (A a k) ≤ r a) (k a : n) :
    v (A.adjugate k a) ≤ ∏ b, (if b = a then 1 else r b) := by
  rw [Matrix.adjugate_apply]
  refine det_le hv _ _ (fun b => by split_ifs <;> [exact zero_le_one; exact hr b]) fun b l => ?_
  by_cases hb : b = a
  · subst hb
    simp only [Matrix.updateRow_self, if_true]
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  · simp only [hb, if_false, Matrix.updateRow_ne hb]
    exact h b l

end DeterminantBound
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace GoodBasis
open DeterminantBound

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {V : Type} [AddCommGroup V] [Module K V]
  {I : Type} [Fintype I]

def HasBoundedCoordinates₂ (v : AbsoluteValue K ℝ) (c : I → V →ₗ[K] K) (x : V) (r : ℝ) : Prop := ∀ i, v (c i x) ≤ r

structure BoundedDualBasis (v : AbsoluteValue K ℝ) (c : I → V →ₗ[K] K) (w : ℕ) where
  b : Fin w → V
  e : Fin w → I
  dual : ∀ a k, c (e a) (b k) = if a = k then 1 else 0
  small : ∀ i k, v (c i (b k)) ≤ 1
  span : ∀ x, x = ∑ k, c (e k) x • b k
  inj : Function.Injective e

def rw' (c : I → V →ₗ[K] K) {w : ℕ} (B : Module.Basis (Fin w) K V) : I → Fin w → K := fun i k => c i (B k)

def mn (c : I → V →ₗ[K] K) {w : ℕ} (B : Module.Basis (Fin w) K V) (e : Fin w → I) : Matrix (Fin w) (Fin w) K :=
  Matrix.of fun p k => c (e p) (B k)

theorem span_rows (c : I → V →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) {w : ℕ}
    (B : Module.Basis (Fin w) K V) : Submodule.span K (Set.range (rw' c B)) = ⊤ := by
  classical
  have hinj : Function.Injective (Matrix.of (rw' c B)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hx : (∑ k, y k • B k) = 0 := hc _ fun i => by
      have := congrFun hy i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, rw',
        Pi.zero_apply] at this
      rw [map_sum]; simp only [map_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have := (Fintype.linearIndependent_iff.1 B.linearIndependent) y hx
    exact funext this
  have h1 := Matrix.rank_eq_finrank_span_row (Matrix.of (rw' c B))
  have h2 : (Matrix.of (rw' c B)).rank = w := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]; exact h1.symm.trans h2


theorem exists_unit (c : I → V →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) {w : ℕ}
    (B : Module.Basis (Fin w) K V) : ∃ e : Fin w → I, (mn c B e).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (K := K) (rw' c B)
  have : Finite κ := hli.finite_of_isNoetherian
  have : Fintype κ := Fintype.ofFinite κ
  have hsp' : Submodule.span K (Set.range (rw' c B ∘ a)) = ⊤ := hsp.trans (span_rows c hc B)
  let bb : Module.Basis κ K (Fin w → K) := Module.Basis.mk hli (by rw [hsp'])
  have hcard : Fintype.card κ = w := by
    rw [← Module.finrank_eq_card_basis bb, Module.finrank_fin_fun]
  let eq : κ ≃ Fin w := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ eq.symm, ?_⟩
  have hl : LinearIndependent K (mn c B (a ∘ eq.symm)).row := hli.comp _ eq.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hl) |>.ne_zero

theorem exists_max (c : I → V →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) {w : ℕ}
    (B : Module.Basis (Fin w) K V) : ∃ e : Fin w → I, (mn c B e).det ≠ 0 ∧
      ∀ e', v (mn c B e').det ≤ v (mn c B e).det := by
  classical
  obtain ⟨e0, he0⟩ := exists_unit c hc B
  have : Nonempty (Fin w → I) := ⟨e0⟩
  obtain ⟨e, he⟩ := Finite.exists_max fun e => v (mn c B e).det
  refine ⟨e, fun h => ?_, he⟩
  have := he e0
  rw [h, map_zero] at this
  exact he0 ((AbsoluteValue.eq_zero v).1 (this.antisymm (v.nonneg _)))


theorem exists_good (c : I → V →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) [FiniteDimensional K V] :
    Nonempty (BoundedDualBasis v c (Module.finrank K V)) := by
  classical
  set w := Module.finrank K V
  let B : Module.Basis (Fin w) K V := Module.finBasis K V
  obtain ⟨e, hD, hmax⟩ := exists_max (v := v) c hc B
  set D := mn c B e
  let Φ : V →ₗ[K] (Fin w → K) := LinearMap.pi fun k => c (e k)
  have hΦ : Φ = (Matrix.toLin' D) ∘ₗ B.equivFun.toLinearMap := by
    refine B.ext fun l => ?_
    funext k
    simp [Φ, D, mn, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  have hinj : Function.Injective Φ := by
    rw [hΦ]
    exact (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (Ne.isUnit hD))).comp B.equivFun.injective
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [w])).1 hinj
  let E := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hE : ∀ x k, E x k = c (e k) x := fun x k => rfl
  let b : Fin w → V := fun k => E.symm (Pi.single k 1)
  have hdual : ∀ a k, c (e a) (b k) = if a = k then 1 else 0 := by
    intro a k
    rw [← hE, LinearEquiv.apply_symm_apply, Pi.single_apply]
  have hspan : ∀ x, x = ∑ k, c (e k) x • b k := by
    intro x
    apply E.injective
    funext a
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, b, LinearEquiv.apply_symm_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hE x a
  refine ⟨⟨b, e, hdual, fun i k => ?_, hspan, fun p q hpq => ?_⟩⟩
  ·
    set z : Fin w → K := fun l => c i (b l)
    have hrow : (fun m => c i (B m)) = ∑ l, z l • D l := by
      funext m
      have := congrArg (c i) (hspan (B m))
      rw [map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      rw [this, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [D, mn, z, mul_comm]
    have hup : D.updateRow k (fun m => c i (B m)) = mn c B (Function.update e k i) := by
      ext p m
      by_cases hp : p = k
      · subst hp; simp [mn]
      · simp [mn, D, Matrix.updateRow_ne hp, Function.update_of_ne hp]
    have h1 := Matrix.det_updateRow_sum D k z
    rw [← hrow, hup, smul_eq_mul] at h1
    have h2 := hmax (Function.update e k i)
    rw [h1, map_mul] at h2
    have hpos : 0 < v D.det := v.pos hD
    nlinarith [v.nonneg (z k)]
  · by_contra hne
    apply hD
    refine Matrix.det_zero_of_row_eq hne ?_
    funext m; simp [D, mn, hpq]

namespace BoundedDualBasis
variable {c : I → V →ₗ[K] K} {w : ℕ} (G : BoundedDualBasis v c w)

theorem coord_b (a k : Fin w) : c (G.e a) (G.b k) = if a = k then 1 else 0 := G.dual a k

theorem eq_zero (x : V) (h : ∀ a, c (G.e a) x = 0) : x = 0 := by
  rw [G.span x]; simp [h]

theorem ext' (x y : V) (h : ∀ a, c (G.e a) x = c (G.e a) y) : x = y :=
  sub_eq_zero.1 (G.eq_zero _ fun a => by rw [map_sub, h, sub_self])

theorem coord_sum (y : Fin w → K) (a : Fin w) : c (G.e a) (∑ k, y k • G.b k) = y a := by
  rw [map_sum]; simp [G.dual]

theorem coord_i (x : V) (i : I) : c i x = ∑ k, c (G.e k) x * c i (G.b k) := by
  conv_lhs => rw [G.span x]
  rw [map_sum]; simp

theorem nb (hv : IsNonarchimedean v) (x : V) (r : ℝ) (hr : 0 ≤ r) (h : ∀ a, v (c (G.e a) x) ≤ r) :
    HasBoundedCoordinates₂ v c x r := fun i => by
  rw [G.coord_i x i]
  refine sum_le hv _ _ _ hr fun k _ => ?_
  rw [map_mul]
  nlinarith [G.small i k, h k, v.nonneg (c (G.e k) x), v.nonneg (c i (G.b k))]

def mat (S : V →ₗ[K] V) : Matrix (Fin w) (Fin w) K := Matrix.of fun a k => c (G.e a) (S (G.b k))

theorem mat_mulVec (S : V →ₗ[K] V) (x : V) :
    G.mat S *ᵥ (fun k => c (G.e k) x) = fun a => c (G.e a) (S x) := by
  funext a
  conv_rhs => rw [G.span x]
  simp [mat, Matrix.mulVec, dotProduct, map_sum, mul_comm]

theorem exists_eigenvector_of_det_eq_zero (S : V →ₗ[K] V) (μ : K) (h : (Matrix.scalar (Fin w) μ - G.mat S).det = 0) :
    ∃ x : V, x ≠ 0 ∧ S x = μ • x := by
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨∑ k, y k • G.b k, fun h0 => hy0 (funext fun a => ?_), G.ext' _ _ fun a => ?_⟩
  · have := G.coord_sum y a; rw [h0, map_zero] at this; exact this.symm
  · have h1 := congrFun (G.mat_mulVec S (∑ k, y k • G.b k)) a
    have h2 := congrFun hy a
    simp only [G.coord_sum] at h1
    rw [← h1, map_smul, G.coord_sum, smul_eq_mul]
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal] at h2
    simp only [Pi.zero_apply] at h2
    linear_combination -h2

end BoundedDualBasis

end GoodBasis
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace CommonEigenvectorCharpolyRoot

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem mprod_ge (m : Multiset K) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ∀ x ∈ m, ρ ≤ v x) :
    ρ ^ Multiset.card m ≤ v m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ]
    have h1 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have h2 := h a (Multiset.mem_cons_self _ _)
    rw [mul_comm]
    exact mul_le_mul h2 h1 (pow_nonneg hρ _) (v.nonneg _)

theorem mprod_eq (m : Multiset K) (ρ : ℝ) (h : ∀ x ∈ m, v x = ρ) :
    v m.prod = ρ ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ,
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx), h a (Multiset.mem_cons_self _ _), mul_comm]

variable [IsAlgClosed K]

theorem det_sub_eq {w : ℕ} (A : Matrix (Fin w) (Fin w) K) (β : K) :
    (Matrix.scalar (Fin w) β - A).det = (A.charpoly.roots.map fun μ => β - μ).prod := by
  rw [← Matrix.eval_charpoly]
  have hc : Multiset.card A.charpoly.roots = A.charpoly.natDegree := IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic hc]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun μ _ => ?_
  simp

theorem card_roots {w : ℕ} (A : Matrix (Fin w) (Fin w) K) : Multiset.card A.charpoly.roots = w := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem root_det {w : ℕ} (A : Matrix (Fin w) (Fin w) K) (μ : K) (h : μ ∈ A.charpoly.roots) :
    (Matrix.scalar (Fin w) μ - A).det = 0 := by
  rw [← Matrix.eval_charpoly]
  exact (Polynomial.mem_roots (A.charpoly_monic.ne_zero)).1 h

section eig
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {J : Type}

theorem common_eig (T : J → Module.End K V) (hc : ∀ a b, T a * T b = T b * T a) :
    ∀ n (W : Submodule K V), Module.finrank K W ≤ n → (∀ a, ∀ x ∈ W, T a x ∈ W) → W ≠ ⊥ →
      ∃ x ∈ W, x ≠ 0 ∧ ∃ s : J → K, ∀ a, T a x = s a • x := by
  intro n
  induction n with
  | zero =>
    intro W hW _ hne
    exact absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)) hne
  | succ n ih =>
    intro W hW hinv hne
    by_cases h : ∀ a, ∃ s : K, ∀ x ∈ W, T a x = s • x
    · choose s hs using h
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hx, hx0, s, fun a => hs a x hx⟩
    · simp only [not_forall, not_exists] at h
      obtain ⟨a, ha⟩ := h
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
      let g : Module.End K W := (T a).restrict (hinv a)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue g
      obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
      have hy1 : T a y = μ • (y : V) := congrArg Subtype.val hy.apply_eq_smul
      let W' : Submodule K V := W ⊓ LinearMap.ker (T a - μ • (1 : Module.End K V))
      have mem : ∀ x, x ∈ W' ↔ x ∈ W ∧ T a x = μ • x := fun x => by
        simp [W', sub_eq_zero]
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        obtain ⟨z, hz, hz'⟩ := ha μ
        exact hz' ((mem z).1 (heq ▸ hz)).2
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨x, hx, hx0, s, hs⟩ := ih W' (by omega) (fun b x hx => by
        obtain ⟨hx1, hx2⟩ := (mem x).1 hx
        refine (mem _).2 ⟨hinv b x hx1, ?_⟩
        have := congrArg (fun F : Module.End K V => F x) (hc a b)
        simp only [Module.End.mul_apply] at this
        rw [this, hx2, map_smul]) (fun h0 => by
          have : (y : V) ∈ W' := (mem _).2 ⟨y.2, hy1⟩
          rw [h0, Submodule.mem_bot] at this
          exact hy.2 (Subtype.ext this))
      exact ⟨x, ((mem x).1 hx).1, hx0, s, hs⟩

end eig

theorem root_of_eig {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] {c : I → V →ₗ[K] K} {w : ℕ}
    (G : GoodBasis.BoundedDualBasis v c w) (S : V →ₗ[K] V) (x : V) (hx : x ≠ 0) (μ : K) (h : S x = μ • x) :
    μ ∈ (G.mat S).charpoly.roots := by
  rw [Polynomial.mem_roots (G.mat S).charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun k => c (G.e k) x, fun h0 => hx (G.eq_zero x fun a => congrFun h0 a), ?_⟩
  rw [Matrix.sub_mulVec, G.mat_mulVec, Matrix.scalar_apply]
  funext a
  simp [h, smul_eq_mul]

end CommonEigenvectorCharpolyRoot
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace LowEigenvalueCount
open DeterminantBound GoodBasis CommonEigenvectorCharpolyRoot

theorem prod_le_q {w : ℕ} (x : Fin w → ℝ) (S : Finset (Fin w)) (q : ℝ) (hx0 : ∀ a, 0 ≤ x a)
    (h1 : ∀ a, x a ≤ 1) (hq : ∀ a ∉ S, x a ≤ q) : ∏ a, x a ≤ q ^ Sᶜ.card := by
  rw [← Finset.prod_mul_prod_compl S x]
  have hA : ∏ a ∈ S, x a ≤ 1 := Finset.prod_le_one₀ (fun a _ => hx0 a) fun a _ => h1 a
  have hB : ∏ a ∈ Sᶜ, x a ≤ q ^ Sᶜ.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ => hx0 a) fun a ha => hq a (Finset.mem_compl.1 ha)
  have hB0 : 0 ≤ ∏ a ∈ Sᶜ, x a := Finset.prod_nonneg fun a _ => hx0 a
  nlinarith [Finset.prod_nonneg (s := S) fun a _ => hx0 a]

theorem prod_le_X {w : ℕ} (x : Fin w → ℝ) (S : Finset (Fin w)) (X : ℝ) (hX : 1 ≤ X) (hx0 : ∀ a, 0 ≤ x a)
    (h1 : ∀ a, x a ≤ X) (hq : ∀ a ∉ S, x a ≤ 1) : ∏ a, x a ≤ X ^ S.card := by
  rw [← Finset.prod_mul_prod_compl S x]
  have hA : ∏ a ∈ S, x a ≤ X ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ => hx0 a) fun a _ => h1 a
  have hB : ∏ a ∈ Sᶜ, x a ≤ 1 :=
    Finset.prod_le_one₀ (fun a _ => hx0 a) fun a ha => hq a (Finset.mem_compl.1 ha)
  have hA0 : 0 ≤ ∏ a ∈ S, x a := Finset.prod_nonneg fun a _ => hx0 a
  have hB0 : 0 ≤ ∏ a ∈ Sᶜ, x a := Finset.prod_nonneg fun a _ => hx0 a
  have : 0 ≤ X ^ S.card := pow_nonneg (by linarith) _
  nlinarith

theorem card_low {I : Type} [Fintype I] (deg : I → ℕ) (N : ℕ → ℕ)
    (hN : ∀ j, (Finset.univ.filter fun i => deg i ≤ j).card ≤ N j) {w : ℕ} (e : Fin w → I)
    (he : Function.Injective e) (j : ℕ) : (Finset.univ.filter fun a => deg (e a) ≤ j).card ≤ N j := by
  classical
  refine le_trans ?_ (hN j)
  rw [← Finset.card_image_of_injective _ he]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
  simpa using (Finset.mem_filter.1 ha).2

theorem dim_le {K : Type} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {V I : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
    (c : I → V →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) (deg : I → ℕ) (N : ℕ → ℕ)
    (hN : ∀ j, (Finset.univ.filter fun i => deg i ≤ j).card ≤ N j) (σ ρ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) (hj : σ ^ (j + 1) ≤ ρ ^ 2) (S : Module.End K V)
    (hS : ∀ x r, HasBoundedCoordinates₂ v c x r → ∀ i, v (c i (S x)) ≤ σ ^ deg i * r)
    (hev : ∀ x μ, x ≠ 0 → S x = μ • x → ρ ≤ v μ) : Module.finrank K V ≤ 2 * N j := by
  classical
  obtain ⟨G⟩ := exists_good (v := v) c hc
  set w := Module.finrank K V
  have hlow : ρ ^ w ≤ v (G.mat S).det := by
    rw [Matrix.det_eq_prod_roots_charpoly]
    have := mprod_ge (v := v) _ ρ hρ0.le fun μ hμ => by
      obtain ⟨x, hx0, hx⟩ := G.exists_eigenvector_of_det_eq_zero S μ (root_det _ μ hμ)
      exact hev x μ hx0 hx
    rwa [card_roots] at this
  have hup : v (G.mat S).det ≤ ∏ a, σ ^ deg (G.e a) :=
    det_le hv _ _ (fun a => pow_nonneg hσ0 _) fun a k => by
      have := hS (G.b k) 1 (fun i => G.small i k) (G.e a)
      simpa [BoundedDualBasis.mat] using this
  set Sl := Finset.univ.filter fun a => deg (G.e a) ≤ j
  have hq := prod_le_q (fun a => σ ^ deg (G.e a)) Sl (σ ^ (j + 1)) (fun a => pow_nonneg hσ0 _)
    (fun a => pow_le_one₀ hσ0 hσ1) fun a ha => pow_le_pow_of_le_one hσ0 hσ1 (by
      simp only [Sl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha; omega)
  have h2 : (σ ^ (j + 1)) ^ Slᶜ.card ≤ (ρ ^ 2) ^ Slᶜ.card := pow_le_pow_left₀ (pow_nonneg hσ0 _) hj _
  have h2' : (ρ ^ 2) ^ Slᶜ.card = ρ ^ (2 * Slᶜ.card) := (pow_mul ρ 2 _).symm
  have h3 : ρ ^ w ≤ ρ ^ (2 * Slᶜ.card) := by linarith
  have h4 := (pow_le_pow_iff_right_of_lt_one₀ hρ0 hρ1).1 h3
  have h5 : Slᶜ.card = w - Sl.card := by rw [Finset.card_compl, Fintype.card_fin]
  have h6 : Sl.card ≤ N j := card_low deg N hN G.e G.inj j
  have h7 : Sl.card ≤ w := by
    calc Sl.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = w := by rw [Finset.card_univ, Fintype.card_fin]
  omega

end LowEigenvalueCount
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace ApproximateFactors
open DeterminantBound GoodBasis CommonEigenvectorCharpolyRoot

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {J : Type}

def FactorListProduct (T : J → Module.End K V) : List (J × K) → Module.End K V
  | [] => 1
  | p :: fs => FactorListProduct T fs * (T p.1 - p.2 • (1 : Module.End K V))

theorem factorListProduct_cons (T : J → Module.End K V) (p : J × K) (fs : List (J × K)) (x : V) :
    FactorListProduct T (p :: fs) x = FactorListProduct T fs (T p.1 x - p.2 • x) := by
  simp [FactorListProduct]

theorem factorListProduct_nil (T : J → Module.End K V) (x : V) : FactorListProduct T [] x = x := rfl

theorem factorListProduct_comm (T : J → Module.End K V) (hc : ∀ a b, T a * T b = T b * T a) (b : J) :
    ∀ fs : List (J × K), ∀ x, T b (FactorListProduct T fs x) = FactorListProduct T fs (T b x) := by
  intro fs
  induction fs with
  | nil => intro x; rfl
  | cons p fs ih =>
    intro x
    rw [factorListProduct_cons, factorListProduct_cons, ih, map_sub, map_smul]
    congr 2
    have := congrArg (fun F : Module.End K V => F x) (hc b p.1)
    simpa using this

theorem factorListProduct_eigenvector (T : J → Module.End K V) (s : J → K) (x : V) :
    ∀ fs : List (J × K), (∀ p ∈ fs, T p.1 x = s p.1 • x) →
      FactorListProduct T fs x = (fs.map fun p => s p.1 - p.2).prod • x := by
  intro fs
  induction fs with
  | nil => intro _; simp [factorListProduct_nil]
  | cons p fs ih =>
    intro hx
    rw [factorListProduct_cons, hx p List.mem_cons_self, ← sub_smul, map_smul,
      ih fun q hq => hx q (List.mem_cons_of_mem _ hq), smul_smul, List.map_cons, List.prod_cons, mul_comm]

section approx
variable {v : AbsoluteValue K ℝ} {I : Type} [Fintype I] {c : I → V →ₗ[K] K}

def IsSupNonIncreasing (v : AbsoluteValue K ℝ) (c : I → V →ₗ[K] K) (S : Module.End K V) : Prop :=
  ∀ x r, HasBoundedCoordinates₂ v c x r → HasBoundedCoordinates₂ v c (S x) r

theorem v_sub_le (hv : IsNonarchimedean v) (a b : K) : v (a - b) ≤ max (v a) (v b) := by
  have := hv a (-b); rwa [← sub_eq_add_neg, v.map_neg] at this

theorem coordBound_sub (hv : IsNonarchimedean v) {x y : V} {r : ℝ} (hx : HasBoundedCoordinates₂ v c x r) (hy : HasBoundedCoordinates₂ v c y r) :
    HasBoundedCoordinates₂ v c (x - y) r := fun i => by
  rw [map_sub]; exact (v_sub_le hv _ _).trans (max_le (hx i) (hy i))

theorem coordBound_add (hv : IsNonarchimedean v) {x y : V} {r : ℝ} (hx : HasBoundedCoordinates₂ v c x r) (hy : HasBoundedCoordinates₂ v c y r) :
    HasBoundedCoordinates₂ v c (x + y) r := fun i => by
  rw [map_add]; exact (hv _ _).trans (max_le (hx i) (hy i))

theorem coordBound_smul {x : V} {r : ℝ} (q : K) (hq : v q ≤ 1) (hx : HasBoundedCoordinates₂ v c x r) : HasBoundedCoordinates₂ v c (q • x) r := fun i => by
  rw [map_smul, smul_eq_mul, map_mul]
  nlinarith [hx i, v.nonneg q, v.nonneg (c i x)]

theorem ctr_Pr_of_valuation_le_one (hv : IsNonarchimedean v) (T : J → Module.End K V) (hT : ∀ a, IsSupNonIncreasing v c (T a)) :
    ∀ fs : List (J × K), (∀ p ∈ fs, v p.2 ≤ 1) → IsSupNonIncreasing v c (FactorListProduct T fs) := by
  intro fs
  induction fs with
  | nil => intro _ x r h; exact h
  | cons p fs ih =>
    intro hfs x r h
    rw [factorListProduct_cons]
    exact ih (fun q hq => hfs q (List.mem_cons_of_mem _ hq)) _ _
      (coordBound_sub hv (hT p.1 x r h) (coordBound_smul _ (hfs p List.mem_cons_self) h))

theorem coordBound_factorListProduct_sub (hv : IsNonarchimedean v) (T : J → Module.End K V) (hT : ∀ a, IsSupNonIncreasing v c (T a))
    (t : J → K) (ht : ∀ a, v (t a) ≤ 1) (f : V) (ε : ℝ) (hε : 0 ≤ ε) (hf : ∀ a, HasBoundedCoordinates₂ v c (T a f - t a • f) ε) :
    ∀ fs : List (J × K), (∀ p ∈ fs, v p.2 ≤ 1) →
      HasBoundedCoordinates₂ v c (FactorListProduct T fs f - (fs.map fun p => t p.1 - p.2).prod • f) ε := by
  intro fs
  induction fs with
  | nil => intro _ i; simpa [factorListProduct_nil] using hε
  | cons p fs ih =>
    intro hfs
    have hfs' : ∀ q ∈ fs, v q.2 ≤ 1 := fun q hq => hfs q (List.mem_cons_of_mem _ hq)
    have hp := hfs p List.mem_cons_self
    have hq : v (t p.1 - p.2) ≤ 1 := (v_sub_le hv _ _).trans (max_le (ht _) hp)
    have key : FactorListProduct T (p :: fs) f - ((p :: fs).map fun p => t p.1 - p.2).prod • f =
        FactorListProduct T fs (T p.1 f - t p.1 • f) +
          (t p.1 - p.2) • (FactorListProduct T fs f - (fs.map fun p => t p.1 - p.2).prod • f) := by
      rw [factorListProduct_cons, List.map_cons, List.prod_cons, smul_sub, mul_smul]
      have : T p.1 f - p.2 • f = (T p.1 f - t p.1 • f) + (t p.1 - p.2) • f := by
        rw [sub_smul]; abel
      rw [this, map_add, map_smul]; abel
    rw [key]
    exact coordBound_add hv (ctr_Pr_of_valuation_le_one hv T hT fs hfs' _ _ (hf p.1)) (coordBound_smul _ hq (ih hfs'))

end approx

theorem factors [IsAlgClosed K] [FiniteDimensional K V] (T : J → Module.End K V)
    (hc : ∀ a b, T a * T b = T b * T a) (P : J → K → Prop)
    (far : ∀ x (s : J → K), x ≠ 0 → (∀ a, T a x = s a • x) → ∃ a, P a (s a)) :
    ∀ n (W : Submodule K V), Module.finrank K W ≤ n → (∀ a, ∀ x ∈ W, T a x ∈ W) →
      ∃ fs : List (J × K), fs.length ≤ Module.finrank K W ∧ (∀ p ∈ fs, P p.1 p.2) ∧
        ∀ x ∈ W, FactorListProduct T fs x = 0 := by
  intro n
  induction n with
  | zero =>
    intro W hW _
    have hW0 := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)
    refine ⟨[], by simp, by simp, fun x hx => ?_⟩
    rw [hW0, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | succ n ih =>
    intro W hW hinv
    by_cases hne : W = ⊥
    · refine ⟨[], by simp, by simp, fun x hx => ?_⟩
      rw [hne, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    obtain ⟨x, hxW, hx0, s, hs⟩ := common_eig T hc _ W le_rfl hinv hne
    obtain ⟨a, ha⟩ := far x s hx0 hs
    let F : Module.End K V := T a - s a • (1 : Module.End K V)
    have hF : ∀ y, F y = T a y - s a • y := fun y => by simp [F]
    let W' : Submodule K V := W.map F
    have hinv' : ∀ b, ∀ y ∈ W', T b y ∈ W' := by
      intro b y hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
      refine Submodule.mem_map.2 ⟨T b z, hinv b z hz, ?_⟩
      rw [hF, hF, map_sub, map_smul]
      have := congrArg (fun G : Module.End K V => G z) (hc b a)
      simp only [Module.End.mul_apply] at this
      rw [this]
    have hlt : Module.finrank K W' < Module.finrank K W := by
      change Module.finrank K (W.map F) < Module.finrank K W
      have h1 := LinearMap.finrank_range_add_finrank_ker (F.domRestrict W)
      rw [LinearMap.range_domRestrict] at h1
      have h2 : 0 < Module.finrank K (LinearMap.ker (F.domRestrict W)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨⟨x, hxW⟩, ?_⟩, ?_⟩
        · rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, hF, hs, sub_self]
        · intro h; apply hx0
          have h' := congrArg Subtype.val (congrArg Subtype.val h)
          simpa using h'
      omega
    obtain ⟨fs, hlen, hP, hkill⟩ := ih W' (by omega) hinv'
    refine ⟨(a, s a) :: fs, by simp; omega, ?_, fun y hy => ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ha
      · exact hP p hp
    · rw [factorListProduct_cons]
      exact hkill _ (Submodule.mem_map.2 ⟨y, hy, hF y⟩)

end ApproximateFactors
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace ScaledProductEstimate
open DeterminantBound GoodBasis CommonEigenvectorCharpolyRoot LowEigenvalueCount ApproximateFactors

theorem prod_le_scaled {w : ℕ} (y : Fin w → ℝ) (S : Finset (Fin w)) (m X : ℝ) (hm : 0 < m) (hX : 1 ≤ X)
    (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∀ b, y b ≤ m * X) (hy2 : ∀ b ∉ S, y b ≤ m) :
    ∏ b, y b ≤ m ^ w * X ^ S.card := by
  have h := prod_le_X (fun b => y b / m) S X hX (fun b => div_nonneg (hy0 b) hm.le)
    (fun b => (div_le_iff₀ hm).2 (by linarith [hy1 b]))
    (fun b hb => (div_le_one hm).2 (hy2 b hb))
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hw : 0 < m ^ w := pow_pos hm _
  rwa [div_le_iff₀ hw, mul_comm] at h

theorem v_sub_eq {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (β μ : K)
    (h : v μ < v β) : v (β - μ) = v β := by
  refine le_antisymm ((v_sub_le hv _ _).trans (max_le le_rfl h.le)) ?_
  have h1 := hv (β - μ) μ
  rw [sub_add_cancel] at h1
  rcases le_total (v (β - μ)) (v μ) with h2 | h2
  · rw [max_eq_right h2] at h1; linarith
  · rwa [max_eq_left h2] at h1

theorem coord_le_of_approx_eigenvector {K : Type} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] {c : I → V →ₗ[K] K} {w : ℕ} (G : BoundedDualBasis v c w)
    (deg : I → ℕ) (N : ℕ → ℕ) (hN : ∀ j, (Finset.univ.filter fun i => deg i ≤ j).card ≤ N j)
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (φ : Module.End K V)
    (hφ : ∀ x r, HasBoundedCoordinates₂ v c x r → ∀ i, v (c i (φ x)) ≤ σ ^ deg i * r) (β : K) (B0 : ℝ) (hB0 : 0 < B0)
    (hB1 : B0 ≤ 1) (hβ : B0 ≤ v β) (j1 : ℕ) (hj1 : σ ^ j1 ≤ B0)
    (hroots : ∀ x μ, x ≠ 0 → φ x = μ • x → v μ < v β) (f : V) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : HasBoundedCoordinates₂ v c (β • f - φ f) ε) (k : Fin w) : v (c (G.e k) f) ≤ (1 / B0) ^ (N j1 + 1) * ε := by
  classical
  set Φ := G.mat φ
  set A := Matrix.scalar (Fin w) β - Φ
  have hvβ : 0 < v β := lt_of_lt_of_le hB0 hβ
  have hX : 1 ≤ 1 / B0 := by rw [le_div_iff₀ hB0]; linarith
  have hΦ : ∀ a l, v (Φ a l) ≤ σ ^ deg (G.e a) := fun a l => by
    have := hφ (G.b l) 1 (fun i => G.small i l) (G.e a)
    simpa [Φ, BoundedDualBasis.mat] using this
  set r : Fin w → ℝ := fun a => max (v β) (σ ^ deg (G.e a))
  have hA : ∀ a l, v (A a l) ≤ r a := fun a l => by
    simp only [A, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    refine (v_sub_le hv _ _).trans (max_le ?_ ((hΦ a l).trans (le_max_right _ _)))
    split_ifs
    · exact le_max_left _ _
    · rw [map_zero]; exact (hvβ.le).trans (le_max_left _ _)
  have hdet : v A.det = v β ^ w := by
    rw [det_sub_eq, mprod_eq (v := v) _ (v β), Multiset.card_map, card_roots]
    intro y hy
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨x, hx0, hx⟩ := G.exists_eigenvector_of_det_eq_zero φ μ (root_det _ μ hμ)
    exact v_sub_eq hv β μ (hroots x μ hx0 hx)
  set Fv : Fin w → K := fun l => c (G.e l) f
  have hGv : A *ᵥ Fv = fun a => c (G.e a) (β • f - φ f) := by
    rw [Matrix.sub_mulVec, G.mat_mulVec]
    funext a
    simp [Matrix.scalar_apply, Fv, map_sub, map_smul]
  have hkey : A.det • Fv = A.adjugate *ᵥ (A *ᵥ Fv) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hk := congrFun hkey k
  rw [hGv] at hk
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hk
  have hprod : ∀ a, ∏ b, (if b = a then 1 else r b) ≤ v β ^ w * (1 / B0) ^ (N j1 + 1) := by
    intro a
    set S := insert a (Finset.univ.filter fun b => deg (G.e b) ≤ j1)
    have hS : S.card ≤ N j1 + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_low deg N hN G.e G.inj j1))
    refine (prod_le_scaled _ S (v β) (1 / B0) hvβ hX (fun b => ?_) (fun b => ?_) (fun b hb => ?_)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hS) (pow_nonneg hvβ.le _))
    · split_ifs <;> [exact zero_le_one; exact hvβ.le.trans (le_max_left _ _)]
    · have h1 : v β ≤ v β * (1 / B0) := by nlinarith
      have h2 : (1 : ℝ) ≤ v β * (1 / B0) := by rw [mul_one_div, le_div_iff₀ hB0]; linarith
      split_ifs
      · exact h2
      · exact max_le h1 ((pow_le_one₀ hσ0 hσ1).trans h2)
    · simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hb
      rw [if_neg hb.1]
      exact max_le le_rfl ((pow_le_pow_of_le_one hσ0 hσ1 hb.2.le).trans (hj1.trans hβ))
  have hsum : v (∑ a, A.adjugate k a * c (G.e a) (β • f - φ f)) ≤ v β ^ w * (1 / B0) ^ (N j1 + 1) * ε := by
    refine sum_le hv _ _ _ (by positivity) fun a _ => ?_
    rw [map_mul]
    have h1 := (adj_le hv A r (fun b => hvβ.le.trans (le_max_left _ _)) hA k a).trans (hprod a)
    exact mul_le_mul h1 (hf (G.e a)) (v.nonneg _) (by positivity)
  rw [← hk, map_mul, hdet] at hsum
  have hw : 0 < v β ^ w := pow_pos hvβ _
  rw [mul_assoc] at hsum
  exact le_of_mul_le_mul_left hsum hw

end ScaledProductEstimate
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace LargeEigenvalueFactors
open DeterminantBound GoodBasis CommonEigenvectorCharpolyRoot LowEigenvalueCount ApproximateFactors

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem lprod_ge (l : List K) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ∀ x ∈ l, ρ ≤ v x) : ρ ^ l.length ≤ v l.prod := by
  have := mprod_ge (v := v) (l : Multiset K) ρ hρ (fun x hx => h x (Multiset.mem_coe.1 hx))
  simpa using this

theorem lprod_le (l : List K) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ∀ x ∈ l, v x ≤ ρ) : v l.prod ≤ ρ ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, map_mul, pow_succ, mul_comm (ρ ^ l.length)]
    exact mul_le_mul (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      (v.nonneg _) hρ

variable {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] {c : I → V →ₗ[K] K}

theorem ev_le_one (hc : ∀ x, (∀ i, c i x = 0) → x = 0) (S : Module.End K V) (hS : IsSupNonIncreasing v c S) (x : V)
    (hx : x ≠ 0) (s : K) (h : S x = s • x) : v s ≤ 1 := by
  have hex : ∃ i, c i x ≠ 0 := by
    by_contra hn; push Not at hn; exact hx (hc x hn)
  obtain ⟨i1, hi1⟩ := hex
  have : Nonempty I := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => v (c i x)
  have hpos : 0 < v (c i0 x) := lt_of_lt_of_le (v.pos hi1) (hi0 i1)
  have := hS x (v (c i0 x)) hi0 i0
  rw [h, map_smul, smul_eq_mul, map_mul] at this
  nlinarith

section big
variable [IsAlgClosed K] {J : Type}

def LargeEigenvalueFactors₂ {w : ℕ} (G : BoundedDualBasis v c w) (T : J → Module.End K V) (u : J) (ρ : ℝ) : List (J × K) :=
  ((G.mat (T u)).charpoly.roots.filter fun μ => ρ ≤ v μ).toList.map fun μ => (u, μ)

theorem largeFactors_kill_eigenvector {w : ℕ} (G : BoundedDualBasis v c w) (T : J → Module.End K V) (u : J) (ρ : ℝ) (x : V) (hx : x ≠ 0)
    (χ : J → K) (hχ : ∀ a, T a x = χ a • x) (hg : ρ ≤ v (χ u)) : FactorListProduct T (LargeEigenvalueFactors₂ G T u ρ) x = 0 := by
  classical
  rw [factorListProduct_eigenvector T χ x _ fun p _ => hχ p.1]
  have hr : χ u ∈ ((G.mat (T u)).charpoly.roots.filter fun μ => ρ ≤ v μ) :=
    Multiset.mem_filter.2 ⟨root_of_eig G (T u) x hx (χ u) (hχ u), hg⟩
  rw [List.prod_eq_zero, zero_smul]
  simp only [LargeEigenvalueFactors₂, List.map_map, List.mem_map, Multiset.mem_toList, Function.comp_apply]
  exact ⟨χ u, hr, sub_self _⟩

theorem le_eigenvalue_of_largeFactors_kill {w : ℕ} (G : BoundedDualBasis v c w) (T : J → Module.End K V) (u : J) (ρ : ℝ) (x : V) (hx : x ≠ 0)
    (l : K) (hl : T u x = l • x) (h0 : FactorListProduct T (LargeEigenvalueFactors₂ G T u ρ) x = 0) : ρ ≤ v l := by
  classical
  have hp : ∀ p ∈ LargeEigenvalueFactors₂ G T u ρ, T p.1 x = (fun _ => l) p.1 • x := by
    intro p hp
    simp only [LargeEigenvalueFactors₂, List.mem_map] at hp
    obtain ⟨μ, _, rfl⟩ := hp
    exact hl
  rw [factorListProduct_eigenvector T (fun _ => l) x _ hp] at h0
  have h1 := (smul_eq_zero.1 h0).resolve_right hx
  rw [List.prod_eq_zero_iff] at h1
  simp only [LargeEigenvalueFactors₂, List.map_map, List.mem_map, Multiset.mem_toList, Function.comp_apply] at h1
  obtain ⟨μ, hμ, he⟩ := h1
  rw [sub_eq_zero.1 he]
  exact (Multiset.mem_filter.1 hμ).2

end big

end LargeEigenvalueFactors
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace DeterminantConclusion
open DeterminantBound GoodBasis CommonEigenvectorCharpolyRoot LowEigenvalueCount ApproximateFactors ScaledProductEstimate LargeEigenvalueFactors

theorem core {K : Type} [Field K] [IsAlgClosed K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {M I J : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Fintype I]
    (c : I → M →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) (deg : I → ℕ) (N : ℕ → ℕ)
    (hN : ∀ j, (Finset.univ.filter fun i => deg i ≤ j).card ≤ N j)
    (T : J → Module.End K M) (hcomm : ∀ a b, T a * T b = T b * T a) (hT : ∀ a, IsSupNonIncreasing v c (T a))
    (u : J) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hTu : ∀ x r, HasBoundedCoordinates₂ v c x r → ∀ i, v (c i (T u x)) ≤ σ ^ deg i * r)
    (t : J → K) (ht : ∀ a, v (t a) ≤ 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j0 : ℕ)
    (hj0 : σ ^ (j0 + 1) ≤ ρ ^ 2) (δ' : ℝ) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (η' : ℝ) (hη0 : 0 < η')
    (hη1 : η' ≤ 1) (hηu : η' ≤ v (t u)) (n : ℕ)
    (hB : ρ ^ (n + 1) < η' ^ (n + 1) * δ' ^ (2 * N j0)) (j1 : ℕ)
    (hj1 : σ ^ j1 ≤ η' ^ (n + 1) * δ' ^ (2 * N j0))
    (far : ∀ x (s : J → K), x ≠ 0 → (∀ a, T a x = s a • x) → ∃ a, δ' < v (t a - s a))
    (f : M) (ε : ℝ) (hε : 0 ≤ ε) (hfε : ∀ a, HasBoundedCoordinates₂ v c (T a f - t a • f) ε) :
    HasBoundedCoordinates₂ v c f ((1 / (η' ^ (n + 1) * δ' ^ (2 * N j0))) ^ (N j1 + 1) * ε) := by
  classical
  set B0 := η' ^ (n + 1) * δ' ^ (2 * N j0)
  have hB0 : 0 < B0 := by positivity
  have hB1 : B0 ≤ 1 := mul_le_one₀ (pow_le_one₀ hη0.le hη1) (by positivity) (pow_le_one₀ hδ0.le hδ1)
  obtain ⟨G⟩ := exists_good (v := v) c hc
  set W : Submodule K M := LinearMap.ker (FactorListProduct T (LargeEigenvalueFactors₂ G T u ρ))
  have hW : ∀ a, ∀ x ∈ W, T a x ∈ W := fun a x hx => by
    simp only [W, LinearMap.mem_ker] at hx ⊢
    rw [← factorListProduct_comm T hcomm a, hx, map_zero]
  have hdim : Module.finrank K W ≤ 2 * N j0 := by
    refine dim_le hv (fun i => (c i).comp W.subtype) (fun x hx => Subtype.ext (hc _ hx)) deg N hN σ ρ
      hσ0 hσ1 hρ0 hρ1 j0 hj0 ((T u).restrict (hW u)) (fun x r hx i => hTu x r hx i) fun x μ hx0 hx => ?_
    have hx' : (x : M) ≠ 0 := fun h => hx0 (Subtype.ext h)
    exact le_eigenvalue_of_largeFactors_kill G T u ρ x hx' μ (congrArg Subtype.val hx) x.2
  obtain ⟨fs, hlen, hP, hkill⟩ := factors T hcomm (fun a s => δ' < v (t a - s) ∧ v s ≤ 1)
    (fun x s hx0 hs => by
      obtain ⟨a, ha⟩ := far x s hx0 hs
      exact ⟨a, ha, ev_le_one hc (T a) (hT a) x hx0 (s a) (hs a)⟩) _ W le_rfl hW

  set rest : List (J × K) := List.replicate n (u, 0) ++ fs
  set full : List (J × K) := (u, 0) :: rest
  set φ := FactorListProduct T full
  set β := (full.map fun p => t p.1 - p.2).prod
  have hrest : ∀ p ∈ rest, v p.2 ≤ 1 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rw [(List.eq_of_mem_replicate hp)]; simp
    · exact (hP p hp).2
  have hfull : ∀ p ∈ full, v p.2 ≤ 1 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · exact hrest p hp
  have hprod : ∀ s : J → K, (full.map fun p => s p.1 - p.2).prod =
      s u ^ (n + 1) * (fs.map fun p => s p.1 - p.2).prod := by
    intro s
    simp only [full, rest, List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
      List.prod_append, List.prod_replicate, sub_zero]
    ring
  have hφrow : ∀ x r, HasBoundedCoordinates₂ v c x r → ∀ i, v (c i (φ x)) ≤ σ ^ deg i * r := by
    intro x r hx i
    have : φ x = T u (FactorListProduct T rest x) := by
      simp only [φ, full, factorListProduct_cons, zero_smul, sub_zero]
      rw [factorListProduct_comm T hcomm u]
    rw [this]
    exact hTu _ r (ctr_Pr_of_valuation_le_one hv T hT rest hrest x r hx) i
  have hβ : B0 ≤ v β := by
    rw [show β = _ from hprod t, map_mul, map_pow]
    have h1 : η' ^ (n + 1) ≤ v (t u) ^ (n + 1) := pow_le_pow_left₀ hη0.le hηu _
    have h2 : δ' ^ (2 * N j0) ≤ v (fs.map fun p => t p.1 - p.2).prod := by
      refine le_trans ?_ (lprod_ge _ δ' hδ0.le fun y hy => ?_)
      · rw [List.length_map]; exact pow_le_pow_of_le_one hδ0.le hδ1 (hlen.trans hdim)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact (hP p hp).1.le
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hβpos : 0 < v β := lt_of_lt_of_le hB0 hβ
  have hroots : ∀ x μ, x ≠ 0 → φ x = μ • x → v μ < v β := by
    intro x μ hx0 hx
    set Wμ : Submodule K M := LinearMap.ker (φ - μ • (1 : Module.End K M))
    have memμ : ∀ y, y ∈ Wμ ↔ φ y = μ • y := fun y => by simp [Wμ, sub_eq_zero]
    have hinv : ∀ a, ∀ y ∈ Wμ, T a y ∈ Wμ := fun a y hy => by
      rw [memμ] at hy ⊢
      rw [← factorListProduct_comm T hcomm a, hy, map_smul]
    have hne : Wμ ≠ ⊥ := fun h => hx0 (by
      have : x ∈ Wμ := (memμ x).2 hx
      rwa [h, Submodule.mem_bot] at this)
    obtain ⟨y, hyW, hy0, χ, hχ⟩ := common_eig T hcomm _ Wμ le_rfl hinv hne
    have hφy : φ y = (full.map fun p => χ p.1 - p.2).prod • y := factorListProduct_eigenvector T χ y full fun p _ => hχ p.1
    have hμ : μ = (full.map fun p => χ p.1 - p.2).prod :=
      smul_left_injective K hy0 (((memμ y).1 hyW).symm.trans hφy)
    rw [hμ, hprod]
    by_cases hg : ρ ≤ v (χ u)
    · have hyW' : y ∈ W := largeFactors_kill_eigenvector G T u ρ y hy0 χ hχ hg
      have h0 := hkill y hyW'
      rw [factorListProduct_eigenvector T χ y fs fun p _ => hχ p.1] at h0
      rw [(smul_eq_zero.1 h0).resolve_right hy0, mul_zero, map_zero]
      exact hβpos
    · push Not at hg
      rw [map_mul, map_pow]
      have h1 : v (χ u) ^ (n + 1) ≤ ρ ^ (n + 1) := pow_le_pow_left₀ (v.nonneg _) hg.le _
      have h2 : v (fs.map fun p => χ p.1 - p.2).prod ≤ 1 := by
        have := lprod_le (v := v) (fs.map fun p => χ p.1 - p.2) 1 zero_le_one fun z hz => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
          exact (v_sub_le hv _ _).trans (max_le (ev_le_one hc (T p.1) (hT p.1) y hy0 _ (hχ p.1))
            (hP p hp).2)
        simpa using this
      calc v (χ u) ^ (n + 1) * v (fs.map fun p => χ p.1 - p.2).prod ≤ ρ ^ (n + 1) * 1 :=
            mul_le_mul h1 h2 (v.nonneg _) (by positivity)
        _ < B0 := by rw [mul_one]; exact hB
        _ ≤ v β := hβ
  have hf : HasBoundedCoordinates₂ v c (β • f - φ f) ε := by
    have h := coordBound_factorListProduct_sub hv T hT t ht f ε hε hfε full hfull
    intro i
    rw [← neg_sub, map_neg, v.map_neg]
    exact h i
  exact G.nb hv f _ (by positivity) fun k =>
    coord_le_of_approx_eigenvector hv G deg N hN σ hσ0 hσ1 φ hφrow β B0 hB0 hB1 hβ j1 hj1 hroots f ε hε hf k

end DeterminantConclusion
end NonPolarizableAndCovers
end
end
section
open Polynomial Filter Topology
noncomputable section

namespace NonPolarizableAndCovers.PolynomialRigidity

variable {p : ℕ} [Fact p.Prime]

def polZ (M : Multiset ℤ) : ℤ[X] := (M.map (fun a => X - C a)).prod

variable (p) in
def polM (M : Multiset ℤ) : (PadicAlgCl p)[X] := (M.map (fun a : ℤ => X - C ((a : ℤ) : PadicAlgCl p))).prod

theorem multisetPolynomial_eq_map (M : Multiset ℤ) : polM p M = (polZ M).map (Int.castRingHom _) := by
  simp [polM, polZ, Polynomial.map_multiset_prod, Multiset.map_map]

theorem weightPolynomial_eq_multisetPolynomial {N : ℕ} (w : Fin N → ℤ) : weightPolynomial p w = polM p (Finset.univ.val.map w) := by
  rw [weightPolynomial, polM, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem multisetPolynomial_add (A B : Multiset ℤ) : polM p (A + B) = polM p A * polM p B := by
  simp [polM]

theorem multisetPolynomial_injective {A B : Multiset ℤ} (h : polM p A = polM p B) : A = B := by
  have e : ∀ M, polM p M = ((M.map (Int.cast : ℤ → PadicAlgCl p)).map (fun a => X - C a)).prod := by
    intro M; simp [polM, Multiset.map_map]
  have h2 := congrArg Polynomial.roots h
  rw [e, e, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h2
  exact Multiset.map_injective Int.cast_injective h2

theorem intMultisetPolynomial_congr (d : ℤ) (P : Multiset (ℤ × ℤ)) (hP : ∀ q ∈ P, d ∣ q.1 - q.2) :
    ∃ R : ℤ[X], polZ (P.map Prod.fst) = polZ (P.map Prod.snd) + C d * R := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp [polZ]⟩
  | cons q P ih =>
    obtain ⟨R, hR⟩ := ih (fun r hr => hP r (Multiset.mem_cons_of_mem hr))
    obtain ⟨e, he⟩ := hP q (Multiset.mem_cons_self _ _)
    refine ⟨(X - C q.1) * R - C e * polZ (P.map Prod.snd), ?_⟩
    simp only [polZ, Multiset.map_cons, Multiset.prod_cons] at hR ⊢
    rw [hR]
    have hq : q.1 = q.2 + d * e := by linarith
    rw [hq]; simp only [C_add, C_mul]; ring

theorem norm_p_eq : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := p) (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

theorem norm_int_dvd {m : ℕ} {z : ℤ} (h : (p : ℤ) ^ m ∣ z) : ‖(z : PadicAlgCl p)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  obtain ⟨c, rfl⟩ := h
  rw [Int.cast_mul, norm_mul, Int.cast_pow, Int.cast_natCast, norm_pow, norm_p_eq]
  have h1 : ‖(c : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one (PadicAlgCl p) c
  have h2 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ m := by positivity
  nlinarith [norm_nonneg (c : PadicAlgCl p)]

theorem coeff_conv (P : ℕ → Multiset (ℤ × ℤ)) (hP : ∀ m, ∀ q ∈ P m, (p : ℤ) ^ m ∣ q.1 - q.2) (i : ℕ) :
    Tendsto (fun m => (polM p ((P m).map Prod.fst)).coeff i - (polM p ((P m).map Prod.snd)).coeff i)
      atTop (𝓝 0) := by
  have hb : ∀ m, ‖(polM p ((P m).map Prod.fst)).coeff i - (polM p ((P m).map Prod.snd)).coeff i‖
      ≤ ((p : ℝ)⁻¹) ^ m := by
    intro m
    obtain ⟨R, hR⟩ := intMultisetPolynomial_congr _ (P m) (hP m)
    rw [multisetPolynomial_eq_map, multisetPolynomial_eq_map, hR, coeff_map, coeff_map, coeff_add, coeff_C_mul]
    simp only [eq_intCast, Int.cast_add, add_sub_cancel_left]
    exact norm_int_dvd (Dvd.dvd.mul_right (dvd_refl _) _)
  refine squeeze_zero_norm hb (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_)
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem eventually_eq_of_multisetPolynomial_tendsto (c : ℕ → Multiset ℤ) (W : Multiset ℤ) (a b : ℤ) (N : ℕ)
    (hcb : ∀ᶠ m in atTop, (c m).card = N ∧ ∀ z ∈ c m, a ≤ z ∧ z ≤ b)
    (ht : ∀ i, Tendsto (fun m => (polM p (c m)).coeff i) atTop (𝓝 ((polM p W).coeff i))) :
    ∀ᶠ m in atTop, c m = W := by
  have h1 : ∀ s ∈ (Finset.Icc a b).sym N, ∀ᶠ m in atTop, ((s : Multiset ℤ) ≠ W → c m ≠ s) := by
    intro s _
    by_cases hs : (s : Multiset ℤ) = W
    · exact Filter.Eventually.of_forall (fun _ h => (h hs).elim)
    · have hne : polM p s ≠ polM p W := fun h => hs (multisetPolynomial_injective h)
      obtain ⟨i, hi⟩ : ∃ i, (polM p W).coeff i ≠ (polM p s).coeff i := by
        by_contra hh; push Not at hh; exact hne (Polynomial.ext fun i => (hh i).symm)
      filter_upwards [(ht i).eventually (isOpen_ne.mem_nhds hi)] with m hm _ hcs
      exact hm (by rw [hcs])
  filter_upwards [(Filter.eventually_all_finset _).2 h1, hcb] with m hm hm2
  by_contra hne
  have hmem : Sym.mk (c m) hm2.1 ∈ (Finset.Icc a b).sym N := by
    rw [Finset.mem_sym_iff]; intro z hz
    exact Finset.mem_Icc.2 (hm2.2 z hz)
  exact hm _ hmem hne rfl

end NonPolarizableAndCovers.PolynomialRigidity

end
end
section
open Finset
noncomputable section

namespace NonPolarizableAndCovers.LowSubsetCombinatorics

theorem exists_submultiset_sum_eq_lowestSum (M : Multiset ℤ) (k : ℕ) (hk : k ≤ M.card) :
    ∃ A ≤ M, A.card = k ∧ lowS M k = A.sum := by
  refine ⟨((M.sort (· ≤ ·)).take k : Multiset ℤ), ?_, ?_, ?_⟩
  · conv_rhs => rw [← Multiset.sort_eq M (· ≤ ·)]
    exact Multiset.coe_le.2 (List.take_sublist _ _).subperm
  · rw [Multiset.coe_card, List.length_take, Multiset.length_sort]; omega
  · rw [lowS, Multiset.sum_coe]

theorem le_of_le_add {A X Y : Multiset ℤ} (h : A ≤ X + Y) (hn : ∀ z ∈ A, z ∉ Y) : A ≤ X := by
  rw [Multiset.le_iff_count] at h ⊢
  intro z
  by_cases hz : z ∈ A
  · have := h z; rw [Multiset.count_add, Multiset.count_eq_zero.2 (hn z hz)] at this; omega
  · rw [Multiset.count_eq_zero.2 hz]; omega

theorem sum_ge (S : Multiset ℤ) (b : ℤ) (h : ∀ z ∈ S, b ≤ z) : (S.card : ℤ) * b ≤ S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    have h1 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have h2 := h z (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Multiset.sum_cons]; push_cast; linarith

theorem sum_le (S : Multiset ℤ) (b : ℤ) (h : ∀ z ∈ S, z ≤ b) : S.sum ≤ (S.card : ℤ) * b := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    have h1 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have h2 := h z (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Multiset.sum_cons]; push_cast; linarith

theorem sum_affine (B : Multiset ℤ) (c m : ℤ) :
    (B.map (fun b => c * (b - m))).sum = c * B.sum - c * m * B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; push_cast; ring

theorem map_sum_le (B : Multiset ℤ) (f : ℤ → ℤ) (r : ℤ) (h : ∀ z ∈ B, f z ≤ r) :
    (B.map f).sum ≤ (B.card : ℤ) * r := by
  have := sum_le (B.map f) r (by intro z hz; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz; exact h y hy)
  simpa using this

theorem far_sum_lt {L A B : Multiset ℤ} {a m : ℤ} {N : ℕ} (hN : L.card < N)
    (hm : ∀ l ∈ L, m ≤ l) (hfar : ∀ l ∈ L, (N : ℤ) * (l - m) < a - m)
    (hA : A ≤ a ::ₘ L) (ha : a ∈ A) (hB : B ≤ L) (hc : A.card = B.card) : B.sum < A.sum := by
  have hA' : A.erase a ≤ L := by
    have := Multiset.erase_le_erase a hA; rwa [Multiset.erase_cons_head] at this
  have hsA := Multiset.sum_erase ha
  have hcA : (A.erase a).card + 1 = A.card := by rw [Multiset.card_erase_of_mem ha]; exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩)
  have hcB : B.card ≤ L.card := Multiset.card_le_card hB
  have hpos : 0 < B.card := by omega
  obtain ⟨l0, hl0⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  have hl0L := Multiset.mem_of_le hB hl0
  have ham : 1 ≤ a - m := by have := hfar l0 hl0L; have := hm l0 hl0L; nlinarith
  have h1 := sum_ge (A.erase a) m (fun z hz => hm z (Multiset.mem_of_le hA' hz))
  have h2 := map_sum_le B (fun b => (N : ℤ) * (b - m)) (a - m - 1)
    (fun z hz => by have := hfar z (Multiset.mem_of_le hB hz); show (N : ℤ) * (z - m) ≤ a - m - 1; omega)
  rw [sum_affine] at h2
  have hcN : (B.card : ℤ) ≤ N := by exact_mod_cast (show B.card ≤ N by omega)
  have hNp : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 : (N : ℤ) * (B.sum - m * B.card) ≤ N * (a - m - 1) := by
    have : (B.card : ℤ) * (a - m - 1) ≤ N * (a - m - 1) := by nlinarith
    nlinarith
  have h4 : B.sum - m * B.card ≤ a - m - 1 := le_of_mul_le_mul_left h3 hNp
  have h5 : ((A.erase a).card : ℤ) + 1 = B.card := by exact_mod_cast (show (A.erase a).card + 1 = B.card by omega)
  rw [← h5] at h4
  linarith

theorem isSeparatedMultiset_cons {L : Multiset ℤ} {a m : ℤ} {N : ℕ} (hs : IsSeparatedMultiset L) (hN : L.card < N)
    (hm : ∀ l ∈ L, m ≤ l) (hfar : ∀ l ∈ L, (N : ℤ) * (l - m) < a - m) : IsSeparatedMultiset (a ::ₘ L) := by
  have hNp : (1 : ℤ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnot : a ∉ L := by
    intro ha; have := hfar a ha; have := hm a ha; nlinarith
  refine ⟨Multiset.nodup_cons.2 ⟨hnot, hs.1⟩, ?_⟩
  intro A B hA hB hc hsum
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B
  · have eA : A.erase a ≤ L := by
      have := Multiset.erase_le_erase a hA; rwa [Multiset.erase_cons_head] at this
    have eB : B.erase a ≤ L := by
      have := Multiset.erase_le_erase a hB; rwa [Multiset.erase_cons_head] at this
    have hcc : (A.erase a).card = (B.erase a).card := by
      rw [Multiset.card_erase_of_mem haA, Multiset.card_erase_of_mem haB, hc]
    have hss : (A.erase a).sum = (B.erase a).sum := by
      have h1 := Multiset.sum_erase haA; have h2 := Multiset.sum_erase haB; omega
    have := hs.2 _ _ eA eB hcc hss
    rw [← Multiset.cons_erase haA, ← Multiset.cons_erase haB, this]
  · have hB' : B ≤ L := (Multiset.le_cons_of_notMem haB).1 hB
    exact absurd hsum (ne_of_gt (far_sum_lt hN hm hfar hA haA hB' hc))
  · have hA' : A ≤ L := (Multiset.le_cons_of_notMem haA).1 hA
    exact absurd hsum (ne_of_lt (far_sum_lt hN hm hfar hB haB hA' hc.symm))
  · exact hs.2 _ _ ((Multiset.le_cons_of_notMem haA).1 hA) ((Multiset.le_cons_of_notMem haB).1 hB) hc hsum

theorem exists_cons_of_le {L A : Multiset ℤ} (h : L ≤ A) (hc : A.card = L.card + 1) :
    ∃ a, A = a ::ₘ L := by
  have h1 : (A - L).card = 1 := by rw [Multiset.card_sub h]; omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h1
  refine ⟨a, ?_⟩
  rw [← Multiset.singleton_add, ← ha, add_comm]; exact (add_tsub_cancel_of_le h).symm

end NonPolarizableAndCovers.LowSubsetCombinatorics

namespace NonPolarizableAndCovers.LowSubsetCombinatorics

theorem digits_unique : ∀ (L : ℕ) (m : Fin L → ℕ) (b : ℕ), 1 < b → (∀ j, m j < b) →
    ∑ j, m j * b ^ (j : ℕ) = ∑ j : Fin L, b ^ (j : ℕ) → ∀ j, m j = 1 := by
  intro L
  induction L with
  | zero => intro m b _ _ _ j; exact j.elim0
  | succ L ih =>
    intro m b hb hm h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e1 : ∑ j : Fin L, m j.succ * (b ^ (j : ℕ) * b) = b * ∑ j : Fin L, m j.succ * b ^ (j : ℕ) := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    have e2 : ∑ j : Fin L, b ^ (j : ℕ) * b = b * ∑ j : Fin L, b ^ (j : ℕ) := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [e1, e2] at h
    have h0 : m 0 = 1 := by
      have := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hm 0), Nat.mod_eq_of_lt hb] at this
    rw [h0] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    have ih' := ih (fun j => m j.succ) b hb (fun j => hm _) h2
    intro j
    refine Fin.cases h0 (fun i => ih' i) j

theorem sidon_core {N : ℕ} (v : Fin N → ℝ) (e : Fin N → ℕ) (t : ℝ) (ht : (N + 1) * ∑ j, |v j| < t)
    (m : Fin N → ℕ) (hm : ∑ j, m j = N)
    (hs : ∑ j, (m j : ℝ) * (v j + t * e j) = ∑ j, (v j + t * e j)) :
    ∑ j, m j * e j = ∑ j, e j ∧ ∑ j, (m j : ℝ) * v j = ∑ j, v j := by
  have e1 : ∑ j, (m j : ℝ) * (v j + t * e j) = ∑ j, (m j : ℝ) * v j + t * ((∑ j, m j * e j : ℕ) : ℝ) := by
    push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext j; ring
  have e2 : ∑ j, (v j + t * e j) = ∑ j, v j + t * ((∑ j, e j : ℕ) : ℝ) := by
    push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hb : |∑ j, v j - ∑ j, (m j : ℝ) * v j| ≤ (N + 1) * ∑ j, |v j| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [show v j - (m j : ℝ) * v j = (1 - m j) * v j by ring, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h1 : (m j : ℝ) ≤ N := by
      have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hm] at this; exact_mod_cast this
    have h2 : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hpos : 0 ≤ (N + 1 : ℝ) * ∑ j, |v j| := by positivity
  have key : t * (((∑ j, m j * e j : ℕ) : ℝ) - ((∑ j, e j : ℕ) : ℝ)) = ∑ j, v j - ∑ j, (m j : ℝ) * v j := by
    linarith [e1, e2, hs]
  by_cases hcd : ∑ j, m j * e j = ∑ j, e j
  · refine ⟨hcd, ?_⟩
    rw [hcd, sub_self, mul_zero] at key; linarith
  · exfalso
    have h1 : (1 : ℤ) ≤ |((∑ j, m j * e j : ℕ) : ℤ) - ((∑ j, e j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hcd))
    have h2 : (1 : ℝ) ≤ |((∑ j, m j * e j : ℕ) : ℝ) - ((∑ j, e j : ℕ) : ℝ)| := by
      have : ((|((∑ j, m j * e j : ℕ) : ℤ) - ((∑ j, e j : ℕ) : ℤ)| : ℤ) : ℝ) =
        |((∑ j, m j * e j : ℕ) : ℝ) - ((∑ j, e j : ℕ) : ℝ)| := by push_cast; rfl
      rw [← this]; exact_mod_cast h1
    have h3 := congrArg abs key
    rw [abs_mul, abs_of_pos (by linarith)] at h3
    nlinarith

theorem sidon_shift {N : ℕ} {v : Fin N → ℝ} (hv : IsSidon v) (e : Fin N → ℕ) (t : ℝ)
    (ht : (N + 1) * ∑ j, |v j| < t) : IsSidon (fun j => v j + t * e j) :=
  fun m hm h => hv m hm (sidon_core v e t ht m hm h).2

theorem sidon_digits {N : ℕ} (v : Fin N → ℝ) (t : ℝ) (ht : (N + 1) * ∑ j, |v j| < t) :
    IsSidon (fun j => v j + t * (((N + 1) ^ (j : ℕ) : ℕ) : ℝ)) := by
  intro m hm h j
  have h1 := (sidon_core v (fun j => (N + 1) ^ (j : ℕ)) t ht m hm h).1
  have hN : 1 < N + 1 := by have := j.2; omega
  refine digits_unique N m (N + 1) hN ?_ h1 j
  intro i
  have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hm] at this; omega

end NonPolarizableAndCovers.LowSubsetCombinatorics

namespace NonPolarizableAndCovers.LowSubsetCombinatorics
open NonPolarizableAndCovers.LowSubsetCombinatorics

theorem elem_bound {A : Multiset ℤ} {j : ℕ} {lo Kz : ℤ} (hc : A.card = j) (hs : A.sum ≤ Kz)
    (hlo : ∀ z ∈ A, lo ≤ z) : ∀ z ∈ A, z ≤ Kz - ((j : ℤ) - 1) * lo := by
  intro z hz
  have h1 := Multiset.sum_erase hz
  have h2 := sum_ge (A.erase z) lo (fun y hy => hlo y (Multiset.mem_of_mem_erase hy))
  have h3 : ((A.erase z).card : ℤ) = (j : ℤ) - 1 := by
    rw [Multiset.card_erase_of_mem hz, hc, Nat.pred_eq_sub_one]
    have : 0 < j := by rw [← hc]; exact Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
    omega
  rw [h3] at h2
  linarith

theorem box_split (M' : Multiset ℤ) (j r0 : ℕ) (lo hi t S0 Kz : ℤ) (hcard : M'.card = j + r0)
    (hr0 : 1 ≤ r0) (hbox : ∀ z ∈ M', lo ≤ z ∧ z ≤ hi + t) (hsum : M'.sum = S0 + r0 * t)
    (hlow : lowS M' j ≤ Kz) :
    ∃ A R : Multiset ℤ, M' = A + R.map (· + t) ∧ A.card = j ∧
      (∀ z ∈ A, lo ≤ z ∧ z ≤ Kz - ((j : ℤ) - 1) * lo) ∧
      ∀ z ∈ R, S0 - Kz - ((r0 : ℤ) - 1) * hi ≤ z ∧ z ≤ hi := by
  obtain ⟨A, hA, hcA, hsA⟩ := exists_submultiset_sum_eq_lowestSum M' j (by omega)
  set Rr := M' - A with hRr
  have hM : M' = A + Rr := (add_tsub_cancel_of_le hA).symm
  have hcR : Rr.card = r0 := by rw [hRr, Multiset.card_sub hA, hcard, hcA]; omega
  have hsR : Rr.sum = M'.sum - A.sum := by rw [hM, Multiset.sum_add]; ring
  have hAlo : ∀ z ∈ A, lo ≤ z := fun z hz => (hbox z (Multiset.mem_of_le hA hz)).1
  refine ⟨A, Rr.map (· - t), ?_, hcA, ?_, ?_⟩
  · rw [Multiset.map_map]
    have : ((· + t) ∘ (· - t) : ℤ → ℤ) = id := by funext z; simp
    rw [this, Multiset.map_id]; exact hM
  · intro z hz
    exact ⟨hAlo z hz, elem_bound hcA (by rw [← hsA]; exact hlow) hAlo z hz⟩
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
    have hrM : r ∈ M' := by rw [hM]; exact Multiset.mem_add.2 (Or.inr hr)
    have hb := hbox r hrM
    refine ⟨?_, by linarith [hb.2]⟩
    have h1 := Multiset.sum_erase hr
    have h2 := sum_le (Rr.erase r) (hi + t) (fun y hy => (hbox y (by
      rw [hM]; exact Multiset.mem_add.2 (Or.inr (Multiset.mem_of_mem_erase hy)))).2)
    have h3 : ((Rr.erase r).card : ℤ) = (r0 : ℤ) - 1 := by
      rw [Multiset.card_erase_of_mem hr, hcR, Nat.pred_eq_sub_one]; omega
    rw [h3] at h2
    have h4 : A.sum ≤ Kz := by rw [← hsA]; exact hlow
    nlinarith

theorem comb_step {W L U A B A1 : Multiset ℤ} {k : ℕ} {lo : ℤ} {Kk : ℝ} (hAB : A + B = W)
    (hLU : W = L + U) (hL : L.card = k) (hA : A.card = k + 1) (hA1 : A1 ≤ A) (hA1c : A1.card = k)
    (hA1s : (A1.sum : ℝ) ≤ Kk) (hlo : ∀ z ∈ A, lo ≤ z)
    (hii : ∀ u ∈ U, ∀ S' : Multiset ℤ, S'.card + 1 = k → (∀ z ∈ S', lo ≤ z) → Kk < (S'.sum : ℝ) + u) :
    ∃ a, A = a ::ₘ L ∧ U = a ::ₘ B := by
  have hLA : L ≤ A := by
    by_contra hLA
    by_cases hex : ∃ a ∈ A1, a ∈ U
    · obtain ⟨a, ha1, haU⟩ := hex
      have hpos : 0 < A1.card := Multiset.card_pos_iff_exists_mem.2 ⟨a, ha1⟩
      have h1 := hii a haU (A1.erase a) (by rw [Multiset.card_erase_of_mem ha1, hA1c, Nat.pred_eq_sub_one]; omega)
        (fun z hz => hlo z (Multiset.mem_of_le hA1 (Multiset.mem_of_mem_erase hz)))
      have hs := Multiset.sum_erase ha1
      have hs' : ((A1.erase a).sum : ℝ) + a = A1.sum := by exact_mod_cast (by linarith : (A1.erase a).sum + a = A1.sum)
      linarith
    · push Not at hex
      have h0 : A1 ≤ L + U := by rw [← hLU, ← hAB]; exact le_trans hA1 (Multiset.le_add_right A B)
      have h1 : A1 ≤ L := le_of_le_add h0 hex
      have h2 : A1 = L := Multiset.eq_of_le_of_card_le h1 (by rw [hL, hA1c])
      exact hLA (h2 ▸ hA1)
  obtain ⟨a, ha⟩ := exists_cons_of_le hLA (by rw [hA, hL])
  refine ⟨a, ha, ?_⟩
  have : L + U = L + (a ::ₘ B) := by rw [← hLU, ← hAB, ha, Multiset.cons_add, Multiset.add_cons]
  exact add_left_cancel this

theorem card_filter_lt (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter (fun j : Fin N => (j : ℕ) < k)).card = k := by
  have : (Finset.univ.filter (fun j : Fin N => (j : ℕ) < k)).map Fin.valEmbedding = Finset.range k := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hz; exact ⟨⟨z, by omega⟩, hz, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

end NonPolarizableAndCovers.LowSubsetCombinatorics

end
end
section
open Polynomial Filter Topology
open scoped Classical
noncomputable section

namespace NonPolarizableAndCovers.ExactGapStep
open NonPolarizableAndCovers.PolynomialRigidity

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

def Exact (x : X) : Prop := ∀ τ, F.sen x τ = weightPolynomial p (F.H x τ)

theorem mover (hF : F.Ok) (τ0 : E) (x : X) (c : Fin (n + 1) → ℕ) (hc : Antitone c) :
    ∃ (y : ℕ → X) (D : ℕ → ℕ), ∀ m, 0 < D m ∧ p ^ m ∣ D m ∧ F.near (y m) x (1 / ((m : ℝ) + 1)) ∧
      F.H (y m) = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D m * c i : ℕ) : ℤ)) ∧
      F.sl (y m) = F.sl x := by
  obtain ⟨Q, hQ, hmv⟩ := hF.mv τ0
  have : ∀ m : ℕ, ∃ (y : X) (D : ℕ), 0 < D ∧ p ^ m ∣ D ∧ F.near y x (1 / ((m : ℝ) + 1)) ∧
      F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) ∧
      F.sl y = F.sl x := by
    intro m
    obtain ⟨M, hM⟩ := hmv x (1 / ((m : ℝ) + 1)) (by positivity)
    have hp : 0 < p := (Fact.out : p.Prime).pos
    set D := Q * p ^ (max M m) with hD
    have hsa : StrictAnti (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) := by
      intro i j hij
      have h1 := hF.anti x τ0 hij
      have h2 : D * c j ≤ D * c i := Nat.mul_le_mul_left _ (hc hij.le)
      have h3 : ((D * c j : ℕ) : ℤ) ≤ ((D * c i : ℕ) : ℤ) := by exact_mod_cast h2
      simp only; omega
    have hdv : ∀ i, ((Q * p ^ M : ℕ) : ℤ) ∣ (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)) i - F.H x τ0 i := by
      intro i
      simp only [add_sub_cancel_left]
      refine Int.natCast_dvd_natCast.2 (Dvd.dvd.mul_right ?_ _)
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (le_max_left _ _))
    obtain ⟨y, hy1, hy2, hy3⟩ := hM _ hsa hdv
    refine ⟨y, D, by positivity, Dvd.dvd.mul_left (Nat.pow_dvd_pow _ (le_max_right _ _)) _, hy3, hy1, hy2⟩
  choose y D hyD using this
  exact ⟨y, D, hyD⟩

theorem map_pair_fst {N : ℕ} (a b : Fin N → ℤ) :
    (Finset.univ.val.map (fun j => (a j, b j))).map Prod.fst = Finset.univ.val.map a := by
  rw [Multiset.map_map]; rfl

theorem map_pair_snd {N : ℕ} (a b : Fin N → ℤ) :
    (Finset.univ.val.map (fun j => (a j, b j))).map Prod.snd = Finset.univ.val.map b := by
  rw [Multiset.map_map]; rfl

theorem tend_eps : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem back (hF : F.Ok) (x : X) (y : ℕ → X) (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
    (hcong : ∀ m τ i, (p : ℤ) ^ m ∣ F.H (y m) τ i - F.H x τ i) (hP : ∀ᶠ m in atTop, Exact F (y m)) :
    Exact F x := by
  intro τ
  ext i
  have h1 := hF.lim x y _ tend_eps hnear τ i
  have h2 := coeff_conv (p := p) (fun m => Finset.univ.val.map (fun j => (F.H (y m) τ j, F.H x τ j)))
    (by intro m q hq; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hq; exact hcong m τ j) i
  simp only [map_pair_fst, map_pair_snd, ← weightPolynomial_eq_multisetPolynomial] at h2
  have h3 : Tendsto (fun m => (weightPolynomial p (F.H (y m) τ)).coeff i) atTop (𝓝 ((weightPolynomial p (F.H x τ)).coeff i)) := by
    have := h2.add_const ((weightPolynomial p (F.H x τ)).coeff i)
    simpa using this
  have h4 : Tendsto (fun m => (F.sen (y m) τ).coeff i) atTop (𝓝 ((weightPolynomial p (F.H x τ)).coeff i)) := by
    refine h3.congr' ?_
    filter_upwards [hP] with m hm
    rw [hm τ]
  exact tendsto_nhds_unique h1 h4

theorem rigid_seq (hF : F.Ok) (x : X) (y : ℕ → X) (hnear : ∀ m, F.near (y m) x (1 / ((m : ℝ) + 1)))
    (τ : E) (W : Multiset ℤ) (hx : F.sen x τ = polM p W) (A B : ℕ → Multiset ℤ) (t : ℕ → ℤ)
    (ht : ∀ m, (p : ℤ) ^ m ∣ t m) (a b : ℤ) (N0 : ℕ)
    (hy : ∀ᶠ m in atTop, F.sen (y m) τ = polM p (A m + (B m).map (· + t m)) ∧
      (A m + B m).card = N0 ∧ ∀ z ∈ A m + B m, a ≤ z ∧ z ≤ b) :
    ∀ᶠ m in atTop, A m + B m = W := by
  refine eventually_eq_of_multisetPolynomial_tendsto (p := p) (fun m => A m + B m) W a b N0 ?_ ?_
  · filter_upwards [hy] with m hm; exact hm.2
  · intro i
    have h1 := hF.lim x y _ tend_eps hnear τ i
    rw [hx] at h1
    have h2 := coeff_conv (p := p) (fun m => (A m).map (fun z => (z, z)) + (B m).map (fun z => (z + t m, z)))
      (by
        intro m q hq
        rcases Multiset.mem_add.1 hq with hq | hq
        · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hq; simp
        · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hq; simpa using ht m) i
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Multiset.map_id'] at h2
    have h3 : Tendsto (fun m => (polM p (A m + (B m).map (· + t m))).coeff i) atTop (𝓝 ((polM p W).coeff i)) := by
      refine h1.congr' ?_
      filter_upwards [hy] with m hm
      rw [hm.1]
    have := h3.sub h2
    simp only [sub_sub_cancel, sub_zero] at this
    exact this

end NonPolarizableAndCovers.ExactGapStep

namespace NonPolarizableAndCovers.ExactGapStep
open NonPolarizableAndCovers.PolynomialRigidity NonPolarizableAndCovers.ExactGapStep NonPolarizableAndCovers.LowSubsetCombinatorics

variable {p n : ℕ} [Fact p.Prime] {X E T : Type} [Fintype E] (F : Fam p n X E T)

theorem weight_update_of_ne {x y : X} {τ0 τ : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hτ : τ ≠ τ0) : F.H y τ = F.H x τ := by
  rw [hH, Function.update_of_ne hτ]

theorem weight_update_self {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h) :
    F.H y τ0 = h := by
  rw [hH, Function.update_self]

theorem val_weight_update {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hs : F.sl y = F.sl x) (w : T) (j : Fin (n + 1)) :
    F.val y w j = F.val x w j + (if F.pl τ0 = w then ((h j.rev - F.H x τ0 j.rev : ℤ) : ℝ) else 0) := by
  have e : ∀ τ, ((F.H y τ j.rev : ℤ) : ℝ) =
      (F.H x τ j.rev : ℝ) + if τ = τ0 then ((h j.rev - F.H x τ0 j.rev : ℤ) : ℝ) else 0 := by
    intro τ
    by_cases hτ : τ = τ0
    · subst hτ; rw [weight_update_self F hH]; simp
    · rw [weight_update_of_ne F hH hτ]; simp [hτ]
  simp only [Fam.val, hs, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]
  ring

theorem val_weight_update_of_ne {x y : X} {τ0 : E} {h : Fin (n + 1) → ℤ} (hH : F.H y = Function.update (F.H x) τ0 h)
    (hs : F.sl y = F.sl x) (w : T) (hw : F.pl τ0 ≠ w) : F.val y w = F.val x w := by
  funext j; rw [val_weight_update F hH hs w j, if_neg hw, add_zero]

theorem gap_weight_update {x y : X} {τ0 : E} {D : ℕ} {c : Fin (n + 1) → ℕ} (hc : Antitone c)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ)))
    {w : T} {g : ℕ} (hg : F.Gap x w g) : F.Gap y w g := by
  obtain ⟨τ, hτ, hgap⟩ := hg
  refine ⟨τ, hτ, fun i j hij => ?_⟩
  by_cases h0 : τ = τ0
  · subst h0
    rw [weight_update_self F hH]
    have h1 := hgap i j hij
    have h2 : D * c j ≤ D * c i := Nat.mul_le_mul_left _ (hc hij.le)
    have h3 : ((D * c j : ℕ) : ℤ) ≤ ((D * c i : ℕ) : ℤ) := by exact_mod_cast h2
    simp only; omega
  · rw [weight_update_of_ne F hH h0]; exact hgap i j hij

theorem gap_mono {x : X} {w : T} {g g' : ℕ} (hg : g ≤ g') (h : F.Gap x w g') : F.Gap x w g := by
  obtain ⟨τ, hτ, hgap⟩ := h
  exact ⟨τ, hτ, fun i j hij => by have := hgap i j hij; omega⟩

theorem pow_dvd_weight_update_sub {x y : X} {τ0 : E} {D m : ℕ} {c : Fin (n + 1) → ℕ} (hD : p ^ m ∣ D)
    (hH : F.H y = Function.update (F.H x) τ0 (fun i => F.H x τ0 i + ((D * c i : ℕ) : ℤ))) (τ : E) (i : Fin (n + 1)) :
    (p : ℤ) ^ m ∣ F.H y τ i - F.H x τ i := by
  by_cases h0 : τ = τ0
  · subst h0; rw [weight_update_self F hH]; simp only [add_sub_cancel_left]
    exact_mod_cast Dvd.dvd.mul_right hD _
  · rw [weight_update_of_ne F hH h0]; simp

end NonPolarizableAndCovers.ExactGapStep

end
end
