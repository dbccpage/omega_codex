import Gln.GaussianModel.Ramanujan.Module.Symmetric.Graphs
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Basic

noncomputable section
namespace RamanujanBound.Symmetric
open MvPolynomial Axes Finset Lines

variable {r : ℕ} {a b c d : Fin r → ℤ} {t : Poly r} {p q : Pairs r} {J J' : Ideal (Pairs r)}

abbrev wt : Exp r →+ Fin r → ℤ := Finsupp.weight fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)

theorem monomial_mem (e : Exp r) : monomial e 1 ∈ linesDeg r (wt e) := isWeightedHomogeneous_monomial _ _ _ rfl

theorem X_mem (i : Fin r) (b) : X (i, b) ∈ linesDeg r (Pi.single i 1) := isWeightedHomogeneous_X ℤ _ (i, b)

def diag (r : ℕ) : AddSubgroup (Fin r → ℤ) := .zmultiples 1

theorem one_mem_diag : 1 ∈ diag r := AddSubgroup.mem_zmultiples _

theorem perm_diag (w) (h : a ∈ diag r) : (perm w).deg a = a := by obtain ⟨n, rfl⟩ := h; rfl

section
variable {M : Type} [AddCommGroup M] [Module (Poly r) M] {Φ Ψ : Pairs r →ₗ[Poly r] M}

theorem pairs_ext (h : ∀ c, ∀ t ∈ linesDeg r c, Φ (second t) = Ψ (second t)) : Φ = Ψ :=
  (basisMonomials _ _).ext fun e => by simpa using h _ _ (monomial_mem e)

def ofParts (f : (Fin r → ℤ) → Poly r →+ M) : Pairs r →ₗ[Poly r] M := (basisMonomials _ _).constr ℕ fun e => f (wt e) (monomial e 1)

theorem ofParts_second (f : (Fin r → ℤ) → Poly r →+ M) (h : t ∈ linesDeg r c) : ofParts f (second t) = f c t := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add, a, b]
  | monomial e n w =>
    rw [show monomial e n = n • monomial e 1 by rw [smul_monomial, smul_eq_mul, mul_one], map_zsmul, map_zsmul, map_zsmul, map_monomial, map_one, ← w]
    exact congrArg (n • ·) ((basisMonomials _ (Poly r)).constr_basis ℕ (fun e => f (wt e) (monomial e 1)) e)

def Kills (J : Ideal (Pairs r)) (Φ : Pairs r →ₗ[Poly r] M) : Prop := ∀ p ∈ J, Φ p = 0

def times (p : Pairs r) (Φ : Pairs r →ₗ[Poly r] M) : Pairs r →ₗ[Poly r] M := Φ ∘ₗ .mulLeft _ p

@[simp] theorem times_apply : times p Φ q = Φ (p * q) := rfl

theorem kills_span {S : Set (Pairs r)} : Kills (.span S) Φ ↔ ∀ p ∈ S, times p Φ = 0 := by
  refine ⟨fun h p m => LinearMap.ext fun q => h _ (Ideal.mul_mem_right _ _ (Ideal.subset_span m)), fun h p m => ?_⟩
  suffices ∀ q, Φ (p * q) = 0 by simpa using this 1
  induction m using Submodule.span_induction with
  | mem p m => exact fun q => congr($(h p m) q)
  | zero => simp
  | add _ _ _ _ a b => simp [add_mul, a, b]
  | smul c _ _ a => intro q; rw [smul_eq_mul, mul_comm c, mul_assoc, a]

theorem kills_sup : Kills (J ⊔ J') Φ ↔ Kills J Φ ∧ Kills J' Φ := by
  refine ⟨fun h => ⟨fun p m => h p (Ideal.mem_sup_left m), fun p m => h p (Ideal.mem_sup_right m)⟩, fun h p m => ?_⟩
  obtain ⟨p, l, q, n, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, h.1 p l, h.2 q n, add_zero]

def graph (w : Equiv.Perm (Fin r)) (μ : (Fin r → ℤ) → M) : Pairs r →ₗ[Poly r] M :=
  ofParts fun c => .mk' (fun t => (perm w).ring t • μ c) fun _ _ => by rw [map_add, add_smul]

theorem graph_second (w) (μ : (Fin r → ℤ) → M) (h : t ∈ linesDeg r c) : graph w μ (second t) = (perm w).ring t • μ c := ofParts_second _ h

theorem perm_X (w : Equiv.Perm (Fin r)) (i b) : (perm w).ring (X (i, b)) = X (w i, b) := rename_X ..

theorem kills_graph (w) {μ : (Fin r → ℤ) → M} (h : ∀ c, μ (1 + c) = μ c) : Kills (matched univ w) (graph w μ) := by
  rw [matched, kills_span]
  rintro _ (⟨k, rfl⟩ | ⟨i, -, rfl⟩) <;> refine pairs_ext fun c t m => ?_
  · have : (perm w).ring (elementary r k) = elementary r k := by
      rw [map_elementary]; exact congr(Polynomial.coeff $(Fintype.prod_equiv w _ _ fun i => by simp only [form, perm_X]) k)
    rw [times_apply, sameSum, sub_mul, ← map_mul, C_mul', map_sub, map_smul, graph_second _ _ m,
      graph_second _ _ (SetLike.mul_mem_graded (elementary_mem r k) m), map_mul, this, h, mul_smul, sub_self]; rfl
  · have : cross i (w i) * second t = (X (w i, 1) : Poly r) • second (X (i, 0) * t) - (X (w i, 0) : Poly r) • second (X (i, 1) * t) := by
      simp only [cross, map_mul, map_X, ← C_mul']; ring
    simp only [times_apply, this, map_sub, map_smul, graph_second _ _ (SetLike.mul_mem_graded (X_mem i _) m), LinearMap.zero_apply]
    simp only [map_mul, perm_X, mul_smul]
    rw [smul_comm, sub_self]
end

abbrev linesVar (r : ℕ) : Variety ℤ := .spaces ℤ (Prod.fst : Fin r × Fin 2 → Fin r)

instance (M : (linesVar r).Mod) : Module (Poly r) M := M.module

variable (M : (linesVar r).Mod) {N : (linesVar r).Mod} {Φ Ψ : Pairs r →ₗ[Poly r] M}

open Classical in
def comp (a b : Fin r → ℤ) (Φ : Pairs r →ₗ[Poly r] M) : Pairs r →ₗ[Poly r] M :=
  ofParts fun c => .mk' (fun t => if c + a ∈ diag r then M.proj (c + a + b) (Φ (second t)) else 0) fun _ _ => by
    split_ifs <;> simp only [map_add, add_zero]

variable {M}

open Classical in
theorem comp_second (h : t ∈ linesDeg r c) :
    comp M a b Φ (second t) = if c + a ∈ diag r then M.proj (c + a + b) (Φ (second t)) else 0 := ofParts_second _ h

@[simp] theorem comp_zero : comp M a b 0 = 0 := pairs_ext fun c t h => by simp [comp_second h]

theorem comp_add : comp M a b (Φ + Ψ) = comp M a b Φ + comp M a b Ψ := pairs_ext fun c t h => by
  simp only [LinearMap.add_apply, comp_second h]; split_ifs <;> simp

@[simp] theorem comp_comp : comp M a b (comp M a b Φ) = comp M a b Φ := pairs_ext fun c t h => by
  simp only [comp_second h]; split_ifs; exacts [M.proj_of_mem (M.proj_mem ..), rfl]

theorem comp_hom (f : M ⟶ N) : comp N a b (f.hom ∘ₗ Φ) = f.hom ∘ₗ comp M a b Φ := pairs_ext fun c t h => by
  simp only [LinearMap.comp_apply, comp_second h]; split_ifs; exacts [Variety.Mod.proj_hom f .., (map_zero _).symm]

def HasBidegree (c d : Fin r → ℤ) (p : Pairs r) : Prop := ∀ M a b Φ, comp M (c + a) (d + b) (times p Φ) = times p (comp M a b Φ)

theorem bideg_second (m : t ∈ linesDeg r c) : HasBidegree c 0 (second t) := fun M a b Φ => pairs_ext fun d s h => by
  simp only [times_apply, comp_second h, ← map_mul, comp_second (SetLike.mul_mem_graded m h), zero_add]
  rw [add_comm c d, add_assoc d c]

theorem bideg_one : HasBidegree (r := r) 0 0 1 := by simpa using bideg_second (SetLike.one_mem_graded (linesDeg r))

theorem bideg_C (m : t ∈ linesDeg r d) : HasBidegree 0 d (C t) := fun M a b Φ => pairs_ext fun c s h => by
  simp only [times_apply, comp_second h, C_mul', map_smul, zero_add, smul_ite, smul_zero]
  rw [add_left_comm, M.proj_add_smul m]

theorem HasBidegree.mul (h : HasBidegree a b p) (k : HasBidegree c d q) : HasBidegree (c + a) (d + b) (p * q) := fun M _ _ Φ => by
  have (Φ : Pairs r →ₗ[Poly r] M) : times (p * q) Φ = times q (times p Φ) := LinearMap.ext (by simp [mul_assoc])
  rw [this, this, add_assoc, add_assoc, k, h]

theorem HasBidegree.sub (h : HasBidegree c d p) (k : HasBidegree c d q) : HasBidegree c d (p - q) := fun M _ _ Φ => by
  have (Φ : Pairs r →ₗ[Poly r] M) : times (p - q) Φ = times p Φ - times q Φ := LinearMap.ext (by simp [sub_mul])
  rw [this, this, ← k, ← h, eq_sub_iff_add_eq, ← comp_add, sub_add_cancel]

theorem bideg_cross (i j : Fin r) : HasBidegree (Pi.single i 1) (Pi.single j 1) (cross i j) := by
  have (a b : Fin 2) := (bideg_second (X_mem i a)).mul (bideg_C (X_mem j b))
  simpa [cross] using (this 0 1).sub (this 1 0)

theorem bideg_sameSum (k) : HasBidegree 1 0 (sameSum r k) := (bideg_second (elementary_mem r k)).sub fun M a b Φ => by
  rw [← bideg_C (elementary_mem r k)]
  refine pairs_ext fun c t h => ?_
  rw [comp_second h, comp_second h]
  classical
  exact if_congr (by rw [add_left_comm, add_mem_cancel_left one_mem_diag, zero_add]) (congrArg (M.proj · _) (by abel)) rfl

def Stable (J : Ideal (Pairs r)) : Prop := ∀ M a b Φ, Kills J Φ → Kills J (comp M a b Φ)

theorem stable_span {S : Set (Pairs r)} (h : ∀ p ∈ S, ∃ c d, HasBidegree c d p) : Stable (.span S) := fun M a b Φ k => kills_span.2 fun p m => by
  obtain ⟨c, d, h⟩ := h p m
  rw [← h, kills_span.1 k p m, comp_zero]

theorem Stable.sup (h : Stable J) (h' : Stable J') : Stable (J ⊔ J') := fun M a b Φ k => kills_sup.2 ((kills_sup.1 k).imp (h M a b Φ) (h' M a b Φ))

theorem stable_matched (D : Finset (Fin r)) (w) : Stable (matched D w) := stable_span <| by
  rintro _ (⟨k, rfl⟩ | ⟨i, -, rfl⟩); exacts [⟨_, _, bideg_sameSum k⟩, ⟨_, _, bideg_cross _ _⟩]

theorem stable_prod (S : Finset (Fin r)) (i) (w : Fin r → Fin r) : Stable (.span {∏ j ∈ S, cross i (w j)}) := stable_span <| by
  rintro _ rfl
  exact prod_induction _ (∃ c d, HasBidegree c d ·) (fun _ _ ⟨_, _, h⟩ ⟨_, _, k⟩ => ⟨_, _, h.mul k⟩) ⟨_, _, bideg_one⟩ fun _ _ => ⟨_, _, bideg_cross _ _⟩

end RamanujanBound.Symmetric
