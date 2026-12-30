import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open World AddMonoidAlgebra SetLike

variable {R E ι : Type} [Ring R] [Ring E]

def segreAt (i : E) (u : ι → Coeffs E) (x : ι → Fin 2 → E) (p : Pencil ι) : Matrix (Fin 2) (Fin 2) E :=
  let P (b) := (bif p.flavour then (u b).target else (u b).source) (x b 0) (x b 1)
  (P p.a).segre ((P p.b).turn (i ^ p.n))

theorem segreAt_mem {G : Type} [AddCommMonoid G] (H : G → Submodule ℤ E) [GradedMonoid H] {i} {u : ι → Coeffs R} {f : R → E} {x} {d : ι → G}
    (h : ∀ a, f a ∈ H 0) (k : ∀ b n, x b n ∈ H (d b)) (p r c) : segreAt (f i) (fun b => (u b).map f) x p r c ∈ H (2 • (d p.a + d p.b)) := by
  have m {a b c s t} (h : s ∈ H a) (k : t ∈ H b) (e : a + b = c := by first | rfl | module) : s * t ∈ H c := e ▸ mul_mem_graded h k
  have s {a s} (t) (k : s ∈ H a) : f t * s ∈ H a := m (h t) k (zero_add _)
  let P (b) := (bif p.flavour then ((u b).map f).target else ((u b).map f).source) (x b 0) (x b 1)
  have key (b) : (P b).x₀ ∈ H (d b) ∧ (P b).x₁ ∈ H (d b) ∧ (P b).η ∈ H (d b + d b) := by
    have q (n l) := m (k b n) (k b l) rfl
    unfold P; cases p.flavour <;> simp only [cond, Coeffs.source, Coeffs.target, Coeffs.map, sq, Matrix.map_apply, Function.comp] <;>
      simp (maxDischargeDepth := 4) only [add_mem, s, q, k, and_self]
  obtain ⟨a, b, e⟩ := key p.a
  obtain ⟨a', b', e'⟩ := key p.b
  replace b' : f i ^ p.n * (P p.b).x₁ ∈ H (d p.b) := m (pow_mem_graded _ (h i)) b' (by simp)
  fin_cases r <;> fin_cases c
  exacts [sub_mem (m (pow_mem_graded 2 a) (pow_mem_graded 2 a')) (m (pow_mem_graded 2 b) (pow_mem_graded 2 b')),
    sub_mem (m (m a b rfl) e') (m (m e a' rfl) b'), add_mem (m (m a b rfl) e') (m (m e a' rfl) b'),
    sub_mem (m (pow_mem_graded 2 b) (pow_mem_graded 2 a')) (m (pow_mem_graded 2 a) (pow_mem_graded 2 b'))]

open scoped IsMulCommutative in
theorem exists_monomials (x : ι → Fin 2 → E) (h : ∀ a b m n, Commute (x a m) (x b n)) : ∃ μ : AddChar ((ι →₀ ℕ) × (ι →₀ ℕ)) E,
    (∀ b, μ (0, .single b 1) = x b 0 ∧ μ (.single b 1, 0) = x b 1) ∧ ∀ y, (∀ b n, Commute y (x b n)) → ∀ n, Commute y (μ n) := by
  let C := Submonoid.closure (.range x.uncurry)
  have : IsMulCommutative C := Submonoid.isMulCommutative_closure _ (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; exact h ..)
  let v (b n) : C := ⟨x b n, Submonoid.subset_closure ⟨(b, n), rfl⟩⟩
  let μ (n : (ι →₀ ℕ) × (ι →₀ ℕ)) : C := n.1.prod (v · 1 ^ ·) * n.2.prod (v · 0 ^ ·)
  refine ⟨C.subtype.compAddChar ⟨μ, by simp [μ], fun _ _ => ?_⟩, by simp [μ, v], fun y c n => ?_⟩
  · simp [μ, Finsupp.prod_add_index', pow_add, mul_mul_mul_comm]
  · exact Submonoid.closure_induction (motive := fun a _ => Commute y a) (by rintro _ ⟨_, rfl⟩; exact c ..) (.one_right _)
      (fun _ _ _ _ => .mul_right) (μ n).2

theorem exists_expansion (φ : R →+* E) (i : R) (u : ι → Coeffs R) (x : ι → Fin 2 → E) (h : ∀ a b m n, Commute (x a m) (x b n))
    (k : ∀ w b n, Commute (φ w) (x b n)) {m} (p : Fin m → Pencil ι) : ∃ ν : (ι →₀ ℕ) → E, ∀ r c,
    kron (fun j => segreAt (φ i) (fun b => (u b).map φ) x (p j)) r c = (pencils i u p r c).coeff.sum fun n w => ν n * φ w := by
  obtain ⟨μ, e, o⟩ := exists_monomials x h
  let H (D : ι →₀ ℕ) : Submodule ℤ (Poly R ι × E) := .span _ {y | ∃ n w, n.1 + n.2 = D ∧ (single n.1 w, μ n * φ w) = y}
  let f (w : R) : Poly R ι × E := (single 0 w, φ w)
  have F (w) : f w ∈ H 0 := Submodule.subset_span ⟨0, w, by simp [f]⟩
  have : GradedMonoid H := by
    refine { one_mem := by simpa [f, ← one_def, Prod.mk_one_one] using F 1, mul_mem := fun a b _ _ s t => ?_ }
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℤ (A := Poly R ι × E) _ _).le (Submodule.mul_mem_mul s t))
    rintro _ ⟨_, ⟨n, w, rfl, rfl⟩, _, ⟨l, v, rfl, rfl⟩, rfl⟩
    exact ⟨n + l, w * v, add_add_add_comm .., by simp [AddChar.map_add_eq_mul, (o _ (k w) l).mul_mul_mul_comm]⟩
  let y (b) : Fin 2 → Poly R ι × E := ![(1, x b 0), (single (.single b 1) 1, x b 1)]
  have Y (b) : ∀ n, y b n ∈ H (.single b 1) := Fin.forall_fin_two.2
    ⟨Submodule.subset_span ⟨(0, .single b 1), 1, by simp [y, e, one_def]⟩, Submodule.subset_span ⟨(.single b 1, 0), 1, by simp [y, e]⟩⟩
  obtain ⟨D, d⟩ : ∃ D, ∀ r c, kron (fun j => segreAt (f i) (fun b => (u b).map f) y (p j)) r c ∈ H D :=
    ⟨_, fun r c => list_prod_ofFn_mem_graded _ _ fun j => segreAt_mem H F Y (p j) _ _⟩
  refine ⟨fun n => μ (n, D - n), fun r c => ?_⟩
  have key {z} (m : z ∈ H D) : z.2 = z.1.coeff.sum fun n w => μ (n, D - n) * φ w := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at m
    induction m using AddSubgroup.closure_induction with
    | mem _ m => obtain ⟨n, w, rfl, rfl⟩ := m; simp
    | zero => simp
    | add _ _ _ _ a b => simp [a, b, Finsupp.sum_add_index', mul_add]
    | neg _ _ a => simp [a, Finsupp.sum_neg_index]
  convert key (d r c)
  · change _ = Matrix.map (kron _) (RingHom.snd (Poly R ι) E) r c; rw [kron_map]
    congr! 2 with j; ext a b; unfold segreAt; rw [Matrix.map_apply, map_segre]; cases (p j).flavour <;> rfl
  · change _ = Matrix.map (kron _) (RingHom.fst (Poly R ι) E) r c; rw [kron_map]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
    have : (single 0 (i ^ (p j).n) : Poly R ι) = single 0 i ^ (p j).n := by simp [single_pow]
    unfold segreAt; dsimp only; rw [Matrix.map_apply, map_segre, this]; cases (p j).flavour <;> rfl

end SteinbergRankThree.Isogeny.Leading
