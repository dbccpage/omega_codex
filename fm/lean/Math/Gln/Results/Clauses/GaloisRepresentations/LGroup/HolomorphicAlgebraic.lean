import Gln.Results.Clauses.GaloisRepresentations.LGroup.Representations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrickProducts
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Matrix Topology

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open LocalLanglandsTheory FunctorialOperations SatoTateMaximalCompact FunctorialOperations.Trick
open CharactersWithLocalConditions (Fld Gal)
namespace LGroupRepresentations

variable {ι : Type} {τ : ι → Type} {n : ι → ℕ} [Finite ι] [∀ i, Finite (τ i)] {m : Type} [Fintype m] [DecidableEq m]

variable (τ n) in
def regProd : Subalgebra ℂ (G τ n → ℂ) := Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : G τ n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}

theorem hol {f : G τ n → ℂ} (hf : f ∈ regProd τ n) : Continuous f ∧ ∃ φ : (∀ i, τ i → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : G τ n,
    DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ f a = φ fun i t => (a i t).val := by
  let _ := Fintype.ofFinite ι
  let _ := fun i => Fintype.ofFinite (τ i)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, t, b, c, hx⟩ := hx
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ regularFunctionsGL (Fin (n i)), x = fun a => f (a i t) := by
      rcases hx with rfl | rfl
      exacts [⟨_, ZariskiClosure.entry_mem b c, rfl⟩, ⟨_, ZariskiClosure.entry_inv_mem b c, rfl⟩]
    obtain ⟨φ, hφ⟩ := Trick.holomorphic hf
    exact ⟨(ZariskiClosure.continuous f hf).comp ((continuous_apply t).comp (continuous_apply i)), fun M => φ (M i t), fun a =>
      ⟨DifferentiableAt.comp (g := φ) (f := fun M : ∀ i, τ i → Fin (n i) → Fin (n i) → ℂ => M i t) _ (hφ (a i t)).1 (by fun_prop), (hφ _).2⟩⟩
  | algebraMap c => exact ⟨continuous_const, fun _ => c, fun _ => ⟨differentiableAt_const c, rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, φ, h⟩ := hx
    obtain ⟨c', φ', h'⟩ := hy
    exact ⟨c.add c', φ + φ', fun a => ⟨(h a).1.add (h' a).1, congrArg₂ (· + ·) (h a).2 (h' a).2⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, φ, h⟩ := hx
    obtain ⟨c', φ', h'⟩ := hy
    exact ⟨c.mul c', φ * φ', fun a => ⟨(h a).1.mul (h' a).1, congrArg₂ (· * ·) (h a).2 (h' a).2⟩⟩

theorem alg (R : G τ n →* Matrix m m ℂ) (c : Continuous R) (h : IsHolomorphicInEntries R) (p q : m) : (fun a => R a p q) ∈ regProd τ n := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i => Fintype.ofFinite (τ i)
  have := fun i => compact_unitary (N := Fin (n i))
  let β : G τ n →* Matrix (Σ x : Σ i, τ i, Fin (n x.1)) (Σ x : Σ i, τ i, Fin (n x.1)) ℂ :=
    { toFun a := blockDiagonal' fun x : Σ i, τ i => (a x.1 x.2).val
      map_one' := blockDiagonal'_one
      map_mul' a b := blockDiagonal'_mul (fun x : Σ i, τ i => (a x.1 x.2).val) fun x => (b x.1 x.2).val }
  have pull : ∀ f ∈ regularFunctionsGL _, (fun a => f (β.toHomUnits a)) ∈ regProd τ n := by
    refine ZariskiClosure.ind (fun x y => ?_) (fun x y => ?_) (fun c => algebraMap_mem _ c) (fun _ _ => add_mem) fun _ _ => mul_mem
    · show (fun a : G τ n => blockDiagonal' (fun x : Σ i, τ i => (a x.1 x.2).val) x y) ∈ _
      simp only [blockDiagonal'_apply]
      split_ifs
      exacts [Algebra.subset_adjoin ⟨_, _, _, _, .inl rfl⟩, zero_mem _]
    · show (fun a : G τ n => blockDiagonal' (fun x : Σ i, τ i => (a x.1 x.2)⁻¹.val) x y) ∈ _
      simp only [blockDiagonal'_apply]
      split_ifs
      exacts [Algebra.subset_adjoin ⟨_, _, _, _, .inr rfl⟩, zero_mem _]
  have ci : Continuous (incl : K τ n → G τ n) := continuous_pi fun i => continuous_pi fun t => continuous_toUnits.comp ((continuous_apply t).comp (continuous_apply i))
  obtain ⟨F, hF, e⟩ := regular (j := β.toHomUnits.comp incl)
    ((continuous_toHomUnits (continuous_matrix fun x y => (hol (pull _ (ZariskiClosure.entry_mem x y))).1)).comp ci)
    (fun u v h => funext₂ fun i t => Subtype.ext (congrFun (blockDiagonal'_injective
      (a₁ := fun x : Σ i, τ i => (u x.1 x.2).val) (a₂ := fun x => (v x.1 x.2).val) (congrArg Units.val h)) ⟨i, t⟩)) (R.comp incl) (c.comp ci)
  have h' : IsHolomorphicInEntries fun a => F (β.toHomUnits a) := fun p q => (hol (pull _ (hF p q))).2
  simp only [h.ent.unique h'.ent fun u => (e u).symm]
  exact pull _ (hF p q)

end LGroupRepresentations
open LGroupRepresentations

theorem algebraic : Algebraic := by
  intro k _ s E _ _ n m r
  let R : G (fun i => Emb k (E i)) n →* Matrix (Fin m) (Fin m) ℂ := (Units.coeHom _).comp (r.comp SemidirectProduct.inl)
  let ρ : Gal k →* GL (Fin m) ℂ := r.comp SemidirectProduct.inr
  refine ⟨fun ⟨⟨N, _, ker⟩, a⟩ => ⟨?_, fun p q => (hol (a p q)).2⟩, fun ⟨c, h⟩ => ⟨?_, alg R (Units.continuous_val.comp (c.comp (continuous_id.prodMk continuous_const))) h⟩⟩
  · have c₁ : Continuous R.toHomUnits := continuous_toHomUnits (continuous_matrix fun p q => (hol (a p q)).1)
    have c₂ : Continuous ρ := continuous_of_continuousAt_one ρ ((continuousAt_const (y := 1)).congr
      (mem_of_superset ((N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (one_mem N.fixingSubgroup)) fun g hg => (ker g hg).symm))
    refine ((c₁.comp continuous_fst).mul (c₂.comp continuous_snd)).congr fun x => Units.ext ?_
    show (r (SemidirectProduct.inl x.1) * r (SemidirectProduct.inr x.2)).val = _
    rw [← map_mul, SemidirectProduct.mk_eq_inl_mul_inr]
  · obtain ⟨U, hU, small⟩ := WeilAux.no_small m
    have c' : Continuous fun g => (ρ g).val := Units.continuous_val.comp (c.comp (continuous_const.prodMk continuous_id))
    obtain ⟨N, fd, sub⟩ := exists_field (c'.tendsto' 1 1 (congrArg Units.val (map_one ρ)) hU)
    refine ⟨N, fd, fun g hg => Units.ext (small (ρ g).val fun j => ?_)⟩
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact sub _ (pow_mem hg _)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
