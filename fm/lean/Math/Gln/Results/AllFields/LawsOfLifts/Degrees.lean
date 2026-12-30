import Gln.Results.AllFields.LawsOfLifts.Steps
import Gln.Results.AllFields.LawsOfLifts.CompositionFactors
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix hiding scalar

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations Lin
open Matrix.GeneralLinearGroup (scalar)
namespace Degrees

variable {s m n : ℕ}

def monomial (d : Fin s → ℤ) : (Fin s → ℂˣ) →* ℂ where
  toFun z := ∏ i, (z i : ℂ) ^ d i
  map_one' := by simp
  map_mul' z z' := by simp only [Pi.mul_apply, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]

variable (s) in
def laurent : Subalgebra ℂ ((Fin s → ℂˣ) → ℂ) := (Submodule.span ℂ ((fun χ : _ →* ℂ => ⇑χ) '' Set.range monomial)).toSubalgebra
  (Submodule.subset_span ⟨_, ⟨0, rfl⟩, funext fun z => by simp [monomial]⟩) fun x y hx hy => by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul hx hy))
    rintro _ ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, _, ⟨_, ⟨d', rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨d + d', rfl⟩, funext fun z => by simp [monomial, zpow_add₀, Finset.prod_mul_distrib]⟩

theorem scalar_val (z : ℂˣ) : (scalar (Fin n) z).val = (z : ℂ) • 1 := (smul_one_eq_diagonal _).symm

theorem scalar_comm (z : ℂˣ) (g : GL (Fin n) ℂ) : scalar (Fin n) z * g = g * scalar (Fin n) z :=
  Units.ext (by simp only [Units.val_mul, scalar_val, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])

theorem inl_comm {N G : Type} [Group N] [Group G] {φ : G →* MulAut N} (x : N) (g : N ⋊[φ] G) (h : x * g.left = g.left * φ g.right x) : ⟨x, 1⟩ * g = g * ⟨x, 1⟩ :=
  SemidirectProduct.ext (by simpa using h) (by simp)

theorem scalar_mem (i : Fin s) (e : ℤ) (b c : Fin n) : (fun z : Fin s → ℂˣ => (scalar (Fin n) (z i) ^ e).val b c) ∈ laurent s := by
  convert (laurent s).smul_mem (Submodule.subset_span ⟨_, ⟨Pi.single i e, rfl⟩, rfl⟩) ((1 : Matrix _ _ ℂ) b c) using 2 with z
  rw [← map_zpow, scalar_val]
  simp [monomial, Pi.single_apply, apply_ite (HPow.hPow _), mul_comm]

theorem pull (i : Fin s) : ∀ f ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n), (fun z : Fin s → ℂˣ => f (scalar (Fin n) (z i))) ∈ laurent s :=
  SatoTateMaximalCompact.ZariskiClosure.ind (fun b c => by simpa only [zpow_one] using scalar_mem i 1 b c) (fun b c => by simpa only [_root_.zpow_neg_one] using scalar_mem i (-1) b c)
    (algebraMap_mem _) (fun _ _ => add_mem) fun _ _ => mul_mem

theorem exists_degrees {G : Type} [Group G] (τ : G →* GL (Fin m) ℂ) (u : (Fin s → ℂˣ) → G) (mul : ∀ z z', u (z * z') = u z * u z')
    (comm : ∀ z g, u z * g = g * u z) (h : ∀ i j, (fun z => (τ (u z)).val i j) ∈ laurent s) : ∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ),
      IsSumOf τ (p := p) a ∧ ∀ j, Piece τ (a j) ∧ ∀ z, (a j (u z)).val = monomial (d j) z • 1 := by
  obtain ⟨c, p, a, e, ha⟩ := factors τ
  have key (j) : ∃ d, ∀ z, (a j (u z)).val = monomial d z • 1 := by
    let o : Fin (p j) := ⟨0, (ha j).1.1⟩
    have sc (z) : (a j (u z)).val = (a j (u z)).val o o • 1 := by
      obtain ⟨x, e⟩ := schur (ha j).1 (a j (u z)).val fun g => by rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, comm]
      simp [e]
    let χ : (Fin s → ℂˣ) →* ℂ :=
      { toFun z := (a j (u z)).val o o
        map_one' := by simp [show u 1 = 1 from map_one (MonoidHom.mk' u mul)]
        map_mul' z z' := by rw [mul, map_mul, Units.val_mul, sc z, smul_mul_assoc, one_mul, ← sc z]; rfl }
    obtain ⟨d, e⟩ : χ ∈ Set.range monomial := by_contra fun x => (linearIndependent_monoidHom _ ℂ).notMem_span_image x ((ha j).2.mem u h o o)
    exact ⟨d, fun z => e ▸ sc z⟩
  choose d hd using key
  exact ⟨c, p, a, d, e, fun j => ⟨(ha j).2, hd j⟩⟩

end Degrees
open Degrees

theorem st_degrees : St_degrees := by
  refine ⟨fun n m r alg => ?_, fun k _ s E _ _ n m r ⟨⟨N, fd, ker⟩, alg⟩ => ?_⟩
  · obtain ⟨c, p, a, d, e, h⟩ := exists_degrees r (fun z : Fin 1 → ℂˣ => scalar (Fin n) (z 0)) (fun z z' => map_mul _ (z 0) (z' 0)) (fun z => scalar_comm (z 0))
      fun i j => (pull (0 : Fin 1) _ (alg i j) :)
    refine ⟨c, p, a, fun j => d j 0, e, fun j => ⟨(h j).1.mem id alg, fun z g ne eq => ?_⟩⟩
    obtain rfl : g = scalar _ (.mk0 z ne) := Units.ext (eq.trans (scalar_val (.mk0 z ne)).symm)
    exact ((h j).2 fun _ => .mk0 z ne).trans (congrArg (· • _) (Fin.prod_univ_one fun i => z ^ d j i))
  · obtain ⟨c, p, a, d, e, h⟩ := exists_degrees r (fun z => ⟨fun i _ => scalar _ (z i), 1⟩)
      (fun z z' => SemidirectProduct.ext (funext₂ fun i _ => map_mul (scalar _) (z i) (z' i)) (mul_one _).symm)
      (fun z g => inl_comm _ g (funext₂ fun i t => scalar_comm (z i) (g.left i t))) fun i j => by
        refine Algebra.adjoin_induction (p := fun f _ => (fun z => f fun i _ => scalar _ (z i)) ∈ laurent s) ?_ (algebraMap_mem _) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) (alg i j)
        rintro _ ⟨i, t, b, c, rfl | rfl⟩
        exacts [(pull i _ (SatoTateMaximalCompact.ZariskiClosure.entry_mem b c) :), (pull i _ (SatoTateMaximalCompact.ZariskiClosure.entry_inv_mem b c) :)]
    refine ⟨c, p, a, d, e, fun j => ⟨⟨⟨N, fd, fun g x => (h j).1.one (ker g x)⟩, (h j).1.mem (fun a => ⟨a, 1⟩) alg⟩, fun z g eq => ?_⟩⟩
    obtain rfl : g = fun i _ => scalar _ (z i) := funext₂ fun i t => Units.ext ((eq i t).trans (scalar_val (z i)).symm)
    exact (h j).2 z

end SectionsAndComplements.Close.LawsOfLifts
