import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq.Hodge
open MainClauses.ArithmeticGeometry FunctorialLifts FunctorialLifts.Weil Place

section
variable {n : ℕ}

def cochar (p : Fin n → ℤ) : ℂˣ →* GL (Fin n) ℂ :=
  MonoidHom.toHomUnits ⟨⟨fun z => diagonal fun b => (z : ℂ) ^ p b, by simp⟩, fun a b => by simp only [diagonal_mul_diagonal, Units.val_mul, mul_zpow]⟩

theorem cochar_mul (p q : Fin n → ℤ) (z z') : (cochar p z * cochar q z').val = diagonal fun b => (z : ℂ) ^ p b * (z' : ℂ) ^ q b := diagonal_mul_diagonal ..

theorem cochar_add (p q : Fin n → ℤ) (z) : cochar (p + q) z = cochar p z * cochar q z :=
  Units.ext (.trans (congrArg diagonal (funext fun _ => zpow_add₀ z.ne_zero ..)) (cochar_mul ..).symm)

def monomial (c : ℤ × ℤ) (g : ℂˣ × ℂˣ) : ℂ := (g.1 : ℂ) ^ c.1 * (g.2 : ℂ) ^ c.2

def laurent : Subalgebra ℂ (ℂˣ × ℂˣ → ℂ) := (Submodule.span ℂ (Set.range monomial)).toSubalgebra (Submodule.subset_span ⟨0, funext fun _ => mul_one _⟩) fun _ _ =>
  FunctorialOperations.Galois.span_mul (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, funext fun g => by simp only [monomial, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _), Pi.mul_apply, mul_mul_mul_comm]⟩)

theorem eq_of_weil {f f' : ℂˣ × ℂˣ → ℂ} (a : f ∈ laurent) (b : f' ∈ laurent) (h : ∀ z, f (z, star z) = f' (z, star z)) (g) : f g = f' g := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem a b)
  have c0 : c = 0 := linearIndependent_iff.1 ((linearIndependent_monoidHom ℂˣ ℂ).comp _ ((Arch.ch_injective₂.comp Place.Hodge.character_injective).comp neg_injective)) c (funext fun u => by
    refine .trans ?_ ((congrFun hc _).trans (sub_eq_zero.2 (h u)))
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun d _ => congrArg (c d • ·) ((Place.Hodge.complexCharacter_eq_zpow_mul_star_zpow (-d.1) (-d.2) u.ne_zero).trans (by rw [neg_neg, neg_neg]; rfl)))
  rw [c0, Finsupp.sum_zero_index] at hc
  exact sub_eq_zero.1 (congrFun hc g).symm

def Good (A : ℂˣ × ℂˣ → GL (Fin n) ℂ) : Prop := ∀ b c, (fun g => (A g).val b c) ∈ laurent

theorem Good.const (X : GL (Fin n) ℂ) : Good fun _ => X := fun _ _ => laurent.algebraMap_mem _

theorem Good.mul {A B : ℂˣ × ℂˣ → GL (Fin n) ℂ} (a : Good A) (b : Good B) : Good fun g => A g * B g := fun i j => by
  have := sum_mem (t := Finset.univ) fun d _ => mul_mem (a i d) (b d j)
  rwa [Finset.sum_fn] at this

theorem Good.conj {la : ℂˣ → GL (Fin n) ℂ} {X p} (h : ∀ z, la z = X * cochar p z * X⁻¹) (c d : ℤ) : Good fun g => la (g.1 ^ c * g.2 ^ d) := by
  simp only [h]
  refine ((Good.const X).mul fun i j => ?_).mul (.const _)
  obtain rfl | e := eq_or_ne i j
  · refine Submodule.subset_span ⟨(c * p i, d * p i), funext fun g => .trans ?_ (diagonal_apply_eq _ i).symm⟩
    simp only [monomial, Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow, _root_.zpow_mul]
  · exact Set.mem_of_eq_of_mem (funext fun g => diagonal_apply_ne _ e) (zero_mem _)

theorem multiset_eq {h h' : Multiset ℤ} (e : ∀ z : ℂˣ, (h.map fun b => (z : ℂ) ^ b).sum = (h'.map fun b => (z : ℂ) ^ b).sum) : h = h' :=
  Arch.multiset_eq_of_sum_characters_eq (fun b : ℤ => (⟨⟨fun z : ℂˣ => (z : ℂ) ^ b, one_zpow b⟩, fun x y => mul_zpow x.val y.val b⟩ : ℂˣ →* ℂ)) (fun a b e =>
    zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using congrArg norm (DFunLike.congr_fun e (.mk0 2 two_ne_zero)))) h h' e

theorem cols {M X N : Matrix (Fin n) (Fin n) ℂ} {d} : M * X = N * diagonal d ↔ ∀ i, M *ᵥ X.col i = d i • N.col i :=
  Matrix.ext_iff.symm.trans (forall_comm.trans (forall_congr' fun i => .trans (forall_congr' fun j => by rw [mul_diagonal, mul_comm]; rfl) funext_iff.symm))

theorem exists_matrix (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) : ∃ X : GL (Fin n) ℂ, ∀ i, b i = X.val.col i :=
  have := (Pi.basisFun ℂ (Fin n)).invertibleToMatrix b
  ⟨unitOfInvertible ((Pi.basisFun ℂ (Fin n)).toMatrix b), fun _ => funext fun _ => (Pi.basisFun_repr ..).symm⟩

theorem exists_basis (X : GL (Fin n) ℂ) : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, b i = X.val.col i :=
  ⟨(Pi.basisFun ℂ (Fin n)).map (GeneralLinearGroup.toLin X).toLinearEquiv, fun i => by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    exact mulVec_single_one X.val i⟩

theorem basis_iff {F : Type} [Field F] {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b p q} {X : GL (Fin n) ℂ} (h : ∀ i, b i = X.val.col i) :
    IsHodgeBasis a b p q ↔ ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂˣ), x.1.val = z.val → mat a x * X = X * (cochar (-p) z * cochar (-q) (star z)) := by
  simp only [IsHodgeBasis, Units.ext_iff, Units.val_mul X, Units.val_mul _ X, cochar_mul, cols, mat_vec, h]
  exact forall_congr' fun x => ⟨fun o z => o z, fun o z e => o (.mk0 z fun y => x.1.ne_zero (e.trans (congrArg _ y))) e⟩
end

variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

theorem mem_regular {φ : Dual ℂ F E n → ℂ} (reg : φ ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : Dual ℂ F E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c})
    {D : ℂˣ × ℂˣ → Dual ℂ F E n} (h : ∀ i t, (Good fun g => D g i t) ∧ Good fun g => (D g i t)⁻¹) : (fun g => φ (D g)) ∈ laurent := by
  refine Algebra.adjoin_induction (p := fun φ _ => (fun g => φ (D g)) ∈ laurent) ?_ (fun c => laurent.algebraMap_mem c) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) reg
  rintro _ ⟨i, t, b, c, rfl | rfl⟩
  exacts [(h i t).1 b c, (h i t).2 b c]

theorem conj_involution {a b : LGroup ℂ F E n} (ha : a * a = 1) (hb : b * b = 1) (e : b.right = a.right)
    (h : ∀ i t, act a.right t = t → ∃ X, b.left i t = X * a.left i t * X⁻¹) : ∃ X : LGroup ℂ F E n, X.right = 1 ∧ b = X * a * X⁻¹ := by
  let _ (i) : MulAction (Γ F) (Emb F (E i)) := Infinite.action
  have r (a : LGroup ℂ F E n) (g) : (zpowersHom _ a g).right = zpowersHom _ a.right g := map_zpow SemidirectProduct.rightHom a _
  choose! Y hY using h
  choose c hc using fun i => Lift.cocycle (zpowersHom _ a.right) (fun g x => (zpowersHom _ a g).left i x) (fun g x => (zpowersHom _ b g).left i x)
    (fun g g' x => by rw [map_mul, ← r]; rfl) (fun g g' x => by rw [map_mul, ← e, ← r]; rfl) fun t => ⟨Y i t, fun g m => by
      simp only [zpowersHom_apply] at m ⊢
      obtain ⟨d, q | q⟩ := Int.even_or_odd' g.toAdd
      · rw [q, (LGroupGaloisRepresentations.AdicHom.zpow_invol ha d).1, (LGroupGaloisRepresentations.AdicHom.zpow_invol hb d).1]
        exact ((congrArg (· * (Y i t)⁻¹) (mul_one _)).trans (mul_inv_cancel _)).symm
      · rw [q, (LGroupGaloisRepresentations.AdicHom.zpow_invol (congrArg (·.right) ha) d).2] at m
        rw [q, (LGroupGaloisRepresentations.AdicHom.zpow_invol ha d).2, (LGroupGaloisRepresentations.AdicHom.zpow_invol hb d).2]
        exact hY i t m⟩
  refine ⟨⟨c, 1⟩, rfl, eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i x => ?_) ((mul_one _).trans (e.trans (one_mul _).symm)))⟩
  have := hc i (.ofAdd 1) x
  simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, ← e] at this
  exact this

end SectionsAndComplements.Close.Gq.Hodge
