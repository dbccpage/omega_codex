import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

namespace PoincareReducibility
variable {K : Type} [Field K]

local instance isComm (A : AbelianVariety K) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

theorem isMonHom_mul {A B : AbelianVariety K} (φ ψ : A.X ⟶ B.X) [IsMonHom φ] [IsMonHom ψ] : IsMonHom (φ * ψ) :=
  isMonHom_of_mul _ fun T x y => by
    simp only [MonObj.comp_mul, MonObj.mul_comp]
    exact mul_mul_mul_comm _ _ _ _

theorem isMonHom_pow {A B : AbelianVariety K} (φ : A.X ⟶ B.X) [IsMonHom φ] (n : ℕ) : IsMonHom (φ ^ n) :=
  isMonHom_of_mul _ fun T x y => by
    simp only [MonObj.comp_pow, MonObj.mul_comp]
    exact mul_pow _ _ _

theorem cancel {T : Over (Spec (.of K))} {A B : AbelianVariety K} (j : B.X ⟶ A.X) (hj : IsClosedImmersion j.left) {x y : T ⟶ B.X} (h : x ≫ j = y ≫ j) : x = y :=
  Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg (·.left) h))

theorem id_eq_one [CharZero K] (ht : St_torsion) (B : AbelianVariety K) {n : ℕ} (hn : 0 < n) (h : 𝟙 B.X ^ n = 1) : 𝟙 B.X = 1 := by
  obtain ⟨ℓ, hl, hp⟩ := Nat.exists_infinite_primes (n + 1)
  refine ht K B B ℓ _ hp inferInstance fun y ⟨m, hm⟩ => ?_
  have h1 : y ^ n = 1 := by
    have := congrArg (y ≫ ·) h
    simpa only [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] using this
  have hc : Nat.Coprime (ℓ ^ m) n := Nat.Coprime.pow_left m ((Nat.coprime_of_lt_prime hn.ne' hl hp))
  rw [Category.comp_id]
  exact (pow_eq_one_iff_of_coprime hc).1 ⟨hm, h1⟩

structure Factor (A : AbelianVariety K) where
  B : AbelianVariety K
  i : B.X ⟶ A.X
  p : A.X ⟶ B.X
  simple : B.Simple
  [hi : IsMonHom i]
  [hp : IsMonHom p]
attribute [instance] Factor.hi Factor.hp

def Decomposes (A : AbelianVariety K) : Prop := ∃ (I : Type) (_ : Fintype I) (m : ℕ) (F : I → Factor A), 0 < m ∧
  (∀ a, (F a).i ≫ (F a).p = 𝟙 (F a).B.X ^ m) ∧ (∀ a b, a ≠ b → (F a).i ≫ (F b).p = 1) ∧ ∏ a, (F a).p ≫ (F a).i = 𝟙 A.X ^ m

def Factor.push {A B : AbelianVariety K} (j : B.X ⟶ A.X) (π : A.X ⟶ B.X) [IsMonHom j] [IsMonHom π] (c : ℕ) (F : Factor B) : Factor A :=
  { B := F.B, i := F.i ≫ j, p := (π ≫ F.p) ^ c, simple := F.simple, hp := isMonHom_pow _ _ }

section push
variable {A B C : AbelianVariety K} (j : B.X ⟶ A.X) (π : A.X ⟶ B.X) [IsMonHom j] [IsMonHom π] (k : C.X ⟶ A.X) (q : A.X ⟶ C.X) [IsMonHom k] [IsMonHom q]

theorem push_same {n : ℕ} (h : j ≫ π = 𝟙 B.X ^ n) (c : ℕ) (F G : Factor B) : (F.push j π c).i ≫ (G.push j π c).p = (F.i ≫ G.p) ^ (n * c) := by
  change (F.i ≫ j) ≫ (π ≫ G.p) ^ c = _
  rw [MonObj.comp_pow, Category.assoc, ← Category.assoc j, h, MonObj.pow_comp, Category.id_comp, MonObj.comp_pow, pow_mul]

theorem push_cross (h : j ≫ q = 1) (c d : ℕ) (F : Factor B) (G : Factor C) : (F.push j π c).i ≫ (G.push k q d).p = 1 := by
  change (F.i ≫ j) ≫ (q ≫ G.p) ^ d = _
  rw [MonObj.comp_pow, Category.assoc, ← Category.assoc j, h, MonObj.one_comp, MonObj.comp_one, one_pow]
  rfl

theorem push_prod {I : Type} [Fintype I] {m : ℕ} (c : ℕ) (F : I → Factor B) (h : ∏ a, (F a).p ≫ (F a).i = 𝟙 B.X ^ m) :
    ∏ a, ((F a).push j π c).p ≫ ((F a).push j π c).i = (π ≫ j) ^ (m * c) := by
  let u : (B.X ⟶ B.X) →* (A.X ⟶ A.X) := MonoidHom.mk' (fun x => π ≫ x ≫ j) fun x y => by rw [MonObj.mul_comp, MonObj.comp_mul]
  have h1 : ∀ a, ((F a).push j π c).p ≫ ((F a).push j π c).i = u ((F a).p ≫ (F a).i) ^ c := fun a => by
    change ((π ≫ (F a).p) ^ c) ≫ ((F a).i ≫ j) = (π ≫ ((F a).p ≫ (F a).i) ≫ j) ^ c
    rw [MonObj.pow_comp, Category.assoc, Category.assoc]
  have h2 : u (𝟙 B.X) = π ≫ j := congrArg (π ≫ ·) (Category.id_comp j)
  rw [Finset.prod_congr rfl fun a _ => h1 a, Finset.prod_pow, ← map_prod, h, map_pow, h2, pow_mul]

theorem decomposes_of_split {n : ℕ} (hn : 0 < n) (h₁ : j ≫ π = 𝟙 B.X ^ n) (h₂ : k ≫ q = 𝟙 C.X ^ n) (h₃ : j ≫ q = 1) (h₄ : k ≫ π = 1)
    (h₅ : (π ≫ j) * (q ≫ k) = 𝟙 A.X ^ n) (hB : Decomposes B) (hC : Decomposes C) : Decomposes A := by
  obtain ⟨I, _, m, F, hm, f₁, f₂, f₃⟩ := hB
  obtain ⟨J, _, l, G, hl, g₁, g₂, g₃⟩ := hC
  refine ⟨I ⊕ J, inferInstance, n * (m * l), Sum.elim (fun a => (F a).push j π l) fun b => (G b).push k q m, by positivity, ?_, ?_, ?_⟩
  · rintro (a | b)
    · refine (push_same j π h₁ l (F a) (F a)).trans ?_
      rw [f₁, ← pow_mul, mul_left_comm]
      rfl
    · refine (push_same k q h₂ m (G b) (G b)).trans ?_
      rw [g₁, ← pow_mul, mul_left_comm, _root_.mul_comm l m]
      rfl
  · rintro (a | a) (b | b) hab
    · refine (push_same j π h₁ l (F a) (F b)).trans ?_
      rw [f₂ a b fun e => hab (congrArg _ e), one_pow]
      rfl
    · exact push_cross j π k q h₃ l m (F a) (G b)
    · exact push_cross k q j π h₄ m l (G a) (F b)
    · refine (push_same k q h₂ m (G a) (G b)).trans ?_
      rw [g₂ a b fun e => hab (congrArg _ e), one_pow]
      rfl
  · rw [Fintype.prod_sum_type]
    refine (congrArg₂ (· * ·) (push_prod j π l F f₃) (push_prod k q m G g₃)).trans ?_
    rw [_root_.mul_comm l m, ← mul_pow, h₅, ← pow_mul]
end push

theorem exists_complement [CharZero K] (hk : St_kernel) {A B : AbelianVariety K} (j : B.X ⟶ A.X) (π : A.X ⟶ B.X) [IsMonHom j] [IsMonHom π] {n : ℕ} (h : j ≫ π = 𝟙 B.X ^ n) :
    ∃ (C : AbelianVariety K) (k : C.X ⟶ A.X) (q : A.X ⟶ C.X), IsMonHom k ∧ IsMonHom q ∧ IsClosedImmersion k.left ∧ k ≫ q = 𝟙 C.X ^ n ∧ j ≫ q = 1 ∧ k ≫ π = 1 ∧
      (π ≫ j) * (q ≫ k) = 𝟙 A.X ^ n := by
  obtain ⟨C, k, hk₁, hk₂, hk₃, -, hk₄⟩ := hk K A B π inferInstance
  have := isMonHom_pow (𝟙 A.X) n
  obtain ⟨q, hq, e⟩ := hk₄ A ((π ≫ j)⁻¹ * 𝟙 A.X ^ n) (isMonHom_mul _ _) (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, h, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id, inv_mul_cancel])
  refine ⟨C, k, q, hk₁, hq, hk₂, cancel k hk₂ ?_, cancel k hk₂ ?_, hk₃, by rw [e, mul_inv_cancel_left]⟩
  · rw [Category.assoc, e, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hk₃, MonObj.one_comp, inv_one, _root_.one_mul, MonObj.comp_pow, MonObj.pow_comp,
      Category.id_comp, Category.comp_id]
  · rw [Category.assoc, e, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, h, MonObj.one_comp, MonObj.comp_pow, MonObj.pow_comp, Category.id_comp,
      Category.comp_id, inv_mul_cancel]

theorem decomposes [CharZero K] (hr : St_retraction) (hk : St_kernel) (hd : St_dimension) (hlt : St_dimension_lt) (ht : St_torsion) (g : ℕ) :
    ∀ A : AbelianVariety K, topologicalKrullDim A.X.left = g → Decomposes A := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro A hA
  have sub : ∀ (B : AbelianVariety K) (j : B.X ⟶ A.X), IsClosedImmersion j.left → ¬ IsIso j → Decomposes B := fun B j h₁ h₂ => by
    obtain ⟨b, -, hb, -⟩ := hd K B
    exact ih b (hlt K A B j g b h₁ h₂ hA hb) B hb
  by_cases h0 : 𝟙 A.X = 1
  · exact ⟨Empty, inferInstance, 1, Empty.elim, one_pos, fun a => a.elim, fun a => a.elim, by rw [Fintype.prod_empty, pow_one, h0]⟩
  by_cases hs : A.Simple
  · exact ⟨Unit, inferInstance, 1, fun _ => { B := A, i := 𝟙 _, p := 𝟙 _, simple := hs }, one_pos, fun _ => by rw [Category.id_comp, pow_one],
      fun _ _ h => (h rfl).elim, by rw [Fintype.prod_unique, Category.id_comp, pow_one]⟩
  obtain ⟨B, j, hj, hc, hj₁, hj₂⟩ : ∃ (B : AbelianVariety K) (j : B.X ⟶ A.X), IsMonHom j ∧ IsClosedImmersion j.left ∧ j ≠ 1 ∧ ¬ IsIso j := by
    by_contra hn
    refine hs ⟨h0, fun B j h₁ h₂ => ?_⟩
    by_contra hb
    exact hn ⟨B, j, h₁, h₂, fun e => hb (.inl e), fun e => hb (.inr e)⟩
  obtain ⟨π, n, hπ, hn, e⟩ := hr K A B j hj hc
  obtain ⟨C, k, q, hk₁, hq, hk₂, e₂, e₃, e₄, e₅⟩ := exists_complement hk j π e
  refine decomposes_of_split j π k q hn e e₂ e₃ e₄ e₅ (sub B j hc hj₂) (sub C k hk₂ fun hi => hj₁ ?_)
  have h₁ : π = 1 := (cancel_epi k).1 (e₄.trans (MonObj.comp_one k).symm)
  have h₂ : 𝟙 B.X = 1 := id_eq_one ht B hn (by rw [← e, h₁, MonObj.comp_one])
  rw [← Category.id_comp j, h₂, MonObj.one_comp]

end PoincareReducibility

open PoincareReducibility in
theorem poincare (h₁ : St_retraction) (h₂ : St_kernel) (h₃ : St_dimension) (h₄ : St_dimension_lt) (h₅ : St_torsion) : St_poincare := by
  intro K _ _ A
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  obtain ⟨g, -, hg, -⟩ := h₃ K A
  obtain ⟨I, _, m, F, hm, f₁, f₂, f₃⟩ := decomposes h₁ h₂ h₃ h₄ h₅ g A hg
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, m, fun a => (F (e a)).B, fun a => (F (e a)).i, fun a => (F (e a)).p, hm,
    fun a => ⟨(F _).simple, (F _).hi, (F _).hp, f₁ _⟩, fun a b h => f₂ _ _ (e.injective.ne h), ?_⟩
  rw [List.prod_ofFn, ← f₃]
  exact e.prod_comp fun a => (F a).p ≫ (F a).i

end MainClauses.AbelianCuspForms
