import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace KillingAlongLongExactSequence
variable {R : Type} [CommRing R]

def IsShortExactComplexes {C₁ C₂ C₃ : NonnegCochainComplex R} (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) : Prop :=
  ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j)

def KillsCohomology (C : NonnegCochainComplex R) (j : ℕ) (r : R) : Prop := ∀ x : C.H j, r • x = 0

theorem kilC_pow_of_le {C : NonnegCochainComplex R} {j : ℕ} {b : R} {e e' : ℕ} (h : KillsCohomology C j (b ^ e)) (he : e ≤ e') : KillsCohomology C j (b ^ e') := by
  intro x
  rw [show e' = (e' - e) + e by omega, pow_add, mul_smul, h x, smul_zero]

theorem kilC_of_kilC_one {C : NonnegCochainComplex R} {j : ℕ} (h : KillsCohomology C j 1) (r : R) : KillsCohomology C j r := by
  intro x
  have := h x
  rw [one_smul] at this
  rw [this, smul_zero]

theorem kilC_zero_of_shortExact {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : IsShortExactComplexes f g) {b : R}
    (h : KillsCohomology C₂ 0 b) : KillsCohomology C₁ 0 b := by
  obtain ⟨δ, hex, -⟩ := snake_lemma_holds R
  intro x
  apply (hex C₁ C₂ C₃ f g hs).1
  rw [map_smul, h, map_zero]

theorem kilC_succ_mul_of_shortExact {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : IsShortExactComplexes f g) {j : ℕ} {b c : R}
    (h₂ : KillsCohomology C₂ (j + 1) b) (h₃ : KillsCohomology C₃ j c) : KillsCohomology C₁ (j + 1) (b * c) := by
  obtain ⟨δ, hex, -⟩ := snake_lemma_holds R
  intro x
  have hk : b • x ∈ LinearMap.ker (f.hmap (j + 1)) := by
    rw [LinearMap.mem_ker, map_smul, h₂]
  rw [← ((hex C₁ C₂ C₃ f g hs).2 j).2.2] at hk
  obtain ⟨z, hz⟩ := hk
  rw [mul_comm, mul_smul, ← hz, ← map_smul, h₃, map_zero]

theorem killsCohomology_quotient_mul {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : IsShortExactComplexes f g) {j : ℕ} {b c : R}
    (h₂ : KillsCohomology C₂ j b) (h₁ : KillsCohomology C₁ (j + 1) c) : KillsCohomology C₃ j (b * c) := by
  obtain ⟨δ, hex, -⟩ := snake_lemma_holds R
  intro x
  have hk : c • x ∈ LinearMap.ker (δ f g j) := by
    rw [LinearMap.mem_ker, map_smul, h₁]
  rw [← ((hex C₁ C₂ C₃ f g hs).2 j).2.1] at hk
  obtain ⟨z, hz⟩ := hk
  rw [mul_smul, ← hz, ← map_smul, h₂, map_zero]

variable {K K' Wc : NonnegCochainComplex R} {f₁ : NonnegCochainMap K' K} {g₁ : NonnegCochainMap K Wc} {f₂ : NonnegCochainMap Wc K} {g₂ : NonnegCochainMap K K'}

theorem up (h₁ : IsShortExactComplexes f₁ g₁) (h₂ : IsShortExactComplexes f₂ g₂) {b : R} {q : ℕ} (hK : ∀ k < q, KillsCohomology K k b) :
    ∀ j < q, KillsCohomology K' j (b ^ (j + 1)) ∧ KillsCohomology Wc j (b ^ (j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [zero_add, pow_one]
    exact ⟨kilC_zero_of_shortExact h₁ (hK 0 hj), kilC_zero_of_shortExact h₂ (hK 0 hj)⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, c⟩ := ih (by omega)
    rw [pow_succ', mul_comm b]
    rw [mul_comm]
    exact ⟨kilC_succ_mul_of_shortExact h₁ (hK _ hj) c, kilC_succ_mul_of_shortExact h₂ (hK _ hj) a⟩

theorem down_aux (h₁ : IsShortExactComplexes f₁ g₁) (h₂ : IsShortExactComplexes f₂ g₂) {b : R} {q D : ℕ} (hK0 : ∀ k, D < k → k ≤ D + 3 → KillsCohomology K k 1)
    (hK'0 : ∀ k, D < k → k ≤ D + 3 → KillsCohomology K' k 1) (hK : ∀ k, q < k → k ≤ D + 2 → KillsCohomology K k b) :
    ∀ m j, q < j → j ≤ D + 2 → D + 2 ≤ j + m → KillsCohomology K' j (b ^ m) ∧ KillsCohomology Wc j (b ^ m) := by
  have top : KillsCohomology K' (D + 2) 1 ∧ KillsCohomology Wc (D + 2) 1 := by
    refine ⟨hK'0 _ (by omega) (by omega), ?_⟩
    have := killsCohomology_quotient_mul h₁ (hK0 (D + 2) (by omega) (by omega)) (hK'0 (D + 2 + 1) (by omega) (by omega))
    rwa [one_mul] at this
  intro m
  induction m with
  | zero =>
    intro j _ hj hj'
    obtain rfl : j = D + 2 := by omega
    rw [pow_zero]; exact top
  | succ m ih =>
    intro j hq hj hj'
    by_cases e : j = D + 2
    · subst e; exact ⟨kilC_of_kilC_one top.1 _, kilC_of_kilC_one top.2 _⟩
    obtain ⟨a, c⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    rw [pow_succ', mul_comm b]
    rw [mul_comm]
    exact ⟨killsCohomology_quotient_mul h₂ (hK j hq hj) c, killsCohomology_quotient_mul h₁ (hK j hq hj) a⟩

theorem down (h₁ : IsShortExactComplexes f₁ g₁) (h₂ : IsShortExactComplexes f₂ g₂) {b : R} {q D : ℕ} (hK0 : ∀ k, D < k → k ≤ D + 3 → KillsCohomology K k 1)
    (hK'0 : ∀ k, D < k → k ≤ D + 3 → KillsCohomology K' k 1) (hK : ∀ k, q < k → k ≤ D + 2 → KillsCohomology K k b) :
    ∀ j, q < j → j ≤ D + 2 → KillsCohomology K' j (b ^ (D + 1)) :=
  fun j hj hj' => (down_aux h₁ h₂ hK0 hK'0 hK (D + 1) j hj hj' (by omega)).1

end KillingAlongLongExactSequence
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace Classicality
namespace VanishingShiftDefs

section
variable {A R Γ ι : Type} [CommRing A] [CommRing R] [Group Γ]
def QuotientByRelations (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (δ : ι → Rˣ) (P : ι → R) (S : Set ι) : ModuleCat.{0} A ⥤ Rep.{0} R Γ :=
  C ⋙ idealQuotientRepFunctor (relationIdealOn δ P S)
def NatAt {F₁ F₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {X : ModuleCat.{0} A} (a : F₁.obj X ⟶ F₂.obj X) : Prop :=
  ∀ (f : X ⟶ X) v, a.hom ((F₁.map f).hom v) = (F₂.map f).hom (a.hom v)
def IsShortExactAt {F₁ F₂ F₃ : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {X : ModuleCat.{0} A} (a : F₁.obj X ⟶ F₂.obj X)
    (b : F₂.obj X ⟶ F₃.obj X) : Prop :=
  Function.Injective a.hom ∧ Function.Surjective b.hom ∧ Function.Exact a.hom b.hom
end

def InducedCochainExact : Prop := ∀ (A R Γ 𝒢 σ Y : Type) [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (F₁ F₂ F₃ : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)
  (a : F₁.obj (ModuleCat.of A M.X) ⟶ F₂.obj (ModuleCat.of A M.X)) (b : F₂.obj (ModuleCat.of A M.X) ⟶ F₃.obj (ModuleCat.of A M.X)),
  NatAt a → NatAt b → IsShortExactAt a b → ∃ (f : NonnegCochainMap (cyC 𝒜 ℬ (indRep P F₁ M)) (cyC 𝒜 ℬ (indRep P F₂ M)))
    (g : NonnegCochainMap (cyC 𝒜 ℬ (indRep P F₂ M)) (cyC 𝒜 ℬ (indRep P F₃ M))), KillingAlongLongExactSequence.IsShortExactComplexes f g

def OneRelationShortExact : Prop := ∀ (A R Γ ι : Type) [CommRing A] [CommRing R] [Group Γ] (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : ℕ)
  (δ : ι → Rˣ) (P : ι → R), CTv C M δ P → ∀ (S : Set ι) (l : ι), l ∉ S →
  ∃ W : ModuleCat.{0} A ⥤ Rep.{0} R Γ, ∀ X : ModuleCat.{0} A, Finite X →
  ∃ (a : (QuotientByRelations C δ P (insert l S)).obj X ⟶ (QuotientByRelations C δ P S).obj X) (b : (QuotientByRelations C δ P S).obj X ⟶ W.obj X)
    (a' : W.obj X ⟶ (QuotientByRelations C δ P S).obj X) (b' : (QuotientByRelations C δ P S).obj X ⟶ (QuotientByRelations C δ P (insert l S)).obj X),
    NatAt a ∧ NatAt b ∧ NatAt a' ∧ NatAt b' ∧ IsShortExactAt a b ∧ IsShortExactAt a' b'

def NoRelationShortExact : Prop := ∀ (A R Γ ι : Type) [CommRing A] [CommRing R] [Group Γ] (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  (δ : ι → Rˣ) (P : ι → R), ∃ Z : ModuleCat.{0} A ⥤ Rep.{0} R Γ, ∀ X : ModuleCat.{0} A, Subsingleton (Z.obj X).V ∧
    ∃ (a : Z.obj X ⟶ C.obj X) (b : C.obj X ⟶ (QuotientByRelations C δ P ∅).obj X), NatAt a ∧ NatAt b ∧ IsShortExactAt a b

def QuotientCohomologyVanishesAt {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] (𝒞 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (δ : ∀ n, ι → (R n)ˣ) (Pl : ∀ n, ι → R n)
    (S : Set ι) (j : ℕ) : Prop :=
  ∀ M : ProfiniteCoefficientModule A P.Δ, 𝒞.Sees M → ∀ i, ∀ᶠ n in (U : Filter ℕ),
    ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (QuotientByRelations (𝒞.F n) (δ n) (Pl n) S) (M.q i))) j, x = 0

def VShiftR : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 P 𝒜 ℬ => ∀ (ι : Type) [Fintype ι] (ℰ : PrimeToPFunctor A Γ U R) (M : ℕ → ℕ) δ Pl
  (g : ∀ n, R n) (q D : ℕ), IsElim (ι := ι) 𝒞 ℰ M δ Pl →
  ((∀ j < q, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j g) → ∀ j < q, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j (g ^ (q + 1) ^ Fintype.card ι)) ∧
  ((∀ S : Set ι, ∀ j > D, QuotientCohomologyVanishesAt 𝒞 P 𝒜 ℬ δ Pl S j) → (∀ j > D, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j 1) → (∀ j > D, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j 1) →
    (∀ j > q, KillsAllFiniteCohomology 𝒞 P 𝒜 ℬ j g) → ∀ j > q, KillsAllFiniteCohomology ℰ P 𝒜 ℬ j (g ^ (D + 1) ^ Fintype.card ι))

end VanishingShiftDefs
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace VanishingShiftInduction
open VanishingShiftDefs KillingAlongLongExactSequence
variable {A R Γ 𝒢 σ Y ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {Mi : FiniteCoefficientModule A P.Δ}

abbrev FiniteModuleComplex (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Mi : FiniteCoefficientModule A P.Δ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) :
    NonnegCochainComplex (MvPolynomial σ R) := cyC 𝒜 ℬ (indRep P F Mi)

theorem kilC_of_subsingleton (Z : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (h : Subsingleton (Z.obj (ModuleCat.of A Mi.X)).V) (j : ℕ)
    (r : MvPolynomial σ R) : KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi Z) j r := by
  have hI : Subsingleton (indRep P Z Mi).V :=
    ⟨fun a b => Subtype.ext (funext fun g => Subsingleton.elim (α := (Z.obj (ModuleCat.of A Mi.X)).V) _ _)⟩
  have hX : Subsingleton ((FiniteModuleComplex P 𝒜 ℬ Mi Z).X j) :=
    ⟨fun a b => Subtype.ext (funext fun y => Subsingleton.elim (α := (indRep P Z Mi).V) _ _)⟩
  have := ChangeOfWeight.CochainCone.hsub _ j hX
  intro x
  rw [Subsingleton.elim x 0, smul_zero]

theorem upCore (hCy : InducedCochainExact) (hCt : OneRelationShortExact) (hB : NoRelationShortExact) {C : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {Mn : ℕ} {δ : ι → Rˣ}
    {Pl : ι → R} (hct : CTv C Mn δ Pl) {q : ℕ} {r : MvPolynomial σ R} (hK : ∀ k < q, KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi C) k r) :
    ∀ S : Finset ι, ∀ k < q, KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi (QuotientByRelations C δ Pl ↑S)) k (r ^ (q ^ S.card)) := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · obtain ⟨Z, hZ⟩ := hB A R Γ ι C δ Pl
    obtain ⟨hz, a, b, na, nb, hab⟩ := hZ (ModuleCat.of A Mi.X)
    obtain ⟨f, g, hs⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ Z C (QuotientByRelations C δ Pl ∅) Mi a b na nb hab
    intro k hk
    have := killsCohomology_quotient_mul hs (hK k hk) (kilC_of_subsingleton Z hz (k + 1) 1)
    rw [Finset.coe_empty, Finset.card_empty, pow_zero, pow_one]
    rwa [mul_one] at this
  · intro l S hl ih
    obtain ⟨Wf, hW⟩ := hCt A R Γ ι C Mn δ Pl hct (↑S) l (by exact_mod_cast hl)
    have hf : Finite (ModuleCat.of A Mi.X) := Mi.fin
    obtain ⟨a, b, a', b', na, nb, na', nb', hab, hab'⟩ := hW _ hf
    obtain ⟨f₁, g₁, h₁⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ _ _ _ Mi a b na nb hab
    obtain ⟨f₂, g₂, h₂⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ _ _ _ Mi a' b' na' nb' hab'
    intro k hk
    have := (up h₁ h₂ ih k hk).1
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hl, pow_succ, pow_mul]
    exact kilC_pow_of_le this (by omega)

theorem downCore (hCy : InducedCochainExact) (hCt : OneRelationShortExact) (hB : NoRelationShortExact) {C : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {Mn : ℕ} {δ : ι → Rˣ}
    {Pl : ι → R} (hct : CTv C Mn δ Pl) {q D : ℕ} {r : MvPolynomial σ R}
    (hV : ∀ S : Finset ι, ∀ k, D < k → k ≤ D + 3 → KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi (QuotientByRelations C δ Pl ↑S)) k 1)
    (hK : ∀ k, q < k → k ≤ D + 2 → KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi C) k r) :
    ∀ S : Finset ι, ∀ k, q < k → k ≤ D + 2 → KillsCohomology (FiniteModuleComplex P 𝒜 ℬ Mi (QuotientByRelations C δ Pl ↑S)) k (r ^ ((D + 1) ^ S.card)) := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · obtain ⟨Z, hZ⟩ := hB A R Γ ι C δ Pl
    obtain ⟨hz, a, b, na, nb, hab⟩ := hZ (ModuleCat.of A Mi.X)
    obtain ⟨f, g, hs⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ Z C (QuotientByRelations C δ Pl ∅) Mi a b na nb hab
    intro k hk hk'
    have := killsCohomology_quotient_mul hs (hK k hk hk') (kilC_of_subsingleton Z hz (k + 1) 1)
    rw [Finset.coe_empty, Finset.card_empty, pow_zero, pow_one]
    rwa [mul_one] at this
  · intro l S hl ih
    obtain ⟨Wf, hW⟩ := hCt A R Γ ι C Mn δ Pl hct (↑S) l (by exact_mod_cast hl)
    have hf : Finite (ModuleCat.of A Mi.X) := Mi.fin
    obtain ⟨a, b, a', b', na, nb, na', nb', hab, hab'⟩ := hW _ hf
    obtain ⟨f₁, g₁, h₁⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ _ _ _ Mi a b na nb hab
    obtain ⟨f₂, g₂, h₂⟩ := hCy A R Γ 𝒢 σ Y P 𝒜 ℬ _ _ _ Mi a' b' na' nb' hab'
    have h0 := hV (insert l S)
    rw [Finset.coe_insert] at h0
    intro k hk hk'
    have := down h₁ h₂ (hV S) h0 ih k hk hk'
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hl, pow_succ, pow_mul]
    exact this

end VanishingShiftInduction
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace VanishingShiftAssembly
open VanishingShiftDefs KillingAlongLongExactSequence VanishingShiftInduction

theorem imp_ev {U : Ultrafilter ℕ} {p : Prop} {Q : ℕ → Prop} (h : p → ∀ᶠ n in (U : Filter ℕ), Q n) :
    ∀ᶠ n in (U : Filter ℕ), p → Q n := by
  by_cases hp : p
  · exact (h hp).mono fun n hn _ => hn
  · exact Eventually.of_forall fun n h => absurd h hp

theorem vShiftR_of (hCy : InducedCochainExact) (hCt : OneRelationShortExact) (hB : NoRelationShortExact) : VShiftR := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 P 𝒜 ℬ ι _ ℰ M δ Pl g q D hE
  have hEF : ∀ n, ℰ.F n = QuotientByRelations (𝒞.F n) (δ n) (Pl n) ↑(Finset.univ : Finset ι) := fun n => by
    rw [hE.F n, Finset.coe_univ]; unfold QuotientByRelations relationIdealOn NormFunctor.diamondEliminationIdeal; rw [Set.image_univ]
  have hSees : ∀ N : ProfiniteCoefficientModule A P.Δ, ℰ.Sees N → 𝒞.Sees N := fun N h => by
    unfold PrimeToPFunctor.Sees at h ⊢; rwa [hE.I] at h
  have tr : ∀ n (N : ProfiniteCoefficientModule A P.Δ) i j (r : MvPolynomial σ (R n)),
      KillsCohomology (FiniteModuleComplex P 𝒜 ℬ (N.q i) (QuotientByRelations (𝒞.F n) (δ n) (Pl n) ↑(Finset.univ : Finset ι))) j r →
      ∀ x : ComplexCohomology ((((ℰ.tw P N).cy 𝒜 ℬ)).X n i) j, r • x = 0 := by
    intro n N i j r h
    show ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (ℰ.F n) (N.q i))) j, r • x = 0
    rw [hEF n]; exact h
  have e : ∀ n (c : ℕ), cR σ (g ^ c) n = MvPolynomial.C (g n) ^ c := fun n c => by
    simp [cR, map_pow]
  refine ⟨fun hC j hj N hN i => ?_, fun hV hEv hCv hC j hj N hN i => ?_⟩
  · have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range q,
        ∀ x : ComplexCohomology ((((𝒞.tw P N).cy 𝒜 ℬ)).X n i) k, cR σ g n • x = 0 :=
      (eventually_all_finset _).2 fun k hk => hC k (Finset.mem_range.1 hk) N (hSees N hN) i
    filter_upwards [hall] with n hn
    have := upCore (P := P) (𝒜 := 𝒜) (ℬ := ℬ) (Mi := N.q i) hCy hCt hB (hE.ct n) (q := q)
      (r := MvPolynomial.C (g n)) (fun k hk x => hn k (Finset.mem_range.2 hk) x) Finset.univ j hj
    rw [Finset.card_univ] at this
    rw [e]
    exact tr n N i j _ (kilC_pow_of_le this (Nat.pow_le_pow_left (Nat.le_succ q) _))
  · by_cases hjD : D < j
    · filter_upwards [hEv j hjD N hN i] with n hn x
      have h1 := hn x
      have e1 : cR σ (1 : ∀ n, R n) n = 1 := by simp [cR]
      rw [e1, one_smul] at h1
      rw [h1, smul_zero]
    · have hall : ∀ᶠ n in (U : Filter ℕ), (∀ S ∈ (Finset.univ : Finset (Finset ι)), ∀ k ∈ Finset.range (D + 4), D < k →
          ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (QuotientByRelations (𝒞.F n) (δ n) (Pl n) ↑S) (N.q i))) k, x = 0) ∧
          ∀ k ∈ Finset.range (D + 3), q < k → ∀ x : ComplexCohomology ((((𝒞.tw P N).cy 𝒜 ℬ)).X n i) k, cR σ g n • x = 0 :=
        ((eventually_all_finset (Finset.univ : Finset (Finset ι))).2 fun S _ => (eventually_all_finset (Finset.range (D + 4))).2
          fun k _ => imp_ev fun hk => hV ((S : Finset ι) : Set ι) k hk N (hSees N hN) i).and
          ((eventually_all_finset (Finset.range (D + 3))).2 fun k _ => imp_ev fun hk => hC k hk N (hSees N hN) i)
      filter_upwards [hall] with n hn
      obtain ⟨h1, h2⟩ := hn
      have := downCore (P := P) (𝒜 := 𝒜) (ℬ := ℬ) (Mi := N.q i) hCy hCt hB (hE.ct n) (q := q) (D := D)
        (r := MvPolynomial.C (g n))
        (fun S k hk hk' x => by rw [one_smul]; exact h1 S (Finset.mem_univ _) k (Finset.mem_range.2 (by omega)) hk x)
        (fun k hk hk' x => h2 k (Finset.mem_range.2 (by omega)) hk x) Finset.univ j hj (by omega)
      rw [Finset.card_univ] at this
      rw [e]
      exact tr n N i j _ this

end VanishingShiftAssembly
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace NoRelationExactSequence
open VanishingShiftDefs
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ]

def prj (𝔞 : Ideal R) (N : Rep.{0} R Γ) : N ⟶ (idealQuotientRepFunctor 𝔞).obj N :=
  Rep.ofHom ⟨(Submodule.mkQ _ : N.V →ₗ[R] N.V ⧸ (𝔞 • ⊤ : Submodule R N.V)), fun _ => LinearMap.ext fun _ => rfl⟩

theorem prj_apply (𝔞 : Ideal R) (N : Rep.{0} R Γ) (v : N.V) : (prj 𝔞 N).hom v = Submodule.Quotient.mk v := rfl

def zeroRepHom (N N' : Rep.{0} R Γ) : N ⟶ N' :=
  Rep.ofHom ⟨(0 : N.V →ₗ[R] N'.V), fun γ => LinearMap.ext fun v => by simp⟩

theorem zeroRepHom_apply (N N' : Rep.{0} R Γ) (v : N.V) : (zeroRepHom N N').hom v = 0 := rfl

theorem noRelationShortExact_holds : NoRelationShortExact := by
  intro A R Γ ι _ _ _ C δ P
  refine ⟨C ⋙ idealQuotientRepFunctor ⊤, fun X => ?_⟩
  have hs : Subsingleton ((C ⋙ idealQuotientRepFunctor (⊤ : Ideal R)).obj X).V := by
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | _ a => ?_
    induction b using Submodule.Quotient.induction_on with | _ b => ?_
    show (Submodule.Quotient.mk a : (C.obj X).V ⧸ ((⊤ : Ideal R) • ⊤ : Submodule R (C.obj X).V)) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq, Submodule.top_smul]; trivial
  refine ⟨hs, zeroRepHom _ _, prj _ _, fun f v => ?_, fun f v => rfl, fun x y _ => Subsingleton.elim x y,
    fun y => ?_, fun y => ?_⟩
  · rw [zeroRepHom_apply, zeroRepHom_apply, map_zero]
  · induction y using Submodule.Quotient.induction_on with | _ y => exact ⟨y, rfl⟩
  · have e : relationIdealOn δ P (∅ : Set ι) = ⊥ := by unfold relationIdealOn; rw [Set.image_empty, Ideal.span_empty]
    show Submodule.Quotient.mk (p := (relationIdealOn δ P ∅ • ⊤ : Submodule R (C.obj X).V)) y = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, e, Submodule.bot_smul, Submodule.mem_bot]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨x, rfl⟩; rfl

end NoRelationExactSequence
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace RelationListQuotients
open VanishingShiftDefs
variable {A R Γ ι : Type} [CommRing A] [CommRing R] [Group Γ]

def wl (δ : ι → Rˣ) (y : ι → R) (l : ι) : R := (δ l : R) * y l
def nl (δ : ι → Rˣ) (y : ι → R) (Mn : ℕ) (l : ι) : R := ∑ i ∈ Finset.range Mn, wl δ y l ^ i

section
variable {V : Type} [AddCommGroup V] [Module R V] {δ : ι → Rˣ} {P y : ι → R} {l : ι}

theorem rel_eq (hy : ∀ v : V, (y l * (1 + P l)) • v = v) (u : V) :
    ((δ l : R) - 1 - P l) • u = (wl δ y l - 1) • ((1 + P l) • u) := by
  have h1 : (wl δ y l - 1) • ((1 + P l) • u) = (δ l : R) • ((y l * (1 + P l)) • u) - (1 + P l) • u := by
    rw [smul_smul, wl, sub_mul, one_mul, mul_assoc, sub_smul, smul_smul]
  rw [h1, hy, sub_smul, sub_smul, add_smul, one_smul]
  abel

theorem w_eq (hy : ∀ v : V, (y l * (1 + P l)) • v = v) (u : V) :
    (wl δ y l - 1) • u = ((δ l : R) - 1 - P l) • (y l • u) := by
  rw [rel_eq hy, smul_smul (1 + P l), mul_comm, hy]

theorem n_w (Mn : ℕ) (hw : ∀ v : V, wl δ y l ^ Mn • v = v) (u : V) : nl δ y Mn l • (wl δ y l - 1) • u = 0 := by
  rw [smul_smul, nl, geom_sum_mul, sub_smul, one_smul, hw, sub_self]
end

theorem elim_insert (δ : ι → Rˣ) (P : ι → R) (S : Set ι) (l : ι) :
    relationIdealOn δ P (insert l S) = Ideal.span {(δ l : R) - 1 - P l} ⊔ relationIdealOn δ P S := by
  unfold relationIdealOn; rw [Set.image_insert_eq, Ideal.span_insert]

section
variable {V : Type} [AddCommGroup V] [Module R V] {δ : ι → Rˣ} {P y : ι → R} {S : Set ι} {l : ι}
  (hy : ∀ v : V, (y l * (1 + P l)) • v = v)
include hy

theorem q_one {x : V} (hx : x ∈ (relationIdealOn δ P (insert l S) • ⊤ : Submodule R V)) :
    ∃ z : V, (Submodule.Quotient.mk x : V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R V)) = (wl δ y l - 1) • Submodule.Quotient.mk z := by
  refine Submodule.smul_induction_on hx (fun r hr n _ => ?_) (fun a b ⟨za, ha⟩ ⟨zb, hb⟩ => ⟨za + zb, ?_⟩)
  · rw [elim_insert, Submodule.mem_sup] at hr
    obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h₁
    refine ⟨c • (1 + P l) • n, ?_⟩
    have h0 : (Submodule.Quotient.mk (r₂ • n) : V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R V)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul h₂ trivial)
    rw [add_smul, Submodule.Quotient.mk_add, h0, add_zero, ← Submodule.Quotient.mk_smul, mul_smul, rel_eq hy,
      smul_comm c, Submodule.Quotient.mk_smul]
  · rw [Submodule.Quotient.mk_add, ha, hb, Submodule.Quotient.mk_add, smul_add]

theorem q_two (z : V) : (wl δ y l - 1) • z ∈ (relationIdealOn δ P (insert l S) • ⊤ : Submodule R V) := by
  rw [w_eq hy]
  refine Submodule.smul_mem_smul (Ideal.subset_span ⟨l, Set.mem_insert _ _, rfl⟩) trivial

theorem q_three (Mn : ℕ) (hw : ∀ v : V, wl δ y l ^ Mn • v = v) {x : V}
    (hx : x ∈ (relationIdealOn δ P (insert l S) • ⊤ : Submodule R V)) :
    nl δ y Mn l • (Submodule.Quotient.mk x : V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R V)) = 0 := by
  obtain ⟨z, hz⟩ := q_one hy hx
  rw [hz, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, n_w Mn hw, Submodule.Quotient.mk_zero]
end

end RelationListQuotients
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace ScalarImageSubmodule
open VanishingShiftDefs RelationListQuotients
variable {A R Γ ι : Type} [CommRing A] [CommRing R] [Group Γ]

theorem hom_smul {N N' : Rep.{0} R Γ} (f : N ⟶ N') (r : R) (v : N.V) : f.hom (r • v) = r • f.hom v :=
  f.hom.toLinearMap.map_smul r v

def smulRange₂ (c : R) (V : Type) [AddCommGroup V] [Module R V] : Submodule R V := LinearMap.range (c • LinearMap.id : V →ₗ[R] V)

theorem mem_smulRange_iff₂ {c : R} {V : Type} [AddCommGroup V] [Module R V] {v : V} : v ∈ smulRange₂ c V ↔ ∃ u, c • u = v := by
  simp [smulRange₂]

def SmulRangeFunctor (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (c : R) : ModuleCat.{0} A ⥤ Rep.{0} R Γ :=
  repSubfunctor F (fun X => smulRange₂ c (F.obj X).V)
    (fun X γ v hv => by
      obtain ⟨u, rfl⟩ := mem_smulRange_iff₂.1 hv
      exact mem_smulRange_iff₂.2 ⟨(F.obj X).ρ γ u, (map_smul _ _ _).symm⟩)
    (fun f v hv => by
      obtain ⟨u, rfl⟩ := mem_smulRange_iff₂.1 hv
      exact mem_smulRange_iff₂.2 ⟨(F.map f).hom u, (hom_smul _ _ _).symm⟩)

def fq {𝔞 𝔟 : Ideal R} (h : 𝔞 ≤ 𝔟) (N : Rep.{0} R Γ) : (idealQuotientRepFunctor 𝔞).obj N ⟶ (idealQuotientRepFunctor 𝔟).obj N :=
  Rep.ofHom ⟨Submodule.factor (Submodule.smul_mono_left h : (𝔞 • ⊤ : Submodule R N.V) ≤ 𝔟 • ⊤),
    fun _ => Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)⟩

theorem quotientFactorHom_mk {𝔞 𝔟 : Ideal R} (h : 𝔞 ≤ 𝔟) (N : Rep.{0} R Γ) (v : N.V) :
    (fq h N).hom (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := rfl

def nq (𝔞 𝔟 : Ideal R) (c : R) (N : Rep.{0} R Γ)
    (h : ∀ x ∈ (𝔟 • ⊤ : Submodule R N.V), c • (Submodule.Quotient.mk x : N.V ⧸ (𝔞 • ⊤ : Submodule R N.V)) = 0) :
    (idealQuotientRepFunctor 𝔟).obj N ⟶ (idealQuotientRepFunctor 𝔞).obj N :=
  Rep.ofHom ⟨(𝔟 • ⊤ : Submodule R N.V).liftQ (c • (𝔞 • ⊤ : Submodule R N.V).mkQ) (fun x hx => h x hx),
    fun γ => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
      show c • (Submodule.Quotient.mk (N.ρ γ v) : N.V ⧸ (𝔞 • ⊤ : Submodule R N.V)) =
        ((idealQuotientRepFunctor 𝔞).obj N).ρ γ (c • Submodule.Quotient.mk v)
      rw [← Submodule.Quotient.mk_smul]
      show _ = Submodule.Quotient.mk (N.ρ γ (c • v))
      rw [map_smul])⟩

theorem nq_hom_quotient_mk (𝔞 𝔟 : Ideal R) (c : R) (N : Rep.{0} R Γ) (h) (v : N.V) :
    (nq 𝔞 𝔟 c N h).hom (Submodule.Quotient.mk v) = c • Submodule.Quotient.mk v := rfl

def sq (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (c : R) (X : ModuleCat.{0} A) : F.obj X ⟶ (SmulRangeFunctor F c).obj X :=
  Rep.ofHom ⟨LinearMap.codRestrict (smulRange₂ c (F.obj X).V) (c • LinearMap.id) (fun v => LinearMap.mem_range_self _ v),
    fun γ => LinearMap.ext fun v => Subtype.ext (by
      show c • (F.obj X).ρ γ v = (F.obj X).ρ γ (c • v)
      rw [map_smul])⟩

theorem sq_val (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (c : R) (X : ModuleCat.{0} A) (v : (F.obj X).V) :
    ((sq F c X).hom v).1 = c • v := rfl

def iq (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (c : R) (X : ModuleCat.{0} A) : (SmulRangeFunctor F c).obj X ⟶ F.obj X :=
  Rep.ofHom ⟨Submodule.subtype _, fun _ => LinearMap.ext fun _ => rfl⟩

theorem iq_hom_apply_eq_coe (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (c : R) (X : ModuleCat.{0} A) (v : (SmulRangeFunctor F c).obj X) :
    (iq F c X).hom v = v.1 := rfl

end ScalarImageSubmodule
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

noncomputable section
namespace Classicality
namespace OneRelationExactSequence
open VanishingShiftDefs RelationListQuotients ScalarImageSubmodule
variable {R Γ : Type} [CommRing R] [Group Γ]

theorem quotient_mk_surjective_rep (𝔞 : Ideal R) (N : Rep.{0} R Γ) (v : ((idealQuotientRepFunctor 𝔞).obj N).V) :
    ∃ u : N.V, (Submodule.Quotient.mk u : N.V ⧸ (𝔞 • ⊤ : Submodule R N.V)) = v :=
  Submodule.Quotient.mk_surjective _ v

section
variable {A ι : Type} [CommRing A] (C : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (Mn : ℕ) (δ : ι → Rˣ) (P y : ι → R) (S : Set ι)
  (l : ι) (X : ModuleCat.{0} A) (hy1 : ∀ v : (C.obj X).V, (y l * (1 + P l)) • v = v)
  (hw : ∀ v : (C.obj X).V, wl δ y l ^ Mn • v = v)

abbrev normMultiplicationHom : (QuotientByRelations C δ P (insert l S)).obj X ⟶ (QuotientByRelations C δ P S).obj X :=
  nq (relationIdealOn δ P S) (relationIdealOn δ P (insert l S)) (nl δ y Mn l) (C.obj X) (fun _ hx => q_three hy1 Mn hw hx)

theorem natAt_normMultiplicationHom : NatAt (normMultiplicationHom C Mn δ P y S l X hy1 hw) := by
  intro f v
  obtain ⟨u, rfl⟩ := quotient_mk_surjective_rep _ _ v
  show nl δ y Mn l • (Submodule.Quotient.mk ((C.map f).hom u) : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V)) =
    ((QuotientByRelations C δ P S).map f).hom (nl δ y Mn l • Submodule.Quotient.mk u)
  exact (hom_smul ((QuotientByRelations C δ P S).map f) _ (Submodule.Quotient.mk u)).symm

theorem nat_sq : NatAt (sq (QuotientByRelations C δ P S) (wl δ y l - 1) X) := by
  intro f v
  apply Subtype.ext
  show (wl δ y l - 1) • ((QuotientByRelations C δ P S).map f).hom v = ((QuotientByRelations C δ P S).map f).hom ((wl δ y l - 1) • v)
  rw [hom_smul]

theorem natAt_iq : NatAt (iq (QuotientByRelations C δ P S) (wl δ y l - 1) X) := by
  intro f v; rfl

theorem natAt_quotientFactorHom (hab : relationIdealOn δ P S ≤ relationIdealOn δ P (insert l S)) : NatAt (X := X) (F₁ := QuotientByRelations C δ P S)
    (F₂ := QuotientByRelations C δ P (insert l S)) (fq hab (C.obj X)) := by
  intro f v
  obtain ⟨u, rfl⟩ := quotient_mk_surjective_rep _ _ v
  have e1 : ((QuotientByRelations C δ P S).map f).hom (Submodule.Quotient.mk u) =
      (Submodule.Quotient.mk ((C.map f).hom u) : ((QuotientByRelations C δ P S).obj X).V) := rfl
  have e2 : (Submodule.Quotient.mk ((C.map f).hom u) : ((QuotientByRelations C δ P (insert l S)).obj X).V) =
      ((QuotientByRelations C δ P (insert l S)).map f).hom (Submodule.Quotient.mk u) := rfl
  rw [e1]
  exact (quotientFactorHom_mk hab (C.obj X) _).trans (e2.trans (congrArg _ (quotientFactorHom_mk hab (C.obj X) u).symm))

theorem normMultiplicationHom_injective (h2 : ∀ v : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V),
      nl δ y Mn l • v = 0 → ∃ v', v = (wl δ y l - 1) • v')
    (hab : relationIdealOn δ P S ≤ relationIdealOn δ P (insert l S)) : Function.Injective (normMultiplicationHom C Mn δ P y S l X hy1 hw).hom := by
  intro v₁ v₂ h
  obtain ⟨u₁, rfl⟩ := quotient_mk_surjective_rep _ _ v₁
  obtain ⟨u₂, rfl⟩ := quotient_mk_surjective_rep _ _ v₂
  change nl δ y Mn l • (Submodule.Quotient.mk u₁ : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V)) =
    nl δ y Mn l • Submodule.Quotient.mk u₂ at h
  rw [← sub_eq_zero, ← smul_sub, ← Submodule.Quotient.mk_sub] at h
  obtain ⟨v', hv'⟩ := h2 _ h
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hv'
  show (Submodule.Quotient.mk u₁ : (C.obj X).V ⧸ (relationIdealOn δ P (insert l S) • ⊤ : Submodule R (C.obj X).V)) =
    Submodule.Quotient.mk u₂
  rw [Submodule.Quotient.eq]
  have := Submodule.add_mem _ (Submodule.smul_mono_left hab hv') (q_two hy1 (S := S) z)
  rwa [sub_add_cancel] at this

theorem surj_sq : Function.Surjective (sq (QuotientByRelations C δ P S) (wl δ y l - 1) X).hom := by
  rintro ⟨x, hx⟩
  obtain ⟨u, rfl⟩ := mem_smulRange_iff₂.1 hx
  exact ⟨u, rfl⟩

theorem ex_sq (h1 : ∀ v : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V),
      (wl δ y l - 1) • v = 0 → ∃ v', v = nl δ y Mn l • v') :
    Function.Exact (normMultiplicationHom C Mn δ P y S l X hy1 hw).hom (sq (QuotientByRelations C δ P S) (wl δ y l - 1) X).hom := by
  intro v
  constructor
  · intro h
    have h' : (wl δ y l - 1) • v = 0 := congrArg Subtype.val h
    obtain ⟨v', rfl⟩ := h1 v h'
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := quotient_mk_surjective_rep _ _ x
    apply Subtype.ext
    change (wl δ y l - 1) • nl δ y Mn l • (Submodule.Quotient.mk u : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V)) = 0
    rw [smul_comm, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, n_w Mn hw, Submodule.Quotient.mk_zero]

theorem quotientFactorHom_surjective (hab : relationIdealOn δ P S ≤ relationIdealOn δ P (insert l S)) : Function.Surjective (fq hab (C.obj X)).hom := by
  intro v
  obtain ⟨u, rfl⟩ := quotient_mk_surjective_rep _ _ v
  exact ⟨Submodule.Quotient.mk u, quotientFactorHom_mk hab _ u⟩

include hy1 in
theorem exact_iq_quotientFactorHom (hab : relationIdealOn δ P S ≤ relationIdealOn δ P (insert l S)) :
    Function.Exact (iq (QuotientByRelations C δ P S) (wl δ y l - 1) X).hom (fq hab (C.obj X)).hom := by
  intro v
  obtain ⟨u, rfl⟩ := quotient_mk_surjective_rep _ _ v
  rw [quotientFactorHom_mk]
  show (Submodule.Quotient.mk u : (C.obj X).V ⧸ (relationIdealOn δ P (insert l S) • ⊤ : Submodule R (C.obj X).V)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hu
    obtain ⟨z, hz⟩ := q_one hy1 hu
    exact ⟨⟨Submodule.Quotient.mk u, mem_smulRange_iff₂.2 ⟨Submodule.Quotient.mk z, hz.symm⟩⟩, rfl⟩
  · rintro ⟨⟨w, hw'⟩, hw2⟩
    obtain ⟨z', rfl⟩ := mem_smulRange_iff₂.1 hw'
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z'
    change (wl δ y l - 1) • (Submodule.Quotient.mk z : (C.obj X).V ⧸ (relationIdealOn δ P S • ⊤ : Submodule R (C.obj X).V)) =
      Submodule.Quotient.mk u at hw2
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hw2
    have := Submodule.sub_mem _ (q_two hy1 (S := S) z) (Submodule.smul_mono_left hab hw2)
    rwa [sub_sub_cancel] at this

end

theorem oneRelationShortExact_holds : OneRelationShortExact := by
  intro A R Γ ι _ _ _ C Mn δ P hct S l hl
  obtain ⟨y, hy⟩ := hct
  have hab : relationIdealOn δ P S ≤ relationIdealOn δ P (insert l S) := Ideal.span_mono (Set.image_mono (Set.subset_insert l S))
  refine ⟨SmulRangeFunctor (QuotientByRelations C δ P S) (wl δ y l - 1), fun X hX => ?_⟩
  have hy1 : ∀ v : (C.obj X).V, (y l * (1 + P l)) • v = v := fun v => ((hy X hX).1 l v).1
  have hw : ∀ v : (C.obj X).V, wl δ y l ^ Mn • v = v := fun v => ((hy X hX).1 l v).2
  have h2 := (hy X hX).2 S l hl
  exact ⟨normMultiplicationHom C Mn δ P y S l X hy1 hw, sq (QuotientByRelations C δ P S) (wl δ y l - 1) X, iq (QuotientByRelations C δ P S) (wl δ y l - 1) X,
    fq hab (C.obj X), natAt_normMultiplicationHom C Mn δ P y S l X hy1 hw, nat_sq C δ P y S l X, natAt_iq C δ P y S l X,
    natAt_quotientFactorHom C δ P S l X hab, ⟨normMultiplicationHom_injective C Mn δ P y S l X hy1 hw (fun v => (h2 v).2) hab, surj_sq C δ P y S l X,
      ex_sq C Mn δ P y S l X hy1 hw (fun v => (h2 v).1)⟩,
    ⟨fun a b h => Subtype.ext h, quotientFactorHom_surjective C δ P S l X hab, exact_iq_quotientFactorHom C δ P y S l X hy1 hab⟩⟩

end OneRelationExactSequence
end Classicality
end
end
