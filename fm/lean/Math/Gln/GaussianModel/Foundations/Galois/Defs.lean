import Gln.GaussianModel.Foundations.Galois.Label.Defs
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms
import Gln.GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Equiv
variable {Ω Ω' Ω'' : Lin} {ι : Type} [Finite ι] {G : Type*} [Group G] [TopologicalSpace G]

section
variable [Sited Ω] [Sited Ω'] [Sited Ω''] {F N : SubField Ω} {X : Ω.Sub ι}

structure PartialFieldEmb (F : SubField Ω) (Ω' : Lin) [Sited Ω'] extends PartialRankEmbedding F.toClass Ω' where
  map_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : F X → toFun (perm g X) = perm g (toFun X)

instance : CoeFun (PartialFieldEmb F Ω') fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

def SitedFieldEmbedding.toPartialFieldEmb (σ : SitedFieldEmbedding Ω Ω') (F : SubField Ω) : PartialFieldEmb F Ω' := ⟨σ.toPartialRankEmbedding _, fun g X _ => σ.map_perm g X⟩
def SitedFieldEmbedding.compPartialFieldEmb (j : SitedFieldEmbedding Ω' Ω'') (σ : PartialFieldEmb F Ω') : PartialFieldEmb F Ω'' := ⟨j.compPEmb σ.toPartialRankEmbedding, fun g _ x => by simp [σ.map_perm g x]⟩
def PartialFieldEmb.restrict (σ : PartialFieldEmb N Ω') (l : F ≤ N) : PartialFieldEmb F Ω' := ⟨σ.toPartialRankEmbedding.restrict l, fun g _ x => σ.map_perm g (l x)⟩

def PartialFieldEmb.comp {N : SubField Ω'} (τ : PartialFieldEmb N Ω'') (σ : PartialFieldEmb F Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → N (σ X)) : PartialFieldEmb F Ω'' :=
  ⟨τ.toPartialRankEmbedding.comp σ.toPartialRankEmbedding m, fun g _ x => by simp [σ.map_perm g x, τ.map_perm g (m x)]⟩

def PartialFieldEmb.range [Complete Ω] (σ : PartialFieldEmb F Ω') : SubField Ω' :=
  ⟨σ.toPHom.range, σ.closed_range F.closed, fun g _ ⟨_, x, e⟩ => ⟨_, F.perm_mem g x, e ▸ σ.map_perm g x⟩⟩

@[simp] theorem SitedFieldEmbedding.toPartialFieldEmb_apply (σ : SitedFieldEmbedding Ω Ω') : σ.toPartialFieldEmb F X = σ X := rfl
@[simp] theorem SitedFieldEmbedding.compPartialFieldEmb_apply (j : SitedFieldEmbedding Ω' Ω'') (σ : PartialFieldEmb F Ω') : j.compPartialFieldEmb σ X = j (σ X) := rfl
@[simp] theorem PartialFieldEmb.restrict_apply (σ : PartialFieldEmb N Ω') (l : F ≤ N) : σ.restrict l X = σ X := rfl
@[simp] theorem PartialFieldEmb.comp_apply {N : SubField Ω'} (τ : PartialFieldEmb N Ω'') (σ : PartialFieldEmb F Ω') (m) : τ.comp σ m X = τ (σ X) := rfl
theorem PartialFieldEmb.range_apply [Complete Ω] (σ : PartialFieldEmb F Ω') {Y : Ω'.Sub ι} : σ.range Y ↔ ∃ X, F X ∧ σ X = Y := .rfl

structure GalExt (K N : SubField Ω) (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : G → PartialFieldEmb N Ω
  mem {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : N X → N (toFun g X)
  one_apply {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) {X : Ω.Sub ι} : N X → toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → Continuous fun g => toFun g X
  faithful (g) : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → toFun g X = X) → g = 1
  fixed_iff {ι : Type} [Finite ι] {X : Ω.Sub ι} : K X ↔ N X ∧ ∀ g, toFun g X = X

instance : CoeFun (GalExt F N G) fun _ => G → PartialFieldEmb N Ω := ⟨GalExt.toFun⟩

theorem GalExt.le (E : GalExt F N G) : F ≤ N := fun _ _ _ h => (E.fixed_iff.1 h).1

end

def NearIndep [Ranked Ω] {κ : Type} [Finite κ] (δ : ℝ) (A B : Ω.Sub ι) (A' B' : Ω.Sub κ) : Prop :=
  ∀ X ∈ [A, B, A ⊓ B, A ⊔ B], ∀ X' ∈ [A', B', A' ⊓ B', A' ⊔ B'], |rk (X.tens X') - rk X * rk X'| ≤ δ

variable [Tensor Ω] [Sited Ω'] {K N : SubField Ω}

structure Test (N : SubField Ω) where
  {ι κ : Type}
  [finite : Finite ι]
  [finite' : Finite κ]
  (A B : Ω.Sub ι)
  (A' B' : Ω.Sub κ)
  mem : N A ∧ N B ∧ N A' ∧ N B'
  on : ∃ S, On S A ∧ On S B ∧ On Sᶜ A' ∧ On Sᶜ B'

attribute [instance] Test.finite Test.finite'

theorem SubField.incl_retract {X : Ω.Sub ι} (h : N X) : N.incl (N.toClass.retract X) = X := by rw [Class.retract_apply _ h]; rfl

def SubField.toLin (N : SubField Ω) : PartialFieldEmb N N.lin :=
  let φ : PartialRankEmbedding N.toClass N.lin := N.toClass.retractEmb
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : N X) : N.incl (φ X) = X := N.incl_retract h
  ⟨φ, fun g _ x => N.incl.eq_iff.1 (by rw [SitedFieldEmbedding.map_perm, e x, e (N.perm_mem g x)])⟩

@[simp] theorem SubField.incl_toLin {X : Ω.Sub ι} (h : N X) : N.incl (N.toLin X) = X := N.incl_retract h
@[simp] theorem SubField.toLin_incl (X : N.lin.Sub ι) : N.toLin (N.incl X) = X := N.incl.eq_iff.1 (N.incl_toLin (N.incl_mem X))

def PartialFieldEmb.toSitedFieldEmbedding (σ : PartialFieldEmb N Ω') : SitedFieldEmbedding N.lin Ω' := ⟨σ.compEmb N.incl.toEmb fun _ _ => N.incl_mem, by simp [σ.map_perm]⟩

@[simp] theorem PartialFieldEmb.toFEmb_apply (σ : PartialFieldEmb N Ω') (X : N.lin.Sub ι) : σ.toSitedFieldEmbedding X = σ (N.incl X) := rfl

namespace GalExt
variable (E : GalExt K N G)

def action : Action G N.lin where
  toFun g := (N.toLin.comp (E g) fun _ _ _ => E.mem g).toSitedFieldEmbedding
  one_apply := by simp [E.one_apply]
  mul_apply := by simp [E.mul_apply, E.mem]
  continuous X := N.toLin.continuous (fun g => E.mem g (N.incl_mem X)) (E.continuous (N.incl_mem X))

@[simp] theorem incl_action (g) (X : N.lin.Sub ι) : N.incl (E.action g X) = E g (N.incl X) := N.incl_toLin (E.mem g (N.incl_mem X))

theorem faithful_action : E.action.Faithful := fun g h => E.faithful g fun ι _ X x => by
  obtain ⟨X, rfl⟩ := N.exists_incl x; rw [← incl_action, h]

theorem fixed_action : E.action.fixed = K.preimage N.incl := by ext; simp [E.fixed_iff, ← incl_action]

end GalExt

def IsGaloisExt (K N : SubField Ω) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G), Nonempty (GalExt K N G)

variable [Complete Ω]

def IsAlgebraicExt (K F : SubField Ω) : Prop :=
  K ≤ F ∧ ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsGaloisExt (K.image j) N ∧ F.image j ≤ N

def IsClosure (K N : SubField Ω) : Prop :=
  IsGaloisExt K N ∧ ∀ (Ω' : Lin) [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (N' : SubField Ω'), IsGaloisExt (K.image j) N' → N' ≤ N.image j

structure GalExt.Facts {G : Type} [Group G] [TopologicalSpace G] (E : GalExt K N G) : Prop where
  intermediate {F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} : K ≤ F → F ≤ N → N X →
    (∀ g, (∀ (κ : Type) [Finite κ] (Y : Ω.Sub κ), F Y → E g Y = Y) → E g X = X) → F X
  subgroup {H : Subgroup G} {g : G} : IsClosed (H : Set G) →
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → (∀ h ∈ H, E h X = X) → E g X = X) → g ∈ H
  quotient {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (π : G →* H) : Continuous π → Function.Surjective π →
    ∃ (F : SubField Ω) (E' : GalExt K F H), (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
      ∀ {ι : Type} [Finite ι] (g) {X : Ω.Sub ι}, F X → E' (π g) X = E g X
  extend {Ω₁ : Lin} [Tensor Ω₁] [Complete Ω₁] (σ : PartialFieldEmb K Ω₁) :
    ∃ (Ω₂ : Lin) (_ : Tensor Ω₂) (_ : Complete Ω₂) (j : SitedFieldEmbedding Ω₁ Ω₂) (τ : PartialFieldEmb N Ω₂), ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = j (σ X)
  conjugate {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Tensor Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂) :
    (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → y (τ X) = x (σ X)) →
      ∃ g, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → y (τ X) = x (σ (E g X))
  approximate {ι : Type} [Finite ι] {B : Ω.Sub ι} {ε : ℝ} : N B → 0 < ε →
    ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : Ω.Sub κ) (tests : List (Test N)), K C ∧
      ∀ {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Sited Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂), dist (y (τ C)) (x (σ C)) ≤ δ →
        (∀ t ∈ tests, NearIndep δ (y (τ t.A)) (x (σ t.B)) (y (τ t.A')) (x (σ t.B'))) → ∃ g, dist (y (τ B)) (x (σ (E g B))) < ε
  tame {ι : Type} [Finite ι] {X : Ω.Sub ι} {S : Set Site} {ε : ℝ} : N X → On S X → 0 < ε →
    ∃ A, N A ∧ On S A ∧ dist X A < ε ∧ ∀ η > 0, ∃ Y, N Y ∧ On S Y ∧ rk Y ≤ rk A + η ∧ ∀ᶠ g in 𝓝 1, E g A ≤ Y
  near_fixed {ι : Type} [Finite ι] {X : Ω.Sub ι} {ε : ℝ} : N X → (∀ g, dist X (E g X) ≤ ε) → ∃ Y, K Y ∧ dist X Y ≤ 2 * ε
  primitive : NoSmallSubgroups G → ∃ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι), N X ∧ ∀ g, E g X = X → g = 1
  flow (α : ℝ → PartialFieldEmb K Ω) : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X →
      (∀ t, K (α t X)) ∧ α 0 X = X ∧ (∀ s t, α (s + t) X = α t (α s X)) ∧ Continuous fun t => α t X) →
    ∃ β : ℝ → PartialFieldEmb N Ω, (∀ {ι : Type} [Finite ι] (t) {X : Ω.Sub ι}, K X → β t X = α t X) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X →
      (∀ t, N (β t X)) ∧ β 0 X = X ∧ (∀ s t, β (s + t) X = β t (β s X)) ∧ (Continuous fun t => β t X) ∧ ∀ t g, β t (E g X) = E g (β t X)
  swaps {k : SubField Ω} : k ≤ K → k.Swaps K → k.Swaps N

structure GalExt.NormalBasis {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul₂ G] (E : GalExt K N G)
    (u : Label Ω G) (S : Set Site) : Prop where
  countable : S.Countable
  on : u.In (On S)
  mem : u.In N.toClass
  normal (g) {V} : MeasurableSet V → E g (u V) = u ((· * g⁻¹) ⁻¹' V)

structure GalExt.NormalFacts {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul₂ G] (E : GalExt K N G)
    (u : Label Ω G) (S : Set Site) : Prop where
  direct_image {ι : Type} [Finite ι] {B : Ω.Sub ι} : N B → On Sᶜ B → K (u.integral fun g => E g B)
  cocycle {g : Perm Site} : Disjoint S (g '' S) → ∃ c : Label Ω G, c.In K.toClass ∧ c.IsCocycle S g ∧ u.Solves c S g
  embeds {Ω₁ : Lin} [Tensor Ω₁] [Complete Ω₁] (σ : PartialFieldEmb K Ω₁) {g : Perm Site} {c : Label Ω G} {c' u' : Label Ω₁ G} :
    Disjoint S (g '' S) → u.Solves c S g → (∀ V, c' V = σ (c V)) → u'.Solves c' S g →
      ∃ τ : PartialFieldEmb N Ω₁, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = σ X) ∧ ∀ V, τ (u V) = u' V

variable (Ω) in
structure TheoryIn : Prop where
  facts {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt K N G) : K.Rich → E.Facts
  exists_closure {K : SubField Ω} : K.Rich →
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsClosure (K.image j) N
  isClosure_iff {K F N : SubField Ω} : K.Rich → IsAlgebraicExt K F → (IsClosure F N ↔ IsClosure K N)
  compositum {I : Type} {K N : I → SubField Ω} {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)] (E : ∀ i, GalExt (K i) (N i) (G i))
    {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (σ : ∀ i, PartialFieldEmb (N i) Ω') (F : SubField Ω') : (∀ i, (K i).Rich) →
    (∀ i (ι : Type) [Finite ι] (X : Ω.Sub ι), K i X → F (σ i X)) →
      ∃ (H : Subgroup (∀ i, G i)) (E' : GalExt F (F ⊔ ⨆ i, (σ i).range) H), IsClosed (H : Set (∀ i, G i)) ∧
        ∀ {ι : Type} [Finite ι] (h : H) (i) {X : Ω.Sub ι}, N i X → E' h (σ i X) = σ i (E i (h.1 i) X)
  exists_normal {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (E : GalExt K N G) {R : Set Site} : K.Rich → R.Countable →
      ∃ u S, Disjoint R S ∧ E.NormalBasis u S
  normalFacts {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {E : GalExt K N G} {u S} : K.Rich → E.NormalBasis u S → E.NormalFacts u S
  isClosure_self {K : SubField Ω} : K.Rich → (IsClosure K K ↔
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] (c : Label Ω G) (S g), c.In K.toClass → c.IsCocycle S g → ∃ u : Label Ω G, u.In K.toClass ∧ u.Solves c S g)
  splitting {K : SubField Ω} {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (K' : SubField Ω') {T : Type} [Fintype T]
    {I : Type 1} {ι : I → Type} [∀ i, Finite (ι i)] (A : ∀ i, T → Ω.Sub (ι i)) : K'.HasPackings → K'.preimage j = K →
    (∀ i t t', rk (A i t) = rk (A i t')) → (∀ i, ∃ (Q : T → Ω'.Sub Unit) (S : Set Site), Finset.univ.sup Q = ⊤ ∧ ∑ t, rk (Q t) = 1 ∧
      (∀ t, Q t ≠ ⊥ ∧ On S (Q t) ∧ On Sᶜ (A i t)) ∧ K' (Finset.univ.sup fun t => j (A i t) ⊓ (Q t).pow (ι i))) →
    IsGaloisExt K (K ⊔ ⨆ i, ⨆ t, .single (A i t))
  excessTensor {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X Y : Ω.Sub ι} {X' Y' : Ω.Sub κ} : On S X → On S Y → On Sᶜ X' → On Sᶜ Y' →
    exc (X.tens X') (Y.left κ ⊔ Y'.right ι) = exc X Y * exc X' Y'
  complement {k F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} {ε : ℝ} : k ≤ F → k.HasPackings → k.Swaps F → F X → 0 < ε →
    ∃ C, k C ∧ rk (X ⊓ C) ≤ ε ∧ exc ⊤ (X ⊔ C) ≤ ε
  rescale {k F : SubField Ω} {ι : Type} [Finite ι] {X : Ω.Sub ι} {S : Set Site} {ε : ℝ} : k ≤ F → k.HasPackings → k.Swaps F → F X →
    X ≠ ⊥ → S.Countable → On S X → 0 < ε → ∃ (α : Type) (_ : Finite α) (Ψ : Ω.Sub (α × ι ⊕ Unit)) (Q : Ω.Sub Unit), k Ψ ∧ On Sᶜ Q ∧
      Ψ.map .fst = Q.pow _ ∧ Ψ.comap .inr = ⊥ ∧ |Nat.card α * rk Q * rk X - 1| ≤ ε ∧ rk (X.right α ⊓ Ψ.comap .inl) ≤ ε

class Theory : Prop where
  out (Ω : Lin) [Tensor Ω] [Complete Ω] : TheoryIn Ω
  specialise {A B N : Lin} [Tensor A] [Tensor B] [Sited N] (α : SitedFieldEmbedding A N) (β : SitedFieldEmbedding B N) {Z : N.Sub Unit} : On ∅ Z → Z ≠ ⊤ →
    (∀ (ι κ : Type) [Finite ι] [Finite κ] (S) (X : A.Sub ι) (Y : B.Sub κ), On S X → On Sᶜ Y → rk ((α X).tens (β Y)) = rk X * rk Y) →
    (∀ (ι : Type) [Finite ι] (X : A.Sub ι), rk (α X ⊓ Z.pow ι) = rk X * rk Z) →
    (∀ (ι : Type) [Finite ι] (Y : B.Sub ι), rk (β Y ⊓ Z.pow ι) = rk Y * rk Z) →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (α' : SitedFieldEmbedding A Ω) (β' : SitedFieldEmbedding B Ω), ∀ {ι : Type} [Finite ι] (X : A.Sub ι) (Y : B.Sub ι),
        (α X ≤ β Y ⊔ Z.pow ι → α' X ≤ β' Y) ∧ (β Y ≤ α X ⊔ Z.pow ι → β' Y ≤ α' X)
  exists_lie (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {V : Set G} : V ∈ 𝓝 1 →
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : IsIsometricSMul H H) (_ : IsIsometricSMul Hᵐᵒᵖ H)
      (π : G →* H), NoSmallSubgroups H ∧ Continuous π ∧ Function.Surjective π ∧ ∀ g, π g = 1 → g ∈ V

end GaussianFoundations.Galois
