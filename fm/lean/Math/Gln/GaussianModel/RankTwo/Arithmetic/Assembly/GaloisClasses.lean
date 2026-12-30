import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields
import Gln.GaussianModel.RankTwo.Descent.CoefficientFields
import Gln.GaussianModel.RankTwo.Algebraicity.Defs

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois Maass Descent
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {E G A B F N : Coeff S} {ι : Type} [Finite ι]

@[simp] theorem emb_f (σ : A.Hom B) (X : S.const.lin.Sub ι) : σ.emb (A.f X) = B.f X := congr($(σ.comm) X)
@[simp] theorem point_f (x : A.Spec B) (X : S.const.lin.Sub ι) : x.point (A.f X) = B.f X := congr($(x.comm) X)

theorem hom_ext {σ τ : A.Hom B} (h : ∀ (ι : Type) [Finite ι] (X : A.k.Sub ι), σ.emb X = τ.emb X) : σ = τ := Coeff.Hom.ext (SitedFieldEmbedding.ext h)
theorem spec_ext {x y : A.Spec B} (h : ∀ (ι : Type) [Finite ι] (X : A.k.Sub ι), x.point X = y.point X) : x = y := Coeff.Spec.ext (Point.ext h)
theorem comp_assoc (a : B.Hom N) (b : A.Hom B) (c : E.Hom A) : (a.comp b).comp c = a.comp (b.comp c) := rfl

section
variable (A) {k : Lin} [Tensor k] [Complete k] [IsRich k]

abbrev push (σ : SitedFieldEmbedding A.k k) : Coeff S := ⟨k, σ.comp A.f⟩
abbrev toPush (σ : SitedFieldEmbedding A.k k) : A.Hom (push A σ) := ⟨σ, rfl⟩

theorem exists_sub {P : SubField A.k} (r : P.Rich) (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : S.const.lin.Sub ι), P (A.f X)) :
    ∃ (B : Coeff S) (u : B.Hom A), u.emb.range = P :=
  have := r.isRich_lin
  ⟨⟨P.lin, A.f.codRestrict P m⟩, ⟨P.incl, SitedFieldEmbedding.ext fun _ _ _ => SitedFieldEmbedding.incl_codRestrict ..⟩, P.range_incl⟩

end

theorem exists_lift (u : B.Hom A) (σ : E.Hom A) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : E.k.Sub ι), u.emb.range (σ.emb X)) : ∃ i : E.Hom B, u.comp i = σ := by
  obtain ⟨i, e⟩ := u.emb.exists_lift σ.emb h
  exact ⟨⟨i, SitedFieldEmbedding.ext fun _ _ X => u.emb.eq_iff.1 ((e _).trans (by simp))⟩, hom_ext fun _ _ => e⟩

def IsGal (i : E.Hom G) : Prop := i.emb.range.IsGalois

theorem isGal (i : E.Hom G) (u : G.Hom A) (h : IsGaloisExt (u.comp i).emb.range u.emb.range) : IsGal i := by
  have := (h.hasRoots (F := i.emb.range) (SitedFieldEmbedding.rich_range _) u.emb.invOn (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨X, trivial, u.emb.invOn_apply.symm⟩)).isGaloisExt i.emb.rich_range.1
  refine IsGaloisExt.isGalois ?_
  convert this
  refine (top_unique ?_).symm
  exact fun _ _ X _ => SubField.sup_right ⟨_, u.emb.range_self X, u.emb.invOn_apply⟩

namespace IsGal
variable {i : E.Hom G} (h : IsGal i)
include h

theorem extend (σ : E.Hom A) : ∃ (B : Coeff S) (j : A.Hom B) (τ : G.Hom B), τ.comp i = j.comp σ := by
  obtain ⟨k, _, _, j, τ, e⟩ := (SubField.IsGalois.top h).extend i.emb.rich_range (i.emb.transfer σ.emb)
  replace e {ι : Type} [Finite ι] (X : E.k.Sub ι) : τ (i.emb X) = j (σ.emb X) := by simpa using e (i.emb.range_self X)
  have g := (SubField.IsGalois.hasRoots (F := j.range) h i.emb.rich_range τ.total (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, (e X).symm⟩)).isGaloisExt j.rich_range.1
  have := (g.rich_of_intermediate j.rich_range le_sup_left le_rfl).isRich_lin
  let j' := j.codRestrict (j.range ⊔ τ.total.range) fun _ _ X => SubField.sup_left (j.range_self X)
  let τ' := τ.total.codRestrict (j.range ⊔ τ.total.range) fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)
  have eq {ι : Type} [Finite ι] (X : E.k.Sub ι) : τ' (i.emb X) = j' (σ.emb X) := congrArg (SubField.toLin _ ·) (e X)
  exact ⟨_, toPush A j', ⟨τ', SitedFieldEmbedding.ext fun _ _ X => by simpa using eq (E.f X)⟩, hom_ext fun _ _ => eq⟩

theorem conjugate {σ τ : G.Hom A} (e : τ.comp i = σ.comp i) : ∃ g : G.Hom G, g.comp i = i ∧ τ = σ.comp g := by
  obtain ⟨_, _, _, _, _, _, ρ, -, f⟩ := h
  obtain ⟨g, k⟩ := ρ.conjugate σ.emb.toPoint τ.emb.toPoint (by rw [f]; rintro _ _ _ ⟨X, -, rfl⟩; exact congr($(e).emb X))
  obtain ⟨g, rfl⟩ := exists_lift σ τ fun _ _ X => ⟨_, trivial, (k X).symm⟩
  exact ⟨g, hom_ext fun _ _ X => σ.emb.eq_iff.1 congr($(e).emb X), rfl⟩

theorem totallyBounded (a : G.k.Sub ι) : TotallyBounded (.range fun g : {g : G.Hom G // g.comp i = i} => g.1.emb a) := by
  obtain ⟨_, _, _, _, _, _, ρ, -, f⟩ := h
  refine (isCompact_range (ρ.continuous a)).totallyBounded.subset (Set.range_subset_iff.2 fun g => ?_)
  exact (ρ.conjugate (SitedFieldEmbedding.id _).toPoint g.1.emb.toPoint (by rw [f]; rintro _ _ _ ⟨X, -, rfl⟩; exact congr($(g.2).emb X))).imp fun _ k => (k a).symm

theorem compositum {e : E.Hom F} {σ : F.Hom A} {τ : G.Hom A} (c : τ.comp i = σ.comp e) :
    ∃ (B : Coeff S) (u : B.Hom A) (j : F.Hom B) (k : G.Hom B), IsGal j ∧ k.comp i = j.comp e ∧ u.comp j = σ ∧ u.comp k = τ := by
  have r := σ.emb.rich_range
  have g := (SubField.IsGalois.hasRoots (F := σ.emb.range) h i.emb.rich_range τ.emb
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, congr($(c).emb X).symm⟩)).isGaloisExt r.1
  obtain ⟨B, u, q⟩ := exists_sub A (g.rich_of_intermediate r le_sup_left le_rfl) fun _ _ X => SubField.sup_left ⟨_, trivial, emb_f σ X⟩
  obtain ⟨j, a⟩ := exists_lift u σ fun _ _ X => q ▸ SubField.sup_left (SitedFieldEmbedding.range_self _ X)
  obtain ⟨k, b⟩ := exists_lift u τ fun _ _ X => q ▸ SubField.sup_right (SitedFieldEmbedding.range_self _ X)
  subst a b
  exact ⟨B, u, j, k, isGal j u (q ▸ g), hom_ext fun _ _ X => u.emb.eq_iff.1 congr($(c).emb X), rfl, rfl⟩

theorem exists_hom (x : G.Spec A) {σ : E.Hom A} (c : x.comp i.spec = σ.spec) : ∃ τ : G.Hom A, τ.spec = x ∧ τ.comp i = σ := by
  obtain ⟨τ, e⟩ := (SubField.IsGalois.top h).exists_emb_of_point i.emb.rich_range (x.point.toPPoint ⊤) (i.emb.transfer σ.emb)
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact congr($(c).point X).trans (i.emb.transfer_apply _).symm)
  exact ⟨⟨τ.total, SitedFieldEmbedding.ext fun _ _ X => (e _).trans (point_f x X)⟩, spec_ext fun _ _ => e, hom_ext fun _ _ X => (e _).trans congr($(c).point X)⟩

theorem inner_eq {e : E.Hom F} {σ : F.Hom A} {τ : G.Hom A} (c : τ.comp i = σ.comp e) (x : A.Spec B) {σ' : F.Hom B} (k : x.comp σ.spec = σ'.spec) :
    ∃ τ' : G.Hom B, τ'.spec = x.comp τ.spec ∧ ∀ D X, ⟪σ'.prim D, τ'.prim X⟫ = ⟪σ.prim D, τ.prim X⟫ := by
  obtain ⟨_, u, j, l, g, -, rfl, rfl⟩ := h.compositum c
  obtain ⟨v, e, rfl⟩ := g.exists_hom (x.comp u.spec) k
  exact ⟨v.comp l, congr($(e).comp l.spec), by simp only [Coeff.Hom.prim_comp, LinearIsometry.inner_map_map, implies_true]⟩

end IsGal

def NearAlgebraic (ν : E.Hom N) (η : N.surf.Prim) (ε : ℝ) : Prop :=
  ∀ (G B : Coeff S) (i : E.Hom G) (e : N.Hom B) (κ : G.Hom B), IsGal i → IsClosure (⊤ : SubField G.k) ⊤ → κ.comp i = e.comp ν →
    ∃ X, ‖X‖ ≤ 1 ∧ ε ≤ ⟪κ.prim X, e.prim η⟫

theorem nearAlgebraic {f : E.Hom F} {ν : E.Hom N} {far : F.Hom A} {near : N.Hom A} {D η ε} (c : near.comp ν = far.comp f)
    (alg : Algebraicity₂.Algebraic f.ground D) (one : ‖D‖ ≤ 1) (d : ε ≤ ⟪far.prim D, near.prim η⟫) : NearAlgebraic ν η ε := by
  intro G B i e κ g closed comm
  obtain ⟨M, j, τ, h⟩ := g.extend (near.comp ν)
  obtain ⟨X, (x : τ.prim X = (j.comp far).prim D)⟩ := alg _ _ i.ground τ.ground (j.comp far).ground (congrArg Coeff.Hom.ground (c ▸ h) :) closed
  obtain ⟨_, u, a, b, g', k, ea, rfl⟩ := g.compositum (σ := j.comp near) h
  replace d : ε ≤ ⟪b.prim X, a.prim η⟫ := by
    rw [← u.prim.inner_map_map, ← Coeff.Hom.prim_comp, ← Coeff.Hom.prim_comp, x, ea]
    simpa only [Coeff.Hom.prim_comp, LinearIsometry.inner_map_map]
  obtain ⟨_, j', v, h'⟩ := g'.extend e
  obtain ⟨γ, -, q⟩ := g.conjugate (σ := j'.comp κ) (τ := v.comp b) (by rw [comp_assoc, k, ← comp_assoc, h', comp_assoc, ← comm, comp_assoc])
  refine ⟨γ.prim X, by rwa [LinearIsometry.norm_map, ← (u.comp b).prim.norm_map, x, LinearIsometry.norm_map], ?_⟩
  rw [← j'.prim.inner_map_map]
  simp only [← Coeff.Hom.prim_comp, ← comp_assoc, ← q, ← h']
  simpa only [Coeff.Hom.prim_comp, LinearIsometry.inner_map_map]

theorem NearAlgebraic.of_neg {ν : E.Hom N} {η ε} (h : NearAlgebraic ν (-η) ε) : NearAlgebraic ν η ε := fun G B i e κ g c k =>
  let ⟨X, one, d⟩ := h G B i e κ g c k
  ⟨-X, by simpa, by simpa using d⟩

theorem dist_le_of_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x y : H} {ε : ℝ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (e : 0 ≤ ε)
    (h : 1 - ε ^ 2 / 2 ≤ ⟪x, y⟫) : dist x y ≤ ε := by
  refine le_of_sq_le_sq ?_ e
  grw [dist_eq_norm, norm_sub_sq_real, a, b]; linarith

end RankTwoForms.Arithmetic.ArithmeticSynthesis
