import Gln.GaussianModel.MaassForms.Classes.Product
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ι ι' : Type}

namespace Curve.Var
variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} (v : C.Var) {N A : Ω.Sub Unit} {T : Frame Ω G P}

def degree (X : Sys Ω) : ℝ := v.ht (X.source ⊓ X.kernel) / X.rank

theorem degree_sys (N A : Ω.Sub Unit) : v.degree (sys N A) = v.ht (N ⊓ A) / exc N A := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A
  rw [degree, n, a, ← Hom.map_inf, Sys.rank_sys]; exact congrArg (· / _) (v.ht_perm g _)

@[irreducible] def push (T : Frame Ω G P) (X : Sys Ω) : Sys Ω :=
  Classical.epsilon fun Y => ∃ N A, On T.sitesᶜ N ∧ On T.sitesᶜ A ∧ sys N A = X ∧ sys (T.K 0 ⊓ N) (v.Γ T A) = Y

theorem push_sys (n : On T.sitesᶜ N) (a : On T.sitesᶜ A) : v.push T (sys N A) = sys (T.K 0 ⊓ N) (v.Γ T A) := by
  obtain ⟨N', A', n', a', e, f⟩ := Classical.epsilon_spec (p := fun Y => ∃ N' A', On T.sitesᶜ N' ∧ On T.sitesᶜ A' ∧ sys N' A' = sys N A ∧
    sys (T.K 0 ⊓ N') (v.Γ T A') = Y) ⟨_, N, A, n, a, rfl, rfl⟩
  rw [push, ← f]
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  obtain ⟨R, l, c, o⟩ := On.exists_countable_family (S := T.sitesᶜ ∩ g ⁻¹' T.sitesᶜ) (X := ![N, A])
    (Fin.forall_fin_two.2 ⟨On.inter n (on_perm.1 n'), On.inter a (on_perm.1 a')⟩)
  obtain ⟨p, p₁, p₂⟩ := Site.exists_glue₂ T.countable c 1 g (Set.disjoint_right.2 fun _ m => (l m).1)
    (Set.disjoint_right.2 (by rintro _ ⟨s, m, rfl⟩; simpa using (l m).2))
  have k E : perm p (T.K E) = T.K E := On.fixed (T.on_K E) p₁
  have t : T.move p = T := Frame.ext (funext k) rfl rfl (Site.image_of_fix p₁)
  refine (sys_eq_iff.2 ⟨p, ?_, ?_⟩).symm
  · rw [Hom.map_inf]; exact congrArg₂ _ (k 0) (On.congr (o 0) p₂)
  · rw [← v.Γ_move, t]; exact congrArg _ (On.congr (o 1) p₂)

end Curve.Var

namespace Product
variable (V : Product Ω ι)

structure Fixed (X : Sys Ω) : Prop where
  «over» : X.Over V.const V.field
  bdl : V.FiniteHeight₂ (X.source ⊓ X.kernel)

theorem fixed_sys {N A : Ω.Sub Unit} : V.Fixed (sys N A) ↔ V.const N ∧ V.field A ∧ 0 < exc N A ∧ V.FiniteHeight₂ (N ⊓ A) := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A
  have : V.FiniteHeight₂ ((sys N A).source ⊓ (sys N A).kernel) ↔ V.FiniteHeight₂ (N ⊓ A) := by
    rw [n, a, ← GaussianFoundations.Hom.map_inf, finiteHeight_iff₂, finiteHeight_iff₂]; exact and_congr (SubField.perm_iff g) (forall_congr' fun i => (V.var i).subbundle_perm g)
  exact ⟨fun ⟨o, b⟩ => by simp_all, fun h => ⟨by simp [h], this.2 h.2.2.2⟩⟩

@[irreducible] def frame (i : ι) (w : ℝ) : Frame Ω (V.curve i).G (V.curve i).P := ((V.defined i).ground.exists_frame w Set.countable_empty).choose

theorem frame_mem (i w) : V.frame i w ∈ V.frames i := by rw [frame]; exact (Exists.choose_spec (p := fun T => T ∈ (V.defined i).ground.frames ∧ _) _).1

@[simp] theorem frame_width (i w) : (V.frame i w).width = w := by rw [frame]; exact ((V.defined i).ground.exists_frame w Set.countable_empty).choose_spec.2.1

variable [Fintype ι]

@[irreducible] def hilbert (X : Sys Ω) (a : ι → ℝ) : ℝ :=
  (Finset.univ.toList.foldr (fun i => (V.var i).push (V.frame i (a i))) X).rank / (X.rank * ∏ i, (V.frame i (a i)).unit)

@[irreducible] def hull (X : Sys Ω) (a : ι → ℝ) (Λ : ℝ) : ℝ := ⨅ B : {B : Ω.Sub Unit // V.field B},
  let Y := sys X.source (X.kernel ⊔ B.1)
  (Y.rank * V.hilbert Y a + Λ * (X.rank - Y.rank)) / X.rank

def Linear (X : Sys Ω) (t : ι → ℝ) : Prop := ∃ (K : Ω.Sub Unit) (N A : ι → Ω.Sub Unit) (R : ι → Set Site), V.const K ∧ Pairwise (Disjoint on R) ∧
  (∃ B, sys K B = X ∧ V.field B ∧ K ⊓ B = K ⊓ Finset.univ.sup A) ∧
  ∀ i, K ≤ N i ∧ A i ≤ N i ∧ On (R i) (N i) ∧ On (R i) (A i) ∧ V.const (N i) ∧ V.fieldOn {i} (A i) ∧
    (V.var i).Subbundle₃ (A i) ∧ 0 ≤ t i ∧ ∀ B, (V.var i).Subbundle₃ B → A i ≤ B → B ≤ N i → V.ht i (A i) - V.ht i B ≤ t i * (rk B - rk (A i))

end Product

structure Product.Hom (V : Product Ω ι) (V' : Product Ω' ι') (idx : ι ↪ ι') (scale : ι → ℝ) where
  emb : PartialFieldEmb V.field Ω'
  pos (i) : 0 < scale i
  const {κ : Type} [Finite κ] {X : Ω.Sub κ} : V.const X → V'.const (emb X)
  mem {κ : Type} [Finite κ] {X : Ω.Sub κ} {i} : V.fieldOn {i} X → V'.fieldOn {idx i} (emb X)
  h0 {κ : Type} [Finite κ] {X : Ω.Sub κ} (i w) : V.field X → (V'.var (idx i)).h0 (emb X) (scale i * w) = scale i * (V.var i).h0 X w

abbrev Product.Hom.sys {V : Product Ω ι} {V' : Product Ω' ι'} {e c} (f : V.Hom V' e c) (X : Sys Ω) : Sys Ω' := X.map f.emb.toPPoint

abbrev Surface.Fixed {C C' : AnyCurve Ω} (S : Surface C C') (X : Sys Ω) : Prop := S.toProduct.Fixed X

end Maass
