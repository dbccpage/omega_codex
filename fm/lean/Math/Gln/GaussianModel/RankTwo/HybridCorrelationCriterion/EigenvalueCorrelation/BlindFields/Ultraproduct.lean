import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Arithmetic.ArithmeticSynthesis Algebraicity₂ Filter Topology
open Algebraicity₂.BlindNearClassOrthogonality (Pair)
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

def back {A : Coeff S} {B : Ground} (f : A.ground.Hom B) : (push A f.emb).ground.Hom B := ⟨.id _, (toPush A f.emb).ground.change.cancel f.change rfl⟩

@[simps] def left {K M : Coeff S} {N : Ground} {j : K.ground.Hom N} {e : K.Hom M} (p : Pair j e.ground) : (push K j.emb).Hom (push M p.right.emb) :=
  ⟨p.left.emb, (congrArg (·.emb.comp K.f) p.comm).trans (congrArg p.right.emb.comp e.comm)⟩

abbrev pair {K M : Ground} {e : K.Hom M} (Q : Residue e) : Pair Q.base e := ⟨_, _, _, Q.comm⟩

variable {I : Type} (𝒰 : Ultrafilter I) {K C M : I → Coeff S} {N : I → Ground} {j : ∀ i, (K i).ground.Hom (N i)} {e : ∀ i, (K i).Hom (M i)}

abbrev ultraproductPair (p : ∀ i, Pair (j i) (e i).ground) : Pair (umap 𝒰 fun i => toPush (K i) (j i).emb).ground (umap 𝒰 e).ground :=
  ⟨_, (umap 𝒰 fun i => left (p i)).ground, (umap 𝒰 fun i => toPush (M i) (p i).right.emb).ground, congrArg Coeff.Hom.ground <|
    (ultraproductMap_comp ..).trans ((congrArg _ (funext fun i => Coeff.Hom.ext (congrArg Ground.Hom.emb (p i).comm))).trans (ultraproductMap_comp 𝒰 (fun i => toPush (M i) (p i).right.emb) e).symm)⟩

variable [Terms] [Unbounded (𝒰 : Filter I)]

variable (j e) in
theorem exists_terms (V W) : ∃ (v : ∀ i, (N i).S.Prim) (w : ∀ i, (M i).surf.Prim), ∀ p : ∀ i, Pair (j i) (e i).ground,
    Tendsto (fun i => (p i).inner (v i) (w i)) 𝒰 (𝓝 ((ultraproductPair 𝒰 p).inner V W)) := by
  obtain ⟨t, -, h⟩ := Terms.out S 𝒰
  refine ⟨fun i => (back (j i)).prim (t _ V i), t _ W, fun p => (h (fun i => left (p i)) (fun i => toPush (M i) (p i).right.emb) V W).congr fun i => ?_⟩
  rw [← (back (p i).right).prim.inner_map_map]
  exact congrArg₂ _ ((Ground.Hom.prim_comp ..).symm.trans ((p i).left.prim_comp (back (j i)) _)) (Ground.Hom.prim_comp ..).symm

variable {𝒰} {k : ∀ i, (K i).Hom (C i)} {τ : ∀ i, (C i).Hom (M i)} (comm : ∀ i, (τ i).comp (k i) = e i) (closed : ∀ i, IsClosure (⊤ : SubField (C i).k) ⊤)
  {Δ : (uprod 𝒰 M).surf.Prim} (t : IsTrue Δ) (orth : ∀ V, ⟪(umap 𝒰 τ).prim V, Δ⟫ = 0)
include comm closed t orth

theorem inner_eq_zero_of_typical {p : ∀ i, Pair (j i) (e i).ground} (h : ∀ i, Typical (p i)) (V) : (ultraproductPair 𝒰 p).inner V Δ = 0 := by
  suffices ∀ V, (ultraproductPair 𝒰 p).inner V Δ ≤ 0 from (this V).antisymm (by simpa [Pair.inner] using this (-V))
  refine fun V => le_of_forall_gt_imp_ge_of_dense fun ε pos => not_lt.1 fun l => ?_
  obtain ⟨δ, d0, small⟩ := exists_between pos
  obtain ⟨m, n, X, Z, Z', c, A, A0, above, R, r, off, zero⟩ :=
    Gauss.exists_separating (umap 𝒰 fun i => toPush (K i) (j i).emb).ground (Ground.id _) (g := (umap 𝒰 e).ground) (Δ := Δ) (D := 0) (by simpa) V d0
  replace zero := zero (i := (umap 𝒰 k).ground) ⟨_, (umap 𝒰 τ).ground, Ground.id _, congrArg Coeff.Hom.ground ((ultraproductMap_comp 𝒰 τ k).trans (congrArg _ (funext comm)))⟩
    fun V => (congrArg (⟪_, ·⟫) ((uprod 𝒰 M).ground.id.change.prim_id Δ)).trans (orth V)
  obtain rfl | A0 := A0.eq_or_lt; · linarith [zero ⊤ (by simp), l.trans_le (above (ultraproductPair 𝒰 p))]
  obtain ⟨δ', lt, small⟩ := exists_between small
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z; obtain ⟨Z', _, rfl⟩ := exists_ultralimit_eq Z'; obtain ⟨X, _, o, rfl⟩ := exists_ultralimit_on off
  obtain ⟨v, w, lim⟩ := exists_terms 𝒰 j e V Δ
  have bound : Bound (.uprod 𝒰 fun i => (τ i).emb) (.uprod 𝒰 fun _ => .id _) (ulim 𝒰 fun i => (e i).emb (Z i)) (ulim 𝒰 Z') Rᶜ ((δ - c) / A) := fun b o => by
    simpa [gap, le_div_iff₀' A0, le_sub_iff_add_le'] using zero b o
  have (i : I) : Nonempty (Pair (j i) (e i).ground) := ⟨p i⟩
  obtain ⟨q, h⟩ := Filter.skolem.1 <| (((lim p).eventually_const_lt l).and (bound.eventually r (r' := ((δ + δ') / 2 - c) / A) (by gcongr; linarith))).mono fun i a =>
    h i (k i).ground (τ i).ground (congrArg Coeff.Hom.ground (comm i)) (closed i) _ _ _ a.1 r a.2 _ (o i) ((δ' - c) / A) (by gcongr; linarith)
  have a := (ge_of_tendsto (lim q) (h.mono fun _ => And.left)).trans (above (ultraproductPair 𝒰 q))
  have b := le_of_tendsto (tendsto_gap 𝒰 (fun i => (q i).left.emb) (fun i => (q i).right.emb) (fun i => (e i).emb (Z i)) Z' X) (h.mono fun _ => And.right)
  rw [le_div_iff₀' A0, le_sub_iff_add_le', ← SitedFieldEmbedding.uprod_ultralimit] at b
  exact small.not_ge (a.trans b)

theorem inner_eq_zero_of_isLimit {Q : ∀ i, Residue (e i).ground} (h : ∀ i, IsLimit (Q i)) (V) : (ultraproductPair 𝒰 fun i => pair (Q i)).inner V Δ = 0 := by
  refine Gauss.blind_inner_eq_zero_of_approximations (d := Ground.id _) (g := (umap 𝒰 e).ground) (D := 0) (by simpa) _ (fun m n b Z Z' R _ off ε pos => ?_) V
  obtain ⟨T, c, o⟩ := exists_on b; generalize (umap 𝒰 e).ground.emb Z = Z
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z; obtain ⟨Z', _, rfl⟩ := exists_ultralimit_eq Z'; obtain ⟨b, _, ob, rfl⟩ := exists_ultralimit_on (On.inter o off)
  have (i : I) := mt (h i (Z i) (Z' i) _ (gap (Q i).near.emb (Q i).far.emb (Z i) (Z' i) (b i) - ε) · _ (ob i)) (by simpa)
  simp only [Bound, not_forall, not_le] at this
  choose N j p typ a oa l using this
  have := HasLim.of_on (c.mono Set.inter_subset_left) oa
  exact ⟨_, _, ultraproductPair 𝒰 p, ulim 𝒰 a, On.mono (on_ultralimit (.of_forall oa)) Set.inter_subset_right, inner_eq_zero_of_typical comm closed t orth typ, sub_le_iff_le_add.1 <|
    le_of_tendsto_of_tendsto' ((tendsto_gap 𝒰 (fun i => (Q i).near.emb) (fun i => (Q i).far.emb) Z Z' b).sub_const ε)
      (tendsto_gap 𝒰 (fun i => (p i).left.emb) (fun i => (p i).right.emb) Z Z' a) fun i => (l i).le⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
