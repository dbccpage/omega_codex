import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.ResidueField
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]
  (G : Data R Q) (C : Arithmetic.Closure Θ) {I ι : Type} [Finite ι]

def Data.Knows (𝒰 : Ultrafilter ℕ) (ξ : LogLeg) (A : Coeff S) (y : ℕ → A.k.Sub Unit) (η : A.surf.Prim) : Prop :=
  ∀ N (e : Coeff.Hom N A) y' η', G.IsNear 𝒰 ξ N y' η' → (∀ j, e.emb (y' j) = y j) → e.prim η' = η

structure Start where
  I : Type
  𝒱 : Ultrafilter I
  n : I → ℕ
  big : Tendsto n 𝒱 atTop
  ξ : I → LogLeg
  ξ₀ : LogLeg
  position : Tendsto ξ 𝒱 (𝓝 ξ₀)
  cls_eq : ξ₀.2.2 = 0
  E : Coeff S
  κ : E.Hom (uprod 𝒱 fun _ => alg R Q C)
  X : E.surf.Prim
  one : ‖X‖ ≤ 1
  near {A η} (x : (uprod 𝒱 fun _ => alg R Q C).Spec A) : (Ranks.limit 𝒱 fun i => reference Q C (G.d (n i)) (ξ i)).Has x.point →
    G.Knows (𝒱.map n) ξ₀ A (fun j => x.point (ulim 𝒱 fun i => G.coeff C j (n i))) η → ∃ k : E.Hom A, x.comp κ.spec = k.spec ∧ ⟪k.prim X, η⟫ = ‖X‖ ^ 2

variable {G C} {𝒱 : Ultrafilter I} {Λ : I → Arithmetic.Legs} (T : ∀ i, Frame R Q C (Λ i)) (P : ∀ i, Sample G C (Λ i))

theorem range_flatten {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] (σ : ∀ i, SitedFieldEmbedding (K i) (FieldUltrapower (Λ i).𝒰 L)) (X : Lin.Sub _ ι) :
    ((FieldUltraproduct.flatten 𝒱 (fun i => (Λ i).𝒰) fun _ _ => L).comp (.uprod 𝒱 σ)).range X ↔
      SubField.uprod 𝒱 (fun i => (σ i).range) (FieldUltraproduct.iterate 𝒱 (fun i => (Λ i).𝒰) (fun _ _ => L) X) := by
  rw [← SitedFieldEmbedding.range_uprod, SitedFieldEmbedding.range_apply, SitedFieldEmbedding.range_apply]
  exact exists_congr fun Z => by rw [← (FieldUltraproduct.iterate 𝒱 (fun i => (Λ i).𝒰) fun _ _ => L).eq_iff, SitedFieldEmbedding.comp_apply, FieldUltraproduct.iterate_flatten]

theorem independents [Independence] (n) : Nonempty (IndependentCopies (umap 𝒱 fun i => (T i).j.comp (T i).e).emb n) := by
  refine Independence.out C _ ((FieldUltraproduct.flatten 𝒱 (fun i => (Λ i).𝒰) fun _ _ => L).comp (.uprod 𝒱 fun i => (T i).incl.emb)) n (fun _ _ X m => ?_) fun _ _ X m => ?_
  · obtain ⟨Z, -, e⟩ := (range_flatten (fun i => ((T i).incl.comp ((T i).j.comp (T i).e)).emb) X).2 (SubField.uprod_mono (.of_forall fun i => by
      rw [(T i).base]; exact (Legs.constants_le_base le_rfl).trans (SubField.range_incl _).ge) ((FieldUltraproduct.uprod_iterate (F := fun _ _ => constants L)).2 m))
    obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
    exact ⟨ulim 𝒱 Z, trivial, .trans (by simp) e⟩
  · exact (FieldUltraproduct.uprod_iterate (F := fun _ _ => C.field)).1 (SubField.uprod_mono (.of_forall fun i => by rintro _ _ _ ⟨X, -, rfl⟩; exact (T i).mem X) ((range_flatten _ X).1 m))

theorem below_ultraproduct_of_has {θ : I → ℝ} {A : Lin} [Tensor A] {x : Point _ A} (old : (Ranks.limit 𝒱 fun i => placeLimitRanks Q (P i).𝒳 Prod.snd fun _ => θ i).Has x)
    {K : I → Lin} [∀ i, Tensor (K i)] {y : ∀ i, Point _ (K i)} (new : ∀ i, (P i).ranks.Has (y i)) : Below x (.uprod 𝒱 y) := fun _ _ _ _ f X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [Point.uprod_ultralimit, ← ultralimit_map₂]
  refine ((Ranks.mono ..).le_of_tendsto (old f _) 0).trans (le_of_tendsto_of_tendsto' (Ranks.tendsto ..) (tendsto_rk_ultralimit ..) fun i => ge_of_tendsto' (new i f _) fun r => ?_)
  obtain ⟨Z, _, e⟩ := exists_ultralimit_eq (X i)
  rw [← e]
  refine le_of_tendsto_of_tendsto (Ranks.tendsto ..) (Ranks.tendsto ..) ?_
  filter_upwards [((G.depths.tendsto.comp (P i).big).const_mul_atTop r.exp_pos).eventually_ge_atTop |θ i|] with z l
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_rkAt ..) (integrable_rkAt ..) fun _ m => Remote.monotone_rkAt _ f _ (mul_le_mul_of_nonneg_left ?_ m.1)
  grw [Real.exp_zero, one_mul, abs_mul, abs_mul, l, mul_assoc, ← le_abs_self (G.d _)]; rfl

theorem inner_congr [Terms] [Unbounded (𝒱 : Filter I)] {A B M M' : I → Coeff S} {f : ∀ i, (A i).Hom (M i)} {g : ∀ i, (B i).Hom (M i)} {f' : ∀ i, (A i).Hom (M' i)}
    {g' : ∀ i, (B i).Hom (M' i)} (h : ∀ i V W, ⟪(f i).prim V, (g i).prim W⟫ = ⟪(f' i).prim V, (g' i).prim W⟫) (V W) :
    ⟪(umap 𝒱 f).prim V, (umap 𝒱 g).prim W⟫ = ⟪(umap 𝒱 f').prim V, (umap 𝒱 g').prim W⟫ :=
  let ⟨_, _, t⟩ := Terms.out S 𝒱; tendsto_nhds_unique ((t f g V W).congr fun _ => h ..) (t f' g' V W)

theorem exists_start [Terms] [Algebraic] [Independence] [Legs.Residues Q] [Unbounded (𝒱 : Filter I)] (mass : S.HasMass) (hard : Strong (constants L).lin) {ξ₀}
    (position : Tendsto (fun p => (Λ p.1).σ p.2.1 - p.2.2.1.leg.log) (uiter 𝒱 fun i => (P i).𝒳).toFilter (𝓝 ξ₀)) (cls : ξ₀.2.2 = 0)
    {A A₀ : Coeff S} {B : Shallow S}
    {x : (uprod 𝒱 fun i => whole R (P i).leg).Spec A} {s : A.Spec B.coeff} {θ : I → ℝ} {x₀ : Point _ A₀.k} {η}
    (has : (Ranks.limit 𝒱 fun i => (P i).ranks).Has x.point) (old : (Ranks.limit 𝒱 fun i => placeLimitRanks Q (P i).𝒳 Prod.snd fun _ => θ i).Has x₀)
    (low : Below (s.comp x).point x₀) (two : |B.ξ| ≤ 2) (isNear : G.𝒦.IsNear s G.φ η)
    (knows : ∀ N (e : Coeff.Hom N A) y η, G.IsNear ((uiter 𝒱 fun i => (P i).𝒳).map (·.2.1)) ξ₀ N y η →
      (∀ j, e.emb (y j) = x.point (ulim 𝒱 fun i => ulim (P i).𝒳 fun z => G.near.y j z.1 (posn ((Λ i).σ z.1)))) → G.𝒦.IsNear (s.comp e.spec) G.φ η) :
    ∃ (far : Coeff.Hom _ A) (v : _) (O : Start G C), x.comp (umap 𝒱 fun i => (P i).β (T i)).spec = far.spec ∧ (∀ W, ⟪far.prim W, η⟫ = ⟪W, v⟫) ∧ ‖O.X‖ = ‖v‖ ∧
      ∀ p : ℕ → LogLeg → Prop, (∀ᶠ i in 𝒱, ∀ᶠ z in (P i).𝒳.toFilter, p z.1 ((Λ i).σ z.1 - z.2.1.leg.log)) → ∀ᶠ y in O.𝒱, p (O.n y) (O.ξ y) := by
  choose N ρ ν V onto base dense using fun i => (P i).exists_view (T i)
  choose α ranks germ using fun i => (P i).exists_germs
  choose β U comm same using fun i => (P i).exists_mirror (T i) (V i) (onto i) (base i) (ranks i)
  choose y rep using fun j i => (P i).exists_coeff j
  have (j : ℕ) : HasLim (y j) := let ⟨_, c, o⟩ := G.near.sites j
    .of_on c fun i => by rw [← (SubField.incl _).on_iff, (rep j i).eq]; exact on_ultralimit (.of_forall fun _ => o ..)
  have big : Tendsto (·.2.1) (uiter 𝒱 fun i => (P i).𝒳).toFilter atTop :=
    tendsto_atTop.2 fun n => eventually_uiter.2 (.of_forall fun i => (P i).big.eventually_ge_atTop n)
  obtain ⟨N', ρ', near, onto', en, has', w, ew⟩ := View.exists_near V has (fun i => (P i).comm (T i)) fun i => ratField_sub_over_ofBase_range R Q (Λ i)
  obtain ⟨η', (out : G.IsNear _ _ _ _ _)⟩ := G.near.out ((uiter 𝒱 fun i => (P i).𝒳).map (·.2.1)) ξ₀ N' (fun j => ρ'.point (ulim 𝒱 (y j))) big
  have is := knows _ near _ _ out fun j => congr($(en).point _).trans <| congrArg (x.point ·) <| (SitedFieldEmbedding.uprod_ultralimit ..).trans <| congrArg _ <| funext fun i =>
    (congrArg _ (rep j i).eq).trans (FieldUltraproduct.reindex_ultralimit _ (P i).heavy.tendsto _)
  obtain rfl := G.𝒦.unique (G.𝒦.map near is) isNear
  obtain ⟨s', es⟩ := exists_spec (y := (s.comp near.spec).comp ρ') (onto_uprod onto) fun _ _ _ _ f X => by
    have e : (umap 𝒱 fun i => (V i).near).spec.comp (ultraproductSpec 𝒱 ρ) = (ultraproductSpec 𝒱 fun i => (V i).x).comp (umap 𝒱 fun i => (P i).α).spec := by
      simp only [ultraproductMap_spec, ultraproductSpec_comp, View.near_eq]
    rw [Coeff.Spec.comp_assoc, en, ← (umap 𝒱 fun i => (V i).near).emb.rk_eq, Hom.map_map]
    exact ((low f _).trans (below_ultraproduct_of_has P old (fun i => (V i).has) f _)).trans_eq congr(rk (($(e).point X).map f)).symm
  obtain ⟨η, shallow, carries⟩ := exists_carries (x := s') w (φ := G.φ) (η' := η') <| by
    rwa [show s'.comp w = s.comp near.spec from Coeff.Spec.ext (onto'.ext fun _ _ X => congr(s'.point ($(ew).point X)).trans congr($(es).point X))]
  obtain ⟨near', far, en', ef, inner⟩ := View.inner_eq V has (fun i => (P i).comm (T i)) (fun i => ratField_sub_over_ofBase_range R Q (Λ i)) onto' has' ew carries
  obtain rfl : near = near' := hom_ext fun _ _ X => congr($(onto'.ext (y := near.spec.point) (z := near'.spec.point) fun _ _ X => congr($(en.trans en'.symm).point X)) X)
  obtain ⟨v, alg⟩ := Algebraic.out 𝒱 (T := fun i => (T i).fields) (fun i => ⟨_, _, ν i, (V i).near, (V i).far, ((V i).comm ((P i).comm (T i)) (base i)).symm, dense i⟩) mass
    (hard.map (.ulim 𝒱 fun i => ((udiag (Λ i).𝒰 L).comp (constants L).incl).codRestrict _ fun _ _ X =>
      Legs.constants_le_base le_rfl (SubField.subfieldUltrapower_udiag_iff.2 (SubField.incl_mem _ X))))
    (independents T) ((G.𝒦.nef 2 G.isType).exists.elim fun _ h => ⟨_, h _ B s' η two shallow⟩)
  have proj W := (inner W).trans (alg W)
  have one : ‖v‖ ≤ 1 := by
    have := (proj ((umap 𝒱 fun i => (T i).κ).prim v)).symm.trans_le (real_inner_le_norm ..)
    simp only [real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at this
    nlinarith [G.norm_le is, norm_nonneg v]
  let flat : (uprod 𝒱 fun i => uprod (P i).𝒳 fun _ => EigenvalueCorrelation.alg R Q C).Hom (uprod (uiter 𝒱 fun i => (P i).𝒳) fun _ => EigenvalueCorrelation.alg R Q C) :=
    ⟨FieldUltraproduct.flatten 𝒱 _ fun _ _ => _, SitedFieldEmbedding.ext fun _ _ X => FieldUltraproduct.flatten_ultralimit (M := fun _ _ => (EigenvalueCorrelation.alg R Q C).k) fun _ _ => (EigenvalueCorrelation.alg R Q C).f X⟩
  refine ⟨far, _, ⟨_, _, _, big, _, ξ₀, position, cls, _, flat.comp (umap 𝒱 β), v, one, fun {D ζ} r ref known => ?_⟩, ef, proj, (LinearIsometry.norm_map ..).symm,
    fun p => (eventually_uiter (p := fun q : I × ℕ × PrimePlace L => p q.2.1 ((Λ q.1).σ q.2.1 - q.2.2.1.leg.log))).2⟩
  obtain ⟨n, k, en, ek, inner⟩ := View.inner_eq U (x := r.comp flat.spec) (by simpa only [flat, Ranks.comap_flatten] using! ref.comap flat.emb) comm (fun i => ratField_sub_over_ofBase_range R Q (Λ i)) onto'
    (by simpa only [ranks] using has') ew carries
  refine ⟨k, ek, ?_⟩
  rw [← known _ n _ _ out fun j => congr($(en).point _).trans (congrArg (r.point ·) ?_), inner, inner_congr same, ← ultraproductMap_comp, Coeff.Hom.prim_comp]
  · exact (alg _).trans (by rw [real_inner_self_eq_norm_sq, LinearIsometry.norm_map])
  · exact (congrArg (flat.emb ·) ((SitedFieldEmbedding.uprod_ultralimit ..).trans (congrArg _ (funext fun i => germ i j _ (rep j i))))).trans
      (FieldUltraproduct.flatten_ultralimit (M := fun _ _ => (EigenvalueCorrelation.alg R Q C).k) fun _ (z : ℕ × PrimePlace L) => G.coeff C j z.1)

end RankTwoForms.Hybrid.EigenvalueCorrelation
