import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.AlgebraicPart

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]
  {G : Data R Q} {C : Arithmetic.Closure Θ} {I : Type} {𝒱 : Ultrafilter I} {Λ : I → Arithmetic.Legs}

variable (𝒱) in
abbrev farFields (T : ∀ i, Frame R Q C (Λ i)) (P : ∀ i, Sample G C (Λ i)) : FarField R Θ fun n => √(G.d n) where
  toCoeff := uprod 𝒱 fun i => (T i).F
  I := I × ℕ
  𝒰 := uiter 𝒱 fun i => (Λ i).𝒰
  m := Prod.snd
  σ p := (Λ p.1).σ p.2
  tendsto := tendsto_atTop.2 fun n => eventually_uiter.2 (.of_forall fun i => (P i).le (eventually_ge_atTop n))
  turn := ⟨_, .of_forall fun p => mem_closedBall_zero_iff.1 ((P p.1).mem p.2).2⟩
  generic := Legs.generic (tendsto_legs fun i => (Λ i).tendsto_legs)
  incl := ((flatten R 𝒱 fun i => (Λ i).tendsto_legs).comp (umap 𝒱 fun i => (T i).incl.comp (T i).j)).emb
  comm := emb_f _
  low Z _ m h := by
    have := HasLim.outer (M := fun _ _ => L) (fun i => (Λ i).𝒰) Z
    refine (SitedFieldEmbedding.range_apply _).1 ((range_flatten (fun i => ((T i).incl.comp (T i).j).emb) _).2 ?_)
    rw [FieldUltraproduct.iterate_ultralimit]
    refine SubField.uprod_ultralimit ((eventually_uiter.1 (h 1 one_pos)).mono fun i l => (T i).range.ge
      ⟨Legs.IsFar.mem ⟨fun _ => (m _).2, fun ε p => ?_⟩, SubField.uprod_ultralimit (.of_forall fun _ => (m _).1)⟩)
    filter_upwards [l, (P i).le (((Real.tendsto_sqrt_atTop.comp G.depths.tendsto).const_mul_atTop p).eventually_ge_atTop 1),
      (P i).le (G.depths.tendsto.eventually_ge_atTop 0)] with n l (k : 1 ≤ ε * √_) z
    grw [l, k, (P i).depth, mul_assoc, ← mul_assoc √_, Real.mul_self_sqrt z]

theorem Sample.β_value {Λ} (P : Sample G C Λ) (T : Frame R Q C Λ) {ι : Type} [Finite ι] (X : (alg R Q C).k.Sub ι) :
    (P.β T).emb (T.value.emb X) = conj C P.heavy.tendsto P.h (C.eval Λ.tendsto_legs 1 (SubField.incl _ X)) := congrArg (conj C P.heavy.tendsto P.h ·) (T.incl_value X)

namespace Start
variable (O : Start G C) {u : I → O.I} (t : Tendsto u 𝒱 O.𝒱)

def pull : O.E.Hom (uprod 𝒱 fun _ => alg R Q C) := .comp ⟨FieldUltraproduct.reindex (fun _ => (alg R Q C).k) t, SitedFieldEmbedding.ext fun _ _ _ => by simp⟩ O.κ

theorem exists_functional [Terms] [Algebraic] [Independence] [Legs.Residues Q] (mass : S.HasMass) (hard : Strong (constants L).lin) (P₀ : ∀ i, Sample G C (Λ i))
    (a : G.Avoid) {B : I → ℕ → Set _} (avoid : ∀ i m, ∀ z ∉ B i m, a.Good (O.n (u i)) m z) : ∃ Φ : _ →ₗ[ℝ] ℝ, (∀ v, Φ v ≤ ‖v‖) ∧
      ∀ (P : ∀ i, Sample G C (Λ i)) {c}, (∀ s : O.I → _, ∀ ε > 0, ∀ᶠ i in 𝒱, (P i).Near (B i) (O.ξ (u i)) (s (u i)) ε) → Tendsto (fun i => (P i).l) 𝒱 (𝓝 c) →
        ∃ O' : Start G C, (Φ ((umap 𝒱 fun i => act R Q C (P i).g).prim ((O.pull t).prim O.X)) - c / 2) ^ 2 + ‖O.X‖ ^ 2 ≤ ‖O'.X‖ ^ 2 ∧
          ∀ p : ℕ → LogLeg → Prop, (∀ i m, ∀ z ∉ B i m, p m (z.1 - z.2.1.leg.log)) → ∀ᶠ y in O'.𝒱, p (O'.n y) (O'.ξ y) := by
  have : Unbounded 𝒱.toFilter := ⟨_, O.big.comp t⟩
  have T i : Frame R Q C (Λ i) := Classical.arbitrary _
  obtain ⟨D, one, out⟩ := G.far.out (farFields 𝒱 T P₀)
  refine ⟨innerₗ _ ((umap 𝒱 fun i => (T i).j).prim D) ∘ₗ (umap 𝒱 fun i => (T i).value).prim.toLinearMap,
    fun w => (real_inner_le_norm ..).trans (by simpa using mul_le_of_le_one_left (norm_nonneg w) one), fun P c near value => ?_⟩
  let 𝒰 := uiter 𝒱 fun i => (P i).𝒳
  have legs : Tendsto (fun p => (p.1, p.2.1)) 𝒰.toFilter (uiter 𝒱 fun i => (Λ i).𝒰) := fun s m =>
    eventually_uiter.2 ((eventually_uiter (p := (· ∈ s)).1 m).mono fun i m => (P i).heavy.tendsto m)
  have position : Tendsto (fun p => (Λ p.1).σ p.2.1 - p.2.2.1.leg.log) 𝒰.toFilter (𝓝 O.ξ₀) :=
    (O.position.comp (t.comp tendsto_fst_uiter)).congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
      eventually_uiter.2 ((near ⊥ ε e).mono fun i h => h.mono fun z h => by
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]; exact h.2.1))
  have good : ∀ᶠ p in 𝒰.toFilter, a.Good (O.n (u p.1)) p.2.1 ((Λ p.1).σ p.2.1, p.2.2) :=
    eventually_uiter.2 ((near ⊥ 1 one_pos).mono fun i h => h.mono fun z h => avoid i _ _ h.1)
  have old : Tendsto (fun p => O.n (u p.1)) 𝒰.toFilter (O.𝒱.map O.n) := tendsto_map.comp (t.comp tendsto_fst_uiter)
  obtain ⟨_, ⟨K⟩⟩ := exists_path G.same (x := fun p : I × ℕ × PrimePlace L => p.2.2) (tendsto_legs fun i => (P i).leg) position (good.mono fun _ => (·.sound))
  obtain ⟨H⟩ := a.chosen ⟨⟨_, 𝒰, (·.2.2.1), (·.2.2.2), ‹_›, K⟩, fun p => (Λ p.1).σ p.2.1, _, position, O.cls_eq⟩ (good.mono fun _ => (·.chosen))
  obtain ⟨A, A', y, η', red, isNear, same⟩ := a.exists_deep H (m := (·.2.1)) (old.mono_right O.big) ((farFields 𝒱 T P₀).tendsto.comp legs)
    (eventually_uiter.2 (.of_forall fun i => (G.depths.tendsto.comp (P i).big).eventually_ge_atTop (G.d (O.n (u i))))) good
  let x := Coeff.Spec.comp (C := A'.toCoeff) ⟨A'.red, Point.ext fun _ _ => A'.comm⟩ (flatten R 𝒱 fun i => (P i).leg).spec
  have has : (Ranks.limit 𝒱 fun i => (P i).ranks).Has x.point := by
    simpa only [𝒰, Ranks.comap_flatten] using! (Ranks.has_limit A'.isReduction (eventually_uiter.2 (.of_forall fun i =>
      ((P i).deep.and (P i).unit_pos).mono fun _ h => (mul_pos h.1 h.2).le))).comap (FieldUltraproduct.flatten 𝒱 (fun i => (P i).𝒳) fun _ _ => L)
  have deep : ∀ᶠ y in O.𝒱, 0 < G.d (O.n y) := (G.depths.tendsto.comp O.big).eventually_gt_atTop 0
  have had : (Ranks.limit 𝒱 fun i => placeLimitRanks Q (P i).𝒳 Prod.snd fun _ => G.d (O.n (u i))).Has (y.comp x).point := by
    rw [show (y.comp x).point = A.red.after (FieldUltraproduct.flatten 𝒱 (fun i => (P i).𝒳) fun _ _ => L) from Point.ext fun _ _ _ => red _]
    simpa only [𝒰, Ranks.comap_flatten] using! (Ranks.has_limit A.isReduction (eventually_uiter.2 ((t.eventually deep).mono fun i d =>
      (P i).unit_pos.mono fun _ h => (mul_pos d h).le))).comap (FieldUltraproduct.flatten 𝒱 (fun i => (P i).𝒳) fun _ _ => L)
  have coeff j := FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒱) (𝒱 := fun i => (P i).𝒳) (M := fun _ _ => L) fun i z => G.near.y j z.1 (posn ((Λ i).σ z.1))
  obtain ⟨far, v, O', ef, proj, norm, prop⟩ := exists_start T P mass hard position O.cls_eq (s := A'.spec) has had
    (fun _ _ _ _ f X => le_of_eq_of_le congr(rk (Lin.Sub.map f $((A'.spec_red _).trans ((A.spec_red _).symm.trans (congrArg _ (red _).symm)))))
      ((rk_mono (A.spec.point.map_le _ f)).trans_eq (A.spec.point.rk_eq _)))
    (le_of_tendsto position.fst_nhds.abs (eventually_uiter.2 (.of_forall fun i => (P i).placed.mono fun _ m => (abs_of_nonneg m.1).trans_le m.2))) isNear
    fun N e _ _ k eq => k _ H _ A' e a.near tendsto_map rfl (good.mono fun _ => (·.near)) fun j => (eq j).trans (congrArg (A'.red ·) (coeff j))
  refine ⟨O', ?_, fun p h => prop p ((near ⊥ 1 one_pos).mono fun i k => k.mono fun z k => h i _ _ k.1)⟩
  let μ : (uprod O.𝒱 fun _ => alg R Q C).Hom _ := (umap 𝒱 fun i => (T i).value).comp <| (umap 𝒱 fun i => act R Q C (P i).g).comp
    ⟨FieldUltraproduct.reindex (fun _ => (alg R Q C).k) t, SitedFieldEmbedding.ext fun _ _ _ => by simp⟩
  let ν := (umap 𝒱 fun i => (P i).β (T i)).comp μ
  have eq {ι : Type} [Finite ι] (X : O.I → (alg R Q C).k.Sub ι) [HasLim X] : ν.emb (ulim _ X) =
      ulim 𝒱 fun i => ((P i).β (T i)).emb ((T i).value.emb ((act R Q C (P i).g).emb (X (u i)))) := by
    have := HasLim.comp X u
    simp only [ν, μ, Coeff.Hom.comp_emb, SitedFieldEmbedding.comp_apply, umap_emb, FieldUltraproduct.reindex_ultralimit, SitedFieldEmbedding.uprod_ultralimit]
  obtain ⟨η, was, -⟩ := G.𝒦.reduce (x := A.spec) y (φ := G.φ) (η' := η') <| by
    rwa [show A.spec.comp y = A'.spec from Coeff.Spec.ext (Onto.ext A'.dense fun _ _ X => by simp [red, A.spec_red, A'.spec_red])]
  obtain ⟨k, ek, close⟩ := O.near (η := η) ((y.comp x).comp ν.spec) (fun _ _ _ _ f X => (had f (ν.emb X)).congr fun r => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have : Nonempty C.Test := (exists_test R Q C f ⊤ r one_pos).nonempty
    obtain ⟨s, h⟩ := (deep.mono fun y d => exists_test R Q C f (X y) r d).choice
    have := HasLim.comp X u
    rw [eq]
    refine eq_of_forall_dist_le fun ε e => le_of_tendsto ((Ranks.tendsto ..).dist ((Ranks.tendsto ..).comp t)) ?_
    filter_upwards [t.eventually h, near ({s ·}) ε e] with i h k
    rw [Function.comp, ← h.1, Sample.β_value]
    exact le_of_tendsto ((h.2 (Λ i).tendsto_legs (P i).heavy.tendsto _ _ (P i).unit_pos).dist tendsto_const_nhds)
      (k.mono fun _ k => k.2.2 _ (Finset.mem_singleton_self _))) fun N e _ _ k h => by
    refine G.𝒦.unique (G.𝒦.map e (k _ H _ A e a.near old rfl (good.mono fun _ => (·.old)) fun j => (h j).trans ((red _).trans (congrArg (A.red ·) ?_)))) was
    have := HasLim.outer (M := fun _ _ => L) (fun i => (P i).𝒳) fun p : I × ℕ × PrimePlace L => G.near.y j (O.n (u p.1)) (posn ((Λ p.1).σ p.2.1))
    refine .trans (congrArg _ ((eq _).trans (ultralimit_congr₄ (((O.big.comp t).eventually (G.eval_coeff C j)).mono fun i h => ?_))))
      (FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun i (z : ℕ × PrimePlace L) => G.near.y j (O.n (u i)) (posn ((Λ i).σ z.1)))
    dsimp only [Function.comp] at h
    rw [h.1, Sample.β_value, h.2, conj_eq C _ _ (SubField.uprod_ultralimit (.of_forall fun _ => G.near.mem _ _ _)), FieldUltraproduct.reindex_ultralimit]
  have ew : (y.comp (far.comp (μ.comp O.κ)).spec) = k.spec := by rw [← ek, far.spec_comp, ← ef]; rfl
  rw [← same was ew, Coeff.Hom.prim_comp, proj] at close
  have half := out _ H (fun p => (p.1, p.2.1)) A' (far.comp (umap 𝒱 fun i => (T i).j)) a.far c η' legs rfl (good.mono fun _ => (·.far)) (fun _ _ X Z _ h => by
    have := HasLim.outer (M := fun _ _ => L) (fun i => (Λ i).𝒰) Z; have := HasLim.comp Z fun p : I × ℕ × PrimePlace L => (p.1, p.2.1)
    have e : (umap 𝒱 fun i => (P i).β (T i)).comp (umap 𝒱 fun i => (T i).j) =
        (umap 𝒱 fun i => reindex R (Λ i).tendsto_legs (P i).heavy.tendsto).comp (umap 𝒱 fun i => (T i).incl.comp (T i).j) := by simp only [ultraproductMap_comp, Sample.β_comp]
    replace h := (FieldUltraproduct.iterate_flatten _).symm.trans ((congrArg _ h).trans (FieldUltraproduct.iterate_ultralimit (M := fun _ _ => L) Z))
    refine congr($(ef).point _).symm.trans (congrArg (A'.red ·) (.trans (congrArg _ (congr($(e).emb X).trans ((congrArg _ h).trans ?_)))
      (FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun i (z : ℕ × PrimePlace L) => Z (i, z.1))))
    simp) (tendsto_uiter (fun i => (P i).value) value) isNear
  rw [Coeff.Hom.prim_comp, proj] at half
  have e : (umap 𝒱 fun i => (T i).value).prim ((umap 𝒱 fun i => act R Q C (P i).g).prim ((O.pull t).prim O.X)) = (μ.comp O.κ).prim O.X := by
    simp only [μ, pull, Coeff.Hom.prim_comp]
  change (⟪(umap 𝒱 fun i => (T i).j).prim D, (umap 𝒱 fun i => (T i).value).prim _⟫ - _) ^ 2 + _ ≤ _
  grw [e, ← half, ← inner_sub_right, ← sq_abs, abs_real_inner_le_norm, LinearIsometry.norm_map, one, one_mul, norm_sub_sq_real, close, norm, LinearIsometry.norm_map]
  linarith

end Start
end RankTwoForms.Hybrid.EigenvalueCorrelation
