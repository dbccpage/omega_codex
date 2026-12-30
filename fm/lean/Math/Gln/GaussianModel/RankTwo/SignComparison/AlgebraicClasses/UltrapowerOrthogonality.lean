import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.LosTheorem.Main

noncomputable section
namespace RankTwoForms.Same.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Hybrid.EigenvalueCorrelation LosTheorem Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I : Type} (𝒰 : Ultrafilter I) {E M : Coeff S}

variable (M) in
@[simps] def diag : M.Hom (uprod 𝒰 fun _ => M) := ⟨.ulim 𝒰 fun _ => .id _, SitedFieldEmbedding.ext fun _ _ _ => by simp⟩

variable [Unbounded (𝒰 : Filter I)]

theorem diag_mem {Z} (z : M.surf.Fixed (sys ⊤ Z)) :
    ((diag 𝒰 M).prim (M.surf.cls (sys ⊤ Z)).2, fun _ => (M.surf.cls (sys ⊤ Z)).2) ∈ pairs 𝒰 fun _ => M := by
  have u := (diag 𝒰 M).ground.change
  have ⟨x, e⟩ : (uprod 𝒰 fun _ => M).surf.Fixed (sys ⊤ (Fun.map (diag 𝒰 M).emb Z)) ∧
      u.cl (M.surf.cls (sys ⊤ Z)) = (uprod 𝒰 fun _ => M).surf.cls (sys ⊤ (Fun.map (diag 𝒰 M).emb Z)) := by
    simpa [Sys.map_sys] using And.intro (u.fixed z) (u.cl_cls z)
  have tilt : (family 𝒰 fun _ => M.surf).tilt (Varieties.quot fun _ => Z) = M.surf.V.family.tilt fun _ => sys ⊤ Z :=
    funext₂ fun j Λ => (tendsto_const_nhds (x := (M.surf.V.height j).tilt (sys ⊤ Z) (Λ * 1) / 1) (f := 𝒰.toFilter)).limUnder_eq.trans
      (tendsto_const_nhds (f := (hyperfilter ℕ).toFilter)).limUnder_eq.symm
  have deg : (family 𝒰 fun _ => M.surf).deg (Varieties.quot fun _ => Z) = M.surf.V.family.deg fun _ => sys ⊤ Z := by
    unfold Varieties.deg; rw [tilt]
  refine ⟨fun _ => Z, _, ⟨x, inferInstance, ?_, ⟨⟨.of_forall fun _ => z.over.exists.choose_spec, tilt ▸ z.bdd⟩, .of_forall fun _ => z, fun j => ?_⟩,
    deg.trans ((funext z.cls_fst).symm.trans (congrArg Prod.fst e))⟩, Prod.ext (congrArg Prod.snd e) rfl⟩
  · simpa using (terms 𝒰 fun _ => M).map (σ := fun _ => .id _) (S.surf.isChange M.f) (fun _ => rfl) (fixed_sys.1 z).2.1
  · rw [deg]; exact tendsto_const_nhds.congr fun _ => (div_one _).symm

theorem near_diag (η) : Near 𝒰 (pairs 𝒰 fun _ => M) ((diag 𝒰 M).prim η) fun _ => η := fun ε p => by
  have : η ∈ ((Submodule.span ℝ (pairs 𝒰 fun _ => M)).comap ((diag 𝒰 M).prim.toLinearMap.prod (.pi fun _ => .id))).topologicalClosure := by
    induction η using Prim.induction with
    | closed => exact isClosed_closure
    | add _ _ a b => exact add_mem a b
    | smul t _ a => exact Submodule.smul_mem _ t a
    | of X =>
      by_cases x : M.surf.Fixed X
      swap
      · rw [cls_of_not x]; exact zero_mem _
      obtain ⟨N, Y, rfl⟩ := X.exists_rep
      obtain ⟨n, y, p, -⟩ := fixed_sys.1 x
      rw [← Submodule.smul_mem_iff _ p.ne', ← Prod.smul_snd, ← poles_kernel n y, poles_eq_chern]
      refine Submodule.smul_mem _ _ ?_
      by_cases z : M.surf.Fixed (sys ⊤ (N ⊓ Y))
      · exact subset_closure (Submodule.subset_span (diag_mem 𝒰 z))
      · rw [cls_of_not z]; exact zero_mem _
  obtain ⟨ν, m, d⟩ := Metric.mem_closure_iff.1 this ε p
  exact ⟨_, m, ((diag 𝒰 M).prim.dist_map ..).trans_lt d, .of_forall fun _ => d⟩

theorem inner_diag {e : E.Hom M} {η} (h : ∀ ν, ⟪e.prim ν, η⟫ = 0) (X) : ⟪(umap 𝒰 fun _ => e).prim X, (diag 𝒰 M).prim η⟫ = 0 := by
  have one {A : Coeff S} (V) : A.id.prim V = V := IsChange.prim_id ..
  have id : (umap 𝒰 fun _ => M.id) = Coeff.id _ := Coeff.Hom.ext (SitedFieldEmbedding.ext_ultralimit fun _ _ _ _ => by simp)
  obtain ⟨x, le, near⟩ := exists_near (dense_pairs 𝒰 fun _ => E) (fun _ => tendsto_norm) X
  refine tendsto_nhds_unique (l := 𝒰.toFilter) ?_ (tendsto_const_nhds.congr fun i => (h (x i)).symm)
  simpa only [id, one] using (near_diag 𝒰 η).tendsto (.of_forall fun i => (e.prim.norm_map ..).trans_le (le i)) fun _ b =>
    near.tendsto (((tendsto_norm (Submodule.subset_span b)).eventually_le_const (lt_add_one _)).mono fun _ => (LinearIsometry.norm_map ..).trans_le)
      fun _ a => tendsto_pairs (fun _ => e) (fun _ => M.id) a b

end RankTwoForms.Same.Fixed
