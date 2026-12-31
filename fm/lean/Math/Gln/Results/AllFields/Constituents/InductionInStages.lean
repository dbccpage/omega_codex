import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.GenericEmbedding
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.LanglandsExternalTensorProducts

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace SectionsAndComplements.Close.Gs.ZelevinskyInduction
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl BlockInducedRepresentation)
open InducedModule.Lang (TensorLinearForms Dd_tprod_eq_prod Dd_map_eq_Dd_comp slice)

theorem tensor_sep {ι : Type} [Fintype ι] [DecidableEq ι] {Y Z A : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] (q : ∀ i, A i → Y i →ₗ[ℂ] Z i) (h : ∀ i y, (∀ a, q i a y = 0) → y = 0)
    {y : ⨂[ℂ] i, Y i} (hy : ∀ a : ∀ i, A i, map (fun i => q i (a i)) y = 0) : y = 0 := by
  have key : ∀ (s : Finset ι) (l : ∀ i, Y i →ₗ[ℂ] ℂ), (∀ i ∉ s, ∃ a μ, l i = μ ∘ₗ q i a) → TensorLinearForms l y = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro l hl
      choose a μ e using fun i => hl i (by simp)
      rw [funext e, ← Dd_map_eq_Dd_comp, hy, map_zero]
    | insert k s _ ih =>
      intro l hl
      obtain ⟨x, hx⟩ := slice l k y
      have : x = 0 := h k x fun a => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ =>
        (hx (μ ∘ₗ q k a)).symm.trans (ih _ fun i hi => by
          by_cases e : i = k
          · subst e; exact ⟨a, μ, by simp⟩
          · rw [Function.update_of_ne e]; exact hl i (by simp [e, hi]))
      rw [← Function.update_eq_self k l, hx, this, map_zero]
  let b := fun i => Module.Basis.ofVectorSpace ℂ (Y i)
  have co : ∀ (z : ⨂[ℂ] i, Y i) p, (Basis.piTensorProduct b).repr z p = TensorLinearForms (fun j => (b j).coord (p j)) z := fun z p => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x => simp [Dd_tprod_eq_prod]
    | add x y hx hy => simp [hx, hy]
  exact (Basis.piTensorProduct b).repr.injective (Finsupp.ext fun p => by rw [co, key .univ _ (by simp)]; simp)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {π α : ∀ i, Rp (GLv (β.B i) v)}
  {ρ : Rp (GLv (Fin n) v)}

theorem tensor_smooth (h : ∀ i, Smooth (π i).π) : Smooth (tensorBlockRep π) := smooth_iff.2 fun y => by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    have : ∀ᶠ l in nhds (1 : ∀ i, GLv (β.B i) v), ∀ i, (π i).π (l i) (x i) = x i := eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (1 : ∀ i, GLv (β.B i) v)).eventually (p := fun g => (π i).π g (x i) = x i) (smooth_iff.1 (h i) (x i))
    filter_upwards [this] with l hl
    simp [tensorBlockRep_apply, hl]
  | add a b ha hb => filter_upwards [ha, hb] with g a b; rw [map_add, a, b]

theorem tensor_subQ (h : ∀ i, SubQ (π i).π (α i).π) : SubQ (tensorBlockRep π) (tensorBlockRep α) := by
  choose A T hA hT e using h
  refine ⟨.span ℂ (tprod ℂ '' {x | ∀ i, x i ∈ A i}), map T, fun l _ hx => Submodule.span_le (p := .comap (tensorBlockRep π l) (.span ℂ _)).2 ?_ hx,
    eq_top_iff.2 fun y hy => ?_, fun l _ hx => Submodule.span_le (p := LinearMap.eqLocus (map T ∘ₗ tensorBlockRep π l) (tensorBlockRep α l ∘ₗ map T)).2 ?_ hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨_, fun i => hA i (l i) _ (hx i), (map_tprod _ _).symm⟩
  · clear hy
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c y =>
      choose x hx ex using fun i => (hT i).ge (Submodule.mem_top (x := y i))
      exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, by simp [ex]⟩
    | add a b ha hb => exact add_mem ha hb
  · rintro _ ⟨x, hx, rfl⟩
    simp [tensorBlockRep_apply, fun i => e i (l i) _ (hx i)]

theorem induced_iff₂ : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ ↔ SubQ (leviInducedRepresentation β.levi ((glD v _).U (mu β)) (nT π)) ρ.π := by
  rw [← ind_eq]; exact sq_iff _

theorem ind_mono {W : Type} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (∀ i, GLv (β.B i) v) W} (hs : Smooth (tensorBlockRep π))
    (s : SubQ (nT π) τ) (t : SubQ (leviInducedRepresentation β.levi ((glD v _).U (mu β)) τ) ρ.π) : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ :=
  have : SecondCountableTopology (GLv (Fin n) v) := SymplecticTransfer.glSecondCountable
  induced_iff₂.2 (((lv (v := v) β).subquotient_leviInducedRepresentation (smooth_nS hs : Smooth (nT π)) s).trans t)

variable {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} {σ : ∀ i j, Rp (GLv ((β' i).B j) v)}

theorem refine_subQ (R : Ref e β' γ o f) (h : ∀ i, AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (α i)))
    (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β α 0) ρ) : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace γ (fl f σ) 0) ρ := by
  let I : ∀ i, Rp (GLv (β.B i) v) := fun i => ⟨ParabolicInducedSpace (β' i) (σ i) 0, (BlockInducedRepresentation (σ i)).comp (rx (e i).toEquiv.symm)⟩
  have s0 : ∀ i, SubQ (I i).π (α i).π := fun i =>
    let ⟨A, T, a, b, c⟩ := (sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (h i)
    ⟨A, T, fun g => a _, b, fun g x hx => (c (rx (e i).toEquiv.symm g) x hx).trans (by rw [reidx_pi, rx_rx_symm]; rfl)⟩
  have s1 : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β I 0) ρ :=
    ind_mono (tensor_smooth fun i => smooth_comp (π := BlockInducedRepresentation (σ i)) smooth_induced_rep _ (continuous_reindexGL₇ _)) ((tensor_subQ s0).tw _) (induced_iff₂.1 s)
  refine EmbedsEquivariantly₂.subquotient_mono ?_ s1
  obtain ⟨N, hN⟩ := R.nest σ
  let ev : ∀ i, GLv (Fin (m i)) v → (I i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y := fun i g => LinearMap.proj g ∘ₗ (ParabolicInducedSpace (β' i) (σ i) 0).subtype
  have k : ∀ M y, map (fun i => ev i 1) (act β I 0 M y) =
      (∏ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i) • map (fun i => ev i (rx (e i).toEquiv.symm (M i))) y := fun M y => by
    rw [act, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp only [Pi.zero_apply, zero_add]
    congr 3; funext i; ext y
    exact congrArg y.1 (one_mul _)
  refine ⟨(N.toLinearMap ∘ₗ map fun i => ev i 1).compLeft _, fun φ hφ => mem_I.2 ⟨(mem_I.1 hφ).1.comp (N.toLinearMap ∘ₗ map fun i => ev i 1), fun l p g hp => ?_⟩,
    fun φ hφ z => funext fun g => tensor_sep ev (fun i y hy => Subtype.ext (funext hy)) fun a => ?_, fun _ _ => rfl⟩
  · obtain ⟨M, L, hM, hL⟩ := R.blk hp
    show N (map _ (φ (p * g))) = act γ (fl f σ) 0 l (N (map _ (φ g)))
    rw [(mem_I.1 hφ).2 M p g hM, k, ← hN p l M L hp hM hL, AutomorphicRepresentationsGL.Lc.map_smul', LinearMap.smul_apply, ← LinearMap.comp_apply (map _),
      ← PiTensorProduct.map_comp]
    congr 4; funext i; ext y
    exact (congrArg y.1 (mul_one _).symm).trans ((mem_I.1 y.2).2 _ _ 1 (hL i))
  · have : N (map (fun i => ev i 1) (φ (β.levi (fun i => rx (e i).toEquiv (a i)) * g))) = 0 := congrFun z _
    rw [N.map_eq_zero_iff, (mem_I.1 hφ).2 _ _ g (Blocks.hasLeviComponent_levi _), k] at this
    have := (smul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ e => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1)
    simpa only [fun i => show rx (e i).toEquiv.symm (rx (e i).toEquiv (a i)) = a i from rx_rx_symm (e i).toEquiv.symm _] using this

end SectionsAndComplements.Close.Gs.ZelevinskyInduction
