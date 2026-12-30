import Gln.Results.AllFields.Constituents.JacobsonDensityFactor
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix
open scoped Classical TensorProduct

noncomputable section
namespace SectionsAndComplements.Close.Gs.Factor
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL (Cusp finitePlaceEmbeddingGL StandardMaximalCompactAdelic)
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK Pl)
open InducedModule InducedModule.Fsp

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

def Zero {n : ℕ} (v : Pl K) (f : Fa K n) : Prop := ∀ g, finitePlaceProjection v g = 1 → f g = 0

def VanishingPreservingMaps (π : ∀ i, Cusp K (Fin (m i))) (h : ∀ i, 0 < m i) (v : Pl K) : Set (localInducedModule π h v →ₗ[ℂ] globalInducedModule π) :=
  {α | (∀ g F F', F'.1 = rt g F.1 → (α F').1 = rt (finitePlaceEmbeddingGL v g) (α F).1) ∧ ∀ F, F.1 1 = 0 → Zero v (α F).1}

variable {π : ∀ i, Cusp K (Fin (m i))} {h : ∀ i, 0 < m i} {v : Pl K}

theorem exists_form {α} (a : α ∈ VanishingPreservingMaps π h v) {g} (e : finitePlaceProjection v g = 1) :
    ∃ Q : LocalTensorSpace π h v →ₗ[ℂ] ℂ, ∀ F b, (α F).1 (g * finitePlaceEmbeddingGL v b) = Q (F.1 b) := by
  obtain ⟨Q, hQ⟩ := LocalHarmonicAnalysis.Jac.exists_fac ((LinearMap.proj 1 : (_ → LocalTensorSpace π h v) →ₗ[ℂ] LocalTensorSpace π h v) ∘ₗ (localInducedModule π h v).subtype)
    ((LinearMap.proj g : Fa K _ →ₗ[ℂ] ℂ) ∘ₗ (globalInducedModule π).subtype ∘ₗ α) fun F z => a.2 F (LinearMap.mem_ker.1 z) g e
  refine ⟨Q, fun F b => ?_⟩
  have e1 := congrFun (a.1 b F ⟨rt b F.1, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ b F.1 F.2⟩ rfl) g
  have e2 : Q (F.1 (1 * b)) = (α _).1 g := hQ ⟨rt b F.1, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ b F.1 F.2⟩
  rw [one_mul] at e2
  exact (e2.trans e1).symm

theorem local_sum {κ : Type} (s : Finset κ) (Q : κ → LocalTensorSpace π h v →ₗ[ℂ] ℂ) (F : κ → localInducedModule π h v) (t : Module.End ℂ (localInducedModule π h v))
    (z : ∀ b, ∑ a ∈ s, Q a ((F a).1 b) = 0) (b) : ∑ a ∈ s, Q a ((t (F a)).1 b) = 0 := by
  have good := fun i => (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1
  have key : ∀ y, ∑ a ∈ s, Q a y • F a = 0 := fun y => Subtype.ext (funext fun c => by
    have := sum_smul_tensor_eq_zero (localBlockRepresentation π h v) (fun i => (good i).2) (fun i T hT => by
      obtain ⟨c, hc⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur (good i).1 (good i).2 T fun g => LinearMap.ext (hT g)
      exact ⟨c, fun x => LinearMap.congr_fun hc x⟩) s Q (fun a => (F a).1 c) (fun l => by
      have L := (grp K r m).1 _ l
      let p : par h (AdelicSymplecticBasics.Fv K v) := ⟨leviBlockDiagonalHom l, exists_inParabolic_of_levi h L⟩
      have e : lev h p = l := levi_uniq (lev_spec h p) L
      have := z (p * c)
      rw [Finset.sum_congr rfl fun a _ => congrArg (Q a) (((mem_localInduced_iff_smooth_and_equivariant π h v).1 (F a).2).2 p c)] at this
      simp only [parabolicActionLocalTensor_apply, e, map_smul, ← Finset.smul_sum] at this
      exact (smul_eq_zero.1 this).resolve_left ((grp K r m).2.2.1 _ 1).2.2) y
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; exact this)
  refine contract s Q _ fun y => ?_
  have := congrFun (congrArg Subtype.val (congrArg t (key y))) b
  simp only [map_sum, map_smul, map_zero, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
  exact this

theorem point (t : Module.End ℂ (localInducedModule π h v)) (s : Finset (VanishingPreservingMaps π h v)) (F : VanishingPreservingMaps π h v → localInducedModule π h v) {g} (e : finitePlaceProjection v g = 1)
    (z : ∀ b, (∑ α ∈ s, α.1 (F α)).1 (g * finitePlaceEmbeddingGL v b) = 0) (b) : (∑ α ∈ s, α.1 (t (F α))).1 (g * finitePlaceEmbeddingGL v b) = 0 := by
  choose Q hQ using fun α : VanishingPreservingMaps π h v => exists_form α.2 e
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hQ] at z ⊢
  exact local_sum s Q F t z b

theorem split {n : ℕ} (v : Pl K) (g : GK K n) : g * (finitePlaceEmbeddingGL v (finitePlaceProjection v g))⁻¹ * finitePlaceEmbeddingGL v (finitePlaceProjection v g) = g := inv_mul_cancel_right _ _

theorem piece {Q} (hQ : KeF π v Q) {Ψ} (hΨ : Ψ ∈ lifts (rhoP π h v) (Tms π h v)) :
    ∃ f ∈ Submodule.span ℂ {φ | ∃ α ∈ VanishingPreservingMaps π h v, ∃ F, φ = α F}, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f.1) = Q k (Ψ (finitePlaceProjection v k)) := by
  have hP := (placeStructure_holds K).2 v
  induction hΨ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, F, f1, f2, rfl⟩ := hx
    obtain ⟨α, a1, a2⟩ := exMap grp finC hP ind0 gExt hQ hT
    have hm := (mem_localInduced_iff_smooth_and_equivariant π h v).2 ⟨f1, f2⟩
    refine ⟨_, Submodule.subset_span ⟨α.restrict fun F hF => (a1 F hF).1, ⟨fun g F F' e => ?_, fun F z g e => ?_⟩, ⟨F, hm⟩, rfl⟩, a2 F hm⟩
    · exact (congrArg α e).trans ((a1 F.1 F.2).2 g)
    · obtain ⟨p, y, k, hk, l, rfl⟩ := (grp K r m).2.2.2.2.2.2.2.2.2.1 g
      let q : par h (AdelicSymplecticBasics.Fv K v) := ⟨finitePlaceProjection v p, exists_inParabolic_of_levi h (hP.levR _ _ _ _ l)⟩
      have e1 : finitePlaceProjection v k = (q⁻¹).1 * 1 := by
        rw [mul_one]; rw [map_mul] at e; exact eq_inv_of_mul_eq_one_right e
      have e2 : F.1 (finitePlaceProjection v k) = 0 := by rw [e1, ((mem_localInduced_iff_smooth_and_equivariant π h v).1 F.2).2, z, map_zero]
      refine (((ind0 K r m h π).2.1 _ (a1 F.1 F.2).1 k hk).2.2 p y l).trans ?_
      rw [a2 _ F.2 k hk, e2, map_zero, map_zero, Pi.zero_apply, mul_zero]
  | zero => exact ⟨0, zero_mem _, fun k _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, b, c⟩ := hx
    obtain ⟨f', b', c'⟩ := hy
    exact ⟨f + f', add_mem b b', fun k hk => by
      rw [Submodule.coe_add, SymplecticTransfer.rightTranslate_add, map_add, c k hk, c' k hk, ← map_add]; rfl⟩
  | smul t x _ hx =>
    obtain ⟨f, b, c⟩ := hx
    exact ⟨t • f, Submodule.smul_mem _ _ b, fun k hk => by
      rw [Submodule.coe_smul, SymplecticTransfer.rightTranslate_smul, map_smul, c k hk, ← map_smul]; rfl⟩

theorem gen (f : globalInducedModule π) : Gen (VanishingPreservingMaps π h v) f := by
  have hP := (placeStructure_holds K).2 v
  obtain ⟨s, φ, Q, a, e⟩ := averagingAwayFromPlace₂ K r m h π _ _ _ _ hP f.1 f.2
  choose g g2 g3 using fun b => piece (a b).2 (psi_lift (h := h) grp hP ind0 (a b).1)
  have e1 : f.1 = ∑ b, (g b).1 := uniq h ind0 f.2 (Submodule.sum_mem _ fun b _ => (g b).2) fun k hk => by
    rw [e k hk, SymplecticTransfer.rightTranslate_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => (g3 b k hk).symm
  have e2 : f = ∑ b, g b := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum, e1])
  apply gen_of_span
  rw [e2]
  exact Submodule.sum_mem _ fun b _ => g2 b

theorem exists_H (π : ∀ i, Cusp K (Fin (m i))) (h : ∀ i, 0 < m i) (v : Pl K) :
    ∃ H : Module.End ℂ (localInducedModule π h v) →ₐ[ℂ] Module.End ℂ (globalInducedModule π), ∀ t, ∀ α ∈ VanishingPreservingMaps π h v, ∀ F, H t (α F) = α (t F) :=
  exists_alg _ gen fun t s F z => Subtype.ext (funext fun g => by
    rw [← split v g]
    exact point t s F (away ((placeStructure_holds K).2 v) g) (fun b => by rw [z]; rfl) _)

end SectionsAndComplements.Close.Gs.Factor
