import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.Constituents.LocalToGlobalMapsFactor

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gs
namespace Factor
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL (Cusp finitePlaceEmbeddingGL StandardMaximalCompactAdelic lieDerivativeAlong)
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK Pl)
open InducedModule InducedModule.Fsp

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))} {h : ∀ i, 0 < m i} {v : Pl K}
  {H : Module.End ℂ (localInducedModule π h v) →ₐ[ℂ] Module.End ℂ (globalInducedModule π)} (hH : ∀ t, ∀ α ∈ VanishingPreservingMaps π h v, ∀ F, H t (α F) = α (t F))
include hH

theorem comm (D : Module.End ℂ (globalInducedModule π)) (c : ∀ g f f', f'.1 = rt (finitePlaceEmbeddingGL v g) f.1 → (D f').1 = rt (finitePlaceEmbeddingGL v g) (D f).1)
    (z : ∀ f, Zero v f.1 → Zero v (D f).1) (t) : Commute (H t) D := ext_gen (gen (h := h) (v := v)) fun α a F =>
  (hH t (D ∘ₗ α) ⟨fun g F F' e => c g _ _ (a.1 g F F' e), fun F e => z _ (a.2 F e)⟩ F).trans (congrArg D (hH t α a F).symm)

theorem comm_rightTranslation {x : GK K (∑ i, m i)} (e : finitePlaceProjection v x = 1) (s : ∀ f ∈ globalInducedModule π, rt x f ∈ globalInducedModule π) (t) (f f' : globalInducedModule π)
    (e' : f'.1 = rt x f.1) : (H t f').1 = rt x (H t f).1 := by
  let D : Module.End ℂ (globalInducedModule π) := (SymplecticTransfer.rtL x).restrict s
  obtain rfl : f' = D f := Subtype.ext e'
  refine congrArg Subtype.val (LinearMap.congr_fun (comm hH D (fun g f f' e' => ?_) (fun f z g e' => ?_) t) f)
  · show rt x f'.1 = rt _ (rt x f.1)
    rw [e', SymplecticTransfer.rightTranslate_rightTranslate, SymplecticTransfer.rightTranslate_rightTranslate, ((placeStructure_holds K).2 v).commuteOfEqOne₂ _ g x e]
  · exact z (g * x) (by rw [map_mul, e, e', one_mul])

theorem comm_lie {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin (∑ i, m i)) 𝕜 →* GK K (∑ i, m i)} (e : ∀ x, finitePlaceProjection v (j x) = 1) (X)
    (s : ∀ f ∈ globalInducedModule π, lieDerivativeAlong j X f ∈ globalInducedModule π)
    (d : ∀ f ∈ globalInducedModule π, ∀ g, HasDerivAt (fun t : ℝ => f (g * j (AutomorphicRepresentationsGL.matrixExpGL X t))) (lieDerivativeAlong j X f g) 0) (t) (f f' : globalInducedModule π)
    (e' : f'.1 = lieDerivativeAlong j X f.1) : (H t f').1 = lieDerivativeAlong j X (H t f).1 := by
  let D : Module.End ℂ (globalInducedModule π) :=
    { toFun := fun f => ⟨lieDerivativeAlong j X f.1, s _ f.2⟩
      map_add' := fun a b => Subtype.ext (funext fun g => (d _ (a + b).2 g).unique ((d _ a.2 g).add (d _ b.2 g)))
      map_smul' := fun c a => Subtype.ext (funext fun g => (d _ (c • a).2 g).unique ((d _ a.2 g).const_mul c)) }
  obtain rfl : f' = D f := Subtype.ext e'
  refine congrArg Subtype.val (LinearMap.congr_fun (comm hH D (fun g f f' e' => ?_) (fun f z g e' => ?_) t) f)
  · funext y
    refine congrArg (deriv · (0 : ℝ)) (funext fun u => ?_)
    rw [e', SymplecticTransfer.rightTranslate_apply₂, mul_assoc, mul_assoc, ((placeStructure_holds K).2 v).commuteOfEqOne₂ _ g _ (e _)]
  · refine (congrArg (deriv · (0 : ℝ)) (funext fun u => ?_)).trans (deriv_const 0 0)
    exact z _ (by rw [map_mul, e, e', one_mul])

theorem keeps {w} (ne : w ≠ v) (t) (f : globalInducedModule π) (z : Zero w f.1) : Zero w (H t f).1 := fun g e => by
  have J : ∀ b, finitePlaceProjection w (finitePlaceEmbeddingGL v b : GK K (∑ i, m i)) = 1 := fun b => AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ ne b
  obtain ⟨s, F, rfl⟩ := gen (h := h) (v := v) f
  rw [map_sum, Finset.sum_congr (s₁ := s) rfl fun α _ => hH t α.1 α.2 (F α), ← split v g]
  exact point t s F (away ((placeStructure_holds K).2 v) g) (fun b => z _ (by rw [map_mul, map_mul, map_inv, J, J, e]; simp)) _

end Factor
open Factor

theorem st_factor : St_factor := fun K _ _ r m h π => by
  choose H hH using exists_H π h
  have S := InducedModule.indSt K r m h π
  have d := fun f (a : f ∈ InducedModule.globalInducedModule π) => ((InducedModule.finC K _).2.2.1 f (((InducedModule.ind0 K r m h π).1 f).1 a).1).2.2.2.2.2
  have one : ∀ v k, InducedModule.finitePlaceProjection v ((k, 1) : RamanujanSelberg.GK K (∑ i, m i)) = 1 := fun v k => map_one (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v))
  refine ⟨H, fun v g t e f => ?_, fun v t f f' => ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k hk => ?_, fun g e => ?_⟩,
    fun v w s t ne => ?_, fun v f => ?_⟩
  · refine LinearMap.congr_fun (ext_gen (gen (h := h) (v := v)) (A := (InducedModule.globalInducedModule π).subtype ∘ₗ H v t)
      (B := SymplecticTransfer.rtL (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) ∘ₗ (InducedModule.globalInducedModule π).subtype) fun α a F => ?_) f
    exact (congrArg Subtype.val (hH v t α a F)).trans (a.1 g F _ (e F))
  · exact comm_lie (hH v) (fun _ => one v _) X (fun f a => (S f a).1.1 w X) (fun f a => ((d f a).1 w X).2) t f f'
  · exact comm_lie (hH v) (fun _ => one v _) X (fun f a => ((S f a).1.2 w).1 X) (fun f a => (((d f a).2 w).1 X).2) t f f'
  · exact comm_lie (hH v) (fun _ => one v _) X (fun f a => ((S f a).1.2 w).2 X) (fun f a => (((d f a).2 w).2 X).2) t f f'
  · exact comm_rightTranslation (hH v) (one v k) (fun f a => (S f a).2.1 k hk) t f f'
  · exact comm_rightTranslation (hH v) e (fun f a => (S f a).2.2 g) t f f'
  · exact comm (hH v) _ (fun g => comm_rightTranslation (hH w) (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ ne.symm g) (fun f a => (S f a).2.2 _) t) (keeps (hH w) ne t) s
  · obtain ⟨s, F, rfl⟩ := gen (h := h) (v := v) f
    obtain ⟨t, a, b⟩ := fix_finite (s.finite_toSet.image F)
    refine ⟨t, a, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun α m => by rw [hH v t α.1 α.2, b _ ⟨α, m, rfl⟩]

end SectionsAndComplements.Close.Gs
