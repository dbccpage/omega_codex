import Gln.Results.AllFields.SatoTateIndependence.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ImageClosureProjections
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups

set_option autoImplicit false

noncomputable section

open NumberField Filter Function
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt CentralIsogenyKernel G0)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)
open Joint (image family compact_image compact_unitary)

namespace Glue

def ev {I : Type} (n : I → ℕ) (i : I) : (∀ i, U (n i)) →ₜ* U (n i) := ⟨Pi.evalMonoidHom _ i, continuous_apply i⟩

theorem exists_sum {I : Type} (n : I → ℕ) (S : Finset I) : ∃ (N : ℕ) (j : (∀ i, U (n i)) →ₜ* U N), (∀ x, unitaryMatrixEigenvalues (j x) = ∑ i ∈ S, unitaryMatrixEigenvalues (x i)) ∧ ∀ x, j x = 1 → ∀ i ∈ S, x i = 1 := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, 1, fun x => Multiset.card_eq_zero.1 (Joint.eig_spec _).1, fun _ _ _ m => absurd m (Finset.notMem_empty _)⟩
  | cons a S m ih =>
    obtain ⟨N, j, e, k⟩ := ih
    obtain ⟨s, e', k'⟩ := Name.Fibre.exists_sum (n a) N
    exact ⟨_, s.comp ((ev n a).prod j), fun x => (e' _).trans ((congrArg _ (e x)).trans (Finset.sum_cons m (f := fun i => unitaryMatrixEigenvalues (x i))).symm),
      fun x q => (Finset.forall_mem_cons m _).2 ⟨congrArg Prod.fst (k' _ q), k x (congrArg Prod.snd (k' _ q))⟩⟩

theorem flat {K G : Cpt} (i : K →ₜ* G) (b : Bijective i) (h : CentralIsogenyKernel K = ⊥) : CentralIsogenyKernel G = ⊥ := by
  let e := i.continuous.homeoOfEquivCompactToT2 (f := .ofBijective i b)
  have c := e.image_connectedComponentIn (Set.mem_univ 1)
  rw [connectedComponentIn_univ, Set.image_univ_of_surjective e.surjective, connectedComponentIn_univ, show e 1 = 1 from map_one i] at c
  refine eq_bot_iff.2 (b.2.forall.2 fun x m => ?_)
  have : x = 1 := h.le ((GeneralLinearForms.Unique.IsoP.flat_iff i b.1 (SetLike.coe_injective c) x).2 m)
  exact this ▸ map_one i

theorem flat_image {D : Datum} {k : Fld} {H H' : Cpt} (φ : Grp D k →ₜ* H) (j : H →ₜ* H') (inj : Injective j) (h : CentralIsogenyKernel (image φ) = ⊥) : CentralIsogenyKernel (image (j.comp φ)) = ⊥ := by
  have e : (image φ).map j.toMonoidHom = image (j.comp φ) := (GeneralLinearForms.Unique.IsoP.map_cl j _).trans (congrArg _ (MonoidHom.map_range _ _))
  exact flat (K := H.sub _ (Subgroup.isClosed_topologicalClosure _)) (G := H'.sub _ (Subgroup.isClosed_topologicalClosure _))
    ⟨(j.toMonoidHom.comp (image φ).subtype).codRestrict (image (j.comp φ)) fun x => e.le ⟨x, x.2, rfl⟩, (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
    ⟨fun _ _ q => Subtype.ext (inj (congrArg Subtype.val q)), fun y => (e.ge y.2).elim fun x m => ⟨⟨x, m.1⟩, Subtype.ext m.2⟩⟩ h

end Glue
open Glue

theorem twoGroups_of (gen : St_generic) (sy : St_system) (wo : ExistsCompactGroupOverGalois) (ri : St_rigid) (ag : St_agree) (F : Type) [Field F] [NumberField F] : TwoGroups F := by
  intro D D' l l' k k' _ _ σ σ' θ θ' t t'
  obtain ⟨_, _, _, generic, along⟩ := gen F
  obtain ⟨D₀, l₀, w⟩ := wo
  obtain ⟨G, p, sp, ab⟩ := w k
  obtain ⟨γ, a⟩ := along D k σ θ t
  obtain ⟨γ', a'⟩ := along D' k' σ' θ' t'
  obtain ⟨γ₀, a₀⟩ := along D₀ k σ θ t
  have tw := (sy F D D' k k' σ σ' θ θ' γ γ' l l' a a').2
  have conj (d ρ ρ') := ri _ _ (sys σ γ₀) (sys σ γ) (sys σ' γ') G p d ρ ρ' generic (sy F D₀ D k k σ σ θ θ γ₀ γ l₀ l a₀ a).1 (sy F D₀ D' k k' σ σ' θ θ' γ₀ γ' l₀ l' a₀ a').1 sp ab
  have A := ag F D D' k k' σ σ' θ θ' γ γ' l l' a a'
  have := compact_unitary
  have := Name.secondU
  refine ⟨fun n ψ ρ ρ' h h' => ?_, fun I _ n ψ ρ ρ' h => ?_⟩
  · have c := (tw n ψ ρ ρ' h).1 h'
    obtain ⟨L, q, q', e, x⟩ := A ⟨U n⟩ Unit (fun _ => n) (fun _ => .id _) ρ ρ' ⟨fun _ _ q => congrFun q (), fun y => ⟨y (), rfl⟩⟩ fun _ => c
    exact ⟨L, q, q', e, x.1, x.2, x.3, x.4, x.5, fun r => x.6 ⟨n, .id _, injective_id, conj n ρ ρ' c r⟩⟩
  · have c (i) := (tw _ _ _ _ (h i).1).1 (h i).2
    obtain ⟨L, q, q', e, x⟩ := A ⟨∀ i, U (n i)⟩ I n (ev n) (family ρ) (family ρ') bijective_id c
    obtain ⟨N, j, ej, kj⟩ := exists_sum n Finset.univ
    have inj : Injective j := (injective_iff_map_eq_one j).2 fun y m => funext fun i => kj y m i (Finset.mem_univ i)
    exact ⟨L, q, q', e, x.1, x.2, x.3, x.4, x.5, fun r => x.6 ⟨N, j, inj, conj N _ _ ((eventually_all.2 c).mono fun v m u u' f f' =>
      (ej _).trans ((Finset.sum_congr rfl fun i _ => m i u u' f f').trans (ej _).symm)) (.inl (flat_image (H := ⟨∀ i, U (n i)⟩) (H' := ⟨U N⟩) _ j inj r))⟩⟩

end SectionsAndComplements.Close.Gr.Two
