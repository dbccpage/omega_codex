import Gln.Results.AllFields.SatoTateIndependence.FrobeniusClasses

set_option autoImplicit false

noncomputable section

open Filter Function Topology
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter Over componentMapKernel proj exists_small t_same)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Lift (U)
open Joint (image toImage dense_toImage)
open Name (down)

variable {ι : Type} {Γ H H' : Cpt} {X Y : Sys ι Γ} {φ : X.Z →ₜ* H} {φ' : Y.Z →ₜ* H'}

theorem isOver {G : Cpt} [TotallyDisconnectedSpace Γ] (S : IsSys X) (t : X.Z →ₜ* G) (dn : DenseRange t) (δ : G →ₜ* Γ) (e : ∀ z, δ (t z) = X.γ z) : Over δ := by
  refine ⟨fun g => (S.onto g).elim fun z h => ⟨t z, (e z).trans h⟩, ?_⟩
  have e : (componentMapKernel δ : Set G) = connectedComponent 1 := by
    refine Set.Subset.antisymm (fun g hg => ?_) fun g hg => ?_
    · rw [connectedComponent_eq_iInter_isClopen]
      refine Set.mem_iInter.2 fun O => ?_
      obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one O.2.1 O.2.2
      let Q := G.quot V.toSubgroup V.toOpenSubgroup.isClosed
      have : Finite Q := Subgroup.quotient_finite_of_isOpen _ V.toOpenSubgroup.isOpen
      obtain ⟨d, r, inj⟩ := exists_small Q (V := {1}) ((isOpen_discrete _).mem_nhds rfl)
      let s : G →ₜ* U d := r.comp (proj V.toSubgroup)
      obtain ⟨a, ha⟩ := S.finite d (s.comp t) ((Set.finite_range r).subset fun _ ⟨z, h⟩ => ⟨_, h⟩)
      have : s g = a (δ g) := congrFun (dn.equalizer s.continuous (a.comp δ).continuous (funext fun z => (DFunLike.congr_fun ha z).trans (congrArg a (e z).symm))) g
      exact hV ((QuotientGroup.eq_one_iff g).1 (inj (this.trans ((congrArg a hg).trans (map_one a)))))
    · have := δ.continuous.image_connectedComponent_eq_singleton 1
      have k : δ g ∈ ({δ 1} : Set Γ) := this ▸ Set.mem_image_of_mem _ hg
      exact (Set.mem_singleton_iff.1 k).trans (map_one δ)
  rw [e]
  exact isConnected_connectedComponent

theorem faithful (g : Γ) (h : ∀ (d : ℕ) (a : Γ →ₜ* U d), a g = 1) : g = 1 := by
  by_contra ne
  obtain ⟨d, a, k⟩ := exists_small Γ (V := {g}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => ne (Eq.symm e))
  exact k (h d a) rfl

theorem Matched.prod (P : IsPair X Y) (M : Matched X Y φ φ') : Matched X Y (H := H.prod Γ) (H' := H'.prod Γ) (φ.prod X.γ) (φ'.prod Y.γ) := by
  obtain ⟨I, d, j, j', a, a', t⟩ := M
  refine ⟨I ⊕ (Σ n : ℕ, Γ →ₜ* U n), Sum.elim d Sigma.fst, Sum.rec (fun i => (j i).comp (.fst H Γ)) fun b => b.2.comp (.snd H Γ), Sum.rec (fun i => (j' i).comp (.fst H' Γ)) fun b => b.2.comp (.snd H' Γ),
    fun h e => Prod.ext (a _ fun i => e (.inl i)) (faithful _ fun n b => e (.inr ⟨n, b⟩)), fun h e => Prod.ext (a' _ fun i => e (.inl i)) (faithful _ fun n b => e (.inr ⟨n, b⟩)), ?_⟩
  rintro (i | b)
  exacts [t i, P.gal b.1 b.2]

theorem s_same (alike : St_alike) : St_same := fun ι Γ X Y H H' φ φ' gen P M => by
  have := gen.td
  let ψ : X.Z →ₜ* H.prod Γ := φ.prod X.γ
  let ψ' : Y.Z →ₜ* H'.prod Γ := φ'.prod Y.γ
  refine t_same ι (img ψ) (img ψ') Γ _ _ _ _ gen (isOver (G := img ψ) P.left (toImage ψ) (dense_toImage ψ) _ fun _ => rfl) (isOver (G := img ψ') P.right (toImage ψ') (dense_toImage ψ') _ fun _ => rfl)
    (alike ι Γ X Y _ _ ψ ψ' P (M.prod P)).1 ?_
  rintro _ ⟨d, a, rfl⟩
  exact HasSameFrobeniusEigenvalues.frobenius_classes_agree (φ := ψ) (φ' := ψ') (r := a.comp (down _)) (r' := a.comp (down _)) (P.gal d a)

end SectionsAndComplements.Close.Gr.Two
