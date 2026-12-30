import Gln.Results.AllFields.LanglandsGroupUniqueness.Steps
import Gln.Results.AllFields.SatoTateIndependence.EqualCharacters
import Gln.Results.AllFields.SatoTateIndependence.ImagesOverGalois
import Gln.Results.AllFields.SatoTateIndependence.RigidImages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Main

set_option autoImplicit false

noncomputable section

open Filter Function Topology
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter SameFrobeniusEigenvalues Gives Alike Same Generic Cheb Rel CentralIsogenyKernel componentMapKernel incl desc proj isCh_tr_rep t_same t_s t_cut t_flat t_iso t_centre)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Lift (U)
open Joint (image toImage dense_toImage family)
open Name (down)

variable {ι : Type} {Γ G G' : Cpt} {X Y : Sys ι Γ} {t : X.Z →ₜ* G} {t' : Y.Z →ₜ* G'}

variable (X t) in
def IsFrobeniusClass (v : ι) (x : G) : Prop := ∃ z, X.Fr v z ∧ IsConj (t z) x

theorem HasSameFrobeniusEigenvalues.cl {d : ℕ} {r : G →ₜ* U d} {r' : G' →ₜ* U d} (h : HasSameFrobeniusEigenvalues X Y (r.comp t) (r'.comp t')) : SameFrobeniusEigenvalues (IsFrobeniusClass X t) (IsFrobeniusClass Y t') (tr r) (tr r') :=
  h.mono fun _ e _ _ ⟨z, f, c⟩ ⟨z', f', c'⟩ k =>
    (Name.Norm.tr_pow r c k).trans ((congrArg (fun m : Multiset ℂ => (m.map (· ^ k)).sum) (e z z' f f')).trans (Name.Norm.tr_pow r' c' k).symm)

theorem gives_cl (S : IsSys X) (dn : DenseRange t) (h : ∀ d (r : G →ₜ* U d), ∃ r' : G' →ₜ* U d, HasSameFrobeniusEigenvalues X Y (r.comp t) (r'.comp t')) : Gives (IsFrobeniusClass X t) (IsFrobeniusClass Y t') := by
  refine ⟨⟨.of_forall fun v => (S.ex v).elim fun z f => ⟨_, z, f, IsConj.refl _⟩, fun O o ne => ?_⟩, fun _ ⟨d, r, e⟩ => (h d r).elim fun r' w => ⟨tr r', isCh_tr_rep r', e ▸ w.cl⟩⟩
  obtain ⟨z, m⟩ := dn.exists_mem_open o ne
  exact ((cheb S t).2 _ (o.preimage continuous_subtype_val) ⟨toImage t z, m⟩).mono fun v ⟨u, m, z, f, c⟩ => ⟨u.1, m, z, f, (image t).subtype.map_isConj c⟩

theorem same_cl (gen : Generic Γ) (P : IsPair X Y) (dn : DenseRange t) (dn' : DenseRange t') {δ : G →ₜ* Γ} {δ' : G' →ₜ* Γ} (e : ∀ z, δ (t z) = X.γ z) (e' : ∀ z, δ' (t' z) = Y.γ z)
    (al : Alike (IsFrobeniusClass X t) (IsFrobeniusClass Y t')) : Same (IsFrobeniusClass X t) (IsFrobeniusClass Y t') δ δ' := by
  have := gen.td
  refine t_same ι G G' Γ _ _ _ _ gen (isOver P.left t dn δ e) (isOver P.right t' dn' δ' e') al ?_
  rintro _ ⟨d, a, rfl⟩
  exact HasSameFrobeniusEigenvalues.cl (r := a.comp δ) (r' := a.comp δ') ((P.gal d a).mono fun v q u u' f f' =>
    (congrArg (fun g => unitaryMatrixEigenvalues (a g)) (e u)).trans ((q u u' f f').trans (congrArg (fun g => unitaryMatrixEigenvalues (a g)) (e' u')).symm))

theorem exists_iso {F : ι → G → Prop} {F' : ι → G' → Prop} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} (gen : Generic Γ) (sa : Same F F' γ γ') (ab : Abelian G) [(CentralIsogenyKernel G).Normal] [(CentralIsogenyKernel G').Normal] :
    CentralIsogenyKernel G' ≤ componentMapKernel γ' ∧ ∃ e : G ⧸ CentralIsogenyKernel G ≃ₜ* G' ⧸ CentralIsogenyKernel G', ∀ g, ∃ g', Rel F F' g g' ∧ γ g = γ' g' ∧ e (QuotientGroup.mk g) = QuotientGroup.mk g' := by
  have := gen.td
  obtain ⟨S, Φ, sub, s, a⟩ := sa.aligned
  obtain ⟨n1, n2, -⟩ := t_centre.2 G
  obtain ⟨A, gA, aA⟩ := ab.1
  obtain ⟨B, gB, aB⟩ := t_flat G ab.2
  obtain ⟨Q, q⟩ := (t_s G G' Γ γ γ' S s Φ a).1
  obtain ⟨Q, q⟩ := t_cut G G' Γ γ γ' S s Φ a Q _ A q gA
  obtain ⟨Q, q⟩ := t_cut G G' Γ γ γ' S s Φ a Q _ B (aA ▸ q) gB
  obtain ⟨e, he⟩ := (t_iso G G' Γ γ γ' S s Φ a).2 Q (aB ▸ q)
  exact ⟨GeneralLinearForms.Unique.IsogP.ker_eq_identityComponent s.2.1 ▸ (inf_le_left.trans inf_le_left).trans inf_le_left, e, fun g => (he g).imp fun g' h => ⟨sub _ _ h.1, s.2.2.1.same _ _ h.1, h.2⟩⟩

theorem eig_conj {d : ℕ} (y u : U d) : unitaryMatrixEigenvalues (y * u * y⁻¹) = unitaryMatrixEigenvalues u := by
  refine congrArg Polynomial.roots ((Matrix.charpoly_mul_comm (y * u).val y⁻¹.val).trans (congrArg Matrix.charpoly ?_))
  exact congrArg Subtype.val (inv_mul_cancel_left y u)

theorem s_quotient : St_quotient := fun ι Γ G A W X p π δ gen P sp ab sj le e => by
  obtain ⟨s, hs⟩ := sp.1
  obtain ⟨n, j, inj⟩ := exists_family G
  choose τ tw using fun i => P.forth (n i) ((j i).comp p)
  let H : Cpt := ⟨∀ i, CompactUnitaryGroup₂ (n i)⟩
  let ev (i) : H →ₜ* U (n i) := ⟨Pi.evalMonoidHom (fun i => U (n i)) i, continuous_apply i⟩
  let ψ : X.Z →ₜ* H.prod Γ := (family τ).prod X.γ
  obtain ⟨I, m, l, l', a, a', w⟩ := Matched.prod (H' := H) (φ := p) (φ' := family τ) P ⟨ℕ, n, j, ev, inj, fun h c => funext c, tw⟩
  have M : Matched W X p ψ := ⟨I, m, fun i => (l i).comp ((ContinuousMonoidHom.id G).prod (δ.comp π)), l', fun g c => congrArg Prod.fst (a _ c), a', fun i => (w i).mono fun v q u u' f f' =>
    (congrArg (fun g => unitaryMatrixEigenvalues (l i (p u, g))) (e u)).trans (q u u' f f')⟩
  have dn : DenseRange p := (RightInverse.surjective hs).denseRange
  let c : G →ₜ* img p := ⟨(MonoidHom.id G).codRestrict _ fun g => Subgroup.le_topologicalClosure _ ⟨s g, hs g⟩, continuous_id.subtype_mk _⟩
  have sa := same_cl (G' := img ψ) (t' := toImage ψ) (δ := δ.comp π) (δ' := down _) gen P dn (dense_toImage ψ) e (fun _ => rfl)
    ⟨gives_cl P.left dn fun d r => factor P M (r.comp (incl _)), gives_cl (G := img ψ) P.right (dense_toImage ψ) fun d r => (factor P.symm M.symm r).elim fun r' h => ⟨r'.comp c, h⟩⟩
  have := (t_centre.2 G).2.2.1
  have := (t_centre.2 (img ψ)).2.2.1
  obtain ⟨le', E, hE⟩ := exists_iso gen sa ab
  let b : img ψ →ₜ* A := (desc (CentralIsogenyKernel G) π le).comp ((E.symm : img ψ ⧸ CentralIsogenyKernel (img ψ) →ₜ* G ⧸ CentralIsogenyKernel G).comp (proj _))
  have hb {g g'} (h : E (QuotientGroup.mk g) = QuotientGroup.mk g') : b g' = π g := congrArg (desc (CentralIsogenyKernel G) π le) (E.symm_apply_eq.2 h.symm)
  have onto : Surjective b := fun x => (sj x).elim fun g h => (hE g).imp fun _ q => (hb q.2.2).trans h
  refine ⟨b.comp (toImage ψ), onto.denseRange.comp (dense_toImage ψ) b.continuous, fun z => ?_, fun d r => ?_⟩
  · obtain ⟨g, h⟩ := QuotientGroup.mk_surjective (E.symm (QuotientGroup.mk (toImage ψ z)))
    have h := E.eq_symm_apply.1 h
    obtain ⟨g', -, q, h'⟩ := hE g
    exact (congrArg δ (hb h)).trans (q.trans (congrArg (desc (CentralIsogenyKernel (img ψ)) (down _) le') (h'.symm.trans h)))
  · filter_upwards [sa.classes.2.2 (U d) (r.comp b)] with v k u u' f f'
    obtain ⟨g', q, -, h⟩ := hE (p u)
    obtain ⟨y, hy⟩ := k _ _ g' ⟨u, f, IsConj.refl _⟩ ⟨u', f', IsConj.refl _⟩ q
    rw [map_mul, map_mul, map_inv] at hy
    exact (congrArg (fun g => unitaryMatrixEigenvalues (r g)) (hb h)).symm.trans ((congrArg unitaryMatrixEigenvalues hy).trans (eig_conj _ _))

end SectionsAndComplements.Close.Gr.Two
