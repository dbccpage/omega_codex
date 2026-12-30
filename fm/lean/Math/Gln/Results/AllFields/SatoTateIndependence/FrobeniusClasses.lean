import Gln.Results.AllFields.SatoTateIndependence.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FaithfulTensorCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.CharacterNorm
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ImageClosureProjections

set_option autoImplicit false

noncomputable section

open Filter Function Topology
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter IrrOn SameFrobeniusEigenvalues Cheb componentMapKernel desc proj isClosed_continuousHomKer isCh_tr_rep exists_small t_ops)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)
open Joint (image toImage dense_toImage)

abbrev CompactUnitaryGroup₂ (d : ℕ) : Cpt := @Cpt.mk (U d) _ _ _ (Joint.compact_unitary d) _ (Name.secondU d)
abbrev img {D : Datum} {k : Fld} {H : Cpt} (φ : Grp D k →ₜ* H) : Cpt := H.sub (image φ) (Subgroup.isClosed_topologicalClosure _)

theorem trace_eig {d : ℕ} (u : U d) : u.val.trace = (unitaryMatrixEigenvalues u).sum := Matrix.trace_eq_sum_roots_charpoly _

theorem isCharacter_tensor₂ {G : Cpt} {f : G → ℂ} (c : IsUnitaryRepCharacter f) (a b : ℕ) : IsUnitaryRepCharacter (f ^ a * star f ^ b) := by
  have pw {g : G → ℂ} (c : IsUnitaryRepCharacter g) (m : ℕ) : IsUnitaryRepCharacter (g ^ m) := by
    induction m with
    | zero => exact pow_zero g ▸ GeneralLinearForms.Unique.isCh_const_one
    | succ m ih => exact pow_succ g m ▸ ((t_ops G ⊥ _).1 g ih c).1
  exact ((t_ops G ⊥ _).1 _ (pw c a) (pw ((t_ops G ⊥ f).1 f c c).2 b)).1

theorem occurs {G : Cpt} {n d : ℕ} (J : G →ₜ* U n) (r : G →ₜ* U d) (i : IrrOn Set.univ r) (le : componentMapKernel J ≤ componentMapKernel r) :
    ∃ (a b : ℕ) (c : G → ℂ), IsUnitaryRepCharacter c ∧ tr r + c = tr J ^ a * star (tr J) ^ b := by
  classical
  let Q := G.quot (componentMapKernel J) (isClosed_continuousHomKer J)
  let J₁ : Q →ₜ* U n := desc (componentMapKernel J) J le_rfl
  obtain ⟨a, b, h⟩ := Name.s_tensor Q n d J₁ (desc (componentMapKernel J) r le) (QuotientGroup.kerLift_injective J.toMonoidHom) ⟨i.1, fun M m => i.2 M fun g _ => m (proj (componentMapKernel J) g) trivial⟩
  obtain ⟨κ, _, m, σ, ir, e⟩ := GeneralLinearForms.Unique.CharP.sum_irr (isCharacter_tensor₂ (isCh_tr_rep J₁) a b)
  let w := (Fintype.equivFin κ).symm
  obtain ⟨l, hl⟩ := h _ _ (fun l => σ (w l)) (fun l => ir _) fun g =>
    (w.sum_comp fun l => tr (σ l) g).trans ((Finset.sum_apply g _ fun l => tr (σ l)).symm.trans (congrFun e g).symm)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (w l)), ← hl] at e
  exact ⟨a, b, _, (GeneralLinearForms.Unique.CharP.isCh_finset_sum (Finset.univ.erase (w l)) fun l _ => isCh_tr_rep (σ l)).comp (proj (componentMapKernel J)), funext fun g => (congrFun e (proj (componentMapKernel J) g)).symm⟩

variable {ι : Type} {Γ H H' : Cpt} {W X Y : Sys ι Γ} {φ : X.Z →ₜ* H} {φ' : Y.Z →ₜ* H'} {d : ℕ}

theorem HasSameFrobeniusEigenvalues.symm {r : X.Z →ₜ* U d} {r' : Y.Z →ₜ* U d} (t : HasSameFrobeniusEigenvalues X Y r r') : HasSameFrobeniusEigenvalues Y X r' r := t.mono fun _ e u u' a b => (e u' u b a).symm
theorem HasSameFrobeniusEigenvalues.trans {r₀ : W.Z →ₜ* U d} {r : X.Z →ₜ* U d} {r' : Y.Z →ₜ* U d} (t : HasSameFrobeniusEigenvalues W X r₀ r) (S : IsSys X) (t' : HasSameFrobeniusEigenvalues X Y r r') : HasSameFrobeniusEigenvalues W Y r₀ r' :=
  (t.and t').mono fun v e u u' a b => (S.ex v).elim fun w c => (e.1 u w a c).trans (e.2 w u' c b)
theorem IsPair.symm (P : IsPair X Y) : IsPair Y X :=
  ⟨P.right, P.left, fun d r => (P.back d r).imp fun _ => HasSameFrobeniusEigenvalues.symm, fun d r => (P.forth d r).imp fun _ => HasSameFrobeniusEigenvalues.symm, fun d a => (P.gal d a).symm⟩
theorem Matched.symm (M : Matched X Y φ φ') : Matched Y X φ' φ :=
  let ⟨I, d, j, j', a, b, t⟩ := M
  ⟨I, d, j', j, b, a, fun i => (t i).symm⟩

theorem HasSameFrobeniusEigenvalues.frobenius_classes_agree {r : img φ →ₜ* U d} {r' : img φ' →ₜ* U d} (t : HasSameFrobeniusEigenvalues X Y (r.comp (toImage φ)) (r'.comp (toImage φ'))) : SameFrobeniusEigenvalues (Cls X φ) (Cls Y φ') (tr r) (tr r') :=
  t.mono fun _ e _ _ ⟨z, f, c⟩ ⟨z', f', c'⟩ k =>
    (Name.Norm.tr_pow r c k).trans ((congrArg (fun m : Multiset ℂ => (m.map (· ^ k)).sum) (e z z' f f')).trans (Name.Norm.tr_pow r' c' k).symm)

theorem Matched.small (M : Matched X Y φ φ') {O : Set H} (o : O ∈ 𝓝 1) : ∃ (n : ℕ) (J : H →ₜ* U n) (J' : H' →ₜ* U n), (∀ h, J h = 1 → h ∈ O) ∧ HasSameFrobeniusEigenvalues X Y (J.comp φ) (J'.comp φ') := by
  classical
  obtain ⟨I, d, j, j', a, -, t⟩ := M
  have sums (s : Finset I) : ∃ (n : ℕ) (J : H →ₜ* U n) (J' : H' →ₜ* U n), (∀ h, J h = 1 → ∀ i ∈ s, j i h = 1) ∧ HasSameFrobeniusEigenvalues X Y (J.comp φ) (J'.comp φ') := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, 1, fun _ _ _ m => (Finset.notMem_empty _ m).elim, .of_forall fun _ _ _ _ _ => rfl⟩
    | insert i s _ ih =>
      obtain ⟨n, J, J', k, tw⟩ := ih
      obtain ⟨p, ei, inj⟩ := Name.Fibre.exists_sum (d i) n
      refine ⟨_, p.comp ((j i).prod J), p.comp ((j' i).prod J'), fun h e => ?_, ((t i).and tw).mono fun v e u u' f f' =>
        (ei _).trans ((congrArg₂ (· + ·) (e.1 u u' f f') (e.2 u u' f f')).trans (ei (j' i (φ' u'), J' (φ' u'))).symm)⟩
      have := Prod.ext_iff.1 (inj _ e)
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨this.1, k h this.2⟩
  obtain ⟨s, e⟩ := (isOpen_interior (s := O)).isClosed_compl.isCompact.elim_finite_subfamily_closed (fun i => (componentMapKernel (j i) : Set H)) (fun i => isClosed_continuousHomKer (j i))
    (Set.disjoint_left.2 fun h m m' => m (a h (Set.mem_iInter.1 m') ▸ mem_interior_iff_mem_nhds.2 o))
  obtain ⟨n, J, J', k, tw⟩ := sums s
  exact ⟨n, J, J', fun h q => interior_subset (by_contra fun m => Set.disjoint_left.1 e m (Set.mem_iInter₂.2 (k h q))), tw⟩

theorem cheb (S : IsSys X) (φ : X.Z →ₜ* H) : Cheb (Cls X φ) := by
  refine ⟨.of_forall fun v => (S.ex v).elim fun z f => ⟨_, z, f, IsConj.refl _⟩, fun O o ne => ?_⟩
  obtain ⟨z, hz⟩ := (dense_toImage φ).exists_mem_open o ne
  obtain ⟨d, π, k⟩ := exists_small (img φ) (V := {a | toImage φ z * a ∈ O}) ((o.preimage (continuous_const_mul _)).mem_nhds (by simpa using hz))
  have := (img φ).cpt
  have cl : IsClosed (π '' Oᶜ) := (o.isClosed_compl.isCompact.image π.continuous).isClosed
  refine (S.dense d (π.comp (toImage φ)) _ z cl.isOpen_compl ?_).mono fun v ⟨u, y, f, m⟩ =>
    ⟨toImage φ (y * u * y⁻¹), by_contra fun n => m ⟨_, n, rfl⟩, u, f, (toImage φ).toMonoidHom.map_isConj (isConj_iff.2 ⟨y, rfl⟩)⟩
  rintro ⟨a, m, e⟩
  have e : π a = π (toImage φ z) := e
  have := k (show π ((toImage φ z)⁻¹ * a) = 1 by rw [map_mul, map_inv, e, inv_mul_cancel])
  exact m (by simpa using this)

theorem eq_of_ae (S : IsSys X) {f g : image φ → ℂ} (c : IsUnitaryRepCharacter f) (c' : IsUnitaryRepCharacter g) (e : ∀ᶠ v in cofinite, ∀ z, X.Fr v z → f (toImage φ z) = g (toImage φ z)) (x) : f x = g x := by
  by_contra ne
  obtain ⟨v, ⟨u, n, z, fr, cj⟩, e⟩ := (((cheb S φ).2 {x | f x ≠ g x} (isOpen_ne_fun c.continuous c'.continuous) ⟨x, ne⟩).and_eventually e).exists
  exact n ((c.isConj cj).symm.trans ((e z fr).trans (c'.isConj cj)))

end SectionsAndComplements.Close.Gr.Two
