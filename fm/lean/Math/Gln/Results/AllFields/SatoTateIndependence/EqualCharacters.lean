import Gln.Results.AllFields.SatoTateIndependence.FrobeniusClasses
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TensorCharacterSumsFactor

set_option autoImplicit false

noncomputable section

open Filter Function Topology
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter Gives componentMapKernel incl isCh_tr_rep t_char)
open GaussianFoundations.Lie (IsLie)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Lift (U)
open Joint (image toImage)

variable {ι : Type} {Γ H H' : Cpt} {X Y : Sys ι Γ} {φ : X.Z →ₜ* H} {φ' : Y.Z →ₜ* H'} {d : ℕ}

theorem summand (M : Matched X Y φ φ') {f : img φ → ℂ} (h : IsUnitaryRepCharacter f) : ∃ (c : img φ → ℂ) (p : H' → ℂ), IsUnitaryRepCharacter c ∧ IsUnitaryRepCharacter p ∧
    ∀ᶠ v in cofinite, ∀ u u', X.Fr v u → Y.Fr v u' → f (toImage φ u) + c (toImage φ u) = p (φ' u') := by
  replace h := ((t_char _).1 f).1 h
  induction h using AddSubmonoid.closure_induction with
  | mem f h =>
    obtain ⟨d, r, i, rfl⟩ := h
    obtain ⟨V, w, hV⟩ := IsLie.out (G := Matrix.unitaryGroup (Fin d) ℂ)
    obtain ⟨O, o, sub⟩ := (mem_nhds_subtype _ _ _).1 (r.continuous.tendsto' 1 1 (map_one r) w)
    obtain ⟨n, J, J', k, t⟩ := M.small o
    obtain ⟨a, b, c, hc, e⟩ := occurs (G := img φ) (J.comp (incl _)) r i ((Subgroup.map_eq_bot_iff _).1 (hV _ fun _ ⟨x, m, e⟩ => e ▸ sub (k x.1 m)))
    refine ⟨c, _, hc, isCharacter_tensor₂ (isCh_tr_rep J') a b, t.mono fun v q u u' x y => (congrFun e (toImage φ u)).trans ?_⟩
    exact congrArg (fun z : ℂ => z ^ a * star z ^ b) ((trace_eig _).trans ((congrArg Multiset.sum (q u u' x y)).trans (trace_eig _).symm))
  | zero => exact ⟨0, 0, GeneralLinearForms.Unique.isUnitaryCharacter_zero, GeneralLinearForms.Unique.isUnitaryCharacter_zero, .of_forall fun _ _ _ _ _ => add_zero (0 : ℂ)⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, p, hc, hp, e⟩ := hf
    obtain ⟨c', p', hc', hp', e'⟩ := hg
    exact ⟨c + c', p + p', hc.add hc', hp.add hp', (e.and e').mono fun v q u u' x y => (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (q.1 u u' x y) (q.2 u u' x y))⟩

theorem factor (P : IsPair X Y) (M : Matched X Y φ φ') (r : img φ →ₜ* U d) : ∃ r' : img φ' →ₜ* U d, HasSameFrobeniusEigenvalues X Y (r.comp (toImage φ)) (r'.comp (toImage φ')) := by
  obtain ⟨_, p, ⟨e, τ, rfl⟩, hp, q⟩ := summand M (isCh_tr_rep r)
  obtain ⟨r', tr'⟩ := P.forth d (r.comp (toImage φ))
  obtain ⟨τ', tτ⟩ := P.forth e (τ.comp (toImage φ))
  obtain ⟨s, ei, inj⟩ := Name.Fibre.exists_sum d e
  let K := H'.prod ((CompactUnitaryGroup₂ d).prod (CompactUnitaryGroup₂ e))
  let ψ : Y.Z →ₜ* K := φ'.prod (r'.prod τ')
  let a : img ψ →ₜ* H' := (ContinuousMonoidHom.fst _ _).comp (incl _)
  let b : img ψ →ₜ* U d × U e := (ContinuousMonoidHom.snd _ _).comp (incl _)
  have key := eq_of_ae (φ := ψ) P.right (isCh_tr_rep (s.comp b)) (hp.comp a) ((q.and (tr'.and tτ)).mono fun v h u' y => by
    obtain ⟨u, x⟩ := P.left.ex v
    refine (trace_eig (s (r' u', τ' u'))).trans (Eq.trans ?_ (h.1 u u' x y))
    rw [ei, Multiset.sum_add]
    exact congrArg₂ (· + ·) ((congrArg Multiset.sum (h.2.1 u u' x y)).symm.trans (trace_eig _).symm) ((congrArg Multiset.sum (h.2.2 u u' x y)).symm.trans (trace_eig _).symm))
  obtain ⟨π, val, sj⟩ := Name.Fibre.exists_map ψ φ' (ContinuousMonoidHom.fst _ _) fun _ => rfl
  have : CompactSpace (img ψ) := Joint.compact_image ψ
  obtain ⟨t, ht⟩ := Name.Factor.descend (G := img ψ) (Γ := img φ') π.toMonoidHom ((ContinuousMonoidHom.fst _ _).comp b).toMonoidHom π.continuous (continuous_fst.comp b.continuous) sj fun g h => by
    have g1 : a g = a 1 := ((val g).symm.trans (congrArg Subtype.val h)).trans (map_one a).symm
    have : s (b g) = 1 := (GeneralLinearForms.Unique.mem_ker_iff_trace_eq_dim (s.comp b) g).2 ((key g).trans ((congrArg p g1).trans ((key 1).symm.trans (GeneralLinearForms.Unique.tr_one _))))
    exact congrArg Prod.fst (inj _ this)
  have e : t.comp (toImage φ') = r' := ContinuousMonoidHom.ext fun z => (congrArg t (Subtype.ext (val (toImage ψ z))).symm).trans (ht (toImage ψ z))
  exact ⟨t, e ▸ tr'⟩

theorem gives (P : IsPair X Y) (M : Matched X Y φ φ') : Gives (Cls X φ) (Cls Y φ') :=
  ⟨cheb P.left φ, fun _ ⟨_, r, e⟩ => (factor P M r).elim fun r' t => ⟨tr r', isCh_tr_rep r', e ▸ t.frobenius_classes_agree⟩⟩

theorem s_alike : St_alike := fun _ _ _ _ _ _ _ _ P M => ⟨⟨gives P M, gives P.symm M.symm⟩, fun _ r => factor P M r⟩

end SectionsAndComplements.Close.Gr.Two
