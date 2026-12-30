import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix

namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF lf LocalFieldModel)
open LocalCorrespondence.LF (deg)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)

def WeilDeligneAgreeAlongModel : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (k : Fld) [NumberField k] (σ : k ≃+* F) (M : LocalFieldModel (lf v)), M.pt = WeilDeligneTheory.ptV k (plE σ v) →
  ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ)) (S : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), Along M R S → Continuous S →
    ∀ V U, AgreesOnModel (y := WeilDeligneTheory.ptV k (plE σ v)) M V U → (IsWeilDeligne R V ↔ ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne S (plE σ v) U)

namespace Join

section
variable {x : LF} {M : LocalFieldModel x} {y : WeilDeligneTheory.Pt} (h : M.pt = y) {E : Type} [Field E] (i : E →+* ℂ) {n : ℕ} {V : WeilDeligne x E n} {U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P E n}
  (f : AgreesOnModel M V U) {W : LocalCorrespondence.WD x n}
include f

theorem character {U' : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P E n} (t : ∀ g, (U'.ρ g).trace = (U.ρ g).trace) (e : h ▸ M.par W = (U'.map i).par) (w) : i (V.ρ w).trace = W.tr w := by
  subst h
  rw [← f.2 w (M.θ w) rfl, ← t, ← PureGeometricRepresentations.chP_par_eq_trace i U', ← e]
  exact (congrFun (WeilDeligneTheory.P.character_par (M.fl W)) _).trans ((dite_eq_left (M.θ w).2).trans (congrArg W.tr (M.θ.symm_apply_apply w)))

theorem isoAfter {U' : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ n} (u : GL (Fin n) ℂ) (N : U'.N = U.N.map i) (a : ∀ w, U'.ρ w = (U.ρ w).map i * (u ^ WeilDeligneTheory.deg y.k y.P w).val) (s : U'.IsFrobeniusSemisimple)
    (e : h ▸ M.par W = U'.par) : V.IsoAfter i u W := by
  obtain ⟨X, p, q⟩ := Model.iso_flat M W h U' s e
  subst h
  refine ⟨X, by rw [← f.1, ← N]; exact p.symm, fun w => ?_⟩
  rw [← f.2 w (M.θ w) rfl, ← M.deg, ← a, q]
  exact congrArg (fun g => W.ρ g * X.val) (M.θ.symm_apply_apply w).symm

theorem semisimplifies (e : h ▸ M.par W = (U.map i).par) : V.Semisimplifies i W := by
  obtain ⟨⟨U', s⟩, all⟩ := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.fss y n (U.map i)
  obtain ⟨fss, par⟩ := all U' s
  obtain ⟨N, Φ, u, frob, nil, comm, -, a⟩ := s
  have iso := isoAfter h i f u N a fss (e.trans par.symm)
  subst h
  obtain ⟨Φ, rfl⟩ := M.θ.surjective Φ
  refine ⟨Φ, u, ?_, nil, f.2 Φ _ rfl ▸ comm, iso⟩
  have inv := M.pt.W.inv_mem (M.θ Φ).2
  have add := WeilDeligneTheory.weil.mul _ _ (M.θ Φ).2 _ inv
  rw [mul_inv_cancel, (WeilDeligneTheory.weil.ker _ _ M.pt.W.one_mem).1.2 (Subgroup.one_mem _), (WeilDeligneTheory.weil.ker _ _ inv).2.2 frob, M.deg] at add
  omega

omit f in
theorem zero_iff {u} (e : V.IsoAfter i u W) : V.N = 0 ↔ W.N = 0 := by
  obtain ⟨X, p, -⟩ := e
  refine ⟨fun z => X.isUnit.mul_left_eq_zero.1 (by rw [p, z]; simp), fun z => ?_⟩
  rw [z, zero_mul] at p
  have := X.isUnit.mul_right_eq_zero.1 p.symm
  exact Matrix.ext fun a b => (map_eq_zero i).1 (congrFun₂ this a b)
end

variable (flat : St_flat) (frame : St_frame) (tie : WeilDeligneAgreeAlongModel) (inertia : St_inertia) (hodge : St_hodge) (sign : St_sign) (mixed : St_mixed)
  {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] (words : Words F)
include flat frame tie inertia hodge sign mixed L words

theorem compatibility : Compatibility rec F := fun ℓ r _ ι ρ ψ geo iso mat => by
  have G := Field.st_galois
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have forms := Field.forms Field.inputs L σ
  obtain ⟨A, has⟩ := (forms.isobaric r ψ).2.1.1 iso
  have W := (words.2.2 ℓ).2 r ρ geo.continuous
  have mix {θ} (t : Field.IsChart σ θ) := mixed k c ℓ r ι _ A ((Field.geometric_iff G t c).1 geo) ((Field.matching_iff G t c has).1 mat)
  have loc (v R) (res : IsRestriction ρ v R) : (∃ V, IsWeilDeligne R V) ∧ ∀ V, IsWeilDeligne R V → (∀ w, ι (V.ρ w).trace = (ψ.fin v).tr w) ∧
      (IsSemisimple ρ → V.IsoAfter ι.toRingHom 1 (ψ.fin v)) ∧ ∀ w : ℤ, Field.IsPure ι ρ w → V.Semisimplifies ι.toRingHom (ψ.fin v) ∧
        ∀ Φ, deg Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w := by
    obtain ⟨⟨M, h, o⟩, all⟩ := (frame F ℓ r ρ v).2.2 k σ
    obtain ⟨θ, t, along⟩ := (all M h o).1 R res
    have T := ((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ
    have tie := tie F v k σ M h ℓ r R _ along (T.1.1 geo.continuous)
    have g := (Field.geometric_iff G t c).1 geo
    have m := (Field.matching_iff G t c has).1 mat
    obtain ⟨-, onto, dg, -, fl⟩ := flat _ M _ h
    obtain ⟨up, down⟩ := fl _ ι.toRingHom r
    have par := has.1 v M h o
    refine ⟨?_, fun V hV => ?_⟩
    · obtain ⟨U, hU⟩ := IsobaricReciprocityDirectSums.st_exists k c ℓ r _ g (plE σ v)
      rw [PureGeometricRepresentations.comp_comp] at hU
      exact (down U).imp fun V f => (tie V U f).2 hU
    obtain ⟨U, f⟩ := up V
    have hU := (tie V U f).1 hV
    refine ⟨?_, fun s => ?_, fun w p => ⟨?_, fun Φ d => ?_⟩⟩
    · obtain ⟨S', wt, ex, -, -, -, -, tr⟩ := mix t
      obtain ⟨U', hU', tr⟩ := tr _ U hU
      exact character h ι.toRingHom f tr (par.trans ((ex.finite _).2 U' hU').symm)
    · have I := isobaricReciprocity.2 k c ℓ ι
      have s := PureGeometricRepresentations.semisimple_comp c ((Model.semisimple_iff θ ρ).1.2 s)
      obtain ⟨-, -, wt, ex⟩ := I.compatible r _ A g s m
      have fss := I.frobenius r _ g s (plE σ v) U
      rw [PureGeometricRepresentations.comp_comp] at ex fss
      exact isoAfter h ι.toRingHom f (U' := U.map ι.toRingHom) 1 rfl (fun w => by rw [_root_.one_zpow, Units.val_one, mul_one]; rfl)
        (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k (plE σ v)) (fss hU) _) (par.trans ((ex.finite _).2 U hU).symm)
    · obtain ⟨⟨A', -, -, ex, one⟩, -⟩ := pureMotives.2.2.2.1 k c ℓ ι r _ w g ((T.2.1 ι w).1 p)
      obtain rfl := one A (.inl m)
      exact semisimplifies h ι.toRingHom f (par.trans ((ex.finite _).2 U hU).symm)
    · obtain ⟨Φ', e⟩ := onto Φ
      have := (pureWeilDeligne k c ℓ ι r _ w g ((T.2.1 ι w).1 p) (plE σ v)).2 U hU Φ' (e ▸ (dg Φ).1.trans d)
      rwa [f.1, f.2 Φ Φ' e, ((G F k σ).1 v).1] at this
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨S', wt, ex, tr, wts, pure, unit, -⟩ := mix t
  obtain ⟨ρ', rfl⟩ : ∃ ρ' : _ →* _, ρ'.comp θ.toMonoidHom = S' := ⟨S'.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg S' (θ.symm_apply_apply g)⟩
  have H := hodge F k σ θ t ℓ r ι ρ' ψ A wt has ex
  refine ⟨((forms.isobaric r ψ).1 _).2.2 ⟨A, has, fun π m => ⟨_, ⟨wt π, rfl⟩, unit π m⟩⟩, fun v => ⟨?_, fun V ⟨R, res, h⟩ => ((loc v R res).2 V h).1⟩,
    fun s v V ⟨R, res, h⟩ => ((loc v R res).2 V h).2.1 s, fun w p => ⟨fun v V ⟨R, res, h⟩ => ((loc v R res).2 V h).2.2 w p, fun τ b p' q h i => ?_⟩,
    fun v R res => ?_, fun τ => ⟨(H τ).1, fun b p q h e a => ?_⟩, fun τ b p q e g j h₁ h₂ h₃ h₄ => ?_⟩
  · obtain ⟨R, res⟩ := (W.restriction v).1
    exact (loc v R res).1.imp fun V h => ⟨R, res, h⟩
  · obtain ⟨π, m, e⟩ := ((H τ).2 b p' q h).1 i
    exact e.symm.trans (pure w (((((G F k σ).2.2.2.2 θ t).2.2 ℓ r ρ).2.1 ι w).1 p) π m)
  · obtain ⟨⟨V, h⟩, all⟩ := loc v R res
    obtain ⟨ch, ss, pu⟩ := all V h
    obtain ⟨x, y⟩ := W.places v R V res h
    obtain ⟨i₁, i₂, -⟩ := inertia flat (lf v)
    have st : IsSemistable R ↔ (ψ.fin v).inv = ⊤ := x.trans ⟨fun z => (i₂ r _).2 fun s d => by rw [← ch, z s d]; simp,
      fun z => i₁ _ ι.toRingHom r V fun s d => ι.injective (by rw [ch, LocalCorrespondence.WD.tr, (i₂ r _).1.1 z s d]; simp)⟩
    refine ⟨st, fun o => y.trans (and_comm.trans (and_congr ?_ st))⟩
    exact o.elim (fun s => zero_iff _ (ss s)) fun ⟨w, p⟩ => let ⟨_, _, _, _, _, e⟩ := (pu w p).1; zero_iff _ e
  · obtain ⟨J, -, cj⟩ := t
    rw [Field.Galois.hasWeights_comp cj, wts, ← Field.Galois.hasWeights_comp cj]
    exact ((H τ).2 b p q h).2 e a
  · obtain ⟨sq, all⟩ := sign F k σ θ t ℓ r ι ρ' ψ A wt has ex τ b p q e g j h₁ h₂ h₃ h₄
    refine all _ ?_ ?_
    · rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, sq]
      simp
    · obtain ⟨g, rfl⟩ := θ.surjective g
      exact (AddMonoidHom.map_trace ι _).symm.trans (congrArg ι (tr g).symm)

omit flat frame tie inertia hodge sign mixed L words in
theorem independence (C : Compatibility rec F) : Independence rec F := fun ℓ ℓ' r _ _ ι ι' ρ ρ' ψ iso g s m g' s' m' v V V' h h' => by
  obtain ⟨X, a, b⟩ := (C ℓ r ι ρ ψ g iso m).semisimple s v V h
  obtain ⟨Y, c, d⟩ := (C ℓ' r ι' ρ' ψ g' iso m').semisimple s' v V' h'
  have key {A B C : Matrix (Fin r) (Fin r) ℂ} (p : C * X.val = X.val * A) (q : C * Y.val = Y.val * B) : B * (Y⁻¹ * X).val = (Y⁻¹ * X).val * A := by
    rw [Units.val_mul, mul_assoc, ← p, ← mul_assoc, ← mul_assoc, (Units.eq_inv_mul_iff_mul_eq Y).2 q.symm, mul_assoc _ _ (Y⁻¹).val, Units.mul_inv_cancel_right]
  exact ⟨Y⁻¹ * X, key a c, fun w => key (by simpa using b w) (by simpa using d w)⟩

end Join

end MainClauses.ArithmeticGeometry.Place
