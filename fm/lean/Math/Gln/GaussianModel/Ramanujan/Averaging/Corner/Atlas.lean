import Gln.GaussianModel.Ramanujan.Averaging.LiftJets
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Main
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Gluing

noncomputable section

namespace RamanujanBound.Average

open CategoryTheory Limits Variety GrMod Filter

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k K : Type} [Field k] [Field K] {P : Variety k} [P.Projective] {Γ : Type} [Group Γ] {π : P.Covering Γ} {B : P.Params} {β : B.generic.CMBound}

section
variable {C C' : Type} [SmallCategory C] [Abelian C] [SmallCategory C'] [Abelian C'] {R : Type} [Ring R] {W W' : C} {S S' : π.Patch → C}

structure IsGlued (U : C ⥤ ModuleCat.{0} R) (j : ∀ Q, W ⟶ S Q) (r : ∀ Q Q' : π.Patch, Q.J ≤ Q'.J → (S Q ⟶ S Q')) : Prop where
  zero (w) : (∀ Q, U.map (j Q) w = 0) → w = 0
  lift (m : ∀ Q, U.obj (S Q)) : (∀ Q Q' (γ : Γ), Q'.T ≤ γ • Q.T → ∀ l, U.map (r Q Q' l) (m Q) = m Q') → ∃ w, ∀ Q, U.map (j Q) w = m Q

theorem IsGlued.congr {U : C ⥤ ModuleCat.{0} R} {j : ∀ Q, W ⟶ S Q} {j' : ∀ Q, W' ⟶ S' Q} {r r'} (h : IsGlued U j r) (a : W ≅ W') (b : ∀ Q, S Q ≅ S' Q)
    (hj : ∀ Q, j Q ≫ (b Q).hom = a.hom ≫ j' Q) (hr : ∀ Q Q' l, r Q Q' l ≫ (b Q').hom = (b Q).hom ≫ r' Q Q' l) : IsGlued U j' r' := by
  have e (Q w) : U.map (j' Q) (U.map a.hom w) = U.map (b Q).hom (U.map (j Q) w) := by simpa using congr(U.map $(hj Q) w).symm
  have bij {V V' : C} (a : V ≅ V') : Function.Bijective (U.map a.hom) := ConcreteCategory.bijective_of_isIso _
  refine ⟨(bij a).2.forall.2 fun w z => by rw [h.zero w fun Q => (bij (b Q)).1 (by rw [← e, z, map_zero]), map_zero], fun m c => ?_⟩
  choose n hn using fun Q => (bij (b Q)).2 (m Q)
  obtain ⟨w, hw⟩ := h.lift n fun Q Q' γ t l => (bij (b Q')).1 (by simpa [hn, c Q Q' γ t l] using congr(U.map $(hr Q Q' l) (n Q)))
  exact ⟨_, fun Q => by rw [e Q w, hw, hn]⟩

variable [B.Good π.I] [π.Small] {E : P.Sheaf C}

theorem isGlued_jet (h : E.OnGeneric B β) (b : P.G) :
    IsGlued (FreydMitchellEmbedding C) (fun Q : π.Patch => (E.jet (horizontal B π.I) (P.O.toQuot Q.J)).app b) fun _ _ l => (E.secMap (shrink l)).app b := by
  have : E.RegularNear π.Z := h.regularNear π.I
  obtain ⟨z, hz, -⟩ := B.exists_maximal π.I
  obtain ⟨N, mono⟩ := (B.eventually_mono_jet β π.I b hz).exists
  let Q₀ : π.Patch := ⟨π.closure z hz.1 1, z.ideal ^ N, fun x l => Covering.base_closure.ge (x.isPrime.le_of_pow_le l)⟩
  have inj := (mono_iff_elements (FreydMitchellEmbedding C) _).1 (mono h Q₀.J (Q₀.base.trans Q₀.T.base_subset) Point.le_near)
  refine ⟨fun w e => inj ((e Q₀).trans (map_zero _).symm), fun m c => ?_⟩
  have lin {J J' : Ideal P.A} [P.Homog J] [P.Homog J'] [HasSat .univ (E.tensor (P.O.quot J'))] (l : J ≤ J') (w) :
      E.secLin (shrink l).hom (of _ _ b w) = of _ _ b ((FreydMitchellEmbedding C).map ((E.secMap (shrink l)).app b) w) := by rw [← modMap_secMap_eq_secLin, modMap_of]
  have order (n) : ∃ w, ∀ Q : π.Patch, π.I ^ n ≤ Q.J → (FreydMitchellEmbedding C).map ((E.jet (horizontal B π.I) (P.O.toQuot Q.J)).app b) w = m Q := by
    obtain ⟨n', le, r⟩ := ((eventually_ge_atTop n).and (B.eventually_retract β π.I b n)).exists
    obtain ⟨q, -, r⟩ := r h
    obtain ⟨t, d, e⟩ := Covering.exists_thickening (E := E) (m := fun Q => of _ _ b (m Q)) (fun Q Q' γ t l => by rw [lin, c Q Q' γ t l]) (fun _ => of_mem ..) n'
    obtain ⟨t, rfl⟩ := (mem_deg ..).1 d
    refine ⟨(FreydMitchellEmbedding C).map q t, fun Q l => ?_⟩
    have l' := (Ideal.pow_le_pow_right le).trans l
    have := e Q l'
    rw [lin, of_inj, ← r (shrink l') (onPatch Q).supp_subset fun a i => (Submodule.Quotient.mk_eq_zero _).2 (l i), Functor.map_comp] at this
    exact this
  obtain ⟨w, e⟩ := order N
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨n, le, i⟩ := ((eventually_ge_atTop N).and (Q.eventually_injective (E := E))).exists
  obtain ⟨w', e'⟩ := order n
  have l := Ideal.pow_right_mono hz.1 N
  obtain rfl := inj ((e Q₀ l).trans (e' Q₀ ((Ideal.pow_le_pow_right le).trans l)).symm)
  let Q' : π.Patch := ⟨Q.T, Q.J ⊔ π.I ^ n, fun x l => Q.base (le_sup_left.trans (α := Ideal P.A) l)⟩
  have : (E.tensor (P.O.quot (Q.J ⊔ π.I ^ n))).IsRegular := (h.regularNear π.I).out _ (onPatch Q').supp_subset
  refine of_injective _ _ b (i ?_)
  have := (e' Q' le_sup_right).trans (c Q Q' 1 (by simp [Q']) le_sup_left).symm
  have J := (h.saturated_sec π.I (onPatch Q).supp_subset).jet_secMap (P.O.toQuot Q.J) (V' := P.O.quot Q'.J)
    (h.saturated_sec π.I (onPatch Q').supp_subset) (shrink le_sup_left)
  refine (lin (J' := Q'.J) ..).trans (.trans (congrArg _ (.trans ?_ this)) (lin (J' := Q'.J) ..).symm)
  exact congr($((FreydMitchellEmbedding C).map_comp ..) w).symm.trans congr((FreydMitchellEmbedding C).map (($J).app b) w)

theorem isGlued_map (h : E.OnGeneric B β) (b : P.G) (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    IsGlued (T ⋙ FreydMitchellEmbedding C') (fun Q : π.Patch => (E.jet (horizontal B π.I) (P.O.toQuot Q.J)).app b) fun _ _ l => (E.secMap (shrink l)).app b := by
  have : E.RegularNear π.Z := h.regularNear π.I
  have := h.hasSat π.I
  have := (isGlued_jet (π := π) (h.map T) b).congr (j' := fun Q => T.map ((E.jet (horizontal B π.I) (P.O.toQuot Q.J)).app b))
    (r' := fun _ _ l => T.map ((E.secMap (shrink l)).app b)) ((GrMod.eval P.deg C' b).mapIso (E.satIso (horizontal B π.I) T))
    (fun Q => (GrMod.eval P.deg C' b).mapIso (E.secIso (P.O.quot Q.J) T))
    (fun Q => by exact GrMod.congr_app ((h.saturated_sec π.I (onPatch Q).supp_subset).jet_secIso (P.O.toQuot Q.J) T) b)
    fun _ _ l => GrMod.congr_app (E.secMap_secIso T (shrink l)) b
  exact ⟨this.1, this.2⟩

end

variable {A : Type} [Fintype A] {D D' : LenCat K}

theorem IsGlued.mean (M : Mean A D D') {R : Type} [Ring R] (U : D' ⥤ ModuleCat.{0} R) [U.Additive] {W : A → D} {S : A → π.Patch → D}
    {j : ∀ a Q, W a ⟶ S a Q} {r : ∀ a, ∀ Q Q' : π.Patch, Q.J ≤ Q'.J → (S a Q ⟶ S a Q')} (h : ∀ a, IsGlued ((M.T a).toFunctor ⋙ U) (j a) (r a)) :
    IsGlued U (fun Q => M.map (j · Q)) fun Q Q' l => M.map (r · Q Q' l) := by
  have e {X Y : A → D} (u : ∀ a, X a ⟶ Y a) (w a) : sumEquiv U _ (U.map (M.map u) w) a = U.map ((M.T a).map (u a)) (sumEquiv U _ w a) := by
    have := congr(U.map $(biproduct.map_π (fun a => (M.T a).map (u a)) a) w)
    rwa [Functor.map_comp, Functor.map_comp] at this
  refine ⟨fun w z => (sumEquiv U _).map_eq_zero_iff.1 (funext fun a => (h a).zero _ fun Q => (e (j · Q) w a).symm.trans (by rw [z, map_zero]; rfl)), fun m c => ?_⟩
  choose w hw using fun a => (h a).lift (fun Q => sumEquiv U _ (m Q) a) fun Q Q' γ t l => (e (r · Q Q' l) ..).symm.trans (by rw [c Q Q' γ t l])
  exact ⟨(sumEquiv U _).symm w, fun Q => (sumEquiv U _).injective (funext fun a => by rw [e, LinearEquiv.apply_symm_apply]; exact hw a Q)⟩

variable [B.Good π.I] [π.Small] [Algebra k K] [P.Integral] {R : Roots B} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  (M : Mean A D D') {l : A → Lifted D R π 𝒞} {n : ℕ} (G : Graph (horizontal B π.I) n) (h : ∀ a, (l a).E.OnGeneric B β)

def cornerAtlas : π.Atlas 𝒞 (R.toBase n) (corner M l G) :=
  have glued {D'' : LenCat K} {w} (T : LenFunctor K D' D'' w) (b) := IsGlued.mean (π := π) M (T.toFunctor ⋙ FreydMitchellEmbedding _) fun a =>
    isGlued_map (h a) (R.δ G b) ((M.T a).comp T rfl).toFunctor
  { ι := π.Patch
    chart := cornerChart M l G
    j := cornerJet M l G
    saturated := M.saturated fun a => ((l a).onFibre.lies G).saturated.mono fun _ h => (R.toBase n).le_pt.1 h.1
    inj T m z := part_ext _ _ fun b => .trans ((glued T b).zero _ fun Q =>
      (part_modMap (FreydMitchellEmbedding _) ((mapCoefficientsFunctor _ T.toFunctor).map (cornerJet M l G Q)) m).symm.trans ((congrArg _ (z Q)).trans (map_zero _))) (map_zero _).symm
    lift T b m d c := by
      choose w hw using fun Q => (mem_deg ..).1 (d Q)
      obtain rfl := funext hw
      refine ((glued T b).lift w fun Q Q' γ t le => ?_).elim fun x e =>
        ⟨((corner M l G).map T.toFunctor).of _ b x, fun Q => (modMap_of ..).trans (congrArg _ (e Q))⟩
      refine of_injective ((cornerChart M l G Q').M.map T.toFunctor) (FreydMitchellEmbedding _) b ((modMap_of ..).symm.trans (c Q Q'
        (M.hom fun a => ((l a).onFibre_sec Q).spreadMap G ((l a).onFibre_sec Q') ((l a).E.secMap (shrink le))) ⟨γ, t, le, fun b C => ?_⟩ (hom_ext fun b => ?_)))
      · have key {X Y : A → D} {e : ∀ a, X a ⟶ X a} {e' : ∀ a, Y a ⟶ Y a} {u : ∀ a, X a ⟶ Y a} (h : ∀ a, e a ≫ u a = u a ≫ e' a) :
            M.map e ≫ M.map u = M.map u ≫ M.map e' := by simp only [← M.map_comp, h]
        refine key (e := fun a => ((l a).col.e (onPatch Q) C).app (R.δ G b)) (e' := fun a => ((l a).col.e (onPatch Q') (γ • C)).app (R.δ G b))
          (u := fun a => ((l a).E.secMap (shrink le)).app _) fun a => ?_
        have := (l a).col.isMap (γ := γ) (V := onPatch Q) (V' := onPatch Q') (u := (shrink le).hom) (a := R.δ G b) (b := R.δ G b)
          (((supp_sub _).trans (onPatch Q').supp_le).trans (Covering.Piece.base_mono (le_inf t le_rfl)))
          (fun _ _ m => by rw [sub_self, add_zero]; exact (shrink le).map_mem m) C
        rwa [← secMap_app] at this
      · exact (M.map_comp ..).symm.trans (congrArg M.map (funext fun a =>
          GrMod.congr_app (((l a).saturated (onPatch Q)).jet_secMap (P.O.toQuot Q.J) ((l a).saturated (onPatch Q')) (shrink le)) _)) }

theorem knows_cornerJet (Q : π.Patch) : (cornerAtlas M G h).Knows (cornerChart M l G Q) (cornerJet M l G Q) := .chart (𝔄 := cornerAtlas M G h) Q

end RamanujanBound.Average
