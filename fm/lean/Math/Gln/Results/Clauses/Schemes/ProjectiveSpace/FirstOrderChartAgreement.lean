import Gln.Results.Clauses.Schemes.ProjectiveSpace.FirstOrderPoints

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Match

variable {κ : Type} [Field κ] {d : ℕ} {V : Scheme.{0}}

abbrev Jet (g : Sp (DualNumber κ) ⟶ Space κ d) (b w : Fin (d + 1) → κ) : Prop :=
  HasCoords (B := .of (DualNumber κ)) g fun l => pr (b l) (w l)

theorem shift {g : Sp (DualNumber κ) ⟶ Space κ d} {b w : Fin (d + 1) → κ} (h : Jet g b w) (t : κ) : Jet g b (w + t • b) := by
  have := HasCoords.scale h (u := pr (1 : κ) t) (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr isUnit_one)
  have e : ∀ c : Fin (d + 1) → DualNumber κ, HasCoords (B := .of (DualNumber κ)) g c → (∀ l, pr (b l) ((w + t • b) l) = c l) →
      Jet g b (w + t • b) := fun c hc e => by rw [Jet, funext e]; exact hc
  refine e _ this fun l => TrivSqZeroExt.ext (one_mul (b l)).symm ?_
  change w l + t * b l = 1 * w l + t * b l
  rw [one_mul]

theorem eq_iff (χ : V ⟶ Space κ d) [Etale χ] {y y' : Sp (DualNumber κ) ⟶ V} (e : spectrumMap₂ (red κ κ) ≫ y = spectrumMap₂ (red κ κ) ≫ y')
    (base : y ≫ χ ≫ Space.π κ d = y' ≫ χ ≫ Space.π κ d) {b w : Fin (d + 1) → κ} (h : Jet (y ≫ χ) b w) (h' : Jet (y' ≫ χ) b 0) :
    y = y' ↔ ∃ t : κ, w = t • b := by
  constructor
  · rintro rfl
    obtain ⟨u, -, hu⟩ := HasCoords.exists_unit h' h
    refine ⟨TrivSqZeroExt.snd u, funext fun l => ?_⟩
    have := congrArg TrivSqZeroExt.snd (hu l)
    change w l = TrivSqZeroExt.fst u * 0 + TrivSqZeroExt.snd u * b l at this
    rw [mul_zero, zero_add] at this
    exact this
  · rintro ⟨t, rfl⟩
    have := shift h' t
    rw [zero_add] at this
    exact lift_unique _ (spm_red_surjective κ κ) χ e (HasCoords.ext h this (by rw [Category.assoc, Category.assoc, base]))

theorem specMap_comp_specMap₁₇ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) : spectrumMap₂ g ≫ spectrumMap₂ f = spectrumMap₂ (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

section

variable {W : Type} [AddCommGroup W] [Module κ W] [Module κᵐᵒᵖ W] [IsCentralScalar κ W]

theorem exists_point (φ : V ⟶ Space κ d) [Etale φ] (z : Sp κ ⟶ V) (hz : z ≫ φ ≫ Space.π κ d = 𝟙 _) {a : Fin (d + 1) → κ}
    (ha : HasCoords (B := .of κ) (z ≫ φ) a) (w : Fin (d + 1) → W) : ∃ q : Sp (TrivSqZeroExt κ W) ⟶ V, spectrumMap₂ (red κ W) ≫ q = z ∧
      q ≫ φ ≫ Space.π κ d = spectrumMap₂ (algebraMap κ _) ∧ HasCoords (B := .of (TrivSqZeroExt κ W)) (q ≫ φ) fun l => pr (a l) (w l) := by
  obtain ⟨i, hi⟩ := ha.unit
  obtain ⟨u, hu, base⟩ := exists_of_coords (R := κ) (B := .of (TrivSqZeroExt κ W))
    (a := fun l => pr (a l) (w l)) (spectrumMap₂ (algebraMap κ _)) (i := i) (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hi)
  have e : z ≫ φ = spectrumMap₂ (red κ W) ≫ u := by
    refine ha.ext (hu.comp (CommRingCat.ofHom (red κ W))) ?_
    have e' : (red κ W).comp (algebraMap κ _) = RingHom.id κ := RingHom.ext (TrivSqZeroExt.fstHom κ κ W).commutes
    rw [Category.assoc, Category.assoc, hz, base, specMap_comp_specMap₁₇, e']
    exact (Spec.map_id _).symm
  obtain ⟨q, h1, h2⟩ := lift_exists _ (red_surjective κ W) (red_nil κ W) φ z u e
  exact ⟨q, h1, by rw [← Category.assoc, h2, base], h2 ▸ hu⟩

theorem exists_eval (f : W →ₗ[κ] κ) : ∃ s : Sp (DualNumber κ) ⟶ Sp (TrivSqZeroExt κ W), spectrumMap₂ (red κ κ) ≫ s = spectrumMap₂ (red κ W) ∧
    s ≫ spectrumMap₂ (algebraMap κ _) = spectrumMap₂ (algebraMap κ _) ∧ ∀ (g : Sp (TrivSqZeroExt κ W) ⟶ Space κ d) (b : Fin (d + 1) → κ) (w : Fin (d + 1) → W),
      HasCoords (B := .of (TrivSqZeroExt κ W)) g (fun l => pr (b l) (w l)) → Jet (s ≫ g) b fun l => f (w l) := by
  obtain ⟨ev, h1, h2, h3⟩ : ∃ ev : TrivSqZeroExt κ W →+* DualNumber κ, (red κ κ).comp ev = red κ W ∧ ev.comp (algebraMap κ _) = algebraMap κ _ ∧
      ∀ x w, pr x (f w) = ev (pr x w) :=
    ⟨(TrivSqZeroExt.map f).toRingHom, RingHom.ext (TrivSqZeroExt.fst_map f), RingHom.ext (TrivSqZeroExt.map f).commutes,
      fun x w => TrivSqZeroExt.ext (TrivSqZeroExt.fst_map f (pr x w)).symm (TrivSqZeroExt.snd_map f (pr x w)).symm⟩
  refine ⟨spectrumMap₂ ev, by rw [specMap_comp_specMap₁₇, h1], by rw [specMap_comp_specMap₁₇, h2], fun g b w h => ?_⟩
  have e : (fun l => pr (b l) (f (w l))) = fun l => ev (pr (b l) (w l)) := funext fun l => h3 _ _
  rw [Jet, e]
  exact h.comp (CommRingCat.ofHom ev)

end

theorem exists_family (φ ψ : V ⟶ Space κ d) [Etale φ] (z : Sp κ ⟶ V) (hz : z ≫ φ ≫ Space.π κ d = 𝟙 _) {a a' : Fin (d + 1) → κ}
    (ha : HasCoords (B := .of κ) (z ≫ φ) a) (ha' : HasCoords (B := .of κ) (z ≫ ψ) a') :
    ∃ (N : Matrix (Fin (d + 1)) (Fin (d + 1)) κ) (Y : (Fin (d + 1) → κ) → (Sp (DualNumber κ) ⟶ V)), ∀ v, spectrumMap₂ (red κ κ) ≫ Y v = z ∧
      Y v ≫ φ ≫ Space.π κ d = spectrumMap₂ (algebraMap κ (DualNumber κ)) ∧ Jet (Y v ≫ φ) a v ∧ Jet (Y v ≫ ψ) a' (N *ᵥ v) := by
  obtain ⟨q, h1, h2, h3⟩ := exists_point (W := Fin (d + 1) → κ) φ z hz ha fun l => Pi.single l 1
  obtain ⟨N, hN⟩ := coords (q ≫ ψ) a' (by rw [← Category.assoc, h1]; exact ha')
  choose s s1 s2 s3 using fun v : Fin (d + 1) → κ => exists_eval (κ := κ) (d := d) (W := Fin (d + 1) → κ)
    { toFun := fun w => w ⬝ᵥ v, map_add' := fun _ _ => add_dotProduct _ _ _, map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  refine ⟨Matrix.of N, fun v => s v ≫ q, fun v => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, s1, h1]
  · rw [Category.assoc, h2, s2]
  · have : Jet (s v ≫ q ≫ φ) a fun l => Pi.single l 1 ⬝ᵥ v := s3 v _ _ _ h3
    rw [funext fun l => single_one_dotProduct l v] at this
    rw [Category.assoc]
    exact this
  · rw [Category.assoc]
    exact s3 v _ _ _ hN

theorem mulVec_jet (M : Matrix (Fin (d + 1)) (Fin (d + 1)) κ) (b w : Fin (d + 1) → κ) :
    M.map (algebraMap κ (DualNumber κ)) *ᵥ (fun l => pr (b l) (w l)) = fun l => pr ((M *ᵥ b) l) ((M *ᵥ w) l) := by
  funext l
  have h1 (x y : κ) : (pr x y).fst = x := rfl
  have h2 (x y : κ) : (pr x y).snd = y := rfl
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [h1, h2, Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl]

end Match

open Match

theorem st_match (maps : St_maps) : St_match := by
  intro κ _ d V φ ψ _ _ z base hz
  obtain ⟨a, ha⟩ := exists_coords_field (z ≫ φ)
  obtain ⟨a', ha'⟩ := exists_coords_field (z ≫ ψ)
  obtain ⟨i, hi⟩ := ha.unit
  obtain ⟨j, hj⟩ := ha'.unit
  obtain ⟨N, Y, hY⟩ := exists_family φ ψ z hz ha ha'
  obtain ⟨M, M', h1, h2, h3, h4⟩ := exists_matrix N a a' hi.ne_zero hj.ne_zero fun v => by
    have e := (hY v).1.trans (hY 0).1.symm
    have e' := (hY v).2.1.trans (hY 0).2.1.symm
    have h0 := (hY 0).2.2.2
    rw [Matrix.mulVec_zero] at h0
    exact (eq_iff ψ e (by rw [base, e']) (hY v).2.2.2 h0).symm.trans (eq_iff φ e e' (hY v).2.2.1 (hY 0).2.2.1)
  obtain ⟨g, hg⟩ := exists_linear maps M M' h1
  obtain ⟨g', hg'⟩ := exists_linear maps M' M h2
  refine ⟨g, ⟨g', comp_eq_id h1 hg hg', comp_eq_id h2 hg' hg⟩, ⟨hg.1, M, fun L _ => hg.2 L⟩, fun y hy => ?_⟩
  have y1 : spectrumMap₂ (red κ κ) ≫ y = z := hy.1
  have y2 : y ≫ φ ≫ Space.π κ d = spectrumMap₂ (algebraMap κ (DualNumber κ)) := by rw [hy.2, hz, Category.comp_id]
  obtain ⟨v, hv⟩ := coords (y ≫ φ) a (by rw [← Category.assoc, y1]; exact ha)
  obtain rfl : y = Y v := lift_unique _ (spm_red_surjective κ κ) φ (y1.trans (hY v).1.symm)
    (HasCoords.ext hv (hY v).2.2.1 (by rw [Category.assoc, Category.assoc, y2, (hY v).2.1]))
  have c := hg.2 (DualNumber κ) (algebraMap κ _) (Y v ≫ φ) _ (by rw [Category.id_comp, Category.assoc, y2]) (by rw [Category.comp_id]; exact hv)
  obtain ⟨t, ht⟩ := h4 v
  rw [mulVec_jet, h3, ht, Category.assoc] at c
  refine HasCoords.ext c (shift (hY v).2.2.2 t) ?_
  rw [Category.assoc, Category.assoc, Category.assoc, hg.1, Category.id_comp, base]

end MainClauses.ArithmeticGeometry.Chow
