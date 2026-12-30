import Gln.Results.AllFields.SatoTateIndependence.CompactSubgroups

set_option autoImplicit false

noncomputable section

open Filter Function
open GeneralLinearForms.Unique (Cpt tr isCh_tr_rep incl componentMapKernel Alike Same Over Inside Cheb)

namespace SectionsAndComplements.Close.Gr.Two.AgreeP
open MainClauses.ArithmeticGeometry
open Lift (U)
open Name (IsComponents)

variable {H : Cpt} {I : Type} {n : I → ℕ} (p : ∀ i, H →ₜ* U (n i)) (bij : Bijective fun h i => p i h) {ι : Type} {K K' : Subgroup H} {Δ : Type} [Group Δ]
  {e : ConjClasses K ≃ ConjClasses K'} (ht : ∀ (a : K) (b : K'), e (.mk a) = .mk b → ∀ i, tr (p i) a = tr (p i) b)
include bij ht

theorem align [Finite Δ] {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} (j : G →ₜ* K) (j' : G' →ₜ* K') {F : ι → G → Prop} {F' : ι → G' → Prop} (r : Γ →* Δ) (q' : K' →* Δ)
    (same : Same F F' γ γ') (sj : Surjective j) (sr : Surjective r) (hq : ∀ g, q' (j' g) = r (γ' g)) (hk : ∀ y, q' y = 1 → y ∈ j' '' (componentMapKernel γ' : Set G'))
    (he : ∀ g g', GeneralLinearForms.Unique.Rel F F' g g' → e (.mk (j g)) = .mk (j' g')) : ∃ q : K →* Δ, IsComponents q ∧ (∀ g, q (j g) = r (γ g)) ∧
      ∃ b₀, Carries q q' e b₀ ⊥ ∧ ∀ s, ∃ b, Carries q q' e b (.zpowers s) ∧ ∀ x, q x = 1 → b * x * b⁻¹ = b₀ * x * b₀⁻¹ := by
  obtain ⟨S, Φ, rel, ⟨ov, -, side, -⟩, ⟨ins, φ, hφ⟩, ext⟩ := same.aligned
  have good : ∀ C : Subgroup (G × G'), Inside C S → ∃ c : H, ∀ w ∈ C, (j' w.2).val = c * j w.1 * c⁻¹ := fun C hC =>
    blocks p bij G G' ((incl K).comp j) ((incl K').comp j') C fun w m => ht _ _ (he _ _ (rel _ _ (hC w m)))
  have inj : ∀ C : Subgroup (G × G'), Inside C S → ∀ w ∈ C, ∀ w' ∈ C, j w.1 = j w'.1 ↔ j' w.2 = j' w'.2 := fun C hC w hw w' hw' => by
    obtain ⟨c, hc⟩ := good C hC
    refine ⟨fun h => Subtype.ext (by rw [hc w hw, hc w' hw', h]), fun h => Subtype.ext ?_⟩
    have : c * j w.1 * c⁻¹ = c * j w'.1 * c⁻¹ := by rw [← hc w hw, ← hc w' hw', h]
    exact mul_left_cancel (mul_right_cancel this)
  have left : ∀ h ∈ componentMapKernel γ, ∃ h', (h, h') ∈ Φ := fun h hh => ⟨_, (hφ _).2 ⟨⟨h, hh⟩, rfl⟩⟩
  have right : ∀ h' ∈ componentMapKernel γ', ∃ h ∈ componentMapKernel γ, (h, h') ∈ Φ := fun h' hh => ⟨_, (φ.symm ⟨h', hh⟩).2, (hφ _).2 ⟨φ.symm ⟨h', hh⟩, by rw [φ.apply_symm_apply]⟩⟩
  have qs : ∀ g g', S g g' → q' (j' g') = r (γ g) := fun g g' h => by rw [hq, side.same _ _ h]
  have le : j.toMonoidHom.ker ≤ (r.comp γ.toMonoidHom).ker := fun g hg => by
    obtain ⟨C, -, hC, g', m⟩ := ext g
    have h1 : j' g' = j' 1 := (inj C hC _ m 1 C.one_mem).1 (show j g = j 1 from (MonoidHom.mem_ker.1 hg).trans (map_one j).symm)
    show r (γ g) = 1
    rw [← qs g g' (hC _ m), h1, map_one, map_one]
  obtain ⟨q, hp⟩ : ∃ q : K →* Δ, ∀ g, q (j g) = r (γ g) :=
    ⟨j.toMonoidHom.liftOfRightInverse (surjInv sj) (rightInverse_surjInv sj) ⟨_, le⟩, j.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  have ker : ∀ a, q a = 1 ↔ a ∈ j '' (componentMapKernel γ : Set G) := fun a => by
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := sj a
      obtain ⟨C, lC, hC, g', m⟩ := ext g
      obtain ⟨h', hh', e'⟩ := hk (j' g') (by rw [qs g g' (hC _ m), ← hp, h])
      obtain ⟨h, hh, m'⟩ := right h' hh'
      exact ⟨h, hh, (inj C hC _ (lC m') _ m).2 e'⟩
    · rintro ⟨h, hh, rfl⟩
      rw [hp, show γ h = 1 from hh, map_one]
  have sp : Surjective q := fun s => ((sr.comp ov.1) s).elim fun g hg => ⟨j g, (hp g).trans hg⟩
  have carry : ∀ (C : Subgroup (G × G')) (c : H) (E : Subgroup Δ), Φ ≤ C → Inside C S → (∀ w ∈ C, (j' w.2).val = c * j w.1 * c⁻¹) →
      (∀ s ∈ E, ∃ w ∈ C, r (γ w.1) = s) → Carries q q' e c E := fun C c E lC hC hc hE => by
    constructor
    · intro a ha
      obtain ⟨w, hw, hs⟩ := hE _ ha
      obtain ⟨h, hh, e'⟩ := (ker ((j w.1)⁻¹ * a)).1 (by rw [map_mul, map_inv, hp, hs, inv_mul_cancel])
      obtain ⟨h', m⟩ := left h hh
      have m' := C.mul_mem hw (lC m)
      have ea : j (w * (h, h')).1 = a := by rw [Prod.fst_mul, map_mul, e', mul_inv_cancel_left]
      rw [← ea]
      exact ⟨j' (w * (h, h')).2, hc _ m', by rw [qs _ _ (hC _ m'), hp], he _ _ (rel _ _ (hC _ m'))⟩
    · intro y hy
      obtain ⟨w, hw, hs⟩ := hE _ hy
      obtain ⟨h', hh', e'⟩ := hk ((j' w.2)⁻¹ * y) (by rw [map_mul, map_inv, qs _ _ (hC _ hw), hs, inv_mul_cancel])
      obtain ⟨h, -, m⟩ := right h' hh'
      have m' := C.mul_mem hw (lC m)
      have ey : j' (w * (h, h')).2 = y := by rw [Prod.snd_mul, map_mul, e', mul_inv_cancel_left]
      exact ⟨j (w * (h, h')).1, by rw [hp, ← qs _ _ (hC _ m'), ey]; exact hy, by rw [← ey]; exact hc _ m'⟩
  refine ⟨q, components ov j q sp ker, hp, ?_⟩
  obtain ⟨b₀, h₀⟩ := good Φ ins
  refine ⟨b₀, carry Φ b₀ ⊥ le_rfl ins h₀ fun s hs => ⟨1, Φ.one_mem, by rw [Prod.fst_one, map_one, map_one, Subgroup.mem_bot.1 hs]⟩, fun s => ?_⟩
  obtain ⟨a, rfl⟩ := sp s
  obtain ⟨g, rfl⟩ := sj a
  obtain ⟨C, lC, hC, g', m⟩ := ext g
  obtain ⟨c, hc⟩ := good C hC
  refine ⟨c, carry C c _ lC hC hc ?_, fun a ha => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨(g, g') ^ k, C.zpow_mem m k, show r (γ (g ^ k)) = q (j g) ^ k by rw [map_zpow, map_zpow, hp]⟩
  · obtain ⟨h, hh, rfl⟩ := (ker a).1 ha
    obtain ⟨h', m'⟩ := left h hh
    exact (hc _ (lC m')).symm.trans (h₀ _ m')

theorem whole [CompactSpace K] [CompactSpace K'] (q : K →* Δ) (q' : K' →* Δ) (cl : IsClosed {w : K × K' | e (.mk w.1) = .mk w.2}) (C : Subgroup (K × K')) (cC : IsClosed (C : Set (K × K')))
    (fn : ∀ x y y', (x, y) ∈ C → (x, y') ∈ C → y = y') (l : ∀ x, ∃ y, (x, y) ∈ C ∧ q' y = q x) (r : ∀ y, ∃ x, (x, y) ∈ C) {F : ι → K → Prop} (ch : Cheb F)
    (fr : ∀ᶠ v in cofinite, ∀ u, F v u → ∃ w ∈ C, IsConj w.1 u ∧ e (.mk w.1) = .mk w.2) : ∃ b, Carries q q' e b ⊤ := by
  have all (x : K) : x ∈ Prod.fst '' ((C : Set (K × K')) ∩ {w | e (.mk w.1) = .mk w.2}) := by
    by_contra h
    obtain ⟨v, ⟨u, o, f⟩, hv⟩ := ((ch.2 _ (isClosedMap_fst_of_compactSpace _ (cC.inter cl)).isOpen_compl ⟨x, h⟩).and_eventually fr).exists
    obtain ⟨w, m, c, ew⟩ := hv u f
    obtain ⟨a, rfl⟩ := isConj_iff.1 c
    obtain ⟨a', m', -⟩ := l a
    refine o ⟨(a, a') * w * (a, a')⁻¹, ⟨C.mul_mem (C.mul_mem m' m) (C.inv_mem m'), ?_⟩, rfl⟩
    exact (congrArg e (ConjClasses.mk_eq_mk_iff_isConj.2 c)).symm.trans (ew.trans (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a', rfl⟩)))
  have rel (x y) (m : (x, y) ∈ C) : e (.mk x) = .mk y := by
    obtain ⟨⟨_, y'⟩, ⟨m', h⟩, rfl⟩ := all x
    rw [fn _ y y' m m']
    exact h
  obtain ⟨b, hb⟩ := blocks p bij ⟨K⟩ ⟨K'⟩ (incl K) (incl K') C fun w m => ht _ _ (rel _ _ m)
  exact ⟨b, fun x _ => (l x).imp fun y h => ⟨hb (x, y) h.1, h.2, rel _ _ h.1⟩, fun y _ => (r y).imp fun x h => ⟨trivial, hb (x, y) h⟩⟩

end SectionsAndComplements.Close.Gr.Two.AgreeP
