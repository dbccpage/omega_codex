import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelPointCounts
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.PlaceIdealPointEquiv
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.KernelSplittingProjector
open _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace _root_.UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : AbelianSchemeWithAction O κ g}
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {Y₁ Y₂ : AbelianSchemeWithAction O κ g} {u : W}
theorem chainQ (hQ : VerschiebungTangentKernelBound) {u : W} {M : ℕ} {A A' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M A A') {a₁ : Hom A'.X Y₁.X}
    {a₂ : Hom A'.X Y₂.X} (q₁ : IsLinearQuasiInvertible a₁) (q₂ : IsLinearQuasiInvertible a₂) (hM : 2 ≤ M) {X₀ : AbelianSchemeWithAction O κ g} {c₀ : Cl.Pic X₀.X.A} {t₀ : ℕ} (π₀ : Hom X₀.X A.X) (qπ₀ : IsLinearQuasiInvertible π₀) (ht₀ : ¬ L.l ∣ t₀)
    (p₀ : IsPol X₀ c₀ t₀) (hR₀ : L.HasHeightAndDimension X₀) (hE : L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c u) X₀ κ)
    (k₁ : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u τ.V)) (k₂ : (L.KernelAtPlace u a₂).le (L.KernelAtPlace u τ.V)) (z₁ : ∀ x, L.KernelAtPlace u a₁ κ x → x = 0)
    (z₂ : ∀ x, L.KernelAtPlace u a₂ κ x → x = 0) : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u a₂) ∨ (L.KernelAtPlace u a₂).le (L.KernelAtPlace u a₁) := by
  obtain ⟨d₀⟩ := (lieEx_holds κ g A'.X).1
  obtain ⟨e₁, h₁⟩ := exists_degreeAt₂ L K u a₁ q₁
  obtain ⟨e₂, h₂⟩ := exists_degreeAt₂ L K u a₂ q₂
  obtain ⟨e, he⟩ := exists_degreeAt₂ L K u τ.V (tv L K hl τ)
  obtain ⟨B, ⟨ρ⟩⟩ := (K.tw O W L g κ hl).1 (e₁ + e₂) A'
  obtain ⟨B₁, ⟨ρ₁⟩⟩ := (K.tw O W L g κ hl).1 1 A'
  obtain ⟨n', -, ho⟩ := (K.fs κ g A'.X d₀ _ _ he).1 g B.X ρ.F
  have hf : Module.finrank κ (L.TangentKernelAt u A' d₀ τ.V) ≤ 1 :=
    hQ O W L g κ hl u M X₀ A A' c₀ t₀ π₀ τ d₀ (by omega) ht₀ p₀ qπ₀ hR₀ hE
  have mem : ∀ v, TanIn d₀ ((L.KernelAtPlace u τ.V).ker ρ.F) v → v ∈ L.TangentKernelAt u A' d₀ τ.V := fun v hv =>
    (((K.dz O W L g κ hl u A' B₁ ρ₁ d₀).2.1 A τ.V (tv L K hl τ).1).1 v).2 fun h => (hv h).1
  exact ((K.fs κ g A'.X d₀ _ _ ho).2.2.2.2.1 ⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u _ κ, map_zero _⟩
    (fun x hx => fr_inj L ρ hx.2)).1 (fun v v' hv hv' => IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace.ind_no L K hl hf (mem v hv) (mem v' hv')) _ _ _ _ h₁ h₂
    (fun T _ _ x hx => ⟨k₁ T x hx, (fr_kill L K hl ρ d₀ h₁ (Nat.le_add_right _ _) z₁ T x hx).2⟩)
    (fun T _ _ x hx => ⟨k₂ T x hx, (fr_kill L K hl ρ d₀ h₂ (Nat.le_add_left _ _) z₂ T x hx).2⟩)
theorem divides_or_divides_of_kernel_points_eq (hQ : VerschiebungTangentKernelBound) {r t : ℕ} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t)
    (p₂ : IsPol Y₂ c₂ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) (hE : L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c u) X κ)
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint X u x ∨ L.IsPrimaryPoint X (L.c u) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) :
    L.DividesAtPlace u f₁ f₂ ∨ L.DividesAtPlace u f₂ f₁ := by
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₁, h₁⟩ := exists_degreeAt₂ L K (L.c u) f₁ q₁
  obtain ⟨d₂, h₂⟩ := exists_degreeAt₂ L K (L.c u) f₂ q₂
  obtain ⟨M, hM⟩ : ∃ M, M = d₁ + d₂ + 2 := ⟨_, rfl⟩
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨Y₁', ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 M Y₁
  obtain ⟨Y₂', ⟨τ₂⟩⟩ := (K.tw O W L g κ hl).1 M Y₂
  obtain ⟨f₁', m₁⟩ := existenceProperty L K hl τ τ₁ f₁
  obtain ⟨f₂', m₂⟩ := existenceProperty L K hl τ τ₂ f₂
  have D₁ := twist_dvdAt_comp_verschiebung L K hl τ τ₂ ht pX p₁ a₁ a₂ m₂ h₁ (by omega) fun x hx h => (H x (Or.inr hx)).1 h
  have D₂ := twist_dvdAt_comp_verschiebung L K hl τ τ₁ ht pX p₂ a₂ a₁ m₁ h₂ (by omega) fun x hx h => (H x (Or.inr hx)).2 h
  obtain ⟨A, π, qπ, hk⟩ := quot_int L K u q₁ q₂.1
  obtain ⟨β₁, b₁, u₁, e₁⟩ : L.DividesAtPlace u π f₁ := (divides_iff_kernel_le L K qπ q₁.1).2 fun T _ _ y hy => ((hk T y).1 hy.1).1
  obtain ⟨β₂, b₂, u₂, e₂⟩ : L.DividesAtPlace u π f₂ := (divides_iff_kernel_le L K qπ q₂.1).2 fun T _ _ y hy => ⟨((hk T y).1 hy.1).2, hy.2⟩
  obtain ⟨A', ⟨τA⟩⟩ := (K.tw O W L g κ hl).1 M A
  obtain ⟨π', mπ⟩ := existenceProperty L K hl τ τA π
  obtain ⟨b₁', n₁⟩ := existenceProperty L K hl τA τ₁ b₁
  obtain ⟨b₂', n₂⟩ := existenceProperty L K hl τA τ₂ b₂
  have E₁ := tw_fac L K hl m₁ mπ n₁ e₁
  have E₂ := tw_fac L K hl m₂ mπ n₂ e₂
  have qπ' : IsLinearQuasiInvertible π' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl mπ).1 ▸ q_comp qπ (tq L K hl τA))
  have qf₁ : IsLinearQuasiInvertible f₁' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₁).1 ▸ q_comp q₁ (tq L K hl τ₁))
  have qf₂ : IsLinearQuasiInvertible f₂' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₂).1 ▸ q_comp q₂ (tq L K hl τ₂))
  have qb₁ : IsLinearQuasiInvertible b₁' := q_cancel qπ' (E₁ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) qf₁)
  have qb₂ : IsLinearQuasiInvertible b₂' := q_cancel qπ' (E₂ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) qf₂)
  have lV := (tv L K hl τA).1
  have K₁ := tw_kill L K hl mπ qπ' q₁ u₂ e₁ E₂ D₁
  have K₂ := tw_kill L K hl mπ qπ' q₂ u₁ e₂ E₁ D₂
  have lb₁ : IsOrderLinearHom A'.i Y₁.i (Hom.comp b₁ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₁ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) q₁))).1
  have lb₂ : IsOrderLinearHom A'.i Y₂.i (Hom.comp b₂ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₂ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) q₂))).1
  have kV : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), L.IsPrimaryPoint A' u x → Hom.app (Hom.comp b₁ τA.V) _ x = 0 →
      Hom.app (Hom.comp b₂ τA.V) _ x = 0 → Hom.app τA.V _ x = 0 := fun T _ _ x hp h₁ h₂ =>
    int_triv L K q₁ q₂ qπ hk u₁ u₂ e₁ e₂ ⟨h₁, primaryAt_map_over_field L lV hp⟩ h₂
  have app0 : ∀ {Y Y' : AbelianSchemeWithAction O κ g} (τ' : L.FrobeniusTwistData₃ M Y Y') {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X}, τA.Map τ' b b' →
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), Hom.app b' _ x = 0 → Hom.app (Hom.comp b τA.V) _ x = 0 :=
    fun τ' _ _ hm T _ _ x h => by rw [(map_comm_frobenius_verschiebung L K hl hm).2, Hom.comp_app, h, map_zero]
  have k₁ : (L.KernelAtPlace u b₁').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 (app0 τ₁ n₁ T x hx.1) ((divides_iff_kernel_le L K qb₁ lb₂).1 K₂ T x hx).1, hx.2⟩
  have k₂ : (L.KernelAtPlace u b₂').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 ((divides_iff_kernel_le L K qb₂ lb₁).1 K₁ T x hx).1 (app0 τ₂ n₂ T x hx.1), hx.2⟩
  have hk' : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace u f₂ T x ∧ Hom.app f₁ _ x = 0 :=
    fun T _ _ x => (hk T x).trans ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩
  have z₁ : ∀ x, L.KernelAtPlace u b₁' κ x → x = 0 := fun x hx => tw_pts L K hl n₁
    (fun y hy => no_pts L K qπ hk u₁ e₁ (fun y p h => (H y (Or.inl p)).1 h) hy) hx
  have z₂ : ∀ x, L.KernelAtPlace u b₂' κ x → x = 0 := fun x hx => tw_pts L K hl n₂
    (fun y hy => no_pts L K qπ hk' u₂ e₂ (fun y p h => (H y (Or.inl p)).2 h) hy) hx
  rcases chainQ L K hl hQ τA qb₁ qb₂ (by omega) π qπ ht pX hR hE k₁ k₂ z₁ z₂ with h | h
  · left
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₁ qb₂.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₁ m₂ q₁ q₂.1 (dividesAt_trans L (dvR L qf₁.1 β₁) (dividesAt_trans L d (dvL L u₂)))
  · right
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₂ qb₁.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₂ m₁ q₂ q₁.1 (dividesAt_trans L (dvR L qf₂.1 β₂) (dividesAt_trans L d (dvL L u₁)))
end UnitaryCusps.PlaceIdealPointEquiv
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.PlaceIdealPointEquiv
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace _root_.UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A}
theorem at_of (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a ≤ 2 * Rank.r) : L.AtW w 1 c (C.y a).c (C.y a).f :=
  (C.typ a (Finset.mem_range.2 (by omega))).2.toAtW
theorem kernel_mono_at_place (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c jA) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * Rank.r) {x : X.X.P κ}
    (hx : L.IsPrimaryPoint X w x) (h : Hom.app (C.y a).f _ x = 0) : Hom.app (C.y b).f _ x = 0 := by
  have D := C.dv a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega)) hab
  exact ((divides_iff_kernel_le L K (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C (by omega))) (at_of C hb).lin).1 D κ x ⟨h, hx⟩).1
theorem kernel_antitone_at_conjugate_place (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c jA) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * Rank.r) {x : X.X.P κ} (hx : L.IsPrimaryPoint X (L.c w) x) (h : Hom.app (C.y b).f _ x = 0) :
    Hom.app (C.y a).f _ x = 0 := by
  have D := C.dv a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega)) hab
  have D' := ((hA O W L g κ w t X c (C.y a) (C.y b) ht C.pol (at_of C (by omega)) (at_of C hb)).1).1 D
  exact ((divides_iff_kernel_le L K (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C hb)) (at_of C (by omega)).lin).1 D' κ x ⟨h, hx⟩).1
theorem eqv_pts (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C C' : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a ≤ 2 * Rank.r)
    (E : L.Eqv w (C.y a).f (C'.y a).f) (x : X.X.P κ) (hx : L.IsPrimaryPoint X w x ∨ L.IsPrimaryPoint X (L.c w) x) :
    Hom.app (C.y a).f _ x = 0 ↔ Hom.app (C'.y a).f _ x = 0 := by
  have q := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C ha)
  have q' := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C' ha)
  rcases hx with hx | hx
  · exact ⟨fun h => ((divides_iff_kernel_le L K q q'.1).1 E.1 κ x ⟨h, hx⟩).1, fun h => ((divides_iff_kernel_le L K q' q.1).1 E.2 κ x ⟨h, hx⟩).1⟩
  · have A1 := ((hA O W L g κ w t X c (C.y a) (C'.y a) ht C.pol (at_of C ha) (at_of C' ha)).1).1 E.1
    have A2 := ((hA O W L g κ w t X c (C'.y a) (C.y a) ht C.pol (at_of C' ha) (at_of C ha)).1).1 E.2
    exact ⟨fun h => ((divides_iff_kernel_le L K q q'.1).1 A2 κ x ⟨h, hx⟩).1, fun h => ((divides_iff_kernel_le L K q' q.1).1 A1 κ x ⟨h, hx⟩).1⟩
theorem not_etale_and_dualEtale_of_rank (hl : (L.l : κ) = 0) (hT : StepTypeClassification) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ}
    (ha : a + 1 ≤ 2 * Rank.r) : ¬ (C.StE κ a (a + 1) ∧ C.StM κ a (a + 1)) :=
  ((hT O W L g κ hl (residueEmbeddings L κ hl) w t X c jA C ht hR).1 a (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega))).1
end UnitaryCusps.PlaceIdealPointEquiv
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem factQ_of (K : IwahoriModel.LocalIsogenyCalculus) (hQ : VerschiebungTangentKernelBound) : FactQ := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ d ht hR pX p₁ p₂ a₁ a₂ _ hE h₁ h₂ H
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ w X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ w X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  have fw := (K.fw O W L g κ w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 a₁ a₂
  have fin : L.DividesAtPlace w f₁ f₂ ∨ L.DividesAtPlace w f₂ f₁ → IsoBy c₁ c₂ f₁ f₂ := by
    rintro (h | h)
    · exact fw (Or.inl ⟨h, ((K.dg O W L g κ w X Y₁ Y₂ f₁ q₁).2.2.2.1 f₂ d d q₂ h₁ h₂ h).2 rfl⟩)
    · exact fw (Or.inl ⟨((K.dg O W L g κ w X Y₂ Y₁ f₂ q₂).2.2.2.1 f₁ d d q₁ h₂ h₁ h).2 rfl, h⟩)
  exact fin (UnitaryCusps.PlaceIdealPointEquiv.divides_or_divides_of_kernel_points_eq L K hl hQ ht hR pX p₁ p₂ a₁ a₂ hE H)
theorem chnRig_of (K : IwahoriModel.LocalIsogenyCalculus) (hF : IwahoriModel.OrdinaryIsogenyDeterminedByPoints) (hT : StepTypeClassification) (hA : ConjugatePlaceDvdReversal) : OrdinaryBlockMiddleRigidity := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t i X c C C' ht hR hO hO' hi E0 E2 hty
  have h1 : i + 1 ≤ 2 * Rank.r := by omega
  have dg : ∀ D : IsogenyChainAtPlace L w t X c jA, L.HasKernelDegreeAtPlace w (D.y (i + 1)).f (i + 1) := fun D => by
    have := (D.typ (i + 1) (Finset.mem_range.2 (by omega))).2.dg
    rwa [Nat.sub_sub_self h1] at this
  refine hF O W L g κ hl w 1 t X _ _ c _ _ _ _ (i + 1) ht hR C.pol (C.y (i + 1)).pol (C'.y (i + 1)).pol
    (UnitaryCusps.PlaceIdealPointEquiv.at_of C h1) (UnitaryCusps.PlaceIdealPointEquiv.at_of C' h1) hO hO' (dg C) (dg C') fun x hx => ?_
  have P0 := UnitaryCusps.PlaceIdealPointEquiv.eqv_pts K hA ht C C' (by omega) E0 x hx
  have P2 := UnitaryCusps.PlaceIdealPointEquiv.eqv_pts K hA ht C C' hi E2 x hx
  rcases hty with ⟨e1, m1, e1', m1'⟩ | ⟨m1, e1, m1', e1'⟩
  · rcases hx with hx | hx
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StM κ (i + 1) (i + 2) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y (i + 2)).f _ x = 0) := fun D m =>
        ⟨UnitaryCusps.PlaceIdealPointEquiv.kernel_mono_at_place K D (by omega) hi hx, fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank (a := i + 1) hl hT ht hR D (by omega) ⟨⟨x, hx, h, hn⟩, m⟩⟩
      rw [S C m1, S C' m1']
      exact P2
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StE κ i (i + 1) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y i).f _ x = 0) := fun D e =>
        ⟨UnitaryCusps.PlaceIdealPointEquiv.kernel_antitone_at_conjugate_place K hA ht D (by omega) h1 hx, fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank hl hT ht hR D h1 ⟨e, ⟨x, hx, h, hn⟩⟩⟩
      rw [S C e1, S C' e1']
      exact P0
  · rcases hx with hx | hx
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StM κ i (i + 1) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y i).f _ x = 0) := fun D m =>
        ⟨fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank hl hT ht hR D h1 ⟨⟨x, hx, h, hn⟩, m⟩, UnitaryCusps.PlaceIdealPointEquiv.kernel_mono_at_place K D (by omega) h1 hx⟩
      rw [S C m1, S C' m1']
      exact P0
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StE κ (i + 1) (i + 2) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y (i + 2)).f _ x = 0) := fun D e =>
        ⟨fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank (a := i + 1) hl hT ht hR D (by omega) ⟨e, ⟨x, hx, h, hn⟩⟩,
          UnitaryCusps.PlaceIdealPointEquiv.kernel_antitone_at_conjugate_place K hA ht D (by omega) hi hx⟩
      rw [S C e1, S C' e1']
      exact P2
end UnitaryVanishing
end
end
