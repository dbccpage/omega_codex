import Gln.Results.AllFields.MultiplicativeGroup.Main
import Gln.Results.AllFields.AffineReduction.AffineModel
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Step

open AffCoh

section

variable {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) (L : EtaleTripleLongExactSequence) (M : ModuleCat.{0} Λ) {O W G Z : Scheme.{0}} {p : W ⟶ O} {σ : O ⟶ W}

theorem surj_congr {γ : W ⟶ O} {U U' : O.Opens} {V V' : W.Opens} (h : U = U') (h' : V = V') {m} (s : Surjective (RelativeEtaleCohomology₂.pull γ U V M m)) :
    Surjective (RelativeEtaleCohomology₂.pull γ U' V' M m) := by
  subst h h'
  exact s

theorem le_of_triple {i : Z ⟶ O} {V' V T} (t : IsTriple i V' V T) : V' ≤ V := fun _ hx => (t.2.1.le hx).1

include H

theorem comp {γ : W ⟶ O} {δ : G ⟶ W} {ε : G ⟶ O} (w : δ ≫ γ = ε) {U V T} (h : γ ⁻¹ᵁ U ≤ V) (h' : δ ⁻¹ᵁ V ≤ T) (m x) :
    RelativeEtaleCohomology₂.pull δ V T M m (RelativeEtaleCohomology₂.pull γ U V M m x) = RelativeEtaleCohomology₂.pull ε U T M m x := by
  subst w
  exact (H.pull_comp γ δ U V T M m x h h').symm

theorem section_pull (w : σ ≫ p = 𝟙 O) {V P} (h : p ⁻¹ᵁ V ≤ P) (h' : σ ⁻¹ᵁ P ≤ V) (m x) : RelativeEtaleCohomology₂.pull σ P V M m (RelativeEtaleCohomology₂.pull p V P M m x) = x :=
  (comp H M w h h' m x).trans (H.pull_id V M m x)

theorem surj_open (j : G ⟶ W) [IsOpenImmersion j] (B P : W.Opens) (h : Set.range j = B) (m) (s : Surjective (RelativeEtaleCohomology₂.pull B.ι P (B.ι ⁻¹ᵁ P) M m)) :
    Surjective (RelativeEtaleCohomology₂.pull j P (j ⁻¹ᵁ P) M m) := fun x => by
  have r := h.trans B.range_ι.symm
  have a := IsOpenImmersion.isoOfRangeEq_hom_fac j B.ι r
  have b := IsOpenImmersion.isoOfRangeEq_inv_fac j B.ι r
  have a' : (IsOpenImmersion.isoOfRangeEq j B.ι r).hom ⁻¹ᵁ B.ι ⁻¹ᵁ P ≤ j ⁻¹ᵁ P := by rw [← Scheme.Hom.comp_preimage, a]
  have b' : (IsOpenImmersion.isoOfRangeEq j B.ι r).inv ⁻¹ᵁ j ⁻¹ᵁ P ≤ B.ι ⁻¹ᵁ P := by rw [← Scheme.Hom.comp_preimage, b]
  obtain ⟨y, hy⟩ := s (RelativeEtaleCohomology₂.pull (IsOpenImmersion.isoOfRangeEq j B.ι r).inv (j ⁻¹ᵁ P) _ M m x)
  exact ⟨y, by rw [← comp H M a le_rfl a', hy, section_pull H M (Iso.hom_inv_id _) b' a']⟩

theorem fibre (S : St_Sub Λ) (V : O.Opens) (h : ∀ (K : D Λ W) (J : D Λ O) (φ : DerivedArrowOver p 0 K J), φ.IsCartesianOfDegree → Bdd J → φ.IsPush) (m : ℕ) :
    Surjective (RelativeEtaleCohomology₂.pull p V (p ⁻¹ᵁ V) M m) := fun x => by
  obtain ⟨e, he⟩ := H.arrow
  obtain ⟨y, hy⟩ := ((h _ _ _ (Cont.ar_cartesian S p V M) (bounded_single₂ _)).acyc m m (zero_add _)).2 (e _ M m x)
  obtain ⟨y, rfl⟩ := (e V M m).surjective y
  exact ⟨y, (e _ M m).injective ((he p V _ M m y).trans hy)⟩

include L

theorem split (w : σ ≫ p = 𝟙 O) {U P V} (t : IsTriple σ U P V) (h : p ⁻¹ᵁ V ≤ P) (m) :
    Injective (RelativeEtaleCohomology₂.pull (𝟙 W) U P M m) ∧ Exact (RelativeEtaleCohomology₂.pull (𝟙 W) U P M m) (RelativeEtaleCohomology₂.pull σ P V M m) := by
  obtain ⟨δ, hδ⟩ := L Λ
  obtain ⟨i, e⟩ := (hδ _ _ _ _ t).1 M
  refine ⟨?_, (e m).1⟩
  cases m with
  | zero => exact i
  | succ m =>
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := ((e m).2.2 x).1 hx
    exact ((e m).2.1 y).2 ⟨_, section_pull H M w h t.2.2.ge m y⟩

theorem surj {q : G ⟶ O} {j : G ⟶ W} {e : O ⟶ G} (w : σ ≫ p = 𝟙 O) (w' : e ≫ q = 𝟙 O) (c : e ≫ j = σ) {U P U' P' V} (t : IsTriple σ U P V) (t' : IsTriple e U' P' V)
    (h : p ⁻¹ᵁ V ≤ P) (h' : q ⁻¹ᵁ V ≤ P') (hU : j ⁻¹ᵁ U ≤ U') (hP : j ⁻¹ᵁ P ≤ P') (m) (s : Surjective (RelativeEtaleCohomology₂.pull j P P' M m)) :
    Surjective (RelativeEtaleCohomology₂.pull j U U' M m) := fun x => by
  obtain ⟨i', e'⟩ := split H L M w' t' h' m
  obtain ⟨y, hy⟩ := s (RelativeEtaleCohomology₂.pull (𝟙 G) U' P' M m x)
  obtain ⟨z, rfl⟩ := ((split H L M w t h m).2 y).1 (by rw [← comp H M c hP t'.2.2.ge, hy, e'.apply_apply_eq_zero])
  refine ⟨z, i' ?_⟩
  rw [← hy, comp H M (Category.id_comp j) hU (le_of_triple t'), comp H M (Category.comp_id j) (le_of_triple t) hP]

theorem inj (w : σ ≫ p = 𝟙 O) (i : Z ⟶ O) [IsClosedImmersion i] {U P' P : W.Opens} {V' V : O.Opens} (t : IsTriple σ U P' V') (hP' : p ⁻¹ᵁ V' = P') (hP : p ⁻¹ᵁ V = P)
    (hV : (V' : Set O) = (V : Set O) \ Set.range i) (m) (s : Surjective (RelativeEtaleCohomology₂.pull (pullback.snd p i) (i ⁻¹ᵁ V) (pullback.snd p i ⁻¹ᵁ i ⁻¹ᵁ V) M m)) :
    Injective (RelativeEtaleCohomology₂.pull (𝟙 W) U P M (m + 1)) := by
  subst hP hP'
  have := t.1
  have sq := IsPullback.of_hasPullback p i
  obtain ⟨τ, τ₁, τ₂⟩ : ∃ τ : Z ⟶ pullback p i, τ ≫ pullback.fst p i = i ≫ σ ∧ τ ≫ pullback.snd p i = 𝟙 Z :=
    ⟨pullback.lift (i ≫ σ) (𝟙 Z) (by rw [Category.assoc, w, Category.comp_id, Category.id_comp]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have sq' : IsPullback i τ σ (pullback.fst p i) := IsPullback.of_bot (by rw [τ₂, w]; exact IsPullback.of_vert_isIso ⟨by simp⟩) τ₁.symm sq
  have t₁ : IsTriple σ (p ⁻¹ᵁ V ⊓ co σ) (p ⁻¹ᵁ V) V := ⟨this, rfl, by rw [← Scheme.Hom.comp_preimage, w]; rfl⟩
  have t₂ : IsTriple (pullback.fst p i) U (p ⁻¹ᵁ V ⊓ co σ) (pullback.fst p i ⁻¹ᵁ (p ⁻¹ᵁ V ⊓ co σ)) := ⟨inferInstance, by
    rw [t.2.1, range_snd sq.flip]
    exact Set.ext fun x => ⟨fun h => ⟨⟨(hV.le h.1).1, h.2⟩, (hV.le h.1).2⟩, fun h => ⟨hV.ge ⟨h.1.1, h.2⟩, h.1.2⟩⟩, rfl⟩
  have t₃ : IsTriple τ (pullback.fst p i ⁻¹ᵁ (p ⁻¹ᵁ V ⊓ co σ)) (pullback.snd p i ⁻¹ᵁ i ⁻¹ᵁ V) (i ⁻¹ᵁ V) := ⟨MorphismProperty.of_isPullback sq' this, by
    rw [range_snd sq', ← Scheme.Hom.comp_preimage, ← sq.w]
    rfl, by rw [← Scheme.Hom.comp_preimage τ, τ₂]; rfl⟩
  obtain ⟨δ, hδ⟩ := id L Λ
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← comp H M (Category.id_comp (𝟙 W)) (le_of_triple t₂) (le_of_triple t₁)] at hx
  obtain ⟨y, rfl⟩ := ((((hδ _ _ _ _ t₂).1 M).2 m).2.2 x).1 ((split H L M w t₁ le_rfl _).1 (hx.trans (map_zero _).symm))
  obtain ⟨i₃, e₃⟩ := split H L M τ₂ t₃ le_rfl m
  obtain ⟨z, hz⟩ := s (RelativeEtaleCohomology₂.pull (𝟙 _) _ _ M m y)
  have z0 : z = 0 := by rw [← section_pull H M τ₂ le_rfl t₃.2.2.ge m z, hz, e₃.apply_apply_eq_zero]
  rw [i₃ (a₁ := y) (a₂ := 0) (by rw [← hz, z0, map_zero, map_zero]), map_zero]

end

theorem complement {O O' : Scheme.{0}} {m} {D : Fin m → O.IdealSheafData} {V} (h : IsComplement D V) (e : O' ⟶ O) :
    IsComplement (fun a => (D a).comap e) (e ⁻¹ᵁ V) := by
  have h' : (V : Set O)ᶜ = ⋃ a, ((D a).support : Set O) := h
  refine (congrArg (fun T : Set O => e ⁻¹' T) h').trans (Set.preimage_iUnion.trans (Set.iUnion_congr fun a => ?_))
  rw [Scheme.IdealSheafData.support_comap]
  rfl

theorem diff {O : Scheme.{0}} {m} {D : Fin (m + 1) → O.IdealSheafData} {V' V} (h' : IsComplement D V') (h : IsComplement (fun a : Fin m => D a.succ) V) :
    (V' : Set O) = (V : Set O) \ Set.range (D 0).subschemeι := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  refine compl_injective (h'.trans (Set.ext fun x => ?_))
  have e : x ∉ (V : Set O) ↔ ∃ a : Fin m, x ∈ ((D a.succ).support : Set O) := (Set.ext_iff.1 h x).trans Set.mem_iUnion
  rw [Set.mem_iUnion, Fin.exists_fin_succ, ← e, Set.mem_compl_iff, Set.mem_diff]
  tauto

variable {k : CharactersWithLocalConditions.Fld} {X Y Z : Scheme.{0}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {h : Z ⟶ Spec (.of k)}

theorem normalCone_baseChangeMap_comp {a : Z ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ X} (w : a ≫ b = c) (ha : a ≫ g = h) (hb : b ≫ f = g) (hc : c ≫ f = h) :
    UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha ≫ UnitarySimilitudeShimura.bcMap _ b hb = UnitarySimilitudeShimura.bcMap _ c hc := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Tr.bcMap_fst₂, ← Category.assoc, Tr.bcMap_fst₂, Tr.bcMap_fst₂, Category.assoc, w]
  · rw [Category.assoc, Tr.bc_snd, Tr.bc_snd, Tr.bc_snd]

theorem baseChange_triple_fibreOpen {i : Y ⟶ X} (w : i ≫ f = g) {V' V T} (t : IsTriple i V' V T) :
    IsTriple (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i w) (fibreOpen f V') (fibreOpen f V) (fibreOpen g T) := by
  subst w
  exact Rel.triple f t

end Step

open Step AffCoh in
theorem step : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_Chg → St_Filt → St_Rels → St_Deform → St_Fibre → St_Restrict → St_Gm → St_All → St_Step := by
  intro S H L C F R hD hF hR hG A k _ ℓ hℓ O W f m D p s V' V i hf d c' c
  obtain ⟨Y, j, o, r, u⟩ : ∃ (Y : Scheme.{0}) (j : Y ⟶ W), IsOpenImmersion j ∧ Set.range j = W.basicOpen s ∧ IsGm (j ≫ p) (fn j s) :=
    ⟨_, _, inferInstance, Scheme.Opens.range_ι _, d.1⟩
  obtain ⟨e, e₁, -, e₃⟩ := GmLimit.unit u
  have a := hD.affine f m D p s d
  have := a.1
  have := (GmLimit.affine u).1
  have G := hG k ℓ f _ _ V' i hf u
  have w : (e ≫ j) ≫ p = 𝟙 O := (Category.assoc _ _ _).trans e₁
  have : IsClosedImmersion ((e ≫ j) ≫ p) := w ▸ inferInstance
  have : IsClosedImmersion (e ≫ j ≫ p) := e₁ ▸ inferInstance
  have : IsClosedImmersion (e ≫ j) := .of_comp _ p
  have t : IsTriple (e ≫ j) (p ⁻¹ᵁ V' ⊓ co (e ≫ j)) (p ⁻¹ᵁ V') V' := ⟨this, rfl, by rw [← Scheme.Hom.comp_preimage, w]; rfl⟩
  have t' : IsTriple e ((j ≫ p) ⁻¹ᵁ V' ⊓ Scheme.basicOpen _ (fn j s - 1)) ((j ≫ p) ⁻¹ᵁ V') V' :=
    ⟨.of_comp e (j ≫ p), by rw [TopologicalSpace.Opens.coe_inf, e₃]; rfl, by rw [← Scheme.Hom.comp_preimage, e₁]; rfl⟩
  have hU : j ⁻¹ᵁ (p ⁻¹ᵁ V' ⊓ co (e ≫ j)) ≤ (j ≫ p) ⁻¹ᵁ V' ⊓ Scheme.basicOpen _ (fn j s - 1) := fun x hx =>
    t'.2.1.ge ⟨hx.1, fun ⟨y, hy⟩ => hx.2 ⟨y, (Scheme.Hom.comp_apply _ _ _).trans (congrArg j hy)⟩⟩
  have hV : 𝟙 W ⁻¹ᵁ (p ⁻¹ᵁ V' ⊓ co (e ≫ j)) ≤ p ⁻¹ᵁ V := fun x hx => ((diff c' c).le hx.1).1
  have wj : j ≫ p ≫ f = (j ≫ p) ≫ f := (Category.assoc _ _ _).symm
  have we : e ≫ (j ≫ p) ≫ f = f := by rw [← Category.assoc, e₁, Category.id_comp]
  have wσ : (e ≫ j) ≫ p ≫ f = f := by rw [← Category.assoc, w, Category.id_comp]
  have hu := (R k ℓ).pull j wj _ _ (i + 1) hU
  have hv := (R k ℓ).pull (𝟙 W) (Category.id_comp (p ≫ f)) _ _ (i + 1) hV
  have hl : (ℓ : CharactersWithLocalConditions.Qb) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  have := Over.qs hf
  have d' := hD.bc f _ _ _ m D p s _ _ (IsPullback.of_hasPullback f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) (Tr.isPullback_bcMap₂ (f := f) p rfl) d
  have w' := (normalCone_baseChangeMap_comp (f := f) w wσ rfl (Category.id_comp f)).trans (Tr.bcMap_id₂ _)
  have pre (T) := Tr.bcMap_preimage_fibreOpen (f := f) p rfl T
  refine F.trans G (F.trans (F.surj _ (TowerLimits.map hu) (TowerLimits.surj' hu (A k ℓ _ _ (GmLimit.finiteType hf a) _).choose_spec.1 fun n => ?_))
    (F.inj _ (TowerLimits.map hv) (TowerLimits.inj hv fun n => ?_)))
  · have : IsOpenImmersion (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) j wj) := MorphismProperty.of_isPullback (Tr.isPullback_bcMap₂ j wj) o
    refine surj (H _) L (Zn ℓ n) w' ((normalCone_baseChangeMap_comp (f := f) e₁ we rfl (Category.id_comp f)).trans (Tr.bcMap_id₂ _)) (normalCone_baseChangeMap_comp rfl we wj wσ) (baseChange_triple_fibreOpen wσ t) (baseChange_triple_fibreOpen we t')
      (pre V').le (Tr.bcMap_preimage_fibreOpen _ _ V').le (Rel.bcMap_preimage_fibreOpen_le j wj hU) (Rel.bcMap_preimage_fibreOpen_le j wj (Scheme.Hom.comp_preimage j p V').ge) _ ?_
    refine (Over.transfer C ℓ _ _ _ ((Tr.bcMap_preimage_fibreOpen j wj _).trans (congrArg _ (Scheme.Hom.comp_preimage j p V').symm)) _ n).2 fun n => ?_
    refine surj_open (H _) _ _ (Scheme.basicOpen _ (fn (pullback.fst (p ≫ f) _) s)) _ (by rw [Tr.range_bcMap₂, r, ← Scheme.preimage_basicOpen_top]; rfl) _ ?_
    exact surj_congr _ (pre V') (by rw [Scheme.Hom.comp_preimage, pre]) (hR (ZMod (ℓ ^ (n + 1))) CharactersWithLocalConditions.Qb hl _ m _ _ _ _ d' (complement c' _) _).2
  · have b : relPull (p ≫ f) ℓ (𝟙 W) (Category.id_comp _) (p ⁻¹ᵁ V' ⊓ co (e ≫ j)) (p ⁻¹ᵁ V) (i + 1) n = RelativeEtaleCohomology₂.pull (𝟙 _) _ _ (Zn ℓ n) _ :=
      congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) _) (Tr.bcMap_id₂ _)
    rw [b]
    refine inj (H _) L (Zn ℓ n) w' _ (baseChange_triple_fibreOpen wσ t) (pre V') (pre V) (diff (complement c' _) (complement c _)) i ?_
    refine (Over.transfer C ℓ _ _ _ rfl _ n).2 fun n => Step.fibre (H _) _ (S _) _ ?_ _
    exact hF (ZMod (ℓ ^ (n + 1))) _ m _ _ _ _ _ _ ((Aff.inv ℓ CharactersWithLocalConditions.Qb).pull (pullback.snd f _)) d' (Scheme.IdealSheafData.range_subschemeι _).le
      (IsPullback.of_hasPullback _ _)

end MainClauses.ArithmeticGeometry.Mixed
