import Gln.Results.Clauses.Motives.ChowGeometry.GraphClosure
import Gln.Results.Clauses.Schemes.ProjectiveSpace.LinearSegreMaps
import Gln.Results.Clauses.Schemes.ProjectiveSpace.IntegralProducts
import Gln.Results.Clauses.Motives.ChowGeometry.DegreeOnFibre

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MvPolynomial
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.One

attribute [local instance] MvPolynomial.gradedAlgebra

section schemes

variable {S T T' O P W W' : Scheme.{0}}

theorem of_isPullback (Q : MorphismProperty Scheme.{0}) [Q.IsStableUnderBaseChange] {s : O ⟶ T} {g : O ⟶ W} {k : T ⟶ P} {i : W ⟶ P} [IsOpenImmersion i]
    (sq : IsPullback s g k i) (h : Q g) {s' : T' ⟶ T} {g' : T' ⟶ W'} {w : W' ⟶ P} (sq' : IsPullback s' g' k w) (le : Set.range w ⊆ Set.range i) : Q g' := by
  rw [← IsOpenImmersion.lift_fac i w le] at sq'
  have e := sq'.w.trans (Category.assoc _ _ _).symm
  exact MorphismProperty.of_isPullback (IsPullback.of_right ((sq.lift_fst _ _ e).symm ▸ sq') (sq.lift_snd _ _ e) sq) h

theorem card_fibre {s : O ⟶ T} {g : O ⟶ W} {k : T ⟶ P} {i : W ⟶ P} (sq : IsPullback s g k i) (p : S ⟶ W) :
    Nat.card {x : S ⟶ O // x ≫ g = p} = Nat.card {x : S ⟶ T // x ≫ k = p ≫ i} :=
  Nat.card_congr ⟨fun x => ⟨x.1 ≫ s, by rw [Category.assoc, sq.w, ← Category.assoc, x.2]⟩, fun x => ⟨sq.lift x.1 p x.2, sq.lift_snd _ _ _⟩,
    fun x => Subtype.ext (sq.hom_ext (sq.lift_fst _ _ _) ((sq.lift_snd _ _ _).trans x.2.symm)), fun x => Subtype.ext (sq.lift_fst _ _ _)⟩

theorem isPullback_dense {s : O ⟶ T} {g : O ⟶ W} {k : T ⟶ P} {i : W ⟶ P} [IsSeparated k] [IsOpenImmersion s] [IsDominant s] [IsOpenImmersion i] [IsProper g]
    (w : s ≫ k = g ≫ i) : IsPullback s g k i := by
  let l : O ⟶ pullback k i := pullback.lift s g w
  have fst : l ≫ pullback.fst _ _ = s := pullback.lift_fst _ _ _
  have snd : l ≫ pullback.snd _ _ = g := pullback.lift_snd _ _ _
  have : IsProper (l ≫ pullback.snd _ _) := by rwa [snd]
  have : IsProper l := IsProper.of_comp l (pullback.snd _ _)
  have : IsOpenImmersion (l ≫ pullback.fst _ _) := by rwa [fst]
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l (pullback.fst _ _)
  have : IsDominant (l ≫ pullback.fst _ _) := by rwa [fst]
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst _ _)
  have : IsIso l := (isIso_iff_isOpenImmersion_and_surjective l).mpr ⟨inferInstance, ⟨by
    rw [← Set.range_eq_univ, ← l.isClosedMap.isClosed_range.closure_eq]
    exact l.denseRange.closure_eq⟩⟩
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso l) fst snd

end schemes

variable (κ : Type) [Field κ] (d e : ℕ)

theorem chart : ∃ j : Sp (MvPolynomial (Fin d) κ) ⟶ Space κ d, IsOpenImmersion j ∧ j ≫ Space.π κ d = spectrumMap₂ C ∧
    HasCoords (B := .of (MvPolynomial (Fin d) κ)) j (Fin.cons 1 X) := by
  let ε := RingEquiv.ofBijective _ (DeRhamComparison.ProjectiveSpaceSmooth.bijective_chart κ (N := d) 0)
  have : IsIso (CommRingCat.ofHom ε.symm.toRingHom) := ε.symm.toCommRingCatIso.isIso_hom
  refine ⟨Spec.map (CommRingCat.ofHom ε.symm.toRingHom) ≫ Proj.awayι _ (X 0) (X_mem 0) one_pos, inferInstance, (HomogeneousCoordinates.chart_π (B := .of _) 0 _).trans ?_,
    0, _, rfl, isUnit_one, fun l => (mul_one _).trans (ε.symm_apply_eq.2 ?_)⟩
  · exact congrArg spectrumMap₂ (RingHom.ext fun r => ε.symm_apply_eq.2 (eval₂Hom_C _ _ r).symm)
  · cases l using Fin.cases with
    | zero => exact (HomogeneousCoordinates.ratio_self 0).trans (map_one ε).symm
    | succ l => exact (eval₂Hom_X' _ (fun j => ratio 0 ((0 : Fin (d + 1)).succAbove j)) l).symm

theorem affine : IsPullback (spectrumMap₂ (rename (R := κ) (Fin.castAdd (n := d) e)).toRingHom) (spectrumMap₂ (rename (R := κ) (Fin.natAdd (m := e) d)).toRingHom) (spectrumMap₂ C) (spectrumMap₂ C) := by
  refine isPullback_SpecMap_of_isPushout _ _ _ _ ⟨⟨CommRingCat.hom_ext (RingHom.ext fun r => by simp)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (eval₂Hom (s.inl.hom.comp C) (Fin.addCases (fun i => s.inl.hom (X i)) fun i => s.inr.hom (X i)))) (fun s => ?_) (fun s => ?_) fun s m a b => ?_⟩⟩
  · exact CommRingCat.hom_ext (ringHom_ext (fun r => by simp) fun i => by simp)
  · exact CommRingCat.hom_ext (ringHom_ext (fun r => by simpa using congrArg (fun f => f.hom r) s.condition) fun i => by simp)
  · refine CommRingCat.hom_ext (ringHom_ext (fun r => by simp [← a]) fun i => ?_)
    cases i using Fin.addCases <;> simp [← a, ← b]

def left : Fin (d + 1) → Fin (d + e + 1) := Fin.cons 0 fun i => (i.castAdd e).succ

def right : Fin (e + 1) → Fin (d + e + 1) := Fin.cons 0 fun i => (i.natAdd d).succ

theorem common : ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ Space κ (d + e)) (l : Spec B ⟶ pullback (Space.π κ d) (Space.π κ e)) (u : Fin (d + e + 1) → B),
    Nonempty (Spec B) ∧ IsOpenImmersion i ∧ IsOpenImmersion l ∧ i ≫ Space.π κ _ = l ≫ pullback.fst _ _ ≫ Space.π κ d ∧ HasCoords i u ∧
      HasCoords (l ≫ pullback.fst _ _) (u ∘ left d e) ∧ HasCoords (l ≫ pullback.snd _ _) (u ∘ right d e) := by
  obtain ⟨i, _, hi, ci⟩ := chart κ (d + e)
  obtain ⟨a, oa, ha, ca⟩ := chart κ d
  obtain ⟨b, ob, hb, cb⟩ := chart κ e
  have := MorphismProperty.pullbackMap (P := @IsOpenImmersion) oa ob ha.symm hb.symm
  refine ⟨_, i, (affine κ d e).isoPullback.hom ≫ pullback.map _ _ _ _ a b (𝟙 _) ((Category.comp_id _).trans ha.symm) ((Category.comp_id _).trans hb.symm), _,
    inferInstance, inferInstance, inferInstance, ?_, ci, ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc, IsPullback.isoPullback_hom_fst_assoc, hi, ha, ← Spec.map_comp]
    exact congrArg spectrumMap₂ (RingHom.ext fun r => (rename_C _ r).symm)
  · rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    convert ca.comp (CommRingCat.ofHom (rename (Fin.castAdd e)).toRingHom) using 1
    funext l
    cases l using Fin.cases <;> simp [left]
  · rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
    convert cb.comp (CommRingCat.ofHom (rename (Fin.natAdd d)).toRingHom) using 1
    funext l
    cases l using Fin.cases <;> simp [right]

variable {κ d e} {X Y Z O W : Scheme.{0}} {m m' : ℕ}

theorem closure {z : Z ⟶ Sp κ} (hz : IsPrime d z) (j : O ⟶ Z) (g : O ⟶ W) (i : W ⟶ Space κ d) [IsOpenImmersion j] [IsOpenImmersion i] [IsFinite g] [Etale g] [Nonempty O]
    (w : g ≫ i ≫ Space.π κ d = j ≫ z) (card : ∀ p : Sp κ ⟶ W, p ≫ i ≫ Space.π κ d = 𝟙 _ → Nat.card {x : Sp κ ⟶ O // x ≫ g = p} = m) :
    ∃ (T : Scheme.{0}) (ρ : T ⟶ Z) (k : T ⟶ Space κ d), IsPrime d (ρ ≫ z) ∧ IsBirational ρ ∧ k ≫ Space.π κ d = ρ ≫ z ∧ HasDegree k m ∧
      ∃ (L : Type) (_ : Field L) (s : Sp L ⟶ T) (t : Sp L ⟶ O), IsDominant s ∧ s ≫ ρ = t ≫ j ∧ s ≫ k = t ≫ g ≫ i := by
  have ne : Nonempty j.opensRange := (Set.range_nonempty j).to_subtype
  obtain ⟨T, ρ, k, h, hT, iso, fac, -⟩ := (st_graph st_maps κ).2.1 d Z z j.opensRange d (j.isoOpensRange.inv ≫ g ≫ i) hz ne (by
    rw [Category.assoc, Category.assoc, w, Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι_assoc])
  let s : O ⟶ T := j.isoOpensRange.hom ≫ inv (ρ ∣_ j.opensRange) ≫ (ρ ⁻¹ᵁ j.opensRange).ι
  have sρ : s ≫ ρ = j := by simp only [s, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have sk : s ≫ k = g ≫ i := by simp only [s, Category.assoc, fac, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have := hT.1
  have := isIntegral_of_isOpenImmersion s
  have : IsDominant s := ⟨s.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsSeparated (k ≫ Space.π κ d) := by
    obtain ⟨n, c, _, hc⟩ := hT.2.1
    have := Space.isProper κ n
    rw [← h, ← hc]
    infer_instance
  have := IsSeparated.of_comp k (Space.π κ d)
  have sq := isPullback_dense sk
  have sq' := (isPullback_morphismRestrict k i.opensRange).flip
  have : IsDominant (O.fromSpecResidueField (genericPoint O)) := ⟨by
    rw [DenseRange, Scheme.range_fromSpecResidueField, dense_iff_closure_eq]
    exact genericPoint_closure O⟩
  refine ⟨T, ρ, k, hT, ⟨_, ne, iso⟩, h.symm, ⟨i.opensRange, ⟨⟨_, g (Classical.arbitrary O), rfl⟩⟩, of_isPullback @IsFinite sq ‹_› sq' (by simp),
    of_isPullback @Etale sq ‹_› sq' (by simp), fun p hp le => ?_⟩, O.residueField (genericPoint O), inferInstance, O.fromSpecResidueField _ ≫ s,
    O.fromSpecResidueField _, inferInstanceAs (IsDominant (O.fromSpecResidueField (genericPoint O) ≫ s)), by rw [Category.assoc, sρ], by rw [Category.assoc, sk]⟩
  rw [← IsOpenImmersion.lift_fac i p le] at hp ⊢
  rw [← card_fibre sq, card _ ((Category.assoc _ _ _).symm.trans hp)]

theorem model [IsAlgClosed κ] {φ : X ⟶ Space κ d} {ψ : Y ⟶ Space κ e} (hX : IsPrime d (φ ≫ Space.π κ d)) (hY : IsPrime e (ψ ≫ Space.π κ e))
    (hφ : HasDegree φ m) (hψ : HasDegree ψ m') (ne : m * m' ≠ 0) :
    ∃ (T : Scheme.{0}) (ρ : T ⟶ pullback (φ ≫ Space.π κ d) (ψ ≫ Space.π κ e)) (k : T ⟶ Space κ (d + e)), IsPrime (d + e) (ρ ≫ pullback.fst _ _ ≫ φ ≫ Space.π κ d) ∧
      IsBirational ρ ∧ k ≫ Space.π κ _ = ρ ≫ pullback.fst _ _ ≫ φ ≫ Space.π κ d ∧ HasDegree k (m * m') ∧
      ∃ (L : Type) (_ : Field L) (s : Sp L ⟶ T) (a : Fin (d + e + 1) → L), IsDominant s ∧ HasCoords (B := .of L) (s ≫ k) a ∧
        HasCoords (B := .of L) (s ≫ ρ ≫ pullback.fst _ _ ≫ φ) (a ∘ left d e) ∧ HasCoords (B := .of L) (s ≫ ρ ≫ pullback.snd _ _ ≫ ψ) (a ∘ right d e) := by
  obtain ⟨V, ⟨v⟩, _, _, cφ⟩ := hφ
  obtain ⟨V', ⟨v'⟩, _, _, cψ⟩ := hψ
  obtain ⟨B, i, l, u, _, _, _, base, ci, c₁, c₂⟩ := common κ d e
  let U := (l ≫ pullback.fst _ _) ⁻¹ᵁ V ⊓ (l ≫ pullback.snd _ _) ⁻¹ᵁ V'
  have r₁ : Set.range ((U.ι ≫ l) ≫ pullback.fst _ _) ⊆ V := Set.range_subset_iff.2 fun x => x.2.1
  have r₂ : Set.range ((U.ι ≫ l) ≫ pullback.snd _ _) ⊆ V' := Set.range_subset_iff.2 fun x => x.2.2
  let a : pullback (Space.π κ d) (ψ ≫ Space.π κ e) ⟶ pullback (Space.π κ d) (Space.π κ e) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ψ) (by rw [Category.assoc, pullback.condition])
  let b : pullback (φ ≫ Space.π κ d) (ψ ≫ Space.π κ e) ⟶ pullback (Space.π κ d) (ψ ≫ Space.π κ e) :=
    pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have a₁ : a ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have a₂ : a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ψ := pullback.lift_snd _ _ _
  have b₁ : b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := pullback.lift_fst _ _ _
  have b₂ : b ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have e₁ : (b ≫ a) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ := by rw [Category.assoc, a₁, b₁]
  have e₂ : (b ≫ a) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ψ := by rw [Category.assoc, a₂, reassoc_of% b₂]
  have sa := IsPullback.of_hasPullback a (U.ι ≫ l)
  have sb := IsPullback.of_hasPullback b (pullback.fst a (U.ι ≫ l))
  have sa' := sa.paste_horiz (IsPullback.of_bot (by rw [a₁]; exact (IsPullback.of_hasPullback _ _).flip) a₂.symm (IsPullback.of_hasPullback _ _).flip)
  have sb' := sb.paste_horiz (IsPullback.of_bot (by rw [b₂]; exact IsPullback.of_hasPullback _ _) b₁.symm (IsPullback.of_hasPullback _ _))
  have sq := sb.paste_vert sa
  rw [← a₁, reassoc_of% sa.w] at sb'
  have key (Q : MorphismProperty Scheme.{0}) [Q.IsStableUnderBaseChange] (h : Q (φ ∣_ V)) (h' : Q (ψ ∣_ V')) :
      Q (pullback.snd b (pullback.fst a (U.ι ≫ l))) ∧ Q (pullback.snd a (U.ι ≫ l)) :=
    ⟨of_isPullback Q (isPullback_morphismRestrict φ V).flip h sb' (Set.range_subset_iff.2 fun x => V.range_ι.ge (r₁ ⟨_, rfl⟩)),
      of_isPullback Q (isPullback_morphismRestrict ψ V').flip h' sa' (r₂.trans V'.range_ι.ge)⟩
  obtain ⟨_, _⟩ := key @IsFinite ‹_› ‹_›
  obtain ⟨_, _⟩ := key @Etale ‹_› ‹_›
  have card (p : Sp κ ⟶ U) (hp : p ≫ (U.ι ≫ i) ≫ Space.π κ _ = 𝟙 _) :
      Nat.card {x // x ≫ pullback.snd b (pullback.fst a (U.ι ≫ l)) ≫ pullback.snd a (U.ι ≫ l) = p} = m * m' := by
    have h₁ : ((p ≫ U.ι ≫ l) ≫ pullback.fst _ _) ≫ Space.π κ d = 𝟙 _ := by simpa only [Category.assoc, base] using hp
    have h₂ : ((p ≫ U.ι ≫ l) ≫ pullback.snd _ _) ≫ Space.π κ e = 𝟙 _ := by rwa [Category.assoc, pullback.condition, ← Category.assoc] at h₁
    rw [card_fibre sq, ← cφ _ h₁ (Set.range_subset_iff.2 fun x => r₁ ⟨p x, rfl⟩), ← cψ _ h₂ (Set.range_subset_iff.2 fun x => r₂ ⟨p x, rfl⟩), ← Nat.card_prod]
    exact Nat.card_congr ⟨fun x => (⟨x.1 ≫ pullback.fst _ _, by rw [Category.assoc, ← e₁, ← Category.assoc x.1, x.2]⟩,
        ⟨x.1 ≫ pullback.snd _ _, by rw [Category.assoc, ← e₂, ← Category.assoc x.1, x.2]⟩),
      fun x => ⟨pullback.lift x.1.1 x.2.1 (by rw [← Category.assoc x.1.1, ← Category.assoc x.2.1, x.1.2, x.2.2, h₁, h₂]), pullback.hom_ext
        (by rw [Category.assoc, e₁, pullback.lift_fst_assoc, x.1.2]) (by rw [Category.assoc, e₂, pullback.lift_snd_assoc, x.2.2])⟩,
      fun x => Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)),
      fun x => Prod.ext (Subtype.ext (pullback.lift_fst _ _ _)) (Subtype.ext (pullback.lift_snd _ _ _))⟩
  have : Nonempty (pullback b (pullback.fst a (U.ι ≫ l)) :) := by
    have := DeRhamComparison.integral_proj κ d
    have := DeRhamComparison.integral_proj κ e
    have := Space.isProper κ d
    have := Product.isIntegral (Space.π κ d) (Space.π κ e)
    obtain ⟨q, hq, hq'⟩ := Scheme.Pullback.exists_preimage_pullback (f := Space.π κ d) (g := Space.π κ e) v.1 v'.1 (Subsingleton.elim _ _)
    obtain ⟨_, hx, x, rfl⟩ := (l.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)).inter_open_nonempty _
      (pullback.fst (Space.π κ d) (Space.π κ e) ⁻¹ᵁ V ⊓ pullback.snd (Space.π κ d) (Space.π κ e) ⁻¹ᵁ V').isOpen
      ⟨q, (congrArg (· ∈ V) hq).mpr v.2, (congrArg (· ∈ V') hq').mpr v'.2⟩
    obtain ⟨p, hp, le⟩ := (st_degreeAt κ (d + e) _ (𝟙 _)).1 (U.ι ≫ i).opensRange ⟨⟨_, ⟨x, hx⟩, rfl⟩⟩
    rw [← IsOpenImmersion.lift_fac _ p le, Category.assoc] at hp
    obtain ⟨⟨y⟩, -⟩ := Nat.card_ne_zero.1 ((card _ hp).trans_ne ne)
    exact ⟨y.1 (IsLocalRing.closedPoint κ)⟩
  obtain ⟨T, ρ, k, hT, bir, hk, deg, L, _, s, t, dom, sρ, sk⟩ := closure (Product.isPrime st_maps hX hY) (pullback.fst b _) _ (U.ι ≫ i) (by
    rw [← reassoc_of% e₁, reassoc_of% sb.w, reassoc_of% sa.w, Category.assoc, Category.assoc, base]) card
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (t ≫ (pullback.snd b _ ≫ pullback.snd a _) ≫ U.ι)
  refine ⟨T, ρ, k, hT, bir, hk, deg, L, _, s, fun n => θ.hom (u n), dom, ?_, ?_, ?_⟩
  · simpa only [hθ, sk, Category.assoc] using ci.comp θ
  · rw [reassoc_of% sρ, ← e₁, ← Category.assoc (pullback.fst b _), sq.w]
    simpa only [hθ, Category.assoc, Function.comp_def] using c₁.comp θ
  · rw [reassoc_of% sρ, ← e₂, ← Category.assoc (pullback.fst b _), sq.w]
    simpa only [hθ, Category.assoc, Function.comp_def] using c₂.comp θ

end MainClauses.ArithmeticGeometry.Chow.Tensor.One
