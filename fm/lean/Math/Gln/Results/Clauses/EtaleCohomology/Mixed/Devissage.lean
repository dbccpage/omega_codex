import Gln.Results.Clauses.EtaleCohomology.Mixed.DevissageStatement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Dimension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory TopologicalSpace Topology

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Devissage₂

theorem exists_closed {Y : Scheme.{0}} (T : Set Y) (hT : IsClosed T) :
    ∃ (W : Scheme.{0}) (i : W ⟶ Y), IsClosedImmersion i ∧ Set.range i = T ∧ (IsIrreducible T → IsIntegral W) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨T, hT⟩
  have hr : Set.range I.subschemeι = T := I.range_subschemeι
  have (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) :=
    (affine_isReduced_iff _).2 ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  have := IsReduced.of_openCover _ I.subschemeCover.openCover
  refine ⟨I.subscheme, I.subschemeι, inferInstance, hr, fun hi => ?_⟩
  have : IrreducibleSpace (Set.range I.subschemeι) := Subtype.irreducibleSpace (hr ▸ hi)
  have : IrreducibleSpace I.subscheme := I.subschemeι.isEmbedding.toHomeomorph.irreducibleSpace_iff.2 this
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exists_component {S : Type} [TopologicalSpace S] [NoetherianSpace S] {T : Set S} (hT : IsClosed T) {x : S} (hx : x ∈ T) :
    ∃ Z O : Set S, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ⊆ T ∧ IsOpen O ∧ O ∩ T ⊆ Z ∧ (Z ∩ O).Nonempty := by
  classical
  obtain ⟨C, hf, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨Z, hZ, hm⟩ := hf.exists_le_maximal ht
  have hf' : (C \ {Z}).Finite := hf.subset fun _ h => h.1
  refine ⟨Z, (⋃₀ (C \ {Z}))ᶜ, hc Z hm.1, hi Z hm.1, hZ hxt, Set.subset_sUnion_of_mem hm.1, ?_, ?_, ?_⟩
  · rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
    exact hf'.isClosed_biUnion fun s hs => hc s hs.1
  · rintro y ⟨h1, s, hs, hy⟩
    by_contra h
    exact h1 ⟨s, ⟨hs, fun e => h ((show s = Z from e) ▸ hy)⟩, hy⟩
  · by_contra h
    have h2 : Z ⊆ ⋃₀ (hf'.toFinset : Set (Set S)) := by
      rw [hf'.coe_toFinset]
      intro y hy
      by_contra h'
      exact h ⟨y, hy, h'⟩
    obtain ⟨s, hs, h3⟩ := isIrreducible_iff_sUnion_isClosed.mp (hi Z hm.1) hf'.toFinset (fun s hs => hc s (hf'.mem_toFinset.1 hs).1) h2
    rw [hf'.mem_toFinset] at hs
    exact hs.2 (Set.Subset.antisymm (hm.2 hs.1 h3) h3)

theorem isIso_of_le {X Y : Scheme.{0}} (π : Y ⟶ X) {V W : X.Opens} (h : V ≤ W) (hi : IsIso (π ∣_ W)) : IsIso (π ∣_ V) := by
  have s := isPullback_morphismRestrict π V
  rw [← X.homOfLE_ι h] at s
  exact (IsPullback.of_bot' s (isPullback_morphismRestrict π W)).isIso_fst_of_isIso hi

theorem isProper {κ : Type} [Field κ] {X Y : Scheme.{0}} {f : X ⟶ Sp κ} {π : Y ⟶ X} : IsRelProj f π → IsProper π := by
  rintro ⟨P, q, e, h, hq, hf⟩
  have := hq.isProper
  have h1 : IsProper (pullback.lift π e h ≫ pullback.fst f q) := inferInstance
  rwa [pullback.lift_fst] at h1

theorem noetherianSpace {κ : Type} [Field κ] {X : Scheme.{0}} {f : X ⟶ Spec (.of κ)} (hf : IsSeparatedOfFiniteType f) : NoetherianSpace X := by
  obtain ⟨_, _, _⟩ := hf
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  infer_instance

theorem sep_comp {S X Y : Scheme.{0}} {f : X ⟶ S} (hf : IsSeparatedOfFiniteType f) (π : Y ⟶ X) [IsProper π] : IsSeparatedOfFiniteType (π ≫ f) := by
  obtain ⟨_, _, _⟩ := hf
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable {k : CharactersWithLocalConditions.Fld} {pr : Prop} {P : ℕ → ∀ {X : Scheme.{0}}, (X ⟶ Spec (.of k)) → X.Opens → Prop}

theorem adm_comp {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} (hf : IsAdmitted pr f) (π : Y ⟶ X) [IsProper π] : IsAdmitted pr (π ≫ f) :=
  ⟨sep_comp hf.1 π, fun h => have := hf.2 h; inferInstance⟩

theorem mono_le (hP : IsStable pr P) {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (hf : IsAdmitted pr f) {U} {e d : ℕ} (h : e ≤ d) (H : P e f U) : P d f U := by
  induction h with
  | refl => exact H
  | step _ ih => exact hP.mono f U hf ih

variable (pr P) in
def All (d : ℕ) : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)), IsAdmitted pr f → ∀ U : X.Opens, topologicalKrullDim U ≤ d → P d f U

theorem shrink (hP : IsStable pr P) {e : ℕ} (ih : ∀ e' < e, All pr P e') {O : Scheme.{0}} [IsIntegral O] {f : O ⟶ Spec (.of k)} (hf : IsAdmitted pr f)
    (hd : topologicalKrullDim O = e) (V : O.Opens) (hV : (V : Set O).Nonempty) (H : P e f ⊤) : P e f V := by
  have hlt : topologicalKrullDim ((V : Set O)ᶜ : Set O) < e :=
    Proper.Dimension.dim_lt V.2.isClosed_compl (Set.compl_ne_univ.2 hV) hd.le
  cases e with
  | zero =>
    have := Proper.Dimension.isEmpty_of_dim_lt hlt
    obtain rfl : V = ⊤ := eq_top_iff.2 fun x _ => by_contra fun h => this.elim ⟨x, h⟩
    exact H
  | succ e =>
    obtain ⟨Z, i, hi, hr, -⟩ := exists_closed _ V.2.isClosed_compl
    refine hP.left f i V ⊤ (i ⁻¹ᵁ ⊤) hf ⟨hi, by rw [hr]; ext; simp, rfl⟩ (ih e e.lt_succ_self Z _ (adm_comp hf i) _ ?_) H
    have h1 : topologicalKrullDim ((V : Set O)ᶜ : Set O) ≤ e := ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hlt)
    refine (topologicalKrullDim_subspace_le Z _).trans (le_trans ?_ h1)
    exact (i.isEmbedding.isInducing.codRestrict (s := (V : Set O)ᶜ) fun z => hr.le ⟨z, rfl⟩).topologicalKrullDim_le

theorem integral (hM : St_Modification) (hP : IsStable pr P) {d : ℕ} (ih : ∀ e < d, All pr P e) {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of k)}
    (hf : IsAdmitted pr f) (hd : topologicalKrullDim X ≤ d) : ∃ W : X.Opens, (W : Set X).Nonempty ∧ ∀ V ≤ W, (V : Set X).Nonempty → P d f V := by
  obtain ⟨e, Y, O, g, j, π, W, hg, -, hO, hj, w, hW, hm, hX, -, hdO, hp⟩ := hM k f hf.1 ‹_›
  have hed : e ≤ d := by rw [hX] at hd; exact_mod_cast hd
  have := isProper hm.1
  refine ⟨W, hW, fun V hV ⟨x, hx⟩ => mono_le hP hf hed ?_⟩
  have hi := isIso_of_le π hV hm.2.1
  have H : P e (j ≫ g) ⊤ := hP.base ⟨Y, g, e, hg⟩ j fun h => hp (hf.2 h)
  rw [w] at H
  obtain ⟨y, -⟩ := (π ∣_ V).surjective ⟨x, hx⟩
  exact hP.exc f π V hf this hm.1 hi (shrink hP (fun e' h => ih e' (h.trans_le hed)) (adm_comp hf π) hdO _ ⟨y.1, y.2⟩ H)

theorem all (hM : St_Modification) (hP : IsStable pr P) (d : ℕ) : All pr P d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X f hf U hU
  have := noetherianSpace hf.1
  obtain ⟨V, ⟨hVU, hV⟩, hmax⟩ := (wellFounded_gt (α := Opens X)).has_min {V | V ≤ U ∧ P d f V} ⟨⊥, bot_le, hP.bot f hf⟩
  by_contra hn
  obtain ⟨x, hxU, hxV⟩ : ∃ x, x ∈ U ∧ x ∉ V := by
    by_contra h
    exact hn (le_antisymm hVU (fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩) ▸ hV)
  obtain ⟨T, O, hT, hTi, hxT, hTV, hO, hOT, y, hyT, hyO⟩ := exists_component V.2.isClosed_compl hxV
  obtain ⟨Z, i, hi, rfl, hZ⟩ := exists_closed T hT
  have := hZ hTi
  obtain ⟨x, rfl⟩ := hxT
  obtain ⟨y, rfl⟩ := hyT
  have hf' := adm_comp hf i
  have := hf'.1.2.1
  have hd : topologicalKrullDim Z ≤ d := by
    rw [← Proper.Dimension.opens (i ≫ f) (i ⁻¹' U) (U.2.preimage i.continuous) ⟨x, hxU⟩]
    exact (i.isEmbedding.isInducing.restrictPreimage (U : Set X)).topologicalKrullDim_le.trans hU
  obtain ⟨W, hW, H⟩ := integral hM hP ih hf' hd
  obtain ⟨W₀, hW₀, e⟩ := i.isEmbedding.isInducing.isOpen_iff.1 W.2
  obtain ⟨z, ⟨hzU, hzO⟩, hzW⟩ := nonempty_preirreducible_inter ((U.2.preimage i.continuous).inter (hO.preimage i.continuous)) W.2
    (nonempty_preirreducible_inter (U.2.preimage i.continuous) (hO.preimage i.continuous) ⟨x, hxU⟩ ⟨y, hyO⟩) hW
  let V' : X.Opens := ⟨V ∪ U ∩ O ∩ W₀, V.2.union ((U.2.inter hO).inter hW₀)⟩
  have hz : i z ∈ V' := .inr ⟨⟨hzU, hzO⟩, e.ge hzW⟩
  refine hmax V' ⟨fun a ha => ha.elim (fun h => hVU h) fun h => h.1.1, hP.mid f i V V' (i ⁻¹ᵁ V') hf ⟨hi, ?_, rfl⟩ hV (H _ ?_ ⟨z, hz⟩)⟩
    (lt_of_le_not_ge (fun a ha => .inl ha) fun h => hTV ⟨z, rfl⟩ (h hz))
  · ext a
    exact ⟨fun h => ⟨.inl h, fun h' => hTV h' h⟩, fun h => h.1.elim id fun h' => by_contra fun h'' => h.2 (hOT ⟨h'.1.2, h''⟩)⟩
  · intro a ha
    exact Or.elim ha (fun h => (hTV ⟨a, rfl⟩ h).elim) fun h => e.le h.2

end Devissage₂

theorem devissage : SchemeBaseChangeLaws → St_Modification → St_Devissage := fun _ hM _ _ f hf =>
  ⟨have := hf.2.1; have := hf.2.2; Proper.Dimension.finite f, fun _ _ hP ha d U hU => Devissage₂.all hM hP d _ f ha U hU⟩

end MainClauses.ArithmeticGeometry.Mixed
