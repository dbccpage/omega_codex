import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Complete

namespace FinOrd

theorem image_mem {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) {s : Set A} (hs : s ∈ irreducibleComponents A) :
    h '' s ∈ irreducibleComponents B := by
  refine ⟨hs.1.image h h.continuous.continuousOn, fun t ht le y hy => ?_⟩
  exact ⟨h.symm y, hs.2 (ht.image h.symm h.symm.continuous.continuousOn) (fun x hx => ⟨h x, le ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩) ⟨y, hy, rfl⟩,
    h.apply_symm_apply y⟩

theorem exists_parts {S : Type} [TopologicalSpace S] [NoetherianSpace S] (h : S ≃ₜ S) :
    ∃ (O : irreducibleComponents S → Opens S) (s : irreducibleComponents S → irreducibleComponents S),
      (∀ C, (O C : Set S).Nonempty ∧ (O C : Set S) ⊆ C.1 ∧ (∀ x, h x ∈ O C → x ∈ O (s C)) ∧ h '' (s C).1 = C.1) ∧ ∀ C D, C ≠ D → Disjoint (O C) (O D) := by
  classical
  have hf (C : Set S) : (irreducibleComponents S \ {C}).Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  let O (C : irreducibleComponents S) : Opens S := ⟨(⋃₀ (irreducibleComponents S \ {C.1}))ᶜ, by
    rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
    exact (hf _).isClosed_biUnion fun s hs => isClosed_of_mem_irreducibleComponents s hs.1⟩
  have mem (C : irreducibleComponents S) (x : S) : x ∈ O C ↔ ∀ D ∈ irreducibleComponents S, x ∈ D → D = C.1 :=
    ⟨fun H D hD hx => by_contra fun ne => H ⟨D, ⟨hD, ne⟩, hx⟩, fun H hx => by
      obtain ⟨D, hD, hx⟩ := hx
      exact hD.2 (H D hD.1 hx)⟩
  have sub (C : irreducibleComponents S) : (O C : Set S) ⊆ C.1 := fun x hx =>
    ((mem C x).1 hx _ (irreducibleComponent_mem_irreducibleComponents x) mem_irreducibleComponent).le mem_irreducibleComponent
  refine ⟨O, fun C => ⟨h.symm '' C.1, image_mem h.symm C.2⟩, fun C => ⟨?_, sub C, fun x hx => (mem _ x).2 fun D hD hxD => ?_, ?_⟩, fun C D ne => ?_⟩
  · by_contra hn
    have h2 : C.1 ⊆ ⋃₀ ((hf C.1).toFinset : Set (Set S)) := by
      rw [(hf C.1).coe_toFinset]
      intro y _
      by_contra h'
      exact hn ⟨y, h'⟩
    obtain ⟨s, hs, h3⟩ := isIrreducible_iff_sUnion_isClosed.mp C.2.1 (hf C.1).toFinset
      (fun s hs => isClosed_of_mem_irreducibleComponents s ((hf C.1).mem_toFinset.1 hs).1) h2
    rw [(hf C.1).mem_toFinset] at hs
    exact hs.2 (Set.Subset.antisymm (C.2.2 hs.1.1 h3) h3)
  · have one := (mem C _).1 hx _ (image_mem h hD) ⟨x, hxD, rfl⟩
    change D = h.symm '' C.1
    rw [← one]
    simp [Set.image_image]
  · simp [Set.image_image]
  · exact disjoint_iff.2 (eq_bot_iff.2 fun x hx => (ne (Subtype.ext ((mem D x).1 hx.2 _ C.2 (sub C hx.1)))).elim)

abbrev hom {X : Scheme.{0}} (a : End X) : X ⟶ X := a

theorem isIso {X : Scheme.{0}} {a : End X} (h : IsOfFinOrder a) : IsIso (hom a) := (isUnit_iff_isIso a).1 h.isUnit

theorem exists_kept {X : Scheme.{0}} [IsIntegral X] {e : End X} (h : IsOfFinOrder e) (W : X.Opens) (hW : (W : Set X).Nonempty) :
    ∃ W' ≤ W, (W' : Set X).Nonempty ∧ hom e ⁻¹ᵁ W' ≤ W' := by
  obtain ⟨N, hN, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  refine ⟨⟨⋂ a ∈ (Submonoid.powers e : Set (End X)), hom a ⁻¹' W, h.finite_powers.isOpen_biInter fun a _ => W.2.preimage (hom a).continuous⟩,
    fun x hx => Set.mem_iInter₂.1 hx 1 (one_mem _), ⟨genericPoint X, Set.mem_iInter₂.2 fun a ha => ?_⟩, fun x hx => Set.mem_iInter₂.2 fun a ha => ?_⟩
  · obtain ⟨m, rfl⟩ := ha
    have := isIso (h.pow (n := m))
    obtain ⟨w, hw⟩ := hW
    obtain ⟨y, rfl⟩ := (hom (e ^ m)).homeomorph.surjective w
    exact ((genericPoint_spec X).mem_open_set_iff (W.2.preimage (hom _).continuous)).2 ⟨y, trivial, hw⟩
  · have one : hom (a * e ^ n) (hom e x) ∈ W := Set.mem_iInter₂.1 hx (a * e ^ n) (mul_mem ha ⟨n, rfl⟩)
    have two : hom e ≫ hom (a * e ^ n) = hom a := by
      change a * e ^ n * e = a
      rw [mul_assoc, ← pow_succ, hp, mul_one]
    rw [← Scheme.Hom.comp_apply, two] at one
    exact one

variable {k : CharactersWithLocalConditions.Fld}

theorem comm {A B : Pair k} {π : B.X ⟶ A.X} (h : B.IsMap A π) (z : B.X) : π (hom B.e z) = hom A.e (π z) := by
  have one : hom B.e ≫ π = π ≫ hom A.e := h.2
  rw [← Scheme.Hom.comp_apply, one, Scheme.Hom.comp_apply]

theorem pow_comm {A B : Pair k} {π : B.X ⟶ A.X} (h : B.IsMap A π) (n : ℕ) : hom (B.e ^ n) ≫ π = π ≫ hom (A.e ^ n) := by
  have one : hom B.e ≫ π = π ≫ hom A.e := h.2
  induction n with
  | zero => exact (Category.id_comp π).trans (Category.comp_id π).symm
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (hom B.e ≫ hom (B.e ^ n)) ≫ π = π ≫ hom A.e ≫ hom (A.e ^ n)
    rw [Category.assoc, ih, ← Category.assoc, one, Category.assoc]

theorem keeps_iff {A : Pair k} {U : A.X.Opens} : A.Keeps U ↔ ∀ x, hom A.e x ∈ U → x ∈ U := Iff.rfl

theorem keeps_preimage {A B : Pair k} {π : B.X ⟶ A.X} (h : B.IsMap A π) {U : A.X.Opens} (hU : A.Keeps U) : B.Keeps (π ⁻¹ᵁ U) :=
  keeps_iff.2 fun z hz => keeps_iff.1 hU (π z) (comm h z ▸ hz)

theorem isOfFinOrder {A B : Pair k} {π : B.X ⟶ A.X} [Mono π] (h : B.IsMap A π) (hA : IsOfFinOrder A.e) : IsOfFinOrder B.e := by
  obtain ⟨N, hN, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 hA
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, (cancel_mono π).1 ((pow_comm h N).trans ?_)⟩
  rw [hp]
  exact (Category.comp_id π).trans (Category.id_comp π).symm

theorem exists_closed (A : Pair k) (T : Set A.X) (hT : IsClosed T) (he : hom A.e '' T ⊆ T) :
    ∃ (Z : Pair k) (i : Z.X ⟶ A.X), Z.IsMap A i ∧ IsClosedImmersion i ∧ Set.range i = T ∧ IsReduced Z.X := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := A.X) ⟨T, hT⟩
  have hr : Set.range I.subschemeι = T := I.range_subschemeι
  have (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) :=
    (affine_isReduced_iff _).2 ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  have red := IsReduced.of_openCover _ I.subschemeCover.openCover
  have := A.proper
  have hov : hom A.e ≫ A.f = A.f := A.comm
  have key : I.subschemeι.ker ≤ (I.subschemeι ≫ hom A.e).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.map_vanishingIdeal]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono (closure_minimal he hT)
  have fac := IsClosedImmersion.lift_fac _ _ key
  exact ⟨⟨I.subscheme, I.subschemeι ≫ A.f, IsClosedImmersion.lift _ _ key, by rw [← Category.assoc, fac, Category.assoc, hov], inferInstance⟩,
    I.subschemeι, ⟨rfl, fac⟩, inferInstance, hr, red⟩

theorem exists_compl (A : Pair k) {V : A.X.Opens} (hV : A.Keeps V) :
    ∃ (Z : Pair k) (i : Z.X ⟶ A.X), Z.IsMap A i ∧ IsClosedImmersion i ∧ Set.range i = (V : Set A.X)ᶜ := by
  obtain ⟨Z, i, hm, hi, hr, -⟩ := exists_closed A _ V.2.isClosed_compl (by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (keeps_iff.1 hV x h))
  exact ⟨Z, i, hm, hi, hr⟩

theorem exists_extend {A Z : Pair k} {i : Z.X ⟶ A.X} [IsClosedImmersion i] (h : Z.IsMap A i) {W : Z.X.Opens} (hW : Z.Keeps W) :
    ∃ V : A.X.Opens, A.Keeps V ∧ (∀ z, i z ∈ V ↔ z ∈ W) ∧ ∀ x ∉ Set.range i, x ∈ V := by
  refine ⟨⟨(i '' (W : Set Z.X)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ W.2.isClosed_compl).isOpen_compl⟩, keeps_iff.2 ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, ?_⟩
  · rintro _ hx ⟨z, hz, rfl⟩
    exact hx ⟨hom Z.e z, fun h' => hz (keeps_iff.1 hW z h'), comm h z⟩
  · exact by_contra fun h' => hz ⟨z, h', rfl⟩
  · rintro ⟨y, hy, e⟩
    obtain rfl := i.isClosedEmbedding.injective e
    exact hy hz
  · rintro _ hx ⟨z, -, rfl⟩
    exact hx ⟨z, rfl⟩

theorem noetherianSpace (A : Pair k) : NoetherianSpace A.X :=
  have := A.proper
  Devissage₂.noetherianSpace (f := A.f) ⟨inferInstance, inferInstance, inferInstance⟩

theorem keeps_bot (A : Pair k) : A.Keeps ⊥ := keeps_iff.2 fun _ h => h

variable {P : ∀ A : Pair k, A.X.Opens → Prop}

theorem bot (hP : IsStable P) (A : Pair k) : P A ⊥ := hP.free A ⊥ (keeps_bot A) (.inr ⟨0, eq_bot_iff.2 fun _ h => h⟩)

variable (P) in
def All (d : ℕ) : Prop := ∀ A : Pair k, IsOfFinOrder A.e → ∀ U : A.X.Opens, A.Keeps U → topologicalKrullDim U < d → P A U

variable {d : ℕ}

theorem shrink (hP : IsStable P) (ih : All P d) (A : Pair k) [IsIntegral A.X] (hA : IsOfFinOrder A.e) (hd : topologicalKrullDim A.X ≤ d)
    (V : A.X.Opens) (hk : A.Keeps V) (hV : (V : Set A.X).Nonempty) (H : P A ⊤) : P A V := by
  have hlt : topologicalKrullDim ((V : Set A.X)ᶜ : Set A.X) < d := Proper.Dimension.dim_lt V.2.isClosed_compl (Set.compl_ne_univ.2 hV) hd
  obtain ⟨Z, i, hm, hi, hr⟩ := exists_compl A hk
  refine hP.left A Z i V ⊤ (i ⁻¹ᵁ ⊤) hm ⟨hi, by rw [hr]; ext; simp, rfl⟩ hk le_top (ih Z (isOfFinOrder hm hA) _ (keeps_preimage hm le_top) ?_) H
  refine ((topologicalKrullDim_subspace_le Z.X _).trans ?_).trans_lt hlt
  exact (i.isEmbedding.isInducing.codRestrict (s := (V : Set A.X)ᶜ) fun z => hr.le ⟨z, rfl⟩).topologicalKrullDim_le

theorem integral (hM : St_Modify) (hP : IsStable P) (ih : All P d) (A : Pair k) [IsIntegral A.X] (hA : IsOfFinOrder A.e) (hd : topologicalKrullDim A.X ≤ d)
    (U : A.X.Opens) (hU : (U : Set A.X).Nonempty) : ∃ V ≤ U, (V : Set A.X).Nonempty ∧ A.Keeps V ∧ P A V := by
  obtain ⟨n, Y, π, W, δ, hY, hv, hW, hi, hπ, hr, hdim, w, hδ⟩ := hM k A.X A.f A.e ‹_› A.proper A.comm hA
  obtain ⟨V, hV, ⟨x, hx⟩, hk⟩ := exists_kept hA (U ⊓ W) (nonempty_preirreducible_inter U.2 W.2 hU hW)
  have := A.proper
  let B : Pair k := ⟨Y, π ≫ A.f, δ, by rw [← Category.assoc, w, Category.assoc, A.comm], inferInstance⟩
  have hm : B.IsMap A π := ⟨rfl, w⟩
  have hi' := Devissage₂.isIso_of_le π (hV.trans inf_le_right) hi
  obtain ⟨y, -⟩ := (π ∣_ V).surjective ⟨x, hx⟩
  have : IsIntegral B.X := hY
  exact ⟨V, hV.trans inf_le_left, ⟨x, hx⟩, hk, hP.exc A B π V hm hr hi' hk
    (shrink hP ih B hδ (hdim.le.trans hd) _ (keeps_preimage hm hk) ⟨y.1, y.2⟩ (hP.base B n hv))⟩

theorem part (hM : St_Modify) (hP : IsStable P) (ih : All P d) (A : Pair k) (hA : IsOfFinOrder A.e) (U : A.X.Opens) (hk : A.Keeps U)
    (hd : topologicalKrullDim U ≤ d) (hU : (U : Set A.X).Nonempty) : ∃ V ≤ U, (V : Set A.X).Nonempty ∧ A.Keeps V ∧ P A V := by
  have := noetherianSpace A
  have := isIso hA
  obtain ⟨O, s, hO, dis⟩ := exists_parts (hom A.e).homeomorph
  obtain ⟨x, hx⟩ := hU
  obtain ⟨C, hxC⟩ : ∃ C : irreducibleComponents A.X, x ∈ C.1 := ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  obtain ⟨y, hyC, hyU, hyO⟩ := C.2.1.2 U (O C) U.2 (O C).2 ⟨x, hxC, hx⟩ ((hO C).1.mono fun y hy => ⟨(hO C).2.1 hy, hy⟩)
  have move (D : irreducibleComponents A.X) (a : A.X) (ha : hom A.e a ∈ U ⊓ O D) : a ∈ U ⊓ O (s D) := ⟨keeps_iff.1 hk a ha.1, (hO D).2.2.1 a ha.2⟩
  by_cases hs : s C = C
  ·
    have him := (hO C).2.2.2
    have mv := move C
    rw [hs] at him mv
    obtain ⟨Z, i, hm, hi, hr, red⟩ := exists_closed A C.1 (isClosed_of_mem_irreducibleComponents _ C.2) him.le
    have : IrreducibleSpace (Set.range i) := Subtype.irreducibleSpace (hr ▸ C.2.1)
    have : IrreducibleSpace Z.X := i.isEmbedding.toHomeomorph.irreducibleSpace_iff.2 this
    have := isIntegral_of_irreducibleSpace_of_isReduced Z.X
    obtain ⟨y, rfl⟩ := hr.ge hyC
    have := Z.proper
    have hZ : topologicalKrullDim Z.X ≤ d := by
      rw [← Proper.Dimension.opens Z.f (i ⁻¹' U) (U.2.preimage i.continuous) ⟨y, hyU⟩]
      exact (i.isEmbedding.isInducing.restrictPreimage (U : Set A.X)).topologicalKrullDim_le.trans hd
    obtain ⟨W, hW, ⟨z, hz⟩, hkW, H⟩ := integral hM hP ih Z (isOfFinOrder hm hA) hZ (i ⁻¹ᵁ (U ⊓ O C)) ⟨y, hyU, hyO⟩
    obtain ⟨V, hkV, hV, -⟩ := exists_extend hm hkW
    have hk' : A.Keeps (V ⊓ (U ⊓ O C)) := keeps_iff.2 fun a ha => ⟨keeps_iff.1 hkV a ha.1, mv a ha.2⟩
    refine ⟨V ⊓ (U ⊓ O C), inf_le_right.trans inf_le_left, ⟨i z, (hV z).2 hz, hW hz⟩, hk',
      hP.mid A Z i ⊥ _ W hm ⟨hi, ?_, ?_⟩ (keeps_bot A) hk' (bot hP A) H⟩
    · ext a
      exact ⟨fun h => False.elim h, fun h => (h.2 (hr.ge ((hO C).2.1 h.1.2.2))).elim⟩
    · ext a
      exact ⟨fun h => ⟨(hV a).2 h, hW h⟩, fun h => (hV a).1 h.1⟩
  ·
    have inj : Function.Injective s := fun D E h => Subtype.ext (by rw [← (hO D).2.2.2, h, (hO E).2.2.2])
    have : Finite (irreducibleComponents A.X) := NoetherianSpace.finite_irreducibleComponents
    let F (D : {D // s D ≠ D}) : A.X.Opens := U ⊓ O D.1
    let t (D : {D // s D ≠ D}) : {D // s D ≠ D} := ⟨s D.1, fun h => D.2 (inj h)⟩
    have hk' : A.Keeps (⨆ D, F D) := keeps_iff.2 fun a ha => by
      obtain ⟨D, hD⟩ := Opens.mem_iSup.1 ha
      exact Opens.mem_iSup.2 ⟨t D, move D.1 a hD⟩
    exact ⟨⨆ D, F D, iSup_le fun D => inf_le_left, ⟨y, Opens.mem_iSup.2 ⟨⟨C, hs⟩, hyU, hyO⟩⟩, hk', hP.free A _ hk' (.inl ⟨_, inferInstance, F, t, rfl,
      fun D E ne => (dis D.1 E.1 fun h => ne (Subtype.ext h)).mono inf_le_right inf_le_right,
      fun D => ⟨fun h => D.2 (congrArg Subtype.val h), fun a ha => move D.1 a ha⟩⟩)⟩

theorem all (hM : St_Modify) (hP : IsStable P) (d : ℕ) : All P d := by
  induction d with
  | zero =>
    intro A _ U _ hU
    have := Proper.Dimension.isEmpty_of_dim_lt hU
    obtain rfl : U = ⊥ := eq_bot_iff.2 fun x hx => this.elim ⟨x, hx⟩
    exact bot hP A
  | succ d ih =>
    intro A hA U hk hU
    replace hU : topologicalKrullDim U ≤ d := ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hU)
    have := noetherianSpace A
    obtain ⟨V, ⟨hVU, hkV, hV⟩, hmax⟩ := (wellFounded_gt (α := Opens A.X)).has_min {V | V ≤ U ∧ A.Keeps V ∧ P A V} ⟨⊥, bot_le, keeps_bot A, bot hP A⟩
    by_contra hn
    obtain ⟨x, hxU, hxV⟩ : ∃ x, x ∈ U ∧ x ∉ V := by
      by_contra h
      exact hn (le_antisymm hVU (fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩) ▸ hV)
    obtain ⟨Z, i, hm, hi, hr⟩ := exists_compl A hkV
    obtain ⟨x, rfl⟩ := hr.ge hxV
    obtain ⟨W, hW, ⟨z, hz⟩, hkW, H⟩ := part hM hP ih Z (isOfFinOrder hm hA) (i ⁻¹ᵁ U) (keeps_preimage hm hk)
      ((i.isEmbedding.isInducing.restrictPreimage (U : Set A.X)).topologicalKrullDim_le.trans hU) ⟨x, hxU⟩
    obtain ⟨V', hk', h1, h2⟩ := exists_extend hm hkW
    have le : V ≤ V' := fun a ha => h2 a fun h => hr.le h ha
    refine hmax V' ⟨fun a ha => by_contra fun h => ?_, hk', hP.mid A Z i V V' W hm ⟨hi, ?_, ?_⟩ hkV hk' hV H⟩
      (lt_of_le_not_ge le fun h => hr.le ⟨z, rfl⟩ (h ((h1 z).2 hz)))
    · obtain ⟨b, rfl⟩ := hr.ge (fun h' => h (hVU h') : a ∈ (V : Set A.X)ᶜ)
      exact h (hW ((h1 b).1 ha))
    · ext a
      exact ⟨fun h => ⟨le h, fun h' => hr.le h' h⟩, fun h => by_contra fun h' => h.2 (hr.ge h')⟩
    · ext a
      exact (h1 a).symm

end FinOrd

theorem finite : St_Modify → St_Finite := fun hM _ _ hP A hA U hU => by
  have := A.proper
  obtain ⟨d, hd⟩ := Proper.Dimension.finite A.f
  refine FinOrd.all hM hP (d + 1) A hA U hU (((topologicalKrullDim_subspace_le A.X _).trans hd).trans_lt ?_)
  exact_mod_cast d.lt_succ_self

end MainClauses.ArithmeticGeometry.Complete
