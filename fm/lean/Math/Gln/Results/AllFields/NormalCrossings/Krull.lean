import Gln.Results.AllFields.NormalCrossings.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MainClauses.ArithmeticGeometry.SchemeModifications

theorem Krull.exists_point {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] {O : Y.Opens} (hO : IsPrincipalOpen O) {y : Y} (hy : y ∉ O) :
    ∃ η : Y, η ∉ O ∧ η ⤳ y ∧ ∀ ξ : Y, ξ ⤳ η → ξ = η ∨ ξ = genericPoint Y := by
  obtain ⟨U, s, hyU, hs⟩ := hO y
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hyU U.isOpen
  have hV : IsAffineOpen V := hV
  have hVU : V ≤ U := hVU
  haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
  haveI : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let t : Γ(Y, V) := Y.presheaf.map (homOfLE hVU).op s
  have hr : ∀ x : Y, x ∈ V ↔ ∃ q : PrimeSpectrum Γ(Y, V), hV.fromSpec q = x := fun x => by
    change x ∈ (V : Set Y) ↔ x ∈ Set.range hV.fromSpec
    rw [hV.range_fromSpec]
  have ht : ∀ q : PrimeSpectrum Γ(Y, V), hV.fromSpec q ∈ O ↔ t ∉ q.asIdeal := fun q => by
    have h1 : hV.fromSpec q ∈ Y.basicOpen t ↔ t ∉ q.asIdeal := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hV.fromSpec_preimage_basicOpen t]
      exact Iff.rfl
    have h2 : hV.fromSpec q ∈ V := (hr _).2 ⟨q, rfl⟩
    have h3 : Y.basicOpen t = V ⊓ (U ⊓ O) := by rw [← hs]; exact Y.basicOpen_res s _
    rw [← h1, h3]
    exact ⟨fun h => ⟨h2, hVU h2, h⟩, fun h => h.2.2⟩
  have hsp : ∀ p q : PrimeSpectrum Γ(Y, V), hV.fromSpec p ⤳ hV.fromSpec q ↔ p ≤ q := fun p q => by
    rw [PrimeSpectrum.le_iff_specializes]
    exact hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff
  obtain ⟨m, rfl⟩ := (hr y).1 hyV
  have hm : Ideal.span {t} ≤ m.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra h
    exact hy ((ht m).2 h)
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hm
  haveI hpp : p.IsPrime := hp.1.1
  have hh : p.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  refine ⟨hV.fromSpec (⟨p, hpp⟩ : PrimeSpectrum Γ(Y, V)), fun h => (ht _).1 h (hp.1.2 (Ideal.mem_span_singleton_self t)), (hsp _ _).2 hpm, fun ξ hξ => ?_⟩
  obtain ⟨q, rfl⟩ := (hr ξ).1 (hξ.mem_open V.isOpen ((hr _).2 ⟨_, rfl⟩))
  rcases ((hsp _ _).1 hξ).eq_or_lt with h | h
  · exact Or.inl (by rw [h])
  · have hq : q.asIdeal < p := h
    have h0 : q.asIdeal = ⊥ := by
      rw [← Ideal.height_eq_zero_iff_eq_bot, ← Order.lt_one_iff]
      exact (Ideal.height_strict_mono_of_isPrime hq).trans_le hh
    obtain ⟨g, hg⟩ := (hr (genericPoint Y)).1 ((genericPoint_specializes _).mem_open V.isOpen hyV)
    have h1 : q ≤ g := by
      change q.asIdeal ≤ g.asIdeal
      rw [h0]; exact bot_le
    have h2 : g ≤ q := (hsp _ _).1 (by rw [hg]; exact genericPoint_specializes _)
    exact Or.inr (by rw [le_antisymm h1 h2, hg])

theorem st_krull : St_krull := by
  intro Y _ _ O n D hO hD hsub y hy
  obtain ⟨η, hη, hηy, hmax⟩ := Krull.exists_point hO hy
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hsub hη)
  rw [← (D a).range_subschemeι] at ha
  obtain ⟨x, rfl⟩ := ha
  have hi := (D a).subschemeι.isClosedEmbedding
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x)) isClosed_irreducibleComponent
  have himg : (D a).subschemeι '' irreducibleComponent x = closure {(D a).subschemeι x} := by
    rcases hmax _ ((hξ.specializes mem_irreducibleComponent).map hi.continuous) with h | h
    · rw [← hξ.def, ← hi.isClosedMap.closure_image_eq_of_continuous hi.continuous, Set.image_singleton, h]
    · refine (hD a ?_).elim
      rw [← Set.univ_subset_iff, ← genericPoint_closure Y, ← (D a).range_subschemeι]
      exact closure_minimal (Set.singleton_subset_iff.2 ⟨ξ, h⟩) hi.isClosed_range
  refine ⟨a, irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x, ?_, ?_⟩
  · rw [himg]; exact hηy.mem_closure
  · rw [himg]; exact closure_minimal (Set.singleton_subset_iff.2 hη) O.isOpen.isClosed_compl

theorem Components.isOpen_connectedComponent {X : Type} [TopologicalSpace X] [NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have h : (connectedComponent x)ᶜ = ⋃ C ∈ {C ∈ irreducibleComponents X | Disjoint C (connectedComponent x)}, C := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    refine ⟨fun hy => ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩, fun ⟨C, hC, hy⟩ => Set.disjoint_left.1 hC.2 hy⟩
    refine Set.disjoint_left.2 fun z hz hzx => hy ?_
    rw [connectedComponent_eq hzx, ← connectedComponent_eq (irreducibleComponent_subset_connectedComponent hz)]
    exact mem_connectedComponent
  rw [← isClosed_compl_iff, h]
  exact (NoetherianSpace.finite_irreducibleComponents.subset fun C hC => hC.1).isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1

theorem st_components (integral : ∀ {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X], IsIntegral X) : St_components := by
  intro κ _ Z z _ _ C hC
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  haveI : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian z }
  obtain ⟨x, hx⟩ := hC.1.nonempty
  let K : Z.Opens := ⟨connectedComponent x, Components.isOpen_connectedComponent x⟩
  haveI : ConnectedSpace K.toScheme := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := x))
  haveI : IsIntegral K.toScheme := integral (K.ι ≫ z)
  have hK : IsIrreducible (K : Set Z) := by
    rw [← K.range_ι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ K.ι.continuous.continuousOn
  have hCK : C ⊆ (K : Set Z) := hC.1.isConnected.subset_connectedComponent hx
  rw [hCK.antisymm (hC.2 hK hCK)]
  exact K.isOpen

end MainClauses.ArithmeticGeometry.SchemeModifications
