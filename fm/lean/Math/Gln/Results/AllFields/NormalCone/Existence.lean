import Gln.Results.AllFields.NormalCone.OpenPart
import Gln.AlgebraicGeometry.Flattening.Comap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory TopologicalSpace

namespace MainClauses.ArithmeticGeometry.Mixed

namespace DeformExists

variable {O : Scheme.{0}}

theorem irreducible {X ι : Type} [TopologicalSpace X] [Nonempty ι] (S : ι → Set X) (ho : ∀ i, IsOpen (S i)) (hi : ∀ i, IsPreirreducible (S i))
    (hc : ∀ x, ∃ i, x ∈ S i) (hm : ∀ i j, (S i ∩ S j).Nonempty) : IrreducibleSpace X := by
  obtain ⟨x, -⟩ := hm (Classical.arbitrary ι) (Classical.arbitrary ι)
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨x⟩ }
  rintro a b ha hb ⟨x, -, hx⟩ ⟨y, -, hy⟩
  obtain ⟨i, hxi⟩ := hc x
  obtain ⟨j, hyj⟩ := hc y
  obtain ⟨z, -, z1, z2⟩ := hi i a (S j) ha (ho j) ⟨x, hxi, hx⟩ (hm i j)
  obtain ⟨w, -, hw⟩ := hi j a b ha hb ⟨z, z2, z1⟩ ⟨y, hyj, hy⟩
  exact ⟨w, trivial, hw⟩

theorem glue [IsIntegral O] (𝒰 : O.OpenCover.{0}) [Preorder 𝒰.I₀] [𝒰.LocallyDirected] [∀ i, Nonempty (𝒰.X i)] (W : 𝒰.I₀ → Scheme.{0}) [∀ i, IsIntegral (W i)]
    (p : ∀ i, W i ⟶ 𝒰.X i) (s t : ∀ i, Γ(W i, ⊤)) (u : ∀ i, Γ(𝒰.X i, ⊤)) (hc : ∀ i, IsConic (p i) (s i) (t i) (u i))
    (hu : ∀ i j (h : i ⟶ j), Associated (u i) (fn (𝒰.trans h) (u j))) :
    ∃ (G : Scheme.{0}) (q : G ⟶ O) (σ : Γ(G, ⊤)) (e : ∀ i, W i ⟶ G), IsIntegral G ∧ ∀ i, IsPullback (e i) (p i) q (𝒰.f i) ∧ fn (e i) σ = s i := by
  have H : ∀ i j (h : i ⟶ j), ∃ e : W i ⟶ W j, IsPullback e (p i) (p j) (𝒰.trans h) ∧ fn e (s j) = s i := fun i j h => by
    obtain ⟨t', ht⟩ := scale (hc i) (hu i j h)
    exact exists_isPullback (hc j) ht
  choose m m1 m2 using H
  have reg : ∀ i, IsLeftRegular (s i) := fun i => (IsRegular.of_ne_zero (ne_zero (hc i))).left
  have mid : ∀ i, m i i (𝟙 i) = 𝟙 _ := fun i =>
    ext_regular (hc i) (by rw [(m1 _ _ _).w, 𝒰.trans_id, Category.comp_id, Category.id_comp]) (by rw [m2, fn_id_g1]) (by rw [fn_id_g1]; exact reg i)
  have mapHomologicalComplexCompHom : ∀ i j k (a : i ⟶ j) (b : j ⟶ k), m i k (a ≫ b) = m i j a ≫ m j k b := fun i j k a b =>
    ext_regular (hc k) (by rw [(m1 _ _ _).w, 𝒰.trans_comp, Category.assoc, (m1 _ _ _).w, (m1 _ _ _).w_assoc]) (by rw [fn_comp_g1, m2, m2, m2])
      (by rw [fn_comp_g1, m2, m2]; exact reg i)
  let F : 𝒰.I₀ ⥤ Scheme.{0} := { obj := W, map := fun {i j} h => m i j h, map_id := mid, map_comp := fun {i j k} => mapHomologicalComplexCompHom i j k }
  let d : 𝒰.RelativeGluingData := ⟨F, ⟨p, fun i j h => (m1 i j h).w⟩, fun i j h => m1 i j h⟩
  have : ∀ {i j : 𝒰.I₀} (h : i ⟶ j), IsOpenImmersion (d.functor.map h) := fun {i j} h =>
    MorphismProperty.of_isPullback (m1 i j h).flip (𝒰.property_trans h)
  have : (d.functor ⋙ Scheme.forget).IsLocallyDirected := Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin d
  have hA := isAff_affineSpace_g1 O Unit
  choose c hc' _ using fun i => hA (W i) (p i ≫ 𝒰.f i) fun _ => s i
  have nat : ∀ i j (h : i ⟶ j), m i j h ≫ c j = c i := fun i j h =>
    hA.ext_g1 (by rw [Category.assoc, (hc' j).1, (hc' i).1, (m1 _ _ _).w_assoc, 𝒰.trans_map]) fun x => by rw [fn_comp_g1, (hc' j).2, (hc' i).2, m2]
  let K : Cocone d.functor := ⟨𝔸(Unit; O), ⟨c, fun i j h => (nat i j h).trans (Category.comp_id _).symm⟩⟩
  let e : ∀ i, W i ⟶ d.glued := fun i => colimit.ι d.functor i
  have hp : ∀ i, IsPullback (e i) (p i) d.toBase (𝒰.f i) := fun i => (d.isPullback_natTrans_ι_toBase i).flip
  have he : ∀ i, IsOpenImmersion (e i) := fun i => MorphismProperty.of_isPullback (hp i).flip inferInstance
  have hw : ∀ i j (h : i ⟶ j), m i j h ≫ e j = e i := fun i j h => colimit.w d.functor h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : d.glued ⟶ 𝔸(Unit; O), ∀ i, e i ≫ ψ = c i := ⟨colimit.desc d.functor K, fun i => colimit.ι_desc K i⟩
  refine ⟨d.glued, d.toBase, fn ψ (AffineSpace.coord O ()), e, ?_, fun i => ⟨hp i, ?_⟩⟩
  · have : ∀ i, IsReduced (d.cover.X i) := fun (i : 𝒰.I₀) => isReduced_of_isIntegral (W i)
    have := IsReduced.of_openCover _ d.cover
    have : Nonempty 𝒰.I₀ := ⟨𝒰.idx (Classical.arbitrary O)⟩
    have : IrreducibleSpace d.glued := by
      refine irreducible (fun i => Set.range (e i)) (fun i => (e i).isOpenEmbedding.isOpen_range) (fun i => ?_)
        (fun x => Scheme.IsLocallyDirected.ι_jointly_surjective d.functor x) fun i j => ?_
      · rw [← Set.image_univ]
        exact (PreirreducibleSpace.isPreirreducible_univ (X := W i)).image _ (e i).continuous.continuousOn
      · obtain ⟨_, ⟨x, rfl⟩, y, hy⟩ := nonempty_preirreducible_inter (𝒰.f i).isOpenEmbedding.isOpen_range (𝒰.f j).isOpenEmbedding.isOpen_range
          (Set.range_nonempty _) (Set.range_nonempty _)
        obtain ⟨k, a, b, -⟩ := 𝒰.exists_of_f_eq_f x y hy.symm
        have z := Classical.arbitrary (W k)
        exact ⟨e k z, ⟨m k i a z, by rw [← Scheme.Hom.comp_apply, hw]⟩, m k j b z, by rw [← Scheme.Hom.comp_apply, hw]⟩
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · rw [← fn_comp_g1, hψ]
    exact (hc' i).2 ()

def Generates (I : O.IdealSheafData) {U : Scheme.{0}} [IsAffine U] (j : U ⟶ O) (u : Γ(U, ⊤)) : Prop :=
  (I.comap j).ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span {u}

theorem Generates.comp {I : O.IdealSheafData} {U V : Scheme.{0}} [IsAffine U] [IsAffine V] {j : U ⟶ O} {u : Γ(U, ⊤)} (h : Generates I j u)
    (k : V ⟶ U) {j' : V ⟶ O} (w : k ≫ j = j') : Generates I j' (fn k u) := by
  subst w
  rw [Generates, Scheme.IdealSheafData.comap_comp, FlatteningTheory.Comap.of_affine, h, Ideal.map_span, Set.image_singleton, fn, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem Generates.associated {I : O.IdealSheafData} {U : Scheme.{0}} [IsAffine U] [IsIntegral U] {j : U ⟶ O} {u v : Γ(U, ⊤)} (h : Generates I j u)
    (h' : Generates I j v) : Associated u v :=
  Ideal.span_singleton_eq_span_singleton.1 (Eq.trans (Eq.symm h) h')

theorem chart_ne_zero {κ : Type} [Field κ] {f : O ⟶ Sp κ} {m : ℕ} {D : Fin m → O.IdealSheafData} {U : Scheme.{0}} [IsAffine U] [IsIntegral U] {j : U ⟶ O}
    {u : Fin m → Γ(U, ⊤)} (h : IsChart f D j u) (a : Fin m) : u a ≠ 0 := by
  obtain ⟨-, -, I, hI, A, α, t, φ, hA, -, _, hφ⟩ := h
  by_cases ha : a ∈ I
  · obtain ⟨e, -⟩ := (isAff_affineSpace_g1 (Sp κ) I).uniq_g1 hA
    have := IsIntegral.of_isIso e.hom
    obtain ⟨b, ⟨-, hb⟩, -⟩ := hA _ (𝟙 _) fun _ => 1
    rw [← hφ ⟨a, ha⟩]
    refine fn_ne_zero φ φ.isOpenMap fun h0 => ?_
    have := hb ⟨a, ha⟩
    rw [h0] at this
    exact zero_ne_one ((map_zero b.appTop.hom).symm.trans this)
  · exact (hI a ha).ne_zero

def IsPrincipalOn (I : O.IdealSheafData) (V : O.Opens) : Prop := Nonempty V.toScheme ∧ ∃ (_ : IsAffine V.toScheme) (u : Γ(V.toScheme, ⊤)), u ≠ 0 ∧ Generates I V.ι u

theorem isPrincipalOn {I : O.IdealSheafData} {U : Scheme.{0}} [IsAffine U] [IsIntegral U] {j : U ⟶ O} [IsOpenImmersion j] {u : Γ(U, ⊤)} (h : Generates I j u) (hu : u ≠ 0)
    {V : O.Opens} (hV : IsAffineOpen V) {x : O} (hx : x ∈ V) (hle : V ≤ j.opensRange) : IsPrincipalOn I V := by
  have hr : Set.range V.ι ⊆ Set.range j := by rw [Scheme.Opens.range_ι]; exact hle
  have : Nonempty V.toScheme := ⟨⟨x, hx⟩⟩
  have : IsAffine V.toScheme := hV
  have w := IsOpenImmersion.lift_fac j V.ι hr
  have : IsOpenImmersion (IsOpenImmersion.lift j V.ι hr ≫ j) := by rw [w]; infer_instance
  have := IsOpenImmersion.of_comp (IsOpenImmersion.lift j V.ι hr) j
  exact ⟨inferInstance, inferInstance, _, fn_ne_zero _ (Scheme.Hom.isOpenEmbedding _).isOpenMap hu, h.comp _ w⟩

end DeformExists

open DeformExists in
theorem deformExists : St_DeformExists := by
  intro κ _ O _ f m D hD
  have basis : ∀ (x : O) (V : O.Opens), x ∈ V → ∃ V' : O.Opens, IsPrincipalOn (D 0) V' ∧ x ∈ V' ∧ V' ≤ V := fun x V hx => by
    obtain ⟨U, _, j, u, ⟨y, rfl⟩, h⟩ := hD x
    have := h.1
    have : Nonempty U := ⟨y⟩
    have := isIntegral_of_isOpenImmersion j
    obtain ⟨V', h1, h2, h3⟩ := Opens.isBasis_iff_nbhd.1 O.isBasis_affineOpens (show j y ∈ V ⊓ j.opensRange from ⟨hx, y, rfl⟩)
    exact ⟨V', isPrincipalOn (h.2.1 0) (chart_ne_zero h 0) h1 h2 (h3.trans inf_le_right), h2, h3.trans inf_le_left⟩
  let 𝒰 : O.OpenCover.{0} := Scheme.Cover.mkOfCovers {V : O.Opens // IsPrincipalOn (D 0) V} (fun V => V.1.toScheme) (fun V => V.1.ι) fun x => by
    obtain ⟨V, h1, h2, -⟩ := basis x ⊤ trivial
    exact ⟨⟨V, h1⟩, ⟨x, h2⟩, rfl⟩
  have hr : ∀ i : 𝒰.I₀, (𝒰.f i).opensRange = i.1 := fun i => Scheme.Opens.opensRange_ι i.1
  let _ : Preorder 𝒰.I₀ := Preorder.lift fun i => (𝒰.f i).opensRange
  let _ : 𝒰.LocallyDirected := .ofIsBasisOpensRange Iff.rfl (Opens.isBasis_iff_nbhd.2 fun {V x} hx => by
    obtain ⟨V', h1, h2, h3⟩ := basis x V hx
    exact ⟨V', ⟨⟨V', h1⟩, hr _⟩, h2, h3⟩)
  have : ∀ i, Nonempty (𝒰.X i) := fun i => i.2.1
  have : ∀ i, IsIntegral (𝒰.X i) := fun i => isIntegral_of_isOpenImmersion (𝒰.f i)
  have H : ∀ i, ∃ (_ : IsAffine (𝒰.X i)) (u : Γ(𝒰.X i, ⊤)), u ≠ 0 ∧ Generates (D 0) (𝒰.f i) u := fun i => i.2.2
  choose _ u u0 hu using H
  choose W p s t _ hc using fun i => exists_conic (u0 i)
  obtain ⟨G, q, σ, e, hG, he⟩ := glue 𝒰 W p s t u hc fun i j h => (hu i).associated ((hu j).comp _ (𝒰.trans_map h))
  refine ⟨G, q, σ, hG, isGm 𝒰 fun i => ⟨W i, e i, p i, t i, u i, (he i).1, (he i).2 ▸ hc i⟩, fun x => ?_⟩
  obtain ⟨U, _, j, v, ⟨y, rfl⟩, h⟩ := hD x
  refine ⟨U, inferInstance, j, v, ⟨y, rfl⟩, h, ?_⟩
  have := h.1
  have : Nonempty U := ⟨y⟩
  have := isIntegral_of_isOpenImmersion j
  let i : 𝒰.I₀ := ⟨j.opensRange, isPrincipalOn (h.2.1 0) (chart_ne_zero h 0) (isAffineOpen_opensRange j) ⟨y, rfl⟩ le_rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : U ⟶ 𝒰.X i, k ≫ 𝒰.f i = j := ⟨_, IsOpenImmersion.lift_fac (𝒰.f i) j (hr i).ge⟩
  have w : pullback.fst q j ≫ q = (pullback.snd q j ≫ k) ≫ 𝒰.f i := by rw [Category.assoc, hk, pullback.condition]
  obtain ⟨l, l1, l2⟩ := (he i).1.exists_lift _ _ w
  have sq : IsPullback l (pullback.snd q j) (p i) k :=
    IsPullback.of_right (by rw [l1, hk]; exact IsPullback.of_hasPullback q j) l2 (he i).1
  have hb := bc (hc i) sq
  rw [← (he i).2, ← fn_comp_g1, l1] at hb
  exact scale hb (((hu i).comp k hk).associated (h.2.1 0))

end MainClauses.ArithmeticGeometry.Mixed
