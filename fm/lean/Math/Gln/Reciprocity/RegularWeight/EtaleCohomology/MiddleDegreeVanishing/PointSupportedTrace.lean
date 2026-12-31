import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PointSupportedTraceArrow
variable {Λ : Type} [CommRing Λ] {X Y V : SmallScheme₂}

theorem core_map {κ : Type} [Field κ] (f : Y ⟶ Sp κ) [IsSeparated f] (c : X ⟶ Y) [IsFinite c] [Etale c]
    {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P} (hφ : φ.IsPush) (hτ : IsTr φ τ)
    (x : Sp κ ⟶ X) (hx : x ≫ c ≫ f = 𝟙 _) (v : V ⟶ X) [IsOpenImmersion v] (hxv : Set.range x ⊆ Set.range v)
    (hl : ∀ p : GPt Y, p.pt ∈ Set.range (x ≫ c) → ∃! q : Sp p.Ω ⟶ V, q ≫ v ≫ c = p.x)
    {QX : D Λ X} {QY : D Λ Y} {cX : EtaleHypercohomology QX 0} {cY : EtaleHypercohomology QY 0} (hcX : IsRes (Set.range x) cX)
    (hcY : IsRes (Set.range (x ≫ c)) cY) (ι : DerivedArrowOver c 0 QX QY)
    (hι : ι.comp cY c 0 = cX.comp (DerivedArrowOver.u c) c 0) {PX : D Λ V} {eX : DerivedArrowOver v 0 PX QX} (heX : eX.IsCartesianOfDegree)
    (hρ : IsRes ((v ≫ c) ⁻¹' Set.range (x ≫ c)) (eX.act cX 0)) {n : ℤ}
    (bX : DerivedArrowOver (𝟙 X) n (done Λ X) QX) (bY : DerivedArrowOver (𝟙 Y) n (done Λ Y) QY) (θ : DerivedArrowOver (𝟙 V) n (done Λ V) PX)
    (hX : (DerivedArrowOver.u v).comp bX v n = θ.comp eX v n)
    (hY : ∀ χ : DerivedArrowOver (v ≫ c) 0 PX QY, χ.comp cY (v ≫ c) 0 = (eX.act cX 0).comp (DerivedArrowOver.u (v ≫ c)) (v ≫ c) 0 →
      (DerivedArrowOver.u (v ≫ c)).comp bY (v ≫ c) n = θ.comp χ (v ≫ c) n) :
    ∃ β : DerivedArrowOver (𝟙 Y) n P QY, φ.comp β c n = bX.comp ι c n ∧ τ.comp β (𝟙 Y) n = bY := by
  have hcl := gal_isClosed_range (c ≫ f) x hx
  have hcl' := gal_isClosed_range f (x ≫ c) (by rw [Category.assoc]; exact hx)
  have huc : (DerivedArrowOver.u (Λ := Λ) c).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  have hug : (DerivedArrowOver.u (Λ := Λ) (v ≫ c)).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨β, hβ⟩ := (hφ n n (by simp) QY).2 (bX.comp ι c n)
  beta_reduce at hβ
  obtain ⟨η, hη, d₂, o₂⟩ := isEtaleShriek_finite_etale hφ (bounded_single₂ _)
  have hτ' := (isTr_iff hφ hη d₂ o₂ τ).1 hτ
  have hκ := DerivedArrowOver.cart_isCartesianOfDegree c QY
  obtain ⟨ι₀, hι₀⟩ := (hκ.bij (𝟙 X) c (by simp) 0 0 (by simp) QX).2 ι
  beta_reduce at hι₀
  have hχw : (eX.comp ι (v ≫ c) 0).comp cY (v ≫ c) 0 = (eX.act cX 0).comp (DerivedArrowOver.u (v ≫ c)) (v ≫ c) 0 := by
    rw [derivedArrow_comp_assoc_right ι cY c 0, hι, derivedArrow_comp_assoc_left eX cX v 0, ← DerivedArrowOver.act_comp_u eX cX (add_zero 0),
      derivedArrow_comp_assoc_right (DerivedArrowOver.u v) (DerivedArrowOver.u c) (v ≫ c) 0, gal_u_comp]
  have hχ : (eX.comp ι (v ≫ c) 0).IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.u (v ≫ c)) hρ hcY hug hχw
  have hk : (eX.comp ι₀ v 0).comp (DerivedArrowOver.cartesianArrow c QY) (v ≫ c) 0 = eX.comp ι (v ≫ c) 0 := by
    rw [derivedArrow_comp_assoc_right ι₀ (DerivedArrowOver.cartesianArrow c QY) c 0, hι₀]
  have hkc : (eX.comp ι₀ v 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hk]; exact hχ) hκ
  have hlo : ∀ p : GPt X, p.pt ∈ Set.range x → ∃! q : Sp p.Ω ⟶ V, q ≫ v = p.x :=
    fun p hp => gal_lift_open v p (hxv hp)
  have bQX : Bdd QX := ⟨0, hcX.isGE 0⟩
  have bQY : Bdd QY := ⟨0, hcY.isGE 0⟩
  obtain ⟨E, hE, -⟩ := excision hcl hlo hcX.1 (hκ.bdd bQY) heX hkc 0 (DerivedArrowOver.id PX)
  have hEι : ι₀.comp E (𝟙 X) 0 = DerivedArrowOver.id QX :=
    (excision hcl hlo hcX.1 bQX heX heX 0 (DerivedArrowOver.id PX)).unique (by rw [derivedArrow_comp_assoc_left eX ι₀ v 0, hE])
      (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id])
  obtain ⟨η₁, rfl⟩ := gal_ofD₀_surj E
  have d₁ : DerivedArrowOver.viaEta η₁ ((DerivedArrowOver.id QX).comp ι c 0) = DerivedArrowOver.id QX := by rw [DerivedArrowOver.id_comp, ← hι₀, gal_viaEta, hEι]
  have N₀ : ∀ (p : ℤ) (hp : 0 + n = p), DerivedArrowOver.viaEta η₁ (((DerivedArrowOver.u c).comp τ c 0).comp β c p) =
      (DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0)).comp bX (𝟙 X) p := by
    intro p hp
    subst hp
    exact eta_nat (j := 𝟙 X) (q := c) (h := c) (Category.id_comp c) (bounded_single₂ _) (e₁ := DerivedArrowOver.id QX)
      (e₂ := DerivedArrowOver.id (done Λ X)) (DerivedArrowOver.id_isCartesianOfDegree _) hφ d₁ (by rw [DerivedArrowOver.id_comp]; exact d₂)
      (gal_offDiag f c x hx hcX.1 η₁ ι) o₂ bX bX β (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) hβ ((DerivedArrowOver.u c).comp τ c 0)
  have N := N₀ n (zero_add n)
  rw [hτ', DerivedArrowOver.id_comp, derivedArrow_comp_assoc_right τ β (𝟙 Y) n] at N
  obtain ⟨Ψ₀, hΨ₀⟩ := (hκ.bij (𝟙 X) c (by simp) n n (by simp) (done Λ X)).2
    ((DerivedArrowOver.u c).comp (τ.comp β (𝟙 Y) n) c n)
  beta_reduce at hΨ₀
  rw [← hΨ₀, gal_viaEta] at N
  obtain ⟨Ψ₁, hΨ₁⟩ := (hkc.bij (𝟙 V) v (by simp) n n (by simp) (done Λ V)).2 ((DerivedArrowOver.u v).comp Ψ₀ v n)
  beta_reduce at hΨ₁
  have h1 : Ψ₁ = θ := (heX.bij (𝟙 V) v (by simp) n n (by simp) (done Λ V)).1 (by
    beta_reduce
    rw [← hX, ← N, derivedArrow_comp_assoc_left (DerivedArrowOver.u v) Ψ₀ v n, ← hΨ₁, derivedArrow_comp_assoc_right (eX.comp ι₀ v 0) (DerivedArrowOver.ofD₀ η₁) v 0, hE, DerivedArrowOver.id_comp])
  have h2 : (DerivedArrowOver.u (v ≫ c)).comp (τ.comp β (𝟙 Y) n) (v ≫ c) n = θ.comp (eX.comp ι (v ≫ c) 0) (v ≫ c) n := by
    rw [← hk, ← h1, derivedArrow_comp_assoc_left Ψ₁ (eX.comp ι₀ v 0) v n, hΨ₁, derivedArrow_comp_assoc_right Ψ₀ (DerivedArrowOver.cartesianArrow c QY) c n, hΨ₀,
      derivedArrow_comp_assoc_left (DerivedArrowOver.u v) (DerivedArrowOver.u c) (v ≫ c) 0, gal_u_comp]
  have hM : τ.comp β (𝟙 Y) n = bY :=
    (excision hcl' hl hcY.1 (bounded_single₂ _) hχ hug n θ).unique h2 (hY _ hχw)
  exact ⟨β, hβ, hM⟩

end NearbyCycles.PointSupportedTraceArrow
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PullbackInjective
variable {Λ : Type} [CommRing Λ]

theorem hom_ext_of_support_in_open {Ub X U : SmallScheme₂} {i : U ⟶ Ub} [IsOpenImmersion i] {pb : Ub ⟶ X} {JUb : D Λ Ub}
    {eU : DerivedArrowOver i 0 (done Λ U) JUb} (he : eU.IsCartesianOfDegree) (hJ : Bdd JUb) {QY : D Λ X} {T : Set X} (hT : IsClosed T)
    (hQ : VanOn QY Tᶜ) (hTi : pb ⁻¹' T ⊆ Set.range i) {m : ℤ} {b₁ b₂ : DerivedArrowOver pb m JUb QY}
    (h : eU.comp b₁ (i ≫ pb) m = eU.comp b₂ (i ≫ pb) m) : b₁ = b₂ := by
  have hψ₀ := DerivedArrowOver.cart_isCartesianOfDegree pb QY
  obtain ⟨a₁, rfl⟩ := (hψ₀.bij (𝟙 Ub) pb (by simp) m m (by simp) JUb).2 b₁
  obtain ⟨a₂, rfl⟩ := (hψ₀.bij (𝟙 Ub) pb (by simp) m m (by simp) JUb).2 b₂
  beta_reduce at h ⊢
  have h' : (eU.comp a₁ i m).comp (DerivedArrowOver.cartesianArrow pb QY) (i ≫ pb) m = (eU.comp a₂ i m).comp (DerivedArrowOver.cartesianArrow pb QY) (i ≫ pb) m := by
    rw [comp_assoc_right eU a₁ (DerivedArrowOver.cartesianArrow pb QY) pb m, comp_assoc_right eU a₂ (DerivedArrowOver.cartesianArrow pb QY) pb m]; exact h
  have h1 : eU.comp a₁ i m = eU.comp a₂ i m := (hψ₀.bij i (i ≫ pb) rfl m m (by simp) (done Λ U)).1 h'
  have hT' : IsClosed (pb ⁻¹' T) := hT.preimage pb.continuous
  have hg : ∀ x : GPt Ub, x.pt ∈ pb ⁻¹' T → ∃! y : Sp x.Ω ⟶ U, y ≫ i = x.x :=
    fun x hx => gal_lift_open i x (hTi hx)
  have hP : VanOn ((derivedEtalePullback Λ pb).obj QY) (pb ⁻¹' T)ᶜ := by
    have := VanOn.pull hψ₀ hQ
    rwa [Set.preimage_compl] at this
  have hc := DerivedArrowOver.cart_isCartesianOfDegree i ((derivedEtalePullback Λ pb).obj QY)
  obtain ⟨b', hb'⟩ := (hc.bij (𝟙 U) i (by simp) m m (by simp) (done Λ U)).2 (eU.comp a₁ i m)
  beta_reduce at hb'
  obtain ⟨a, -, hu⟩ := excision hT' hg hP hJ hc he m b'
  have e1 := hu a₁ hb'.symm
  have e2 := hu a₂ (h1.symm.trans hb'.symm)
  rw [e1, e2]

end NearbyCycles.PullbackInjective
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PointSupportedTraceOpen
variable {Λ : Type} [CommRing Λ]

theorem pre_range {A U Ub : SmallScheme₂} (i : U ⟶ Ub) [IsOpenImmersion i] (x : A ⟶ U) :
    i ⁻¹' Set.range (x ≫ i) = Set.range x := by
  ext q
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, i.isOpenEmbedding.injective ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

theorem core_open {κ : Type} [Field κ] {X U V Ub V' W₂ : SmallScheme₂} (f : X ⟶ Sp κ) [IsSeparated f] (fb : Ub ⟶ Sp κ)
    [IsSeparated fb] {j : V ⟶ X} [IsOpenImmersion j] {i : U ⟶ Ub} [IsOpenImmersion i] {pb : Ub ⟶ X}
    {p : U ⟶ V} [IsFinite p] [Etale p] (hpb : i ≫ pb = p ≫ j) (hr : pb ⁻¹' Set.range j = Set.range i)
    {JV JU : D Λ X} {JUb : D Λ Ub} {eV : DerivedArrowOver j 0 (done Λ V) JV} {eU : DerivedArrowOver i 0 (done Λ U) JUb} (heV : eV.IsExt0)
    (heU : eU.IsExt0) (hJV : Bdd JV) (hJUb : Bdd JUb) {φ : DerivedArrowOver pb 0 JUb JU} (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 JV JU)
    {P₀ : D Λ V} {φ₀ : DerivedArrowOver p 0 (done Λ U) P₀} {τ₀ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₀} {β : DerivedArrowOver j 0 P₀ JU}
    (hφ₀ : φ₀.IsPush) (hτ₀ : IsTr φ₀ τ₀) (hβ : β.IsCartesianOfDegree)
    (hcU : eU.comp φ (i ≫ pb) 0 = φ₀.comp β (i ≫ pb) 0 (by rw [hpb])) (hcV : eV.comp τ j 0 = τ₀.comp β j 0)
    (x₀ : Sp κ ⟶ U) (hx₀ : x₀ ≫ i ≫ fb = 𝟙 _) (hx₁ : x₀ ≫ p ≫ j ≫ f = 𝟙 _)
    (v' : V' ⟶ U) [IsOpenImmersion v'] (hxv : Set.range x₀ ⊆ Set.range v')
    (hl : ∀ q : GPt V, q.pt ∈ Set.range (x₀ ≫ p) → ∃! r : Sp q.Ω ⟶ V', r ≫ v' ≫ p = q.x)
    (w₂ : W₂ ⟶ V) [IsOpenImmersion w₂] (c' : V' ⟶ W₂) (hc' : c' ≫ w₂ = v' ≫ p)
    {QX : D Λ Ub} {QY : D Λ X} {cX : EtaleHypercohomology QX 0} {cY : EtaleHypercohomology QY 0} (hcX : IsRes (Set.range (x₀ ≫ i)) cX)
    (hcY : IsRes (Set.range (x₀ ≫ p ≫ j)) cY) {PX : D Λ V'} {eX : DerivedArrowOver (v' ≫ i) 0 PX QX} (heX : eX.IsCartesianOfDegree)
    (hρ : IsRes ((v' ≫ p) ⁻¹' Set.range (x₀ ≫ p)) (eX.act cX 0)) {PY : D Λ W₂} {eY : DerivedArrowOver (w₂ ≫ j) 0 PY QY}
    (heY : eY.IsCartesianOfDegree) {m : ℤ} (bX : DerivedArrowOver (𝟙 Ub) m JUb QX) (bY : DerivedArrowOver (𝟙 X) m JV QY) (θ : DerivedArrowOver (𝟙 V') m (done Λ V') PX)
    (θY : DerivedArrowOver (𝟙 W₂) m (done Λ W₂) PY)
    (hX : ((DerivedArrowOver.u v').comp eU (v' ≫ i) 0).comp bX (v' ≫ i) m = θ.comp eX (v' ≫ i) m)
    (hY : ((DerivedArrowOver.u w₂).comp eV (w₂ ≫ j) 0).comp bY (w₂ ≫ j) m = θY.comp eY (w₂ ≫ j) m)
    (nat : ∀ ψ : DerivedArrowOver c' 0 PX PY, ψ.comp (eY.act cY 0) c' 0 = (eX.act cX 0).comp (DerivedArrowOver.u c') c' 0 →
      θ.comp ψ c' m = (DerivedArrowOver.u c').comp θY c' m) :
    ∃ w₁ : EtaleHypercohomology JU m, φ.act w₁ m = bX.act cX m ∧ τ.act w₁ m = bY.act cY m := by
  have hεX := DerivedArrowOver.cart_isCartesianOfDegree i QX
  obtain ⟨eX', heX'e⟩ := (hεX.bij v' (v' ≫ i) rfl 0 0 (by simp) PX).2 eX
  beta_reduce at heX'e
  have heX' : eX'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [heX'e]; exact heX) hεX
  obtain ⟨bXU, hbXU⟩ := (hεX.bij (𝟙 U) i (by simp) m m (by simp) (done Λ U)).2 (eU.comp bX i m)
  beta_reduce at hbXU
  have hεY := DerivedArrowOver.cart_isCartesianOfDegree j QY
  obtain ⟨eY', heY'e⟩ := (hεY.bij w₂ (w₂ ≫ j) rfl 0 0 (by simp) PY).2 eY
  beta_reduce at heY'e
  have heY' : eY'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [heY'e]; exact heY) hεY
  obtain ⟨bYV, hbYV⟩ := (hεY.bij (𝟙 V) j (by simp) m m (by simp) (done Λ V)).2 (eV.comp bY j m)
  beta_reduce at hbYV
  have aX : eX'.act ((DerivedArrowOver.cartesianArrow i QX).act cX 0) 0 = eX.act cX 0 := by
    rw [DerivedArrowOver.act_act eX' (DerivedArrowOver.cartesianArrow i QX) cX (ef := v' ≫ i) (a := 0) (b := 0) (d := 0) rfl (by simp) (by simp) (by simp), heX'e]
  have aY : eY'.act ((DerivedArrowOver.cartesianArrow j QY).act cY 0) 0 = eY.act cY 0 := by
    rw [DerivedArrowOver.act_act eY' (DerivedArrowOver.cartesianArrow j QY) cY (ef := w₂ ≫ j) (a := 0) (b := 0) (d := 0) rfl (by simp) (by simp) (by simp), heY'e]
  have hcXU : IsRes (Set.range x₀) ((DerivedArrowOver.cartesianArrow i QX).act cX 0) := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u i) hcX (DerivedArrowOver.cst_isCartesianOfDegree _) hεX (DerivedArrowOver.act_comp_u (DerivedArrowOver.cartesianArrow i QX) cX (add_zero 0)).symm
    rwa [pre_range] at this
  have hcYV : IsRes (Set.range (x₀ ≫ p)) ((DerivedArrowOver.cartesianArrow j QY).act cY 0) := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u j) hcY (DerivedArrowOver.cst_isCartesianOfDegree _) hεY (DerivedArrowOver.act_comp_u (DerivedArrowOver.cartesianArrow j QY) cY (add_zero 0)).symm
    have e : x₀ ≫ p ≫ j = (x₀ ≫ p) ≫ j := (Category.assoc _ _ _).symm
    rwa [e, pre_range] at this
  have hcl : IsClosed (Set.range (x₀ ≫ i)) := gal_isClosed_range fb (x₀ ≫ i) (by rw [Category.assoc]; exact hx₀)
  have hclU : IsClosed (Set.range x₀) := gal_isClosed_range (i ≫ fb) x₀ hx₀
  have hclY : IsClosed (Set.range (x₀ ≫ p ≫ j)) :=
    gal_isClosed_range f (x₀ ≫ p ≫ j) (by rw [Category.assoc, Category.assoc]; exact hx₁)
  have e : x₀ ≫ p ≫ j = (x₀ ≫ i) ≫ pb := by rw [Category.assoc, hpb]
  obtain ⟨ιX, hιX, -⟩ := IsRes.lift (DerivedArrowOver.u pb) hcX hcY hcl (by rintro _ ⟨t, rfl⟩; exact ⟨t, by rw [e]; rfl⟩)
  obtain ⟨ιU, hιU, -⟩ := IsRes.lift (DerivedArrowOver.u p) hcXU hcYV hclU (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
  have hιXa : ιX.act cY 0 = cX := ((DerivedArrowOver.cst_isCartesianOfDegree (f := pb) _).bij (𝟙 Ub) pb (by simp) 0 0 (by simp) QX).1 (by
    beta_reduce; rw [DerivedArrowOver.act_comp_u, hιX])
  have hrel : (DerivedArrowOver.cartesianArrow i QX).comp ιX (i ≫ pb) 0 = ιU.comp (DerivedArrowOver.cartesianArrow j QY) (i ≫ pb) 0 (by rw [hpb]) := by
    obtain ⟨ψ₀, -, hu⟩ := IsRes.lift (DerivedArrowOver.u (i ≫ pb)) hcXU hcY hclU
      (by rintro _ ⟨t, rfl⟩; exact ⟨t, by rw [e]; rfl⟩)
    have h1 : ((DerivedArrowOver.cartesianArrow i QX).comp ιX (i ≫ pb) 0).comp cY (i ≫ pb) 0 =
        ((DerivedArrowOver.cartesianArrow i QX).act cX 0).comp (DerivedArrowOver.u (i ≫ pb)) (i ≫ pb) 0 := by
      rw [derivedArrow_comp_assoc_right ιX cY pb 0, hιX, derivedArrow_comp_assoc_left (DerivedArrowOver.cartesianArrow i QX) cX i 0, ← DerivedArrowOver.act_comp_u (DerivedArrowOver.cartesianArrow i QX) cX (add_zero 0),
        derivedArrow_comp_assoc_right (DerivedArrowOver.u i) (DerivedArrowOver.u pb) (i ≫ pb) 0, gal_u_comp]
    have h2 : (ιU.comp (DerivedArrowOver.cartesianArrow j QY) (i ≫ pb) 0 (by rw [hpb])).comp cY (i ≫ pb) 0 =
        ((DerivedArrowOver.cartesianArrow i QX).act cX 0).comp (DerivedArrowOver.u (i ≫ pb)) (i ≫ pb) 0 := by
      rw [comp_assoc_right ιU (DerivedArrowOver.cartesianArrow j QY) cY j 0, ← DerivedArrowOver.act_comp_u (DerivedArrowOver.cartesianArrow j QY) cY (add_zero 0),
        comp_assoc_left ιU ((DerivedArrowOver.cartesianArrow j QY).act cY 0) (DerivedArrowOver.u j) p 0, hιU,
        comp_assoc_right ((DerivedArrowOver.cartesianArrow i QX).act cX 0) (DerivedArrowOver.u p) (DerivedArrowOver.u j) (i ≫ pb) 0 hpb.symm, gal_u_comp]
    exact (hu _ h1).trans (hu _ h2).symm
  have hXU : (DerivedArrowOver.u v').comp bXU v' m = θ.comp eX' v' m :=
    (hεX.bij v' (v' ≫ i) rfl m m (by simp) (done Λ V')).1 (by
      beta_reduce
      rw [comp_assoc_right (DerivedArrowOver.u v') bXU (DerivedArrowOver.cartesianArrow i QX) i m, hbXU, comp_assoc_left (DerivedArrowOver.u v') eU bX (v' ≫ i) 0, hX,
        comp_assoc_right θ eX' (DerivedArrowOver.cartesianArrow i QX) (v' ≫ i) 0, heX'e])
  have hYV' : (DerivedArrowOver.u w₂).comp bYV w₂ m = θY.comp eY' w₂ m :=
    (hεY.bij w₂ (w₂ ≫ j) rfl m m (by simp) (done Λ W₂)).1 (by
      beta_reduce
      rw [comp_assoc_right (DerivedArrowOver.u w₂) bYV (DerivedArrowOver.cartesianArrow j QY) j m, hbYV, comp_assoc_left (DerivedArrowOver.u w₂) eV bY (w₂ ≫ j) 0, hY,
        comp_assoc_right θY eY' (DerivedArrowOver.cartesianArrow j QY) (w₂ ≫ j) 0, heY'e])
  obtain ⟨βz, hβ1, hβ2⟩ := NearbyCycles.PointSupportedTraceArrow.core_map (j ≫ f) p hφ₀ hτ₀ x₀ hx₁ v' hxv hl hcXU hcYV ιU hιU heX'
    (by rw [aX]; exact hρ) bXU bYV θ hXU (fun χ hχ => gal_loc (c' := c') hc' heY' ((DerivedArrowOver.cartesianArrow j QY).act cY 0)
      (eX'.act ((DerivedArrowOver.cartesianArrow i QX).act cX 0) 0) bYV θ θY hYV' (fun ψ hψ => nat ψ (by rw [← aY, ← aX]; exact hψ)) χ hχ)
  have hJU : Bdd JU := hφ.bdd hJUb
  have hgj : ∀ q : GPt X, q.pt ∈ Set.range (x₀ ≫ p ≫ j) → ∃! r : Sp q.Ω ⟶ V, r ≫ j = q.x :=
    fun q hq => gal_lift_open j q (by obtain ⟨t, ht⟩ := hq; exact ⟨(x₀ ≫ p) t, ht⟩)
  obtain ⟨B, hB, -⟩ := excision hclY hgj hcY.1 hJU hεY hβ m βz
  have hτB : τ.comp B (𝟙 X) m = bY := by
    obtain ⟨b₀, -, hu⟩ := excision hclY hgj hcY.1 hJV hεY heV.1 m bYV
    refine (hu _ ?_).trans (hu _ hbYV.symm).symm
    beta_reduce
    rw [comp_assoc_left eV τ B j 0, hcV, comp_assoc_right τ₀ β B j m, hB, comp_assoc_left τ₀ βz (DerivedArrowOver.cartesianArrow j QY) (𝟙 V) m, hβ2]
  have hφB : φ.comp B pb m = bX.comp ιX pb m := by
    refine NearbyCycles.PullbackInjective.hom_ext_of_support_in_open heU.1 hJUb hclY hcY.1 ?_ ?_
    · rw [← hr]
      rintro q ⟨t, ht⟩
      exact ⟨(x₀ ≫ p) t, ht⟩
    · rw [comp_assoc_left eU φ B (i ≫ pb) 0, hcU, comp_assoc_right φ₀ β B j m, hB, comp_assoc_left φ₀ βz (DerivedArrowOver.cartesianArrow j QY) p m, hβ1,
        comp_assoc_right bXU ιU (DerivedArrowOver.cartesianArrow j QY) (i ≫ pb) 0 hpb.symm, ← hrel, comp_assoc_left bXU (DerivedArrowOver.cartesianArrow i QX) ιX i m, hbXU,
        comp_assoc_right eU bX ιX pb m]
  refine ⟨B.act cY m, ?_, ?_⟩
  · rw [DerivedArrowOver.act_act φ B cY (ef := pb) (a := m) (b := m) (d := m) (by simp) (by simp) (by simp) (by simp), hφB,
      ← DerivedArrowOver.act_act bX ιX cY (ef := pb) (a := 0) (b := m) (d := m) (by simp) (by simp) (by simp) (by simp), hιXa]
  · rw [DerivedArrowOver.act_act τ B cY (ef := 𝟙 X) (a := m) (b := m) (d := m) (by simp) (by simp) (by simp) (by simp), hτB]

end NearbyCycles.PointSupportedTraceOpen
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles.PointSupportPreimage

theorem pre_set {κ : Type} [Field κ] {U V V' W₂ : SmallScheme₂} {p : U ⟶ V} {v' : V' ⟶ U} {c' : V' ⟶ W₂}
    {w₂ : W₂ ⟶ V} [IsOpenImmersion w₂] {x₀ : Sp κ ⟶ U} {x' : Sp κ ⟶ V'} {y : Sp κ ⟶ W₂}
    (hc' : c' ≫ w₂ = v' ≫ p) (hy : y ≫ w₂ = x₀ ≫ p) (hx' : x' ≫ v' = x₀)
    (exists_place_above₆ : ∀ q : V', c' q = y (IsLocalRing.closedPoint κ) → q = x' (IsLocalRing.closedPoint κ)) :
    (v' ≫ p) ⁻¹' Set.range (x₀ ≫ p) = Set.range x' := by
  ext q
  constructor
  · rintro ⟨r, hr⟩
    have : c' q = y (IsLocalRing.closedPoint κ) := by
      apply w₂.isOpenEmbedding.injective
      show (c' ≫ w₂) q = (y ≫ w₂) (IsLocalRing.closedPoint κ)
      rw [hc', hy, gal_pt_eq (IsLocalRing.closedPoint κ) r]
      exact hr.symm
    exact ⟨_, (exists_place_above₆ q this).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [← hx']; rfl⟩

end NearbyCycles.PointSupportPreimage

namespace NearbyCycles

theorem finiteEtaleTraceCompatibility_holds (Λ : Type) [CommRing Λ] (l : ℕ) : FiniteEtaleTraceCompatibility Λ l := by
  intro k _ κ _ _ ζ hζ n X U V Ub f _ _ fb _ _ j _ _ i _ _ pb hf p _ _ hpb hr _ JV JU JUb eV eU heV heU φ hφ τ P₀ φ₀
    τ₀ β hφ₀ hτ₀ hβ hcU hcV tV tU hNV hNU hPU w
  have hJV : Bdd JV := bdd_of_isExt0 (l := l) (k := k) heV
  have hJUb : Bdd JUb := bdd_of_isExt0 (l := l) (k := k) heU
  have hfb : i ≫ fb = p ≫ j ≫ f := by rw [← hf, ← Category.assoc, hpb, Category.assoc]
  let E := LinearEquiv.ofBijective (φ.actLinearMap (2 * n) (2 * n)) (hφ.acyc (2 * n) (2 * n) (zero_add _))
  have hE : ∀ z, E.symm (φ.act z (2 * n)) = z := E.symm_apply_apply
  have hn : Norm (l ^ k) hζ fb eU n (tV ∘ₗ τ.actLinearMap (2 * n) (2 * n) ∘ₗ E.symm.toLinearMap) := by
    intro W v h x w' H
    have hx₀ : (x ≫ v) ≫ i ≫ fb = 𝟙 _ := by rw [Category.assoc]; exact H.2.1
    have hx₁ : (x ≫ v) ≫ p ≫ j ≫ f = 𝟙 _ := by rw [← hfb]; exact hx₀
    obtain ⟨W₂, w₂, _, _, h₂, y, hy, hch₂, hz₂⟩ := exists_chart_at (d := n) (j ≫ f) ((x ≫ v) ≫ p)
      (by rw [Category.assoc]; exact hx₁)
    obtain ⟨V', v', _, c', x', hc', hx', _, exists_place_above₆⟩ := gal_geom (j ≫ f) p (x ≫ v) hx₁ w₂ y hy
    have hxy : x' ≫ c' = y := by rw [← cancel_mono w₂, Category.assoc, hc', ← Category.assoc, hx', hy]
    have hzer : Zer (fun t => fn c' (h₂ t)) = Set.range x' := by
      rw [zer_fn_fin_eq_preimage, hz₂]
      ext q
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨_, (exists_place_above₆ q (by rw [← hr, gal_pt_eq r (IsLocalRing.closedPoint κ)])).symm⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r, congrArg (fun m => m r) hxy.symm⟩
    obtain ⟨A, a, t, e₀, hA, he₀, hea, ht⟩ := hch₂
    have ef : v' ≫ i ≫ fb = c' ≫ w₂ ≫ j ≫ f := by rw [hfb, ← Category.assoc, ← hc', Category.assoc]
    obtain ⟨wX, HX, -⟩ := exists_ptCl hζ (f := fb) heU v' (fun t => fn c' (h₂ t)) x'
      (by rw [← Category.assoc, hx']; exact hx₀)
      ⟨A, a, t, c' ≫ e₀, hA, inferInstance, by rw [ef, Category.assoc, hea], fun t' => by
        beta_reduce; rw [← ht t']; rfl⟩ hzer
    obtain ⟨wY, HY, -⟩ := exists_ptCl hζ (f := f) heV w₂ h₂ y
      (by rw [← Category.assoc, hy, Category.assoc]; exact hx₁) ⟨A, a, t, e₀, hA, he₀, hea, ht⟩ hz₂
    have hw : w' = wX := IsPtCl.indep hζ heU H HX hx'.symm
    obtain ⟨-, -, -, -, PX, ρX, hρX, QX, eX, bX, cX, heX, hvX, hqX, haX, hwX⟩ := id HX
    obtain ⟨-, -, -, -, PY, ρY, hρY, QY, eY, bY, cY, heY, hvY, hqY, haY, hwY⟩ := id HY
    subst haX haY
    have e1 : x' ≫ v' ≫ i = (x ≫ v) ≫ i := by rw [← Category.assoc, hx']
    have e2 : y ≫ w₂ ≫ j = (x ≫ v) ≫ p ≫ j := by rw [← Category.assoc, hy, Category.assoc]
    have hcX : IsRes (Set.range ((x ≫ v) ≫ i)) cX := by
      have := gal_isRes (v' ≫ i) heX (by rw [hzer, gal_img]; exact hvX) hρX cX rfl
      rwa [hzer, gal_img, e1] at this
    have hcY : IsRes (Set.range ((x ≫ v) ≫ p ≫ j)) cY := by
      have := gal_isRes (w₂ ≫ j) heY (by rw [hz₂, gal_img]; exact hvY) hρY cY rfl
      rwa [hz₂, gal_img, e2] at this
    have hρ : IsRes ((v' ≫ p) ⁻¹' Set.range ((x ≫ v) ≫ p)) (eX.act cX 0) := by
      rw [NearbyCycles.PointSupportPreimage.pre_set hc' hy hx' exists_place_above₆, ← hzer]; exact hρX
    have hxv : Set.range (x ≫ v) ⊆ Set.range v' := by
      rintro _ ⟨r, rfl⟩; exact ⟨x' r, by rw [← hx']; rfl⟩
    have hl : ∀ q : GPt V, q.pt ∈ Set.range ((x ≫ v) ≫ p) → ∃! r : Sp q.Ω ⟶ V', r ≫ v' ≫ p = q.x :=
      gal_lift (j ≫ f) (v' ≫ p) ((x ≫ v) ≫ p) (by rw [Category.assoc]; exact hx₁) x'
        (by rw [← Category.assoc, hx']) (fun q hq => exists_place_above₆ q (w₂.isOpenEmbedding.injective (by
          show (c' ≫ w₂) q = (y ≫ w₂) (IsLocalRing.closedPoint κ)
          rw [hc', hy]; exact hq)))
    have nat : ∀ ψ : DerivedArrowOver c' 0 PX PY, ψ.comp (eY.act cY 0) c' 0 = (eX.act cX 0).comp (DerivedArrowOver.u c') c' 0 →
        (thom (l ^ k) (hζ.cn (v' ≫ i ≫ fb)) (fun t => fn c' (h₂ t)) hρX).comp ψ c' (2 * n) =
          (DerivedArrowOver.u c').comp (thom (l ^ k) (hζ.cn (w₂ ≫ j ≫ f)) h₂ hρY) c' (2 * n) := fun ψ hψ => by
      have N : ∀ (q : ℤ) (hq : 0 + 2 * (n : ℤ) = q),
          (thom (l ^ k) (hζ.cn (v' ≫ i ≫ fb)) (fun t => fn c' (h₂ t)) hρX).comp ψ c' q =
            (DerivedArrowOver.u c').comp (thom (l ^ k) (hζ.cn (w₂ ≫ j ≫ f)) h₂ hρY) c' q := by
        intro q hq
        subst hq
        exact thom_nat _ (DerivedArrowOver.u c') ψ hψ _ (by rw [ef]; rfl) (fun _ => rfl) hρX hρY
      exact N _ (zero_add _)
    obtain ⟨w₁, h1, h2⟩ := NearbyCycles.PointSupportedTraceOpen.core_open f fb hpb hr heV heU hJV hJUb hφ τ hφ₀ hτ₀ hβ hcU hcV (x ≫ v) hx₀
      hx₁ v' hxv hl w₂ c' hc' hcX hcY heX hρ heY bX bY _ _ hqX hqY nat
    have hw₁ : E.symm w' = w₁ := by rw [hw, hwX, ← h1, hE]
    show tV (τ.act (E.symm w') (2 * n)) = 1
    rw [hw₁, h2, ← hwY]
    exact hNV _ _ _ _ HY
  have hu := eq_of_perfOn_of_norm hζ (f := fb) (j := i) heU hPU hNU hn
  rw [← hu]
  show _ = tV (τ.act (E.symm (φ.act w (2 * n))) (2 * n))
  rw [hE]

end NearbyCycles
end
end
