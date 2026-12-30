import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
set_option linter.unusedSectionVars false
namespace CellOpenSet
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

theorem smoothOfRelativeDimension_preimage_open (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (V : X.C.Opens)
    (h : SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f)) :
    SmoothOfRelativeDimension c.dm ((M.b ⁻¹ᵁ V).ι ≫ M.A.f) := by
  have hp := (isPullback_morphismRestrict M.b V).paste_vert M.sq
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.dm)
  exact MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension c.dm f) hp h

theorem gen_of (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (V : X.C.Opens)
    (hgen : ∀ t : X.C, (X.toXL₀.f t).asIdeal = ⊥ → t ∈ V) : Set.range M.A.g ⊆ M.b ⁻¹ᵁ V := by
  rintro _ ⟨x, rfl⟩
  apply hgen
  have e : M.A.g ≫ M.b ≫ X.toXL₀.f = M.A.fG ≫ spm (algebraMap c.𝒪 c.Ω) ≫ spm c.r := by
    rw [M.sq.w, ← Category.assoc, M.A.sq.w, Category.assoc]
  have h0 : (M.A.fG x).asIdeal = ⊥ := Ideal.eq_bot_of_prime (h := PrimeSpectrum.isPrime (M.A.fG x)) _
  have hinj : Function.Injective (algebraMap c.𝒪 c.Ω) := Subtype.val_injective
  have key : ((M.A.g ≫ M.b ≫ X.toXL₀.f) x).asIdeal = ⊥ := by
    rw [e]
    show Ideal.comap c.r (Ideal.comap (algebraMap c.𝒪 c.Ω) (M.A.fG x).asIdeal) = ⊥
    rw [h0, Ideal.comap_bot_of_injective _ hinj, Ideal.comap_bot_of_injective _ c.rinj]
  exact key

theorem mem_of (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (V : X.C.Opens) (y : M.A.Pt) :
    y.red.pt ∈ M.b ⁻¹ᵁ V ↔ M.uq y.red (closedPoint c.κ) ∈ V := Iff.rfl

theorem ev_comp {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W e₃ s := by
  rw [← Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂]; rfl

theorem ev_res {X Y : Scheme} (f : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens} (hU : U ≤ U') (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ f ⁻¹ᵁ U') (s : Γ(Y, U')) : f.appLE U V e (NearbyCycles.rsF hU s) = f.appLE U' V e' s := by
  rw [← Scheme.Hom.map_appLE f e (homOfLE hU).op]; rfl

theorem res_ev {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens} {V V' : X.Opens} (hV : V' ≤ V) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V' ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) : NearbyCycles.rsF hV (f.appLE U V e s) = f.appLE U V' e' s := by
  rw [← Scheme.Hom.appLE_map f e (homOfLE hV).op]; rfl

theorem appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by subst h; rfl

theorem spm_appLE_gammaSpecIso_inv {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (e : ⊤ ≤ (spm φ) ⁻¹ᵁ ⊤) :
    (spm φ).appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of R)).inv x) = (Scheme.ΓSpecIso (.of S)).inv (φ x) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  have h2 : (spm φ).appLE ⊤ ⊤ e = (spm φ).appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [show (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Sp S).Opens)) from rfl]
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [h2]
  have h3 := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h3
  exact h3.symm

theorem cst_ev {T R : Type} [CommRing T] [CommRing R] {Y Z : Scheme} (y : Z ⟶ Y) (f : Y ⟶ Sp R) (φ : R →+* T)
    (g : Z ⟶ Sp T) (hyf : y ≫ f = g ≫ spm φ) (W : Y.Opens) (W' : Z.Opens) (hy : W' ≤ y ⁻¹ᵁ W) (x : R) :
    y.appLE W W' hy (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of R)).inv x)) =
      g.appLE ⊤ W' le_top ((Scheme.ΓSpecIso (.of T)).inv (φ x)) := by
  rw [ev_comp y f ⊤ W W' (fun _ _ => trivial) hy (fun _ _ => trivial),
    appLE_congr hyf ⊤ W' (fun _ _ => trivial) (fun _ _ => trivial),
    ← ev_comp g (spm φ) ⊤ ⊤ W' (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)]
  exact congrArg _ (spm_appLE_gammaSpecIso_inv φ x _)

theorem v_pow {O : Type} [CommRing O] [IsDomain O] (ν : NearbyCycles.TraitValuation O) (x : O) (hx : x ≠ 0) (n : ℕ) :
    ν.v (x ^ n) = n * ν.v x := by
  induction n with
  | zero =>
    have h := ν.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, ν.mul _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem assoc_of_v {O : Type} [CommRing O] [IsDomain O] (ν : NearbyCycles.TraitValuation O) {x y : O} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ν.v x = ν.v y) : Associated x y :=
  associated_of_dvd_dvd ((ν.dvd x y hx hy).2 h.le) ((ν.dvd y x hy hx).2 h.ge)


theorem id_ev (Y : Scheme) (e : (⊤ : Y.Opens) ≤ (𝟙 Y) ⁻¹ᵁ ⊤) (s : Γ(Y, ⊤)) :
    Scheme.Hom.appLE (𝟙 Y) ⊤ ⊤ e s = s := by
  have h : Scheme.Hom.appLE (𝟙 Y) ⊤ ⊤ e = 𝟙 _ := by
    simp [Scheme.Hom.appLE]
    exact Y.presheaf.map_id _
  rw [h]; rfl

theorem degree_function_associated_const (hd : DK) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {ν : NearbyCycles.TraitValuation c.𝒪} {I : Type} (Δ : NearbyCycles.DegreeFunctions ν M.A I) (d : I → ℕ)
    (V : X.C.Opens) (hl : ν.v c.L.l = 1) (hB : LocalFunctionsComeFromModel M Δ) (hsm : SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f))
    (hmem : ∀ y : M.A.Pt, M.uq y.red (closedPoint c.κ) ∈ V ↔ ∀ i, Δ.deg i y = d i) (a : Δ.I) (j : I) (t : c.𝒪)
    (ht : t ≠ 0) (hv : ν.v t = d j) :
    Associated (NearbyCycles.rsF (inf_le_left : Δ.U a ⊓ M.b ⁻¹ᵁ V ≤ _) (Δ.δ a j)) (M.A.cst _ t) := by
  obtain ⟨V', δ', h, -, hU, hδ⟩ := hB a
  have hl0 : ((c.L.l : ℕ) : c.O₀) ≠ 0 := Nat.cast_ne_zero.2 c.lne
  have hlO : ((c.L.l : ℕ) : c.𝒪) ≠ 0 := by
    rw [← map_natCast c.r]; exact (map_ne_zero_iff _ c.rinj).2 hl0
  have htt : ((c.L.l : ℕ) : c.O₀) ^ (2 * Rank.r) ≠ 0 := pow_ne_zero _ hl0
  have ht0 : ((c.L.l : ℕ) : c.O₀) ^ d j ≠ 0 := pow_ne_zero _ hl0
  have hv0 : ν.v (c.r (((c.L.l : ℕ) : c.O₀) ^ d j)) = d j := by
    rw [map_pow, map_natCast, v_pow ν _ hlO, hl, mul_one]
  have hr0 : c.r (((c.L.l : ℕ) : c.O₀) ^ d j) ≠ 0 := (map_ne_zero_iff _ c.rinj).2 ht0
  have : SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f) := hsm
  have : Smooth (V.ι ≫ X.toXL₀.f) := SmoothOfRelativeDimension.smooth c.dm _
  have : Smooth ((V' ⊓ V).ι ≫ X.toXL₀.f) := by
    rw [← X.C.homOfLE_ι (inf_le_right : V' ⊓ V ≤ V), Category.assoc]; infer_instance
  let _ := c.sΩ.toAlgebra
  have hinj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsAlgebraic c.O₀ c.Ω := ⟨fun x => (c.alg x).of_ringHom_of_comp_eq c.sΩ.rangeRestrict
    (RingHom.id _) c.sΩ.rangeRestrict_surjective Function.injective_id rfl⟩
  have hdiv : NearbyCycles.rsF (inf_le_left : V' ⊓ V ≤ V') (δ' j) ∣
      X.toXL₀.f.appLE ⊤ (V' ⊓ V) le_top ((Scheme.ΓSpecIso (.of c.O₀)).inv (((c.L.l : ℕ) : c.O₀) ^ (2 * Rank.r))) := by
    have := map_dvd (X.C.presheaf.map (homOfLE (inf_le_left : V' ⊓ V ≤ V')).op).hom (hδ j).2
    exact (res_ev X.toXL₀.f (U := ⊤) (inf_le_left : V' ⊓ V ≤ V') (fun _ _ => trivial) (fun _ _ => trivial) _) ▸ this
  have hpts : ∀ (y : Sp c.𝒪 ⟶ X.C) (hy : ⊤ ≤ y ⁻¹ᵁ (V' ⊓ V)), y ≫ X.toXL₀.f = spm c.r →
      Associated ((Scheme.ΓSpecIso (.of c.𝒪)).hom (y.appLE (V' ⊓ V) ⊤ hy (NearbyCycles.rsF inf_le_left (δ' j))))
        (c.r (((c.L.l : ℕ) : c.O₀) ^ d j)) := by
    intro y hy hyf
    let yA := M.sq.lift y (𝟙 _) (by rw [hyf, Category.id_comp])
    have h1 : yA ≫ M.b = y := M.sq.lift_fst _ _ _
    have h2 : yA ≫ M.A.f = 𝟙 _ := M.sq.lift_snd _ _ _
    let P : M.A.Pt := ⟨yA, h2⟩
    have hin : ∀ z, y z ∈ V' ⊓ V := fun z => hy (show z ∈ (⊤ : (Sp c.𝒪).Opens) from trivial)
    have hPV : M.uq P.red (closedPoint c.κ) ∈ V := by
      have e : M.uq P.red = spm (residue c.𝒪) ≫ y := by
        show (spm (residue c.𝒪) ≫ yA) ≫ M.b = _
        rw [Category.assoc, h1]
      rw [e]; exact (hin _).2
    have hdeg : Δ.deg j P = d j := (hmem P).1 hPV j
    have hUa : ⊤ ≤ P.1 ⁻¹ᵁ Δ.U a := by
      rw [hU]; intro z _
      show (yA ≫ M.b) z ∈ V'
      rw [h1]; exact (hin z).1
    have hev := Δ.deg_eq a j P hUa
    have hcomp : P.ev hUa (Δ.δ a j) = (Scheme.ΓSpecIso (.of c.𝒪)).hom
        (y.appLE (V' ⊓ V) ⊤ hy (NearbyCycles.rsF inf_le_left (δ' j))) := by
      change (Scheme.ΓSpecIso (.of c.𝒪)).hom (yA.appLE (Δ.U a) ⊤ hUa (Δ.δ a j)) = _
      rw [(hδ j).1, ev_comp yA M.b V' (Δ.U a) ⊤ h hUa
          (fun z _ => by show (yA ≫ M.b) z ∈ V'; rw [h1]; exact (hin z).1),
        appLE_congr h1 V' ⊤ _ (fun z _ => (hin z).1), ev_res y inf_le_left hy (fun z _ => (hin z).1)]
    have hne : (Scheme.ΓSpecIso (.of c.𝒪)).hom (y.appLE (V' ⊓ V) ⊤ hy (NearbyCycles.rsF inf_le_left (δ' j))) ≠ 0 := by
      intro h0
      have hd2 := map_dvd (ConcreteCategory.hom (Scheme.ΓSpecIso (.of c.𝒪)).hom)
        (map_dvd (ConcreteCategory.hom (y.appLE (V' ⊓ V) ⊤ hy)) hdiv)
      rw [cst_ev y X.toXL₀.f c.r (𝟙 _) (by rw [hyf, Category.id_comp]) (V' ⊓ V) ⊤ hy] at hd2
      erw [id_ev] at hd2
      rw [Iso.inv_hom_id_apply, h0, zero_dvd_iff] at hd2
      exact (map_ne_zero_iff _ c.rinj).2 htt hd2
    rw [hcomp] at hev
    exact assoc_of_v ν hne hr0 (by rw [← hev, hdeg, hv0])
  have key := hd.assOf c.O₀ c.Ω c.𝒪 c.r rfl X.C X.toXL₀.f (V' ⊓ V) (NearbyCycles.rsF inf_le_left (δ' j)) _ _ htt ht0 hdiv hpts
  have hle : Δ.U a ⊓ M.b ⁻¹ᵁ V ≤ M.b ⁻¹ᵁ (V' ⊓ V) := fun z hz => ⟨h hz.1, hz.2⟩
  have k2 := key.map (ConcreteCategory.hom (M.b.appLE (V' ⊓ V) (Δ.U a ⊓ M.b ⁻¹ᵁ V) hle))
  rw [ev_res M.b inf_le_left hle (le_trans inf_le_left h),
    cst_ev M.b X.toXL₀.f c.r M.A.f M.sq.w (V' ⊓ V) _ hle] at k2
  have k3 : NearbyCycles.rsF (inf_le_left : Δ.U a ⊓ M.b ⁻¹ᵁ V ≤ _) (Δ.δ a j) =
      M.b.appLE V' (Δ.U a ⊓ M.b ⁻¹ᵁ V) (le_trans inf_le_left h) (δ' j) := by
    rw [(hδ j).1, res_ev M.b inf_le_left h (le_trans inf_le_left h) (δ' j)]
  rw [k3]
  refine k2.trans ?_
  exact ((assoc_of_v ν hr0 ht (by rw [hv0, hv])).map (ConcreteCategory.hom (Scheme.ΓSpecIso (.of c.𝒪)).inv)).map
    (ConcreteCategory.hom (M.A.f.appLE ⊤ (Δ.U a ⊓ M.b ⁻¹ᵁ V) le_top))

end CellOpenSet

theorem limP_of (hd : DK) : OpenSetOfCell := by
  intro c Jf X M ν I Δ d V hl hB hsm hgen hmem
  exact ⟨CellOpenSet.smoothOfRelativeDimension_preimage_open M V hsm, CellOpenSet.gen_of M V hgen, fun y => (CellOpenSet.mem_of M V y).trans (hmem y),
    fun a j t ht hv => CellOpenSet.degree_function_associated_const hd M Δ d V hl hB hsm hmem a j t ht hv⟩

end UnitaryVanishing
