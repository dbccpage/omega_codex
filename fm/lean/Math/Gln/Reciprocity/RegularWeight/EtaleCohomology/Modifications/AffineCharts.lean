import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.TowerBaseChange
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.GeometricPointStalks
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.HenselianLifting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.SchemeTheoreticImages
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffineMapRingHom
variable {O R : Type} [CommRing O] [CommRing R] {X : SmallScheme₂}
theorem hg_of (g : Sp R ⟶ X) (W : X.Opens) (h : Set.range g ⊆ W) : ⊤ ≤ g ⁻¹ᵁ W :=
  fun p _ => h ⟨p, rfl⟩
def gR (g : Sp R ⟶ X) {W : X.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ W) : Γ(X, W) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom.comp (g.appLE W ⊤ hg).hom
def specMapAlgebra (g : Sp R ⟶ X) (f : X ⟶ Sp O) : Algebra O R := (Spec.preimage (g ≫ f)).hom.toAlgebra
theorem specMapAlgebra_spec (g : Sp R ⟶ X) (f : X ⟶ Sp O) :
    letI := specMapAlgebra g f
    g ≫ f = specMapOfRingHom₂ (algebraMap O R) := by
  letI := specMapAlgebra g f
  show g ≫ f = Spec.map (CommRingCat.ofHom (Spec.preimage (g ≫ f)).hom)
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
end AffineMapRingHom
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecConstantUnits
variable {O R : Type} [CommRing O] [CommRing R] {X : SmallScheme₂}
theorem spec_appLE (φ : O →+* R) (e : (⊤ : (Sp R).Opens) ≤ specMapOfRingHom₂ φ ⁻¹ᵁ ⊤) (a : O) :
    (Scheme.ΓSpecIso (.of R)).hom ((specMapOfRingHom₂ φ).appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of O)).inv a)) = φ a := by
  have h1 : (specMapOfRingHom₂ φ).appLE ⊤ ⊤ e = (specMapOfRingHom₂ φ).appTop := by
    rw [Scheme.Hom.appLE]
    erw [(Sp R).presheaf.map_id]
    exact Category.comp_id _
  rw [h1, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  erw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl
theorem affineMapRingHom_const (g : Sp R ⟶ X) (f : X ⟶ Sp O) {W : X.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ W) (a : O) :
    letI := AffineMapRingHom.specMapAlgebra g f
    AffineMapRingHom.gR g hg (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a)) = algebraMap O R a := by
  letI := AffineMapRingHom.specMapAlgebra g f
  have e1 : g.appLE W ⊤ hg (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a)) =
      (g ≫ f).appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of O)).inv a) := by
    rw [← Scheme.Hom.appLE_comp_appLE]; rfl
  show (Scheme.ΓSpecIso (.of R)).hom (g.appLE W ⊤ hg (f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a))) = _
  rw [e1]
  have e2 := AffineMapRingHom.specMapAlgebra_spec g f
  revert e2
  generalize g ≫ f = h
  intro e2
  subst e2
  exact spec_appLE _ _ a
theorem affineMapRingHom_dvd_const (g : Sp R ⟶ X) (f : X ⟶ Sp O) {W : X.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ W) (δ σ : Γ(X, W)) (a : O)
    (h : δ * σ = f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a)) :
    letI := AffineMapRingHom.specMapAlgebra g f
    AffineMapRingHom.gR g hg σ ∣ algebraMap O R a := by
  letI := AffineMapRingHom.specMapAlgebra g f
  refine ⟨AffineMapRingHom.gR g hg δ, ?_⟩
  rw [← affineMapRingHom_const g f hg a, ← h, map_mul, mul_comm]
theorem mem_basicOpen_iff_affineMapRingHom_notMem (g : Sp R ⟶ X) {W : X.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ W) (c : Γ(X, W)) (p : Sp R) :
    g p ∈ X.basicOpen c ↔ AffineMapRingHom.gR g hg c ∉ PrimeSpectrum.asIdeal (R := R) p := by
  have hb := Scheme.basicOpen_appLE g ⊤ W hg c
  have e : p ∈ (Sp R).basicOpen (g.appLE W ⊤ hg c) ↔ g p ∈ X.basicOpen c := by
    rw [hb]; exact ⟨fun h' => h'.2, fun h' => ⟨trivial, h'⟩⟩
  rw [← e, basicOpen_eq_of_affine']
  rfl
theorem pre_eq {J : Type} (g : Sp R ⟶ X) {W : X.Opens} (hg : ⊤ ≤ g ⁻¹ᵁ W) (Y₀ : Set X) (S : Finset J)
    (σ : J → Γ(X, W)) (P : J → Prop) (hY : ∀ z ∈ W, (z ∈ Y₀ ↔ z ∈ X.basicOpen (∏ j ∈ S, σ j)))
    (hu : ∀ j ∈ S, ¬ P j → IsUnit (σ j)) (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ P j}) :
    g ⁻¹' Y₀ = (PrimeSpectrum.basicOpen (∏ i, AffineMapRingHom.gR g hg (σ (ι i).1)) : Set (PrimeSpectrum R)) := by
  ext p
  have hpW : g p ∈ W := hg (show p ∈ (⊤ : (Sp R).Opens) from trivial)
  show g p ∈ Y₀ ↔ _
  rw [hY _ hpW, mem_basicOpen_iff_affineMapRingHom_notMem g hg]
  change _ ↔ (∏ i, AffineMapRingHom.gR g hg (σ (ι i).1)) ∉ PrimeSpectrum.asIdeal (R := R) p
  rw [map_prod]
  have hpr := (PrimeSpectrum.isPrime (R := R) p)
  apply not_congr
  rw [Ideal.IsPrime.prod_mem_iff, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨j, hj, hjm⟩
    by_cases hP : P j
    · obtain ⟨i, hi⟩ := ι.surjective ⟨j, hj, hP⟩
      exact ⟨i, Finset.mem_univ _, by rw [hi]; exact hjm⟩
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hjm ((hu j hj hP).map _)) hpr.ne_top
  · rintro ⟨i, -, hi⟩
    exact ⟨(ι i).1, (ι i).2.1, hi⟩
theorem mem_range_q {T U₀ U₁ Mm M : SmallScheme₂} (r : Mm ⟶ M) (g : T ⟶ M) (u₀ : U₀ ⟶ T) (i' : U₁ ⟶ pullback r g)
    (q : U₁ ⟶ U₀) (sq : IsPullback i' q (pullback.snd r g) u₀) (p : U₀) (w : Mm) (hw : r w = g (u₀ p)) :
    p ∈ Set.range q := by
  obtain ⟨y, hy1, hy2⟩ := Scheme.Pullback.exists_preimage_pullback w (u₀ p) hw
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y p hy2
  refine ⟨sq.isoPullback.inv z, ?_⟩
  have e : sq.isoPullback.inv ≫ q = pullback.snd (pullback.snd r g) u₀ := IsPullback.isoPullback_inv_snd sq
  rw [← hz2, ← e]
  rfl
theorem closed_q {T U₀ U₁ Mm M : SmallScheme₂} (r : Mm ⟶ M) (g : T ⟶ M) (u₀ : U₀ ⟶ T) (i' : U₁ ⟶ pullback r g)
    (q : U₁ ⟶ U₀) (sq : IsPullback i' q (pullback.snd r g) u₀) (D : M.Opens)
    (hD : Set.range (u₀ ≫ g) ⊆ D) [IsClosedImmersion (r ∣_ D)] : IsClosedImmersion q := by
  have norms_le_uniformBound := IsPullback.paste_horiz sq (IsPullback.of_hasPullback r g)
  have hDr : Set.range (u₀ ≫ g) ⊆ Set.range D.ι := by rw [Scheme.Opens.range_ι]; exact hD
  let h := IsOpenImmersion.lift D.ι (u₀ ≫ g) hDr
  have hh : h ≫ D.ι = u₀ ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hr : Set.range (i' ≫ pullback.fst r g) ⊆ Set.range (r ⁻¹ᵁ D).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    show r ((i' ≫ pullback.fst r g) z) ∈ D
    have e : ((i' ≫ pullback.fst r g) ≫ r) z = (q ≫ u₀ ≫ g) z := by rw [norms_le_uniformBound.w]
    rw [← Scheme.Hom.comp_apply, e]
    exact hD ⟨q z, rfl⟩
  let t' := IsOpenImmersion.lift (r ⁻¹ᵁ D).ι (i' ≫ pullback.fst r g) hr
  have ht' : t' ≫ (r ⁻¹ᵁ D).ι = i' ≫ pullback.fst r g := IsOpenImmersion.lift_fac _ _ _
  have hsq : IsPullback (r ⁻¹ᵁ D).ι (r ∣_ D) r D.ι := (isPullback_morphismRestrict r D).flip
  have hbig' : IsPullback (t' ≫ (r ⁻¹ᵁ D).ι) q r (h ≫ D.ι) := by
    rw [ht', hh]; exact norms_le_uniformBound
  have p : t' ≫ (r ∣_ D) = q ≫ h := by
    rw [← cancel_mono D.ι, Category.assoc, ← hsq.w, ← Category.assoc, ht', Category.assoc, Category.assoc, hh]
    simpa only [Category.assoc] using norms_le_uniformBound.w
  have hl : IsPullback t' q (r ∣_ D) h := IsPullback.of_right hbig' p hsq
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hl inferInstance
section mdl
variable {K : Type} [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ] {A : IntegralModel₂ O K}
theorem gen_lift {μ' μ : ModelModification Λ A} (o : μ'.Over μ) [IsIso o.d] (z : μ.B.M) (hz : z ∈ μ.B.spᶜ) :
    ∃ w, o.r w = z := by
  have hz' : z ∈ Set.range μ.B.g := by simpa [IntegralModel₂.sp] using hz
  obtain ⟨w0, rfl⟩ := hz'
  refine ⟨μ'.B.g (inv o.d w0), ?_⟩
  have e : (inv o.d ≫ μ'.B.g ≫ o.r) w0 = μ.B.g w0 := by
    rw [← o.wd, IsIso.inv_hom_id_assoc]
  exact e
theorem unit_sig (ν : TraitValuation O) [Nontrivial O] {X' : SmallScheme₂} (f : X' ⟶ Sp O) {W : X'.Opens} (δ σ : Γ(X', W)) (a : O) (ha : a ≠ 0)
    (hv : ν.v a = 0) (h : δ * σ = f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a)) : IsUnit σ := by
  have hu : IsUnit a := isUnit_of_dvd_one ((ν.dvd a 1 ha one_ne_zero).2 (by rw [hv, ValuationDegreeEvaluation.v_one]))
  have hu2 : IsUnit (δ * σ) := by
    rw [h]; exact (hu.map _).map _
  exact isUnit_of_mul_isUnit_right hu2
theorem pre_sub {ν : TraitValuation O} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
    (tw : ModificationTower ν Δ S d μ) (m : ℕ)
    (hB : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
    (s s₀ : TruncationPiece μ.B.M) (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    (W : μ.B.M.Opens) (hWY : W ≤ s.Y) (D : μ.B.M.Opens) (hD : D ≤ W) (hD0 : ∀ z ∈ D, z ∈ s₀.Y)
    (Vm : (tw.μs m).B.M.Opens)
    (hiff : ∀ y : (tw.μs m).B.Pt, y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W →
      (y.red.pt ∈ Vm ↔ ∀ j ∈ S, (d j : ℝ) - tw.cs m ≤ Δ.deg j (y.map (tw.μs m).a (tw.μs m).ov)))
    (hgen : ((tw.os m).r ⁻¹ᵁ W : Set (tw.μs m).B.M) \ (tw.μs m).B.sp ⊆ Vm) :
    ((tw.os m).r ⁻¹ᵁ D : Set (tw.μs m).B.M) ⊆ Vm := by
  intro z hz
  by_contra hzV
  by_cases hzs : z ∈ (tw.μs m).B.sp
  · have hT : IsLocallyClosed (((tw.os m).r ⁻¹ᵁ D : Set (tw.μs m).B.M) ∩ (Vm : Set (tw.μs m).B.M)ᶜ ∩ (tw.μs m).B.sp) :=
      (((tw.os m).r ⁻¹ᵁ D).isOpen.isLocallyClosed.inter Vm.isOpen.isClosed_compl.isLocallyClosed).inter
        (tw.μs m).B.isClosed_sp₂.isLocallyClosed
    obtain ⟨y, ⟨hyD, hyV⟩, -⟩ := hB _ hT (fun _ h => h.2) ⟨z, ⟨hz, hzV⟩, hzs⟩
    apply hyV
    have hyW : y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W := hD hyD
    refine (hiff y hyW).2 fun j hj => ?_
    have hr := NearbyCycleTower.over_r_comp_f (tw.os m)
    have e1 : (y.map (tw.os m).r hr).red.pt ∈ D := by rw [NearbyCycleTower.red_map]; exact hyD
    have e2 := ((hpt (y.map (tw.os m).r hr) (hWY (hD e1))).2.1 (hD0 _ e1)) j hj
    rw [NearbyCycleTower.map_map y (tw.os m).r hr μ.a μ.ov (tw.μs m).a (tw.os m).w (tw.μs m).ov] at e2
    rw [e2]
    have := tw.pos m
    have : (0 : ℝ) < tw.cs m := by exact_mod_cast this
    linarith
  · exact hzV (hgen ⟨hD hz, hzs⟩)
end mdl
end SpecConstantUnits
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
def NaiveChartOverBasicOpen : Prop := ∀ (O : Type) [CommRing O] (X Mm : SmallScheme₂) (f : X ⟶ Sp O) (r : Mm ⟶ X) (W : X.Opens) (hW : IsAffineOpen W)
  (k : ℕ) (σ : Fin k → Γ(X, W)) (t' : O) (Vm : Mm.Opens),
  letI : Algebra O Γ(X, W) := ((f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
  ∀ (ch : (Vm : SmallScheme₂) ⟶ Sp (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t'))), IsIso ch →
    ch ≫ specMapOfRingHom₂ (algebraMap Γ(X, W) (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t'))) ≫ hW.isoSpec.inv ≫ W.ι = Vm.ι ≫ r →
    ∀ D : X.Opens, D ≤ X.basicOpen (∏ i, σ i) → r ⁻¹ᵁ D ≤ Vm → IsProper r → IsClosedImmersion (r ∣_ D)
namespace BasicOpenProductDivides
theorem prod_dvd {J : Type} {B : Type} [CommRing B] (S : Finset J) (σ : J → B) (P : J → Prop) (k : ℕ)
    (ι : Fin k ≃ {j // j ∈ S ∧ P j}) : (∏ i, σ (ι i).1) ∣ ∏ j ∈ S, σ j := by
  classical
  rw [← Finset.prod_image (s := Finset.univ) (g := fun i => (ι i).1)
    (fun a _ b _ h => ι.injective (Subtype.ext h))]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    exact (ι i).2.1)
theorem basicOpen_le_of_dvd {X : SmallScheme₂} {W : X.Opens} {a b : Γ(X, W)} (h : a ∣ b) : X.basicOpen b ≤ X.basicOpen a := by
  obtain ⟨c, rfl⟩ := h
  rw [Scheme.basicOpen_mul]; exact inf_le_left
end BasicOpenProductDivides
theorem affine_chart_clauses {Λ : Type} [CommRing Λ] {l : ℕ} (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hC : NaiveChartOverBasicOpen)
    {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K)
    (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    (tw : ModificationTower ν Δ S d μ) (N : ∀ m, Set (tw.μs m).B.M) (hN : tw.IsLowDegreeLocus N) (W : μ.B.M.Opens) (hW : IsAffineOpen W)
    (hWY : W ≤ s.Y) (a : J → Δ.I) (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W))
    (ht0 : ∀ j ∈ S, t j ≠ 0) (htv : ∀ j ∈ S, ν.v (t j) = d j)
    (hσ : ∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j))
    (hY : ∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j)))
    (hch : ∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
      ∀ (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}), TorsionFreeQuotientAlgebra.ChartAt tw m W hW σ t' k ι)
    (R : Type) [CommRing R] (g : Sp R ⟶ μ.B.M) (hg : Set.range g ⊆ W)
    (x : tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g) (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}) :
    letI := AffineMapRingHom.specMapAlgebra g μ.B.f
    g ≫ μ.B.f = specMapOfRingHom₂ (algebraMap O R) ∧
    (∀ i, ∃ t₀ : O, t₀ ≠ 0 ∧ AffineMapRingHom.gR g (AffineMapRingHom.hg_of g W hg) (σ (ι i).1) ∣ algebraMap O R t₀) ∧
    Set.range x.u₀ =
      (PrimeSpectrum.basicOpen (∏ i, AffineMapRingHom.gR g (AffineMapRingHom.hg_of g W hg) (σ (ι i).1)) : Set (PrimeSpectrum R)) ∧
    ∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
      IsClosedImmersion (x.q m) ∧ (x.u₀ ≫ g) ⁻¹' μ.B.spᶜ ⊆ Set.range (x.q m) := by
  letI := AffineMapRingHom.specMapAlgebra g μ.B.f
  have hg' := AffineMapRingHom.hg_of g W hg
  haveI := (inferInstance : Trait O K).dom
  refine ⟨AffineMapRingHom.specMapAlgebra_spec g μ.B.f,
    fun i => ⟨t (ι i).1, ht0 _ (ι i).2.1, SpecConstantUnits.affineMapRingHom_dvd_const g μ.B.f hg' _ _ _ (hσ _ (ι i).2.1)⟩, ?_, ?_⟩
  · rw [x.rg₀]
    refine SpecConstantUnits.pre_eq g hg' (s₀.Y : Set μ.B.M) S σ (fun j => d j ≠ 0) hY (fun j hj hP => ?_) k ι
    have hd : d j = 0 := not_not.1 hP
    have hv : ν.v (t j) = 0 := by rw [htv j hj, hd]; simp
    exact SpecConstantUnits.unit_sig ν μ.B.f _ _ (t j) (ht0 j hj) hv (hσ j hj)
  · intro m t' h1 h2 h3
    obtain ⟨Vm, ch, hiso, hVW, hcomm, hiff, hgen⟩ := hch m t' h1 h2 h3 k ι
    have hDW : μ.B.M.basicOpen (∏ j ∈ S, σ j) ≤ W := μ.B.M.basicOpen_le _
    have hB := ((hM O K hl hL).1 (tw.μs m).B).2.2.2.2.2.2.2.2
    have hsub := SpecConstantUnits.pre_sub tw m hB s s₀ hpt W hWY _ hDW (fun z hz => (hY z (hDW hz)).2 hz) Vm hiff hgen
    haveI : IsClosedImmersion ((tw.os m).r ∣_ μ.B.M.basicOpen (∏ j ∈ S, σ j)) :=
      hC O μ.B.M (tw.μs m).B.M μ.B.f (tw.os m).r W hW k (fun i => σ (ι i).1) t' Vm ch hiso hcomm _
        (BasicOpenProductDivides.basicOpen_le_of_dvd (BasicOpenProductDivides.prod_dvd S σ _ k ι)) (fun z hz => hsub hz)
        ((hO O K hl hL ν A J Δ).1 (tw.μs m) μ (tw.os m)).1
    haveI := ((hO O K hl hL ν A J Δ).1 (tw.μs m) μ (tw.os m)).2.1
    refine ⟨SpecConstantUnits.closed_q (tw.os m).r g x.u₀ (x.i m ≫ x.u m) (x.q m) (x.sq m) (μ.B.M.basicOpen (∏ j ∈ S, σ j)) ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      have hp : x.u₀ p ∈ Set.range x.u₀ := ⟨p, rfl⟩
      rw [x.rg₀] at hp
      exact (hY _ (hg ⟨_, rfl⟩)).1 hp
    · intro p hp
      obtain ⟨w, hw⟩ := SpecConstantUnits.gen_lift (tw.os m) ((x.u₀ ≫ g) p) hp
      exact SpecConstantUnits.mem_range_q (tw.os m).r g x.u₀ _ (x.q m) (x.sq m) p w (by rw [hw]; rfl)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TorsionFreeChartExt
variable {O P : Type} [CommRing O] [CommRing P] [Algebra O P] {k : ℕ} (σ : Fin k → P) (t' : O)
theorem torsionFreeChart_relation (i : Fin k) :
    algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')) (σ i) *
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
    algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')) (algebraMap O P t') := by
  have e : Ideal.Quotient.mk (Ideal.span (Set.range fun j => MvPolynomial.C (σ j) * MvPolynomial.X j -
      MvPolynomial.C (algebraMap O P t'))) (MvPolynomial.C (σ i) * MvPolynomial.X i -
      MvPolynomial.C (algebraMap O P t')) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  have e2 := congrArg (Ideal.Quotient.mk (Ideal.span (Submodule.torsion O (NaiveChartFamily P σ t') : Set (NaiveChartFamily P σ t')))) e
  simp only [map_zero, map_sub, map_mul, sub_eq_zero] at e2
  exact e2
theorem hom_ext {C : Type} [CommRing C] (φ ψ : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t') →+* C)
    (h : φ.comp (algebraMap P _) = ψ.comp (algebraMap P _))
    (hu : ∀ i, IsUnit (φ (algebraMap P _ (σ i)))) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro p
    exact congrArg (fun f : P →+* C => f p) h
  · intro i
    have hP : ∀ p, φ (algebraMap P _ p) = ψ (algebraMap P _ p) := fun p => congrArg (fun f : P →+* C => f p) h
    have r1 := congrArg φ (torsionFreeChart_relation σ t' i)
    have r2 := congrArg ψ (torsionFreeChart_relation σ t' i)
    rw [map_mul] at r1 r2
    rw [hP, hP] at r1
    obtain ⟨u, hu'⟩ := hu i
    rw [hP] at hu'
    have : ψ (algebraMap P _ (σ i)) * φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        ψ (algebraMap P _ (σ i)) * ψ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X i))) := by
      rw [r1, r2]
    rw [← hu'] at this
    exact (Units.mul_right_inj u).1 this
theorem chartHom_comp_algebraMap₂ {T : SmallScheme₂} (γ : T ⟶ Sp (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t'))) :
    ((Scheme.ΓSpecIso (.of (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')))).inv ≫ γ.appTop).hom.comp (algebraMap P _) =
      ((Scheme.ΓSpecIso (.of P)).inv ≫ (γ ≫ specMapOfRingHom₂ (algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')))).appTop).hom := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl
theorem spec_ext {T : SmallScheme₂} (α β : T ⟶ Sp (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')))
    (h : α ≫ specMapOfRingHom₂ (algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t'))) = β ≫ specMapOfRingHom₂ (algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t'))))
    (hu : ∀ i, IsUnit ((α ≫ specMapOfRingHom₂ (algebraMap P (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')))).appTop
      ((Scheme.ΓSpecIso (.of P)).inv (σ i)))) : α = β := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily P σ t')))).inv]
  apply CommRingCat.hom_ext
  apply hom_ext σ t'
  · rw [chartHom_comp_algebraMap₂, chartHom_comp_algebraMap₂, h]
  · intro i
    have := congrArg (fun f => f (σ i)) (chartHom_comp_algebraMap₂ σ t' α)
    simp only [RingHom.comp_apply] at this
    rw [this]
    exact hu i
end TorsionFreeChartExt
namespace TorsionFreeChartExt
theorem unit_of_all {T : SmallScheme₂} (f : Γ(T, ⊤)) (h : ∀ x : T, x ∈ T.basicOpen f) : IsUnit f :=
  RingedSpace.isUnit_of_isUnit_germ T.toRingedSpace ⊤ f (fun x hx => (T.mem_basicOpen f x hx).1 (h x))
end TorsionFreeChartExt
theorem naiveChartIsoOverBasicOpen_holds : NaiveChartOverBasicOpen := by
  intro O _ X Mm f r W hW k σ t' Vm
  letI : Algebra O Γ(X, W) := ((f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
  intro ch hiso hcomm D hD hsub hpr
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨inferInstance, ⟨fun {T} a b hab => ?_⟩⟩
  rw [← cancel_mono (r ⁻¹ᵁ D).ι]
  have hra : ∀ c : T ⟶ r ⁻¹ᵁ D, Set.range (c ≫ (r ⁻¹ᵁ D).ι) ⊆ Set.range Vm.ι := by
    intro c
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    apply hsub
    exact (c z).2
  have fa := IsOpenImmersion.lift_fac Vm.ι (a ≫ (r ⁻¹ᵁ D).ι) (hra a)
  have fb := IsOpenImmersion.lift_fac Vm.ι (b ≫ (r ⁻¹ᵁ D).ι) (hra b)
  rw [← fa, ← fb]
  congr 1
  have hmr : (r ⁻¹ᵁ D).ι ≫ r = (r ∣_ D) ≫ D.ι := (morphismRestrict_ι r D).symm
  have key : ∀ c : T ⟶ r ⁻¹ᵁ D, IsOpenImmersion.lift Vm.ι (c ≫ (r ⁻¹ᵁ D).ι) (hra c) ≫ Vm.ι ≫ r =
      c ≫ (r ∣_ D) ≫ D.ι := by
    intro c
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hmr]
  rw [← cancel_mono ch]
  apply TorsionFreeChartExt.spec_ext (fun i => σ i) t'
  · rw [← cancel_mono (hW.isoSpec.inv ≫ W.ι)]
    simp only [Category.assoc]
    rw [hcomm, key, key, ← Category.assoc, hab, Category.assoc]
  · intro i
    apply TorsionFreeChartExt.unit_of_all
    intro z
    have hz : (a ≫ (r ∣_ D) ≫ D.ι) z ∈ X.basicOpen (σ i) := by
      apply BasicOpenProductDivides.basicOpen_le_of_dvd (Finset.dvd_prod_of_mem σ (Finset.mem_univ i))
      apply hD
      exact ((a ≫ r ∣_ D) z).2
    have e2 : ((IsOpenImmersion.lift Vm.ι (a ≫ (r ⁻¹ᵁ D).ι) (hra a) ≫ ch) ≫
        specMapOfRingHom₂ (algebraMap Γ(X, W) (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t')))) ≫ (hW.isoSpec.inv ≫ W.ι) =
        a ≫ (r ∣_ D) ≫ D.ι := by
      simp only [Category.assoc]
      rw [hcomm, key]
    rw [← e2] at hz
    have hz2 : ((IsOpenImmersion.lift Vm.ι (a ≫ (r ⁻¹ᵁ D).ι) (hra a) ≫ ch) ≫
        specMapOfRingHom₂ (algebraMap Γ(X, W) (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t')))) z ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen (σ i) := hz
    rw [IsAffineOpen.fromSpec_preimage_basicOpen'] at hz2
    rw [← Scheme.preimage_basicOpen_top]
    exact hz2
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ChartRangeOpen
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Λ : Type} [CommRing Λ] {A : IntegralModel₂ O K}
theorem sub_V {ν : TraitValuation O} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
    (tw : ModificationTower ν Δ S d μ) (m : ℕ)
    (hB : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
    {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (s : TruncationPiece μ.B.M) (W : μ.B.M.Opens) (Vm : (tw.μs m).B.M.Opens)
    (hiff : ∀ y : (tw.μs m).B.Pt, y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W →
      (y.red.pt ∈ Vm ↔ ∀ j ∈ S, (d j : ℝ) - tw.cs m ≤ Δ.deg j (y.map (tw.μs m).a (tw.μs m).ov)))
    (hgen : ((tw.os m).r ⁻¹ᵁ W : Set (tw.μs m).B.M) \ (tw.μs m).B.sp ⊆ Vm) :
    ∀ z, z ∈ (tw.Q hN s genericFibrePair m).Y → z ∈ (tw.os m).r ⁻¹ᵁ W → z ∈ Vm := by
  intro z hzY hzW
  by_contra hzV
  have hzN : z ∉ N m := hzY.2
  by_cases hzs : z ∈ (tw.μs m).B.sp
  · have hT : IsLocallyClosed (((tw.os m).r ⁻¹ᵁ W : Set (tw.μs m).B.M) ∩ (N m)ᶜ ∩ (Vm : Set (tw.μs m).B.M)ᶜ ∩
        (tw.μs m).B.sp) :=
      ((((tw.os m).r ⁻¹ᵁ W).isOpen.isLocallyClosed.inter (hN m).1.isOpen_compl.isLocallyClosed).inter
        Vm.isOpen.isClosed_compl.isLocallyClosed).inter (tw.μs m).B.isClosed_sp₂.isLocallyClosed
    obtain ⟨y, ⟨⟨hyW, hyN⟩, hyV⟩, -⟩ := hB _ hT (fun _ h => h.2) ⟨z, ⟨⟨hzW, hzN⟩, hzV⟩, hzs⟩
    apply hyN
    refine ((hN m).2.2 y).2 ?_
    by_contra hc
    apply hyV
    refine (hiff y hyW).2 fun j hj => ?_
    by_contra hlt
    exact hc ⟨j, hj, lt_of_not_ge hlt⟩
  · exact hzV (hgen ⟨hzW, hzs⟩)
theorem V_sub {ν : TraitValuation O} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
    (tw : ModificationTower ν Δ S d μ) (m : ℕ)
    (hB : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
    {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (s : TruncationPiece μ.B.M) (W : μ.B.M.Opens) (hWY : W ≤ s.Y)
    (Vm : (tw.μs m).B.M.Opens) (hVW : Vm ≤ (tw.os m).r ⁻¹ᵁ W)
    (hiff : ∀ y : (tw.μs m).B.Pt, y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W →
      (y.red.pt ∈ Vm ↔ ∀ j ∈ S, (d j : ℝ) - tw.cs m ≤ Δ.deg j (y.map (tw.μs m).a (tw.μs m).ov))) :
    ∀ z, z ∈ Vm → z ∈ (tw.Q hN s genericFibrePair m).Y := by
  intro z hzV
  refine ⟨hWY (hVW hzV), fun hzN => ?_⟩
  have hT : IsLocallyClosed ((Vm : Set (tw.μs m).B.M) ∩ N m) :=
    Vm.isOpen.isLocallyClosed.inter (hN m).1.isLocallyClosed
  obtain ⟨y, hyV, hyN⟩ := hB _ hT (fun _ h => (hN m).2.1 h.2) ⟨z, hzV, hzN⟩
  obtain ⟨j, hj, hlt⟩ := ((hN m).2.2 y).1 hyN
  have := ((hiff y (hVW hyV)).1 hyV) j hj
  linarith
theorem range_eq_preimage_chart {ν : TraitValuation O} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
    (tw : ModificationTower ν Δ S d μ) (m : ℕ)
    (hB : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
    {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (s s₀ : TruncationPiece μ.B.M) (W : μ.B.M.Opens) (hWY : W ≤ s.Y)
    (Vm : (tw.μs m).B.M.Opens) (hVW : Vm ≤ (tw.os m).r ⁻¹ᵁ W)
    (hiff : ∀ y : (tw.μs m).B.Pt, y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W →
      (y.red.pt ∈ Vm ↔ ∀ j ∈ S, (d j : ℝ) - tw.cs m ≤ Δ.deg j (y.map (tw.μs m).a (tw.μs m).ov)))
    (hgen : ((tw.os m).r ⁻¹ᵁ W : Set (tw.μs m).B.M) \ (tw.μs m).B.sp ⊆ Vm)
    {T : SmallScheme₂} (g : T ⟶ μ.B.M) (hg : Set.range g ⊆ W) (x : tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g) :
    Set.range (x.u m) = pullback.fst (tw.os m).r g ⁻¹' (Vm : Set (tw.μs m).B.M) := by
  rw [x.rg m]
  ext p
  simp only [Set.mem_preimage]
  have hpW : pullback.fst (tw.os m).r g p ∈ (tw.os m).r ⁻¹ᵁ W := by
    show (tw.os m).r (pullback.fst (tw.os m).r g p) ∈ W
    have e : (pullback.fst (tw.os m).r g ≫ (tw.os m).r) p = (pullback.snd (tw.os m).r g ≫ g) p := by
      rw [pullback.condition]
    rw [Scheme.Hom.comp_apply] at e
    rw [e]
    exact hg ⟨_, rfl⟩
  exact ⟨fun h => sub_V tw m hB hN s W Vm hiff hgen _ h hpW, fun h => V_sub tw m hB hN s W hWY Vm hVW hiff _ h⟩
end ChartRangeOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace TorsionFreeQuotient
open TorsionFreeQuotientAlgebra

section alg
variable {O : Type} [CommRing O] [IsDomain O] {N : Type} [CommRing N] [Algebra O N]

omit [IsDomain O] in
theorem mem_span_torsion (x : N) :
    x ∈ Ideal.span (Submodule.torsion O N : Set N) ↔ x ∈ Submodule.torsion O N := by
  constructor
  · intro hx
    refine Submodule.span_induction (fun y hy => hy) (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
      (fun a y _ hy => ?_) hx
    obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff y).1 hy
    refine (Submodule.mem_torsion_iff _).2 ⟨c, ?_⟩
    have hc' : (c : O) • y = 0 := hc
    change (c : O) • (a * y) = 0
    rw [← mul_smul_comm, hc', mul_zero]
  · intro hx; exact Ideal.subset_span hx

theorem torsionFreeQuotient_eq_zero_of_smul_eq_zero (a : O) (b : TFq O N) (ha : a ≠ 0) (hb : a • b = 0) : b = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← Ideal.Quotient.mkₐ_eq_mk O, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    mem_span_torsion] at hb
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_torsion]
  obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).1 hb
  refine (Submodule.mem_torsion_iff _).2 ⟨⟨c.1 * a, mem_nonZeroDivisors_of_ne_zero
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero c) ha)⟩, ?_⟩
  rw [Submonoid.smul_def] at hc ⊢
  rw [mul_smul]; exact hc

theorem flat_torsionFreeQuotient {O : Type} [CommRing O] [IsDomain O] (ν : TraitValuation O) (N : Type) [CommRing N] [Algebra O N] :
    Module.Flat O (TFq O N) :=
  FlatTorsionFree.flat_of_torsionFree ν _ fun a b ha hb => torsionFreeQuotient_eq_zero_of_smul_eq_zero a b ha hb

omit [IsDomain O] in
theorem eq_mul_of_torsionFree {C : Type} [CommRing C] [Algebra O C] (htf : ∀ (a : O) (b : C), a ≠ 0 → a • b = 0 → b = 0)
    {t' u : O} (ht' : t' ≠ 0) {δ σ x : C} (hx : σ * x = algebraMap O C t')
    (hδ : δ * σ = algebraMap O C t' * algebraMap O C u) : δ = algebraMap O C u * x := by
  have : t' • (δ - algebraMap O C u * x) = 0 := by
    rw [Algebra.smul_def]
    linear_combination x * hδ - δ * hx
  exact sub_eq_zero.1 (htf t' _ ht' this)
end alg
end TorsionFreeQuotient
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace TorsionFreeChartRing
open TorsionFreeQuotientAlgebra

section
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (t' : O)

def chartVariable (i : Fin k) : TFq O (NaiveChartFamily A s t') :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X i))

variable {C : Type} [CommRing C] [Algebra O C] (ψ : A →+* C) (hψ : ψ.comp (algebraMap O A) = algebraMap O C)
  (x : Fin k → C) (hx : ∀ i, ψ (s i) * x i = algebraMap O C t')
include hψ hx

theorem ker_le : Ideal.span (Set.range fun j => MvPolynomial.C (s j) * MvPolynomial.X j -
    MvPolynomial.C (algebraMap O A t')) ≤ RingHom.ker (MvPolynomial.eval₂Hom ψ x) := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rw [hx j, ← RingHom.comp_apply, hψ, sub_self]

def naiveChartLift : NaiveChartFamily A s t' →+* C := Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom ψ x)
  (fun _ hp => RingHom.mem_ker.1 (ker_le s t' ψ hψ x hx hp))

theorem liftN_algebraMap (c : O) : naiveChartLift s t' ψ hψ x hx (algebraMap O _ c) = algebraMap O C c := by
  have e : (algebraMap O (NaiveChartFamily A s t') c) = Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap O A c)) := rfl
  rw [e, naiveChartLift, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, ← RingHom.comp_apply, hψ]

variable [Nontrivial O] (htf : ∀ (a : O) (b : C), a ≠ 0 → a • b = 0 → b = 0)
include htf

theorem tor_le : Ideal.span (Submodule.torsion O (NaiveChartFamily A s t') : Set (NaiveChartFamily A s t')) ≤ RingHom.ker (naiveChartLift s t' ψ hψ x hx) := by
  rw [Ideal.span_le]
  intro p hp
  obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff p).1 hp
  have hc' : (c : O) • p = 0 := hc
  refine htf c _ (nonZeroDivisors.coe_ne_zero c) ?_
  rw [Algebra.smul_def, ← liftN_algebraMap s t' ψ hψ x hx, ← map_mul, ← Algebra.smul_def, hc', map_zero]

def torsionFreeChartLift : TFq O (NaiveChartFamily A s t') →+* C := Ideal.Quotient.lift _ (naiveChartLift s t' ψ hψ x hx)
  (fun _ hp => RingHom.mem_ker.1 (tor_le s t' ψ hψ x hx htf hp))

theorem torsionFreeChartLift_chartVariable (i : Fin k) : torsionFreeChartLift s t' ψ hψ x hx htf (chartVariable s t' i) = x i := by
  simp only [torsionFreeChartLift, chartVariable, naiveChartLift, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

theorem torsionFreeChartLift_comp_algebraMap : (torsionFreeChartLift s t' ψ hψ x hx htf).comp (algebraMap A (TFq O (NaiveChartFamily A s t'))) = ψ := by
  ext a
  show torsionFreeChartLift s t' ψ hψ x hx htf (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.C a))) = ψ a
  simp only [torsionFreeChartLift, naiveChartLift, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C]
end

theorem ext_T {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) (t' : O)
    {C : Type} [CommRing C] (φ₁ φ₂ : TFq O (NaiveChartFamily A s t') →+* C)
    (hA : φ₁.comp (algebraMap A _) = φ₂.comp (algebraMap A _)) (hX : ∀ i, φ₁ (chartVariable s t' i) = φ₂ (chartVariable s t' i)) : φ₁ = φ₂ := by
  refine Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => hX i)))
  exact RingHom.congr_fun hA a
end TorsionFreeChartRing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartStructureMap
open IntegralModel₂ MiddleDegreeVanishing TorsionFreeQuotientAlgebra
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

abbrev chartSpecMap (B : IntegralModel₂ O K) (W : B.M.Opens) (hW : IsAffineOpen W) (R : Type) [CommRing R] [Algebra Γ(B.M, W) R] :
    Sp R ⟶ B.M :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(B.M, W) R)) ≫ hW.fromSpec

theorem chartSpecMap_comp_structure (B : IntegralModel₂ O K) (W : B.M.Opens) (hW : IsAffineOpen W) (R : Type) [CommRing R]
    [Algebra Γ(B.M, W) R] [Algebra O R]
    (hR : ∀ o, algebraMap Γ(B.M, W) R (B.cst W o) = algebraMap O R o) :
    chartSpecMap B W hW R ≫ B.f = Spec.map (CommRingCat.ofHom (algebraMap O R)) := by
  rw [Category.assoc]
  exact AppLEFromSpec.comp_over hW B.f _ _ hR

theorem flat_chartSpecMap_comp (B : IntegralModel₂ O K) (W : B.M.Opens) (hW : IsAffineOpen W) (R : Type) [CommRing R]
    [Algebra Γ(B.M, W) R] [Algebra O R] [Module.Flat O R]
    (hR : ∀ o, algebraMap Γ(B.M, W) R (B.cst W o) = algebraMap O R o) : Flat (chartSpecMap B W hW R ≫ B.f) := by
  rw [chartSpecMap_comp_structure B W hW R hR, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance


theorem degreeDivisible_of_eq_const_mul {Λ : Type} [CommRing Λ] (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) {T : SmallScheme₂}
    (q : T ⟶ μ.B.M) (aj : Δ.I) (j : J) (h : ⊤ ≤ (q ≫ μ.a) ⁻¹ᵁ Δ.U aj) {u : O} (hu : u ≠ 0) (X : Γ(T, ⊤))
    (hX : (q ≫ μ.a).appLE (Δ.U aj) ⊤ h (Δ.δ aj j) = globalConstant (q ≫ μ.B.f) u * X) {r : ℚ} (hr : 0 ≤ r)
    (hru : (r : ℝ) ≤ ν.v u) : DegreeFunctionLocallyComparable ν Δ (q ≫ μ.a) j r := by
  intro x
  obtain ⟨t, ht, hvt⟩ := ν.sur r hr
  refine ⟨⊤, aj, h, t, trivial, ht, hvt, Or.inl ?_⟩
  have e1 : T.presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op (globalConstant ((q ≫ μ.a) ≫ A.f) t) = globalConstant (q ≫ μ.B.f) t := by
    rw [show homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id, T.presheaf.map_id, Category.assoc, μ.ov]
    rfl
  rw [e1, hX]
  refine Dvd.dvd.mul_right ?_ X
  exact map_dvd ((q ≫ μ.B.f).appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom)
    ((ν.dvd t u ht hu).2 (by rw [hvt]; exact hru))

theorem top_le_chartSpecMap_preimage (B : IntegralModel₂ O K) (W : B.M.Opens) (hW : IsAffineOpen W) (R : Type) [CommRing R] [Algebra Γ(B.M, W) R] :
    ⊤ ≤ chartSpecMap B W hW R ⁻¹ᵁ W := by
  intro z _
  show _ ∈ (W : Set B.M)
  rw [← hW.range_fromSpec]; exact ⟨_, rfl⟩

theorem chartSpecMap_mem (B : IntegralModel₂ O K) (W : B.M.Opens) (hW : IsAffineOpen W) (R : Type) [CommRing R] [Algebra Γ(B.M, W) R]
    (z : Sp R) : chartSpecMap B W hW R z ∈ W :=
  top_le_chartSpecMap_preimage B W hW R (show z ∈ (⊤ : (Sp R).Opens) from trivial)

theorem chartSpecMap_delta_eq {Λ : Type} [CommRing Λ] (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A)
    (W : μ.B.M.Opens) (hW : IsAffineOpen W) (aj : Δ.I) (j : J) (hWa : W ≤ μ.a ⁻¹ᵁ Δ.U aj) (σj : Γ(μ.B.M, W))
    {tj u t' : O} (hσ : μ.a.appLE (Δ.U aj) W hWa (Δ.δ aj j) * σj = μ.B.cst W tj) (htj : tj = t' * u) (ht' : t' ≠ 0)
    (R : Type) [CommRing R] [Algebra Γ(μ.B.M, W) R] [Algebra O R]
    (hR : ∀ o, algebraMap Γ(μ.B.M, W) R (μ.B.cst W o) = algebraMap O R o)
    (htf : ∀ (a : O) (b : R), a ≠ 0 → a • b = 0 → b = 0) (x : R) (hx : algebraMap _ R σj * x = algebraMap O R t')
    (h : ⊤ ≤ (chartSpecMap μ.B W hW R ≫ μ.a) ⁻¹ᵁ Δ.U aj) :
    (chartSpecMap μ.B W hW R ≫ μ.a).appLE (Δ.U aj) ⊤ h (Δ.δ aj j) =
      globalConstant (chartSpecMap μ.B W hW R ≫ μ.B.f) u * (Scheme.ΓSpecIso (.of R)).inv x := by
  have e1 : (chartSpecMap μ.B W hW R ≫ μ.a).appLE (Δ.U aj) ⊤ h (Δ.δ aj j) =
      (chartSpecMap μ.B W hW R).appLE W ⊤ (top_le_chartSpecMap_preimage μ.B W hW R) (μ.a.appLE (Δ.U aj) W hWa (Δ.δ aj j)) := by
    rw [ValuationDegreeEvaluation.appLE_apply_comp]
  rw [e1, AppLEFromSpec.appLE_spec_fromSpec]
  have e2 : algebraMap Γ(μ.B.M, W) R (μ.a.appLE (Δ.U aj) W hWa (Δ.δ aj j)) = algebraMap O R u * x := by
    refine TorsionFreeQuotient.eq_mul_of_torsionFree htf ht' hx ?_
    rw [← map_mul, hσ, hR, htj, map_mul]
  have e3 : globalConstant (chartSpecMap μ.B W hW R ≫ μ.B.f) u = (Scheme.ΓSpecIso (.of R)).inv (algebraMap O R u) := by
    rw [globalConstant, chartSpecMap_comp_structure μ.B W hW R hR]
    exact EtaleDuality.ProjStandardCharts.fn_specMap (R := CommRingCat.of O) (CommRingCat.ofHom (algebraMap O R)) u
  rw [e2, e3, map_mul]
end ChartStructureMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TorsionFreeSpecLift
open IntegralModel₂ MiddleDegreeVanishing TorsionFreeQuotientAlgebra ChartStructureMap
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}

theorem torsionFreeQuotient_algebraMap_const (W : μ.B.M.Opens) {k : ℕ} (s : Fin k → Γ(μ.B.M, W)) (t' : O) :
    letI := modelOpenAlgebra μ.B W
    ∀ o, algebraMap Γ(μ.B.M, W) (TFq O (NaiveChartFamily Γ(μ.B.M, W) s t')) (μ.B.cst W o) =
      algebraMap O (TFq O (NaiveChartFamily Γ(μ.B.M, W) s t')) o := by
  intro o; rfl

theorem coordinate_torsionFreeQuotient (W : μ.B.M.Opens) {k : ℕ} (s : Fin k → Γ(μ.B.M, W)) (t' : O) :
    letI := modelOpenAlgebra μ.B W
    ∀ i, algebraMap Γ(μ.B.M, W) (TFq O (NaiveChartFamily Γ(μ.B.M, W) s t')) (s i) * TorsionFreeChartRing.chartVariable s t' i =
      algebraMap O (TFq O (NaiveChartFamily Γ(μ.B.M, W) s t')) t' := by
  letI := modelOpenAlgebra μ.B W
  intro i
  show Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.C (s i))) *
    Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
    Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap O _ t')))
  rw [← map_mul, ← map_mul]
  congr 1
  refine Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)


theorem spec_lift (tw : ModificationTower ν Δ S d μ) (m : ℕ) (W : μ.B.M.Opens) (hW : IsAffineOpen W) (a : J → Δ.I)
    (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W))
    (hσ : ∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j))
    (t' : O) (ht' : t' ≠ 0) (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0})
    (u : Fin k → O) (hu : ∀ i, u i ≠ 0) (htu : ∀ i, t (ι i).1 = t' * u i)
    (hvu : ∀ i, ν.v (u i) = d (ι i).1 - tw.cs m) :
    letI := modelOpenAlgebra μ.B W
    ∃ q' : Sp (TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t')) ⟶ (tw.μs m).B.M,
      q' ≫ (tw.os m).r = chartSpecMap μ.B W hW (TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t')) := by
  letI := modelOpenAlgebra μ.B W
  have := (inferInstance : Trait O K).dom
  set R := TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t')
  have hR := torsionFreeQuotient_algebraMap_const (μ := μ) W (fun i => σ (ι i).1) t'
  have : Module.Flat O R := TorsionFreeQuotient.flat_torsionFreeQuotient ν _
  have hfl := flat_chartSpecMap_comp μ.B W hW R hR
  suffices hdiv : ∀ m' ≤ m, ∀ j ∈ S, 0 ≤ d j - tw.cs m' → DegreeFunctionLocallyComparable ν Δ (chartSpecMap μ.B W hW R ≫ μ.a) j (d j - tw.cs m') by
    obtain ⟨q', hq', -⟩ := tw.univ m _ (chartSpecMap μ.B W hW R) hfl hdiv
    exact ⟨q', hq'⟩
  intro m' hm' j hj hr
  by_cases hdj : d j = 0
  · exfalso
    have := tw.pos m'
    rw [hdj] at hr; linarith
  set i := ι.symm ⟨j, hj, hdj⟩
  have hij : (ι i).1 = j := by simp [i]
  have hl : ⊤ ≤ (chartSpecMap μ.B W hW R ≫ μ.a) ⁻¹ᵁ Δ.U (a j) := fun z hz => hWa j hj (top_le_chartSpecMap_preimage μ.B W hW R hz)
  refine degreeDivisible_of_eq_const_mul ν Δ μ _ (a j) j hl (hu i) _ (chartSpecMap_delta_eq ν Δ μ W hW (a j) j (hWa j hj) (σ j) (hσ j hj)
    (hij ▸ htu i) ht' R hR (fun a b ha hb => TorsionFreeQuotient.torsionFreeQuotient_eq_zero_of_smul_eq_zero a b ha hb) (TorsionFreeChartRing.chartVariable _ t' i) ?_ hl) hr ?_
  · have := coordinate_torsionFreeQuotient (μ := μ) W (fun i => σ (ι i).1) t' i
    rw [hij] at this
    exact this
  · rw [hvu i, hij]
    have : (tw.cs m : ℝ) ≤ tw.cs m' := by exact_mod_cast tw.anti hm'
    push_cast; linarith
end TorsionFreeSpecLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartPointCriterion
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J}

theorem map_appLE' {X Z : SmallScheme₂} (f : X ⟶ Z) {U U' : Z.Opens} (hU : U' ≤ U) {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U')
    (s : Γ(Z, U)) : f.appLE U' V e (rsF hU s) = f.appLE U V (e.trans (f.preimage_mono hU)) s := by
  rw [rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem cut_at (μ : ModelModification Λ A) {j : J} {r : ℚ} (hc : μ.Cut Δ j r) (aj : Δ.I) (x : μ.B.M) (hx : x ∈ μ.a ⁻¹ᵁ Δ.U aj) :
    ∃ (V : μ.B.M.Opens) (h : V ≤ μ.a ⁻¹ᵁ Δ.U aj) (t : O), x ∈ V ∧ t ≠ 0 ∧ ν.v t = r ∧
      (μ.B.cst V t ∣ μ.a.appLE (Δ.U aj) V h (Δ.δ aj j) ∨ μ.a.appLE (Δ.U aj) V h (Δ.δ aj j) ∣ μ.B.cst V t) := by
  obtain ⟨V₀, a, h₀, t, hx₀, ht, hv, hd⟩ := hc x
  have hV : V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj ≤ μ.a ⁻¹ᵁ (Δ.U a ⊓ Δ.U aj) := fun z hz => ⟨h₀ hz.1, hz.2⟩
  have has := (Δ.ass a aj j).map (μ.a.appLE (Δ.U a ⊓ Δ.U aj) (V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj) hV).hom
  rw [map_appLE', map_appLE'] at has
  have hcst : rsF (inf_le_left : V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj ≤ V₀) (μ.B.cst V₀ t) = μ.B.cst _ t :=
    ValuationDegreeEvaluation.res_appLE μ.B.f _ inf_le_left _
  have hres : rsF (inf_le_left : V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj ≤ V₀) (μ.a.appLE (Δ.U a) V₀ h₀ (Δ.δ a j)) =
      μ.a.appLE (Δ.U a) _ (inf_le_left.trans h₀) (Δ.δ a j) := ValuationDegreeEvaluation.res_appLE μ.a h₀ inf_le_left _
  refine ⟨V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj, inf_le_right, t, ⟨hx₀, hx⟩, ht, hv, ?_⟩
  rcases hd with hd | hd
  · left
    have := map_dvd (μ.B.M.presheaf.map (homOfLE (inf_le_left : V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj ≤ V₀)).op).hom hd
    change rsF _ _ ∣ rsF _ _ at this
    rw [hcst, hres] at this
    exact (has.dvd_iff_dvd_right).1 this
  · right
    have := map_dvd (μ.B.M.presheaf.map (homOfLE (inf_le_left : V₀ ⊓ μ.a ⁻¹ᵁ Δ.U aj ≤ V₀)).op).hom hd
    change rsF _ _ ∣ rsF _ _ at this
    rw [hcst, hres] at this
    exact (has.dvd_iff_dvd_left).1 this

theorem cst_dvd (B : IntegralModel₂ O K) (V : B.M.Opens) {u t : O} (hu : u ≠ 0) (ht : t ≠ 0) (h : ν.v u ≤ ν.v t) :
    B.cst V u ∣ B.cst V t :=
  map_dvd ((B.f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom) ((ν.dvd u t hu ht).2 h)

theorem ev_ne (μ : ModelModification Λ A) (aj : Δ.I) (j : J) {V : μ.B.M.Opens} (h : V ≤ μ.a ⁻¹ᵁ Δ.U aj) (y : μ.B.Pt)
    (hV : ⊤ ≤ y.1 ⁻¹ᵁ V) : y.ev hV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) ≠ 0 := by
  have := (inferInstance : Trait O K).dom
  obtain ⟨t₀, ht₀, e, he⟩ := Δ.dv aj j
  have h2 := congrArg (μ.a.appLE (Δ.U aj) V h) he
  rw [map_mul, ValuationDegreeEvaluation.appLE_cst μ.a μ.ov] at h2
  intro h0
  have h3 := congrArg (y.ev hV) h2
  rw [ValuationDegreeEvaluation.ev_cst] at h3
  simp only [Pt.ev, map_mul] at h3 h0
  rw [h0, zero_mul] at h3
  exact ht₀ h3

theorem pt_iff (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) (μ : ModelModification Λ A)
    (hmB : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) {j : J} {r : ℚ}
    (hc : μ.Cut Δ j r) (aj : Δ.I) {u : O} (hu : u ≠ 0) (hvu : ν.v u = r) (y : μ.B.Pt)
    (hy : y.red.pt ∈ μ.a ⁻¹ᵁ Δ.U aj) :
    (∃ (V : μ.B.M.Opens) (h : V ≤ μ.a ⁻¹ᵁ Δ.U aj), y.red.pt ∈ V ∧ μ.B.cst V u ∣ μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) ↔
      (r : ℝ) ≤ Δ.deg j (y.map μ.a μ.ov) := by
  have := (inferInstance : Trait O K).dom
  constructor
  · rintro ⟨V, h, hyV, hd⟩
    have hV := (hmB V y).1 hyV
    rw [ValuationDegreeEvaluation.deg_ev hmA h j y hV hyV, ← hvu]
    have hne := ev_ne μ aj j h y hV
    refine (ν.dvd u _ hu hne).1 ?_
    have h1 := map_dvd ((Scheme.ΓSpecIso (.of O)).hom.hom.comp (y.1.appLE V ⊤ hV).hom) hd
    have hct := ValuationDegreeEvaluation.ev_cst y hV u
    simp only [Pt.ev] at hct hne ⊢
    simp only [RingHom.comp_apply] at h1
    rw [hct] at h1
    exact h1
  · intro hle
    obtain ⟨V, h, t, hyV, ht, hvt, hd⟩ := cut_at μ hc aj _ hy
    have hV := (hmB V y).1 hyV
    have hut : μ.B.cst V u ∣ μ.B.cst V t := cst_dvd μ.B V hu ht (by rw [hvu, hvt])
    rcases hd with hd | hd
    · exact ⟨V, h, hyV, hut.trans hd⟩
    · obtain ⟨e, he⟩ := hd
      have hne := ev_ne μ aj j h y hV
      rw [ValuationDegreeEvaluation.deg_ev hmA h j y hV hyV] at hle
      have hprod : y.ev hV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) * y.ev hV e = t := by
        rw [← ValuationDegreeEvaluation.ev_cst y hV t, he]; simp only [Pt.ev, map_mul]
      have hne2 : y.ev hV e ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact ht hprod.symm
      have hvv := ν.mul _ _ hne hne2
      rw [hprod, hvt] at hvv
      have hunit : IsUnit (y.ev hV e) := by
        by_contra hnu
        have := ValuationDegreeEvaluation.v_pos ν hne2 hnu
        linarith
      have hyD : y.red.pt ∈ μ.B.M.basicOpen e := by
        rw [ValuationDegreeEvaluation.red_pt]; exact (ValuationDegreeEvaluation.red_basicOpen y.1 hV e).2 hunit
      have hDV : μ.B.M.basicOpen e ≤ V := Scheme.basicOpen_le _ _
      refine ⟨μ.B.M.basicOpen e, hDV.trans h, hyD, ?_⟩
      have hue : IsUnit (rsF hDV e) := μ.B.M.toRingedSpace.isUnit_res_basicOpen e
      have hcst : rsF hDV (μ.B.cst V u) = μ.B.cst _ u := ValuationDegreeEvaluation.res_appLE μ.B.f _ hDV _
      have hδ : rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) = μ.a.appLE (Δ.U aj) _ (hDV.trans h) (Δ.δ aj j) :=
        ValuationDegreeEvaluation.res_appLE μ.a h hDV _
      rw [← hcst, ← hδ]
      have h1 := map_dvd (μ.B.M.presheaf.map (homOfLE hDV).op).hom hut
      change rsF hDV _ ∣ rsF hDV _ at h1
      rw [he] at h1
      have h2 : rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j) * e) = rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) *
          rsF hDV e := by simp only [rsF, map_mul]
      rw [h2] at h1
      exact (hue.dvd_mul_right).1 h1

theorem lands (μ : ModelModification Λ A) {j : J} {r : ℚ} (hc : μ.Cut Δ j r) (aj : Δ.I) {u : O} (hu : u ≠ 0) (hvu : ν.v u = r)
    {T : SmallScheme₂} (q : T ⟶ μ.B.M) [Flat (q ≫ μ.B.f)] (hq : ⊤ ≤ q ⁻¹ᵁ (μ.a ⁻¹ᵁ Δ.U aj)) (X : Γ(T, ⊤))
    (hX : (q ≫ μ.a).appLE (Δ.U aj) ⊤ hq (Δ.δ aj j) = FlatTorsionFree.oV (q ≫ μ.B.f) ⊤ u * X) (z : T) :
    ∃ (V : μ.B.M.Opens) (h : V ≤ μ.a ⁻¹ᵁ Δ.U aj), q z ∈ V ∧ μ.B.cst V u ∣ μ.a.appLE (Δ.U aj) V h (Δ.δ aj j) := by
  have := (inferInstance : Trait O K).dom
  obtain ⟨V, h, t, hzV, ht, hvt, hd⟩ := cut_at μ hc aj (q z) (hq trivial)
  have hut : μ.B.cst V u ∣ μ.B.cst V t := cst_dvd μ.B V hu ht (by rw [hvu, hvt])
  rcases hd with hd | hd
  · exact ⟨V, h, hzV, hut.trans hd⟩
  obtain ⟨e, he⟩ := hd
  obtain ⟨w, hw⟩ := (ν.dvd u t hu ht).2 (by rw [hvu, hvt])
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact ht hw
  have hwu : IsUnit w := by
    have h1 := ν.mul u w hu hw0
    rw [← hw, hvt, hvu] at h1
    exact ValuationDegreeEvaluation.unit_of_v ν hw0 (by linarith)
  set V' := q ⁻¹ᵁ V
  have hV'a : V' ≤ (q ≫ μ.a) ⁻¹ᵁ Δ.U aj := fun x hx => h hx
  have e1 : q.appLE V V' le_rfl (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) =
      FlatTorsionFree.oV (q ≫ μ.B.f) V' u * T.presheaf.map (homOfLE le_top).op X := by
    rw [ValuationDegreeEvaluation.appLE_apply_comp, ← ValuationDegreeEvaluation.res_appLE (q ≫ μ.a) hq (le_top : V' ≤ ⊤), hX]
    simp only [rsF, map_mul]
    rw [DivisibilityGluing.restrict_constOn]
  have e2 : ∀ a : O, q.appLE V V' le_rfl (μ.B.cst V a) = FlatTorsionFree.oV (q ≫ μ.B.f) V' a := by
    intro a
    show q.appLE V V' le_rfl (μ.B.f.appLE ⊤ V le_top _) = _
    rw [← CommRingCat.comp_apply]
    erw [Scheme.Hom.appLE_comp_appLE]
    rfl
  have e3 := congrArg (q.appLE V V' le_rfl) he
  rw [map_mul, e2, e1, hw] at e3
  set e' := q.appLE V V' le_rfl e
  have e4 : FlatTorsionFree.oV (q ≫ μ.B.f) V' u * (FlatTorsionFree.oV (q ≫ μ.B.f) V' w - T.presheaf.map (homOfLE le_top).op X * e') = 0 := by
    rw [mul_sub, ← map_mul, e3]; ring
  have e5 := sub_eq_zero.1 (DivisibilityGluing.eq_zero_of_const_mul_eq_zero_of_flat (q ≫ μ.B.f) V' hu _ e4)
  have hu' : IsUnit (T.presheaf.map (homOfLE le_top).op X * e') := by
    rw [← e5]; exact hwu.map _
  have hue : IsUnit e' := isUnit_of_mul_isUnit_right hu'
  have hzD : q z ∈ μ.B.M.basicOpen e := by
    have hz : z ∈ T.basicOpen e' := by
      rw [T.basicOpen_of_isUnit hue]; exact hzV
    rw [Scheme.basicOpen_appLE] at hz
    exact hz.2
  have hDV : μ.B.M.basicOpen e ≤ V := Scheme.basicOpen_le _ _
  refine ⟨μ.B.M.basicOpen e, hDV.trans h, hzD, ?_⟩
  have hue2 : IsUnit (rsF hDV e) := μ.B.M.toRingedSpace.isUnit_res_basicOpen e
  have hcst : rsF hDV (μ.B.cst V u) = μ.B.cst _ u := ValuationDegreeEvaluation.res_appLE μ.B.f _ hDV _
  have hδ : rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) = μ.a.appLE (Δ.U aj) _ (hDV.trans h) (Δ.δ aj j) :=
    ValuationDegreeEvaluation.res_appLE μ.a h hDV _
  rw [← hcst, ← hδ]
  have h1 := map_dvd (μ.B.M.presheaf.map (homOfLE hDV).op).hom hut
  change rsF hDV _ ∣ rsF hDV _ at h1
  rw [he] at h1
  have h2 : rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j) * e) = rsF hDV (μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)) *
      rsF hDV e := by simp only [rsF, map_mul]
  rw [h2] at h1
  exact (hue2.dvd_mul_right).1 h1
end ChartPointCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DivisibilityOpenLocus
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J}

def DividesOn (μ : ModelModification Λ A) (aj : Δ.I) (j : J) (u : O) (V : μ.B.M.Opens) : Prop :=
  ∃ h : V ≤ μ.a ⁻¹ᵁ Δ.U aj, μ.B.cst V u ∣ μ.a.appLE (Δ.U aj) V h (Δ.δ aj j)

theorem DividesOn.mono {μ : ModelModification Λ A} {aj : Δ.I} {j : J} {u : O} {V V' : μ.B.M.Opens} (hV : V' ≤ V) (h : DividesOn μ aj j u V) :
    DividesOn μ aj j u V' := by
  obtain ⟨h, hd⟩ := h
  refine ⟨hV.trans h, ?_⟩
  have hcst : rsF hV (μ.B.cst V u) = μ.B.cst V' u := ValuationDegreeEvaluation.res_appLE μ.B.f _ hV _
  rw [← ValuationDegreeEvaluation.res_appLE μ.a h hV, ← hcst]
  exact map_dvd _ hd

def DivisibilityOpens (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O) : Type :=
  {V : μ.B.M.Opens // V ≤ Y ∧ ∀ i, DividesOn μ (aj i) (j i) (u i) V}

def DivisibilityLocus (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O) : μ.B.M.Opens :=
  ⨆ V : DivisibilityOpens μ Y aj j u, V.1

theorem divisibilityLocus_le (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O) :
    DivisibilityLocus μ Y aj j u ≤ Y := iSup_le fun V => V.2.1

theorem mem_divisibilityLocus (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O)
    (z : μ.B.M) : z ∈ DivisibilityLocus μ Y aj j u ↔ z ∈ Y ∧ ∀ i, ∃ V, z ∈ V ∧ DividesOn μ (aj i) (j i) (u i) V := by
  constructor
  · intro hz
    obtain ⟨V, hzV⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
    exact ⟨V.2.1 hzV, fun i => ⟨V.1, hzV, V.2.2 i⟩⟩
  · rintro ⟨hzY, h⟩
    choose V hzV hV using h
    let V₀ : μ.B.M.Opens := Y ⊓ Finset.univ.inf V
    have hV₀ : ∀ i, V₀ ≤ V i := fun i => inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
    have hz₀ : z ∈ V₀ := by
      refine ⟨hzY, ?_⟩
      have key : ∀ s : Finset (Fin k), z ∈ s.inf V := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact trivial
        | insert i s _ ih => rw [Finset.inf_insert]; exact ⟨hzV i, ih⟩
      exact key _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V₀, inf_le_left, fun i => (hV i).mono (hV₀ i)⟩, hz₀⟩

theorem gen_mem (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O)
    (hu : ∀ i, u i ≠ 0) (hY : ∀ i, Y ≤ μ.a ⁻¹ᵁ Δ.U (aj i)) (z : μ.B.M) (hz : z ∈ Y) (hzs : z ∉ μ.B.sp) :
    z ∈ DivisibilityLocus μ Y aj j u := by
  refine (mem_divisibilityLocus μ Y aj j u z).2 ⟨hz, fun i => ?_⟩
  have hzg : z ∈ Set.range μ.B.g := by by_contra h'; exact hzs h'
  set V := μ.a ⁻¹ᵁ Δ.U (aj i)
  have h1 := ValuationDegreeEvaluation.gen_basicOpen μ.B V (hu i) (hY i hz) hzg
  have hDV : μ.B.M.basicOpen (μ.B.cst V (u i)) ≤ V := Scheme.basicOpen_le _ _
  refine ⟨_, h1, hDV, ?_⟩
  have hcst : rsF hDV (μ.B.cst V (u i)) = μ.B.cst _ (u i) := ValuationDegreeEvaluation.res_appLE μ.B.f _ hDV _
  rw [← hcst]
  exact (μ.B.M.toRingedSpace.isUnit_res_basicOpen _).dvd

theorem pt_mem (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) (μ : ModelModification Λ A)
    (hmB : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) (Y : μ.B.M.Opens) {k : ℕ}
    (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O) (hu : ∀ i, u i ≠ 0) (hY : ∀ i, Y ≤ μ.a ⁻¹ᵁ Δ.U (aj i))
    (r : Fin k → ℚ) (hc : ∀ i, μ.Cut Δ (j i) (r i)) (hvu : ∀ i, ν.v (u i) = r i) (y : μ.B.Pt)
    (hy : y.red.pt ∈ Y) : y.red.pt ∈ DivisibilityLocus μ Y aj j u ↔ ∀ i, (r i : ℝ) ≤ Δ.deg (j i) (y.map μ.a μ.ov) := by
  rw [mem_divisibilityLocus]
  refine ⟨fun h i => ?_, fun h => ⟨hy, fun i => ?_⟩⟩
  · obtain ⟨V, hV, h', hd⟩ := h.2 i
    exact (ChartPointCriterion.pt_iff hmA μ hmB (hc i) (aj i) (hu i) (hvu i) y (hY i hy)).1 ⟨V, h', hV, hd⟩
  · obtain ⟨V, h', hV, hd⟩ := (ChartPointCriterion.pt_iff hmA μ hmB (hc i) (aj i) (hu i) (hvu i) y (hY i hy)).2 (h i)
    exact ⟨V, hV, h', hd⟩

theorem map_mem_divisibilityLocus_of_flat (μ : ModelModification Λ A) (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (u : Fin k → O)
    (hu : ∀ i, u i ≠ 0) (r : Fin k → ℚ) (hc : ∀ i, μ.Cut Δ (j i) (r i)) (hvu : ∀ i, ν.v (u i) = r i)
    {T : SmallScheme₂} (q : T ⟶ μ.B.M) [Flat (q ≫ μ.B.f)] (hqY : ∀ z, q z ∈ Y)
    (hq : ∀ i, ⊤ ≤ q ⁻¹ᵁ (μ.a ⁻¹ᵁ Δ.U (aj i))) (X : Fin k → Γ(T, ⊤))
    (hX : ∀ i, (q ≫ μ.a).appLE (Δ.U (aj i)) ⊤ (hq i) (Δ.δ (aj i) (j i)) = FlatTorsionFree.oV (q ≫ μ.B.f) ⊤ (u i) * X i)
    (z : T) : q z ∈ DivisibilityLocus μ Y aj j u := by
  refine (mem_divisibilityLocus μ Y aj j u _).2 ⟨hqY z, fun i => ?_⟩
  obtain ⟨V, h, hzV, hd⟩ := ChartPointCriterion.lands μ (hc i) (aj i) (hu i) (hvu i) q (hq i) (X i) (hX i) z
  exact ⟨V, hzV, h, hd⟩
end DivisibilityOpenLocus
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace QuotientSectionExistence
open IntegralModel₂ MiddleDegreeVanishing TorsionFreeQuotientAlgebra DivisibilityOpenLocus
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J}

theorem sec_ex (μ : ModelModification Λ A) [Flat μ.B.f] (Y : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J)
    (u : Fin k → O) (hu : ∀ i, u i ≠ 0) (i : Fin k) (hY : DivisibilityLocus μ Y aj j u ≤ μ.a ⁻¹ᵁ Δ.U (aj i)) :
    ∃ x : Γ(μ.B.M, DivisibilityLocus μ Y aj j u), μ.B.cst _ (u i) * x = μ.a.appLE (Δ.U (aj i)) _ hY (Δ.δ (aj i) (j i)) := by
  have := (inferInstance : Trait O K).dom
  have hU : ∀ V : DivisibilityOpens μ Y aj j u, V.1 ≤ μ.a ⁻¹ᵁ Δ.U (aj i) := fun V => (V.2.2 i).1
  obtain ⟨x, hx⟩ := DivisibilityGluing.glue_div μ.B.f (fun V : DivisibilityOpens μ Y aj j u => V.1) (μ.a ⁻¹ᵁ Δ.U (aj i)) hU (hu i)
    (μ.a.appLE (Δ.U (aj i)) _ le_rfl (Δ.δ (aj i) (j i))) (fun V => by
      obtain ⟨h, hd⟩ := V.2.2 i
      rw [← ValuationDegreeEvaluation.res_appLE μ.a le_rfl (hU V)] at hd
      exact hd)
  refine ⟨x, ?_⟩
  have e := ValuationDegreeEvaluation.res_appLE μ.a (le_rfl : μ.a ⁻¹ᵁ Δ.U (aj i) ≤ _) (iSup_le hU) (Δ.δ (aj i) (j i))
  exact hx.trans e

theorem phi_ex (μ' μ : ModelModification Λ A) [Flat μ'.B.f] (r : μ'.B.M ⟶ μ.B.M) (hrf : r ≫ μ.B.f = μ'.B.f)
    (W : μ.B.M.Opens) {k : ℕ} (aj : Fin k → Δ.I) (j : Fin k → J) (hWa : ∀ i, W ≤ μ.a ⁻¹ᵁ Δ.U (aj i))
    (σ : Fin k → Γ(μ.B.M, W)) (tj u : Fin k → O) (t' : O) (hu : ∀ i, u i ≠ 0) (htu : ∀ i, tj i = t' * u i)
    (hσ : ∀ i, μ.a.appLE (Δ.U (aj i)) W (hWa i) (Δ.δ (aj i) (j i)) * σ i = μ.B.cst W (tj i))
    (V : μ'.B.M.Opens) (hV : V ≤ r ⁻¹ᵁ W) (x : Fin k → Γ(μ'.B.M, V))
    (hx : ∀ i, μ'.B.cst V (u i) * x i = r.appLE W V hV (μ.a.appLE (Δ.U (aj i)) W (hWa i) (Δ.δ (aj i) (j i)))) :
    letI := modelOpenAlgebra μ.B W
    ∃ φ : TFq O (NaiveChartFamily Γ(μ.B.M, W) σ t') →+* Γ(μ'.B.M, V),
      φ.comp (algebraMap Γ(μ.B.M, W) _) = (r.appLE W V hV).hom ∧ ∀ i, φ (TorsionFreeChartRing.chartVariable σ t' i) = x i := by
  letI := modelOpenAlgebra μ.B W
  letI : Algebra O Γ(μ'.B.M, V) := (FlatTorsionFree.oV μ'.B.f V).toAlgebra
  have := (inferInstance : Trait O K).dom
  have hcst : ∀ o, r.appLE W V hV (μ.B.cst W o) = μ'.B.cst V o := fun o => ValuationDegreeEvaluation.appLE_cst (A := μ.B) (B := μ'.B)
    r hrf hV o
  have hψ : (r.appLE W V hV).hom.comp (algebraMap O Γ(μ.B.M, W)) = algebraMap O Γ(μ'.B.M, V) := by
    ext o; exact hcst o
  have htf : ∀ (a : O) (b : Γ(μ'.B.M, V)), a ≠ 0 → a • b = 0 → b = 0 := fun a b ha hb =>
    DivisibilityGluing.eq_zero_of_const_mul_eq_zero_of_flat μ'.B.f V ha b hb
  have hxx : ∀ i, (r.appLE W V hV).hom (σ i) * x i = algebraMap O Γ(μ'.B.M, V) t' := by
    intro i
    refine sub_eq_zero.1 (DivisibilityGluing.eq_zero_of_const_mul_eq_zero_of_flat μ'.B.f V (hu i) _ ?_)
    have e1 : FlatTorsionFree.oV μ'.B.f V (u i) = μ'.B.cst V (u i) := rfl
    have e2 : algebraMap O Γ(μ'.B.M, V) t' = μ'.B.cst V t' := rfl
    have cm : ∀ a b : O, μ'.B.cst V (a * b) = μ'.B.cst V a * μ'.B.cst V b := fun a b =>
      map_mul ((μ'.B.f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom) a b
    have h1 : μ'.B.cst V (u i) * ((r.appLE W V hV).hom (σ i) * x i) = μ'.B.cst V (tj i) := by
      rw [mul_left_comm, hx i, ← hcst, ← hσ i, map_mul, mul_comm]
    rw [e1, e2, mul_sub, h1, htu, cm, mul_comm, sub_self]
  exact ⟨TorsionFreeChartRing.torsionFreeChartLift σ t' (r.appLE W V hV).hom hψ x hxx htf, TorsionFreeChartRing.torsionFreeChartLift_comp_algebraMap σ t' _ hψ x hxx htf,
    TorsionFreeChartRing.torsionFreeChartLift_chartVariable σ t' _ hψ x hxx htf⟩
end QuotientSectionExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DivisibilityLocusIso
open IntegralModel₂ MiddleDegreeVanishing TorsionFreeQuotientAlgebra ChartStructureMap DivisibilityOpenLocus
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}

theorem u_ex (tw : ModificationTower ν Δ S d μ) (m : ℕ) (t : J → O) (ht : ∀ j ∈ S, t j ≠ 0) (hv : ∀ j ∈ S, ν.v (t j) = d j)
    (t' : O) (ht' : t' ≠ 0) (hvt' : ν.v t' = tw.cs m) (hdc : ∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j)
    (j : J) (hj : j ∈ S ∧ d j ≠ 0) : ∃ u : O, u ≠ 0 ∧ t j = t' * u ∧ ν.v u = d j - tw.cs m := by
  have hcd : tw.cs m ≤ d j := (hdc j hj.1).resolve_left hj.2
  obtain ⟨u, hu⟩ := (ν.dvd t' (t j) ht' (ht j hj.1)).2 (by rw [hvt', hv j hj.1]; exact_mod_cast hcd)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact ht j hj.1 hu
  refine ⟨u, hu0, hu, ?_⟩
  have := ν.mul t' u ht' hu0
  rw [← hu, hv j hj.1, hvt'] at this
  linarith


theorem conv {X Z Y : SmallScheme₂} (r : Z ⟶ X) (a : X ⟶ Y) (a' : Z ⟶ Y) (hra : r ≫ a = a') {U : Y.Opens} {W : X.Opens}
    {V : Z.Opens} (hV : V ≤ r ⁻¹ᵁ W) (hW : W ≤ a ⁻¹ᵁ U) (h' : V ≤ a' ⁻¹ᵁ U) (s : Γ(Y, U)) :
    r.appLE W V hV (a.appLE U W hW s) = a'.appLE U V h' s := by
  rw [ValuationDegreeEvaluation.appLE_apply_comp]
  exact congrArg (fun φ => φ s) (congrArg (fun g => g.hom) (ValuationDegreeEvaluation.appLE_congr hra _ _ _ h'))

theorem chart_eqn {X Z : SmallScheme₂} (r : Z ⟶ X) {W : X.Opens} (hW : IsAffineOpen W) (V : Z.Opens) (hV : V ≤ r ⁻¹ᵁ W)
    {R : Type} [CommRing R] [Algebra Γ(X, W) R] (φ0 : R →+* Γ(Z, V))
    (hφ1 : φ0.comp (algebraMap Γ(X, W) R) = (r.appLE W V hV).hom) (hVV : ⊤ ≤ V.ι ⁻¹ᵁ V) :
    ((V : SmallScheme₂).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((V.ι.appLE V ⊤ hVV).hom.comp φ0))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) R)) ≫ hW.isoSpec.inv ≫ W.ι = V.ι ≫ r := by
  have hl : ⊤ ≤ (V.ι ≫ r) ⁻¹ᵁ W := fun z _ => hV z.2
  have e : (V.ι.appLE V ⊤ hVV).hom.comp (r.appLE W V hV).hom = ((V.ι ≫ r).appLE W ⊤ hl).hom := by
    ext s
    rw [RingHom.comp_apply]
    exact ValuationDegreeEvaluation.appLE_apply_comp V.ι r W V ⊤ hV hVV s
  have key : Spec.map (CommRingCat.ofHom ((V.ι.appLE V ⊤ hVV).hom.comp φ0)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) R)) = Spec.map ((V.ι ≫ r).appLE W ⊤ hl) := by
    rw [← Spec.map_comp]
    congr 1
    ext s
    show ((V.ι.appLE V ⊤ hVV).hom.comp φ0) (algebraMap Γ(X, W) R s) = _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply φ0, hφ1]
  rw [IsAffineOpen.isoSpec_inv_ι]
  calc _ = (V : SmallScheme₂).toSpecΓ ≫ (Spec.map (CommRingCat.ofHom ((V.ι.appLE V ⊤ hVV).hom.comp φ0)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) R))) ≫ hW.fromSpec := by simp only [Category.assoc]
    _ = _ := by erw [key]; exact ToSpecFromSpec₂.toSpec_fromSpec (V.ι ≫ r) hW hl

theorem delta_eq_const_mul_section {Λ : Type} [CommRing Λ] (μ' μ : ModelModification Λ A) (r : μ'.B.M ⟶ μ.B.M) (hra : r ≫ μ.a = μ'.a)
    (hrf : r ≫ μ.B.f = μ'.B.f) (V : μ'.B.M.Opens) (aj : Δ.I) (j : J) (hVa : V ≤ μ'.a ⁻¹ᵁ Δ.U aj) (u : O)
    (x : Γ(μ'.B.M, V)) (hx : μ'.B.cst V u * x = μ'.a.appLE (Δ.U aj) V hVa (Δ.δ aj j)) (hVV : ⊤ ≤ V.ι ⁻¹ᵁ V)
    (h : ⊤ ≤ ((V.ι ≫ r) ≫ μ.a) ⁻¹ᵁ Δ.U aj) :
    ((V.ι ≫ r) ≫ μ.a).appLE (Δ.U aj) ⊤ h (Δ.δ aj j) = globalConstant ((V.ι ≫ r) ≫ μ.B.f) u * V.ι.appLE V ⊤ hVV x := by
  have h1 := congrArg (V.ι.appLE V ⊤ hVV) hx
  rw [map_mul] at h1
  have e1 : V.ι.appLE V ⊤ hVV (μ'.a.appLE (Δ.U aj) V hVa (Δ.δ aj j)) =
      ((V.ι ≫ r) ≫ μ.a).appLE (Δ.U aj) ⊤ h (Δ.δ aj j) := by
    rw [ValuationDegreeEvaluation.appLE_apply_comp]
    exact congrArg (fun φ => φ (Δ.δ aj j)) (congrArg (fun g => g.hom)
      (ValuationDegreeEvaluation.appLE_congr (by rw [Category.assoc, hra]) _ _ _ h))
  have e2 : V.ι.appLE V ⊤ hVV (μ'.B.cst V u) = globalConstant ((V.ι ≫ r) ≫ μ.B.f) u := by
    have e3 : (V.ι ≫ r) ≫ μ.B.f = V.ι ≫ μ'.B.f := by rw [Category.assoc, hrf]
    rw [e3]
    show V.ι.appLE V ⊤ hVV (μ'.B.f.appLE ⊤ V le_top _) = _
    rw [← CommRingCat.comp_apply]
    erw [Scheme.Hom.appLE_comp_appLE]
    simp only [globalConstant, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  rw [← e1, ← h1, e2]

theorem deg_nonneg (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) (j : J) (y : A.Pt) :
    0 ≤ Δ.deg j y := by
  have := (inferInstance : Trait O K).dom
  obtain ⟨a, ha⟩ := Δ.cov y.red.pt
  have hU := (hmA _ y).1 ha
  rw [Δ.deg_eq a j y hU]
  obtain ⟨t₀, ht₀, e, he⟩ := Δ.dv a j
  have h1 := congrArg (y.ev hU) he
  rw [ValuationDegreeEvaluation.ev_cst] at h1
  simp only [Pt.ev, map_mul] at h1
  have hne : y.ev hU (Δ.δ a j) ≠ 0 := by
    intro h0; simp only [Pt.ev] at h0; rw [h0, zero_mul] at h1; exact ht₀ h1
  have := (ν.dvd 1 _ one_ne_zero hne).1 (one_dvd _)
  rw [ValuationDegreeEvaluation.v_one] at this
  exact this

theorem constSection_eq_constOn {T : SmallScheme₂} (f : T ⟶ Sp O) (t : O) : globalConstant f t = FlatTorsionFree.oV f ⊤ t := by
  simp only [globalConstant, FlatTorsionFree.oV, RingHom.comp_apply, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem constSection_comp_eq_pullback {T X : SmallScheme₂} (q : T ⟶ X) (f : X ⟶ Sp O) (t : O) : globalConstant (q ≫ f) t = fn q (globalConstant f t) :=
  EtaleDuality.FunctionPullbackUnits.fn_comp q f _

theorem fn_appLE {T Y Z : SmallScheme₂} (q : T ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} (h : ⊤ ≤ g ⁻¹ᵁ U) (h' : ⊤ ≤ (q ≫ g) ⁻¹ᵁ U)
    (s : Γ(Z, U)) : fn q (g.appLE U ⊤ h s) = (q ≫ g).appLE U ⊤ h' s := by
  simp only [fn, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact ValuationDegreeEvaluation.appLE_apply_comp q g U ⊤ (q ⁻¹ᵁ ⊤) h le_rfl s


theorem iso2 {Λ : Type} [CommRing Λ] (μ' μ : ModelModification Λ A) (r : μ'.B.M ⟶ μ.B.M) (hra : r ≫ μ.a = μ'.a)
    (hrf : r ≫ μ.B.f = μ'.B.f) {W : μ.B.M.Opens} (hW : IsAffineOpen W) {R : Type} [CommRing R]
    [Algebra Γ(μ.B.M, W) R] {k : ℕ} (xs : Fin k → R)
    (hext : ∀ φ₁ φ₂ : R →+* Γ(Sp R, ⊤), φ₁.comp (algebraMap Γ(μ.B.M, W) R) = φ₂.comp (algebraMap Γ(μ.B.M, W) R) →
      (∀ i, φ₁ (xs i) = φ₂ (xs i)) → φ₁ = φ₂)
    (V : μ'.B.M.Opens) (hV : V ≤ r ⁻¹ᵁ W) (hVV : ⊤ ≤ V.ι ⁻¹ᵁ V) (φ0 : R →+* Γ(μ'.B.M, V))
    (hφ1 : φ0.comp (algebraMap Γ(μ.B.M, W) R) = (r.appLE W V hV).hom)
    (aj : Fin k → Δ.I) (j : Fin k → J) (hVa : ∀ i, V ≤ μ'.a ⁻¹ᵁ Δ.U (aj i)) (u : Fin k → O) (hu : ∀ i, u i ≠ 0)
    (x : Fin k → Γ(μ'.B.M, V)) (hφ2 : ∀ i, φ0 (xs i) = x i)
    (hx : ∀ i, μ'.B.cst V (u i) * x i = μ'.a.appLE (Δ.U (aj i)) V (hVa i) (Δ.δ (aj i) (j i)))
    [Flat (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.B.f)]
    (hqd : ∀ i (h : ⊤ ≤ (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.a) ⁻¹ᵁ Δ.U (aj i)),
      (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.a).appLE (Δ.U (aj i)) ⊤ h (Δ.δ (aj i) (j i)) =
      globalConstant (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.B.f) (u i) * (Scheme.ΓSpecIso (.of R)).inv (xs i))
    (q'' : Sp R ⟶ (V : SmallScheme₂)) (hq : q'' ≫ V.ι ≫ r = ChartStructureMap.chartSpecMap μ.B W hW R) :
    q'' ≫ ((V : SmallScheme₂).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((V.ι.appLE V ⊤ hVV).hom.comp φ0))) = 𝟙 _ := by
  have := (inferInstance : Trait O K).dom
  have hl : ⊤ ≤ (V.ι ≫ r) ⁻¹ᵁ W := fun z _ => hV z.2
  have hql : ⊤ ≤ (q'' ≫ V.ι ≫ r) ⁻¹ᵁ W := fun z _ => hl trivial
  set φ := (V.ι.appLE V ⊤ hVV).hom.comp φ0 with hφ
  have hA : (q''.appTop.hom.comp φ).comp (algebraMap Γ(μ.B.M, W) R) =
      (Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap Γ(μ.B.M, W) R) := by
    ext s
    change fn q'' (V.ι.appLE V ⊤ hVV (φ0 (algebraMap Γ(μ.B.M, W) R s))) = _
    rw [← RingHom.comp_apply φ0, hφ1]
    change fn q'' (V.ι.appLE V ⊤ hVV (r.appLE W V hV s)) = _
    rw [ValuationDegreeEvaluation.appLE_apply_comp V.ι r W V ⊤ hV hVV s, fn_appLE q'' (V.ι ≫ r) hl hql]
    have e := ValuationDegreeEvaluation.appLE_congr hq W ⊤ hql (by rw [← hq]; exact hql)
    rw [e]
    exact AppLEFromSpec.appLE_spec_fromSpec hW _ _ s
  have key : q''.appTop.hom.comp φ = (Scheme.ΓSpecIso (.of R)).inv.hom := by
    refine hext _ _ hA fun i => ?_
    change fn q'' (V.ι.appLE V ⊤ hVV (φ0 (xs i))) = (Scheme.ΓSpecIso (.of R)).inv (xs i)
    rw [hφ2 i]
    have hVa' : ⊤ ≤ ((V.ι ≫ r) ≫ μ.a) ⁻¹ᵁ Δ.U (aj i) := fun z _ => by
      have := hVa i z.2; rw [← hra] at this; exact this
    have hs := delta_eq_const_mul_section μ' μ r hra hrf V (aj i) (j i) (hVa i) (u i) (x i) (hx i) hVV hVa'
    have hq2 : q'' ≫ (V.ι ≫ r) ≫ μ.a = ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.a := by
      rw [← hq]; simp only [Category.assoc]
    have hq3 : q'' ≫ (V.ι ≫ r) ≫ μ.B.f = ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.B.f := by
      rw [← hq]; simp only [Category.assoc]
    have hql2 : ⊤ ≤ (q'' ≫ (V.ι ≫ r) ≫ μ.a) ⁻¹ᵁ Δ.U (aj i) := fun z _ => hVa' trivial
    have hqm : ⊤ ≤ (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.a) ⁻¹ᵁ Δ.U (aj i) := by rw [← hq2]; exact hql2
    have e1 := congrArg (fn q'') hs
    rw [fn_appLE q'' _ hVa' hql2, EtaleDuality.FunctionPullbackUnits.fn_mul, ← constSection_comp_eq_pullback, hq3] at e1
    have e2 := ValuationDegreeEvaluation.appLE_congr hq2 (Δ.U (aj i)) ⊤ hql2 hqm
    rw [e2, hqd i hqm] at e1
    refine (sub_eq_zero.1 (DivisibilityGluing.eq_zero_of_const_mul_eq_zero_of_flat (ChartStructureMap.chartSpecMap μ.B W hW R ≫ μ.B.f) ⊤ (hu i) _ ?_)).symm
    rw [← constSection_eq_constOn, mul_sub, e1, sub_self]
  refine EtaleDuality.ProjStandardCharts.hom_spec_ext_of_sections fun b => ?_
  rw [EtaleDuality.FunctionPullbackUnits.fn_comp, EtaleDuality.FunctionPullbackUnits.fn_id]
  erw [EtaleDuality.ProjStandardCharts.fn_toSpecΓ (B := (V : SmallScheme₂)) φ b]
  exact congrArg (fun g => g b) key
end DivisibilityLocusIso
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartConstantSections
open IntegralModel₂ MiddleDegreeVanishing TorsionFreeQuotientAlgebra ChartStructureMap DivisibilityOpenLocus
set_option linter.unusedSectionVars false
theorem delta_eq_constOn_mul_of_eq {O K : Type} [CommRing O] [Field K] [Algebra O K] {Λ : Type} [CommRing Λ] {ν : TraitValuation O} {A : IntegralModel₂ O K}
    {J : Type} {Δ : DegreeFunctions ν A J} (μ' μ : ModelModification Λ A) {T : SmallScheme₂} (q' : T ⟶ μ'.B.M) (q : T ⟶ μ.B.M)
    (hqa : q' ≫ μ'.a = q ≫ μ.a) (hqf : q' ≫ μ'.B.f = q ≫ μ.B.f) (aj : Δ.I) (j : J) (u : O) (X : Γ(T, ⊤))
    (h1 : ⊤ ≤ q' ⁻¹ᵁ (μ'.a ⁻¹ᵁ Δ.U aj)) (h2 : ⊤ ≤ (q ≫ μ.a) ⁻¹ᵁ Δ.U aj)
    (hd : (q ≫ μ.a).appLE (Δ.U aj) ⊤ h2 (Δ.δ aj j) = globalConstant (q ≫ μ.B.f) u * X) :
    (q' ≫ μ'.a).appLE (Δ.U aj) ⊤ h1 (Δ.δ aj j) = FlatTorsionFree.oV (q' ≫ μ'.B.f) ⊤ u * X := by
  have e : (q' ≫ μ'.a).appLE (Δ.U aj) ⊤ h1 = (q ≫ μ.a).appLE (Δ.U aj) ⊤ h2 := ValuationDegreeEvaluation.appLE_congr hqa _ _ h1 h2
  rw [e, hd]
  congr 1
  rw [hqf]
  simp only [globalConstant, FlatTorsionFree.oV, RingHom.comp_apply, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
theorem constSection_eq_constOn_top {O : Type} [CommRing O] {T : SmallScheme₂} (f : T ⟶ Sp O) (t : O) : globalConstant f t = FlatTorsionFree.oV f ⊤ t := by
  simp only [globalConstant, FlatTorsionFree.oV, RingHom.comp_apply, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
end ChartConstantSections
open TorsionFreeQuotientAlgebra

set_option maxHeartbeats 1000000 in
theorem chartV_of_modelProperties (Λ : Type) [CommRing Λ] (l : ℕ) (hM : ModelProperties Λ l) : ChartV Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ hc tw m W hW a hWa t σ ht hv hσ t' ht' hvt' hdc k ι
  letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra μ.B W
  have := (inferInstance : Trait O K).dom
  have hA := (hM O K hl hL).1
  have hmA := (hA A).2.2.2.2.2.2.2.1
  have hmB := (hA (tw.μs m).B).2.2.2.2.2.2.2.1
  haveI : Flat (tw.μs m).B.f := tw.flat m
  set r := (tw.os m).r with hr
  have hra : r ≫ μ.a = (tw.μs m).a := (tw.os m).w
  have hrf : r ≫ μ.B.f = (tw.μs m).B.f := by rw [← μ.ov, ← Category.assoc, hra, (tw.μs m).ov]
  choose u hu0 htu hvu using fun i : Fin k => DivisibilityLocusIso.u_ex tw m t ht hv t' ht' hvt' hdc (ι i).1 (ι i).2
  set aj : Fin k → Δ.I := fun i => a (ι i).1
  set ji : Fin k → J := fun i => (ι i).1
  set Y := r ⁻¹ᵁ W
  have hYa : ∀ i, Y ≤ (tw.μs m).a ⁻¹ᵁ Δ.U (aj i) := by
    intro i z hz
    have := hWa (ι i).1 (ι i).2.1 hz
    rw [← hra]; exact this
  set V := DivisibilityOpenLocus.DivisibilityLocus (tw.μs m) Y aj ji u
  have hVY : V ≤ Y := DivisibilityOpenLocus.divisibilityLocus_le _ _ _ _ _
  set R := TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t')
  have hR := TorsionFreeSpecLift.torsionFreeQuotient_algebraMap_const (μ := μ) W (fun i => σ (ι i).1) t'
  have : Module.Flat O R := TorsionFreeQuotient.flat_torsionFreeQuotient ν _
  have htfR : ∀ (a : O) (b : R), a ≠ 0 → a • b = 0 → b = 0 := fun a b ha hb => TorsionFreeQuotient.torsionFreeQuotient_eq_zero_of_smul_eq_zero a b ha hb
  obtain ⟨q', hq'0⟩ := TorsionFreeSpecLift.spec_lift tw m W hW a hWa t σ hσ t' ht' k ι u hu0 htu hvu
  obtain ⟨q, hqq⟩ : ∃ q, q = ChartStructureMap.chartSpecMap μ.B W hW R := ⟨_, rfl⟩
  have hfl : Flat (q ≫ μ.B.f) := hqq ▸ ChartStructureMap.flat_chartSpecMap_comp μ.B W hW R hR
  have hq' : q' ≫ r = q := by rw [hqq]; exact hq'0
  have hfl' : Flat (q' ≫ (tw.μs m).B.f) := by rw [← hrf, ← Category.assoc, hq']; exact hfl
  have hqa : q' ≫ (tw.μs m).a = q ≫ μ.a := by rw [← hra, ← Category.assoc, hq']
  have hqd : ∀ i (h : ⊤ ≤ (q ≫ μ.a) ⁻¹ᵁ Δ.U (aj i)), (q ≫ μ.a).appLE (Δ.U (aj i)) ⊤ h (Δ.δ (aj i) (ji i)) =
      globalConstant (q ≫ μ.B.f) (u i) * (Scheme.ΓSpecIso (.of R)).inv (TorsionFreeChartRing.chartVariable _ t' i) := fun i h => by
    subst hqq
    exact ChartStructureMap.chartSpecMap_delta_eq ν Δ μ W hW (aj i) (ji i) (hWa _ (ι i).2.1) (σ (ι i).1) (hσ _ (ι i).2.1) (htu i) ht' R hR htfR
      (TorsionFreeChartRing.chartVariable _ t' i) (TorsionFreeSpecLift.coordinate_torsionFreeQuotient (μ := μ) W (fun i => σ (ι i).1) t' i) h
  have hqW : ∀ z, q z ∈ W := by rw [hqq]; exact ChartStructureMap.chartSpecMap_mem μ.B W hW R
  have hqY : ∀ z, q' z ∈ Y := fun z => by
    have e : r (q' z) = q z := by rw [← Scheme.Hom.comp_apply, hq']
    have h1 : r (q' z) ∈ W := e ▸ hqW z
    exact h1
  have hq : ∀ i, ⊤ ≤ q' ⁻¹ᵁ ((tw.μs m).a ⁻¹ᵁ Δ.U (aj i)) := fun i z _ => hYa i (hqY z)
  have hcut : ∀ i, (tw.μs m).Cut Δ (ji i) (d (ι i).1 - tw.cs m) := fun i =>
    tw.cut m _ (ι i).2.1 (by have := (hdc _ (ι i).2.1).resolve_left (ι i).2.2; linarith)
  have hvu' : ∀ i, ν.v (u i) = ((d (ι i).1 - tw.cs m : ℚ) : ℝ) := fun i => by rw [hvu i]; push_cast; rfl
  have hX : ∀ i, (q' ≫ (tw.μs m).a).appLE (Δ.U (aj i)) ⊤ (hq i) (Δ.δ (aj i) (ji i)) =
      FlatTorsionFree.oV (q' ≫ (tw.μs m).B.f) ⊤ (u i) * (Scheme.ΓSpecIso (.of R)).inv (TorsionFreeChartRing.chartVariable _ t' i) := by
    intro i
    have h2 : ⊤ ≤ (q ≫ μ.a) ⁻¹ᵁ Δ.U (aj i) := by rw [← hqa]; exact hq i
    have hqf : q' ≫ (tw.μs m).B.f = q ≫ μ.B.f := by rw [← hrf, ← Category.assoc, hq']
    exact ChartConstantSections.delta_eq_constOn_mul_of_eq _ _ q' q hqa hqf _ _ _ _ (hq i) h2 (hqd i h2)
  have hland : ∀ z, q' z ∈ V := DivisibilityOpenLocus.map_mem_divisibilityLocus_of_flat (tw.μs m) Y aj ji u hu0 _ hcut hvu' q' hqY hq _ hX
  have hVa : ∀ i, V ≤ (tw.μs m).a ⁻¹ᵁ Δ.U (aj i) := fun i => hVY.trans (hYa i)
  choose x hx using fun i => QuotientSectionExistence.sec_ex (tw.μs m) Y aj ji u hu0 i (hVa i)
  have hx' : ∀ i, (tw.μs m).B.cst V (u i) * x i =
      r.appLE W V hVY (μ.a.appLE (Δ.U (aj i)) W (hWa _ (ι i).2.1) (Δ.δ (aj i) (ji i))) := fun i =>
    (hx i).trans (DivisibilityLocusIso.conv r μ.a (tw.μs m).a hra hVY (hWa _ (ι i).2.1) (hVa i) _).symm
  obtain ⟨φ0, hφ1, hφ2⟩ := QuotientSectionExistence.phi_ex (tw.μs m) μ r hrf W aj ji (fun i => hWa _ (ι i).2.1)
    (fun i => σ (ι i).1) (fun i => t (ι i).1) u t' hu0 htu (fun i => hσ _ (ι i).2.1) V hVY x hx'
  have hVV : ⊤ ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have heq := DivisibilityLocusIso.chart_eqn r hW V hVY φ0 hφ1 hVV
  obtain ⟨q'', hq''⟩ : ∃ q'' : Sp R ⟶ (V : SmallScheme₂), q'' ≫ V.ι = q' :=
    ⟨IsOpenImmersion.lift V.ι q' (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact hland z),
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨e, he⟩ : ∃ e : (V : SmallScheme₂) ⟶ Sp R,
      e = (V : SmallScheme₂).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((V.ι.appLE V ⊤ hVV).hom.comp φ0)) := ⟨_, rfl⟩
  rw [← he] at heq
  have hq2 : q'' ≫ V.ι ≫ r = ChartStructureMap.chartSpecMap μ.B W hW R := by rw [← Category.assoc, hq'', hq', hqq]
  have hi2 : q'' ≫ e = 𝟙 _ := by
    rw [he]
    subst hqq
    exact DivisibilityLocusIso.iso2 (tw.μs m) μ r hra hrf hW (TorsionFreeChartRing.chartVariable _ t')
      (fun φ₁ φ₂ h1 h2 => TorsionFreeChartRing.ext_T _ t' φ₁ φ₂ h1 h2) V hVY hVV φ0 hφ1 aj ji hVa u hu0 x hφ2 hx
      hqd q'' hq2
  have hflV : Flat ((V.ι ≫ r) ≫ μ.B.f) := by rw [Category.assoc, hrf]; infer_instance
  have hdivV : ∀ m' ≤ m, ∀ j ∈ S, 0 ≤ d j - tw.cs m' → DegreeFunctionLocallyComparable ν Δ ((V.ι ≫ r) ≫ μ.a) j (d j - tw.cs m') := by
    intro m' hm' j hj hr
    by_cases hdj : d j = 0
    · exfalso; have := tw.pos m'; rw [hdj] at hr; linarith
    obtain ⟨i, hij⟩ : ∃ i, (ι i).1 = j := ⟨ι.symm ⟨j, hj, hdj⟩, by simp⟩
    subst hij
    have hl : ⊤ ≤ ((V.ι ≫ r) ≫ μ.a) ⁻¹ᵁ Δ.U (aj i) := fun z _ => by
      have := hVa i z.2; rw [← hra] at this; exact this
    refine ChartStructureMap.degreeDivisible_of_eq_const_mul ν Δ μ (V.ι ≫ r) (aj i) (ji i) hl (hu0 i) _
      (DivisibilityLocusIso.delta_eq_const_mul_section (tw.μs m) μ r hra hrf V (aj i) (ji i) (hVa i) (u i) (x i) (hx i) hVV hl) hr ?_
    rw [hvu i]
    have : (tw.cs m : ℝ) ≤ tw.cs m' := by exact_mod_cast tw.anti hm'
    push_cast; linarith
  obtain ⟨q₁, -, huniq⟩ := tw.univ m (V : SmallScheme₂) (V.ι ≫ r) hflV hdivV
  have hi1 : e ≫ q'' = 𝟙 _ := by
    apply (cancel_mono V.ι).1
    rw [Category.assoc, hq'', Category.id_comp]
    have a1 := huniq (e ≫ q') (by
      show (e ≫ q') ≫ r = V.ι ≫ r
      rw [Category.assoc, hq', hqq, ← heq]
      rfl)
    have a2 := huniq V.ι rfl
    exact a1.trans a2.symm
  have hiso : IsIso e := ⟨⟨q'', hi1, hi2⟩⟩
  refine ⟨V, e, hiso, hVY, heq, fun y hy => ?_, fun z hz => ?_⟩
  · rw [DivisibilityOpenLocus.pt_mem hmA (tw.μs m) hmB Y aj ji u hu0 hYa _ hcut hvu' y hy]
    constructor
    · intro h j hj
      by_cases hdj : d j = 0
      · rw [hdj]
        have := DivisibilityLocusIso.deg_nonneg (Δ := Δ) hmA j (y.map (tw.μs m).a (tw.μs m).ov)
        have := tw.pos m
        have : (0 : ℝ) < tw.cs m := by exact_mod_cast this
        push_cast; linarith
      · have := h (ι.symm ⟨j, hj, hdj⟩)
        have e : ji (ι.symm ⟨j, hj, hdj⟩) = j := by
          show (ι (ι.symm ⟨j, hj, hdj⟩)).1 = j
          rw [Equiv.apply_symm_apply]
        simp only [Equiv.apply_symm_apply] at this
        rw [e] at this
        push_cast at this; exact this
    · intro h i
      have := h (ι i).1 (ι i).2.1
      push_cast; exact this
  · exact DivisibilityOpenLocus.gen_mem (tw.μs m) Y aj ji u hu0 hYa z hz.1 hz.2
end NearbyCycles
end
end
