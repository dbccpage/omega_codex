import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.PadicGroups.GL4.GenerationByDoubleCoset
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
open CategoryTheory AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
namespace TorsionBijectiveMaps

variable {A B C A' B' C' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup A']
  [AddCommGroup B'] [AddCommGroup C']

structure AddHomBijectiveOnTorsion (f : A →+ B) : Prop where
  inj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → f z = 0 → z = 0
  surj : ∀ (n : ℕ) z', 0 < n → n • z' = 0 → ∃ z, n • z = 0 ∧ f z = z'

structure MapBijectiveOnTorsion (β : A → B) : Prop where
  add : ∀ (n : ℕ) z z', 0 < n → n • z = 0 → n • z' = 0 → β (z + z') = β z + β z'
  tor : ∀ (n : ℕ) z, 0 < n → n • z = 0 → n • β z = 0
  inj : ∀ (n : ℕ) z, 0 < n → n • z = 0 → β z = 0 → z = 0
  surj : ∀ (n : ℕ) z', 0 < n → n • z' = 0 → ∃ z, n • z = 0 ∧ β z = z'

def TorsCm (β : A → B) (β' : A' → B') (φ : A →+ A') (φ' : B →+ B') : Prop :=
  ∀ (n : ℕ) z, 0 < n → n • z = 0 → φ' (β z) = β' (φ z)

theorem AddHomBijectiveOnTorsion.of_bij {f : A →+ B} (h : Function.Bijective f) : AddHomBijectiveOnTorsion f := by
  refine ⟨fun n z hn hz e => h.1 (by rw [e, map_zero]), fun n z hn hz => ?_⟩
  obtain ⟨y, rfl⟩ := h.2 z
  exact ⟨y, h.1 (by rw [map_nsmul, hz, map_zero]), rfl⟩

theorem MapBijectiveOnTorsion.of_hom {f : A →+ B} (h : AddHomBijectiveOnTorsion f) : MapBijectiveOnTorsion f :=
  ⟨fun _ _ _ _ _ _ => map_add f _ _, fun n z _ hz => by rw [← map_nsmul, hz, map_zero], h.inj, h.surj⟩

theorem MapBijectiveOnTorsion.zero {β : A → B} (h : MapBijectiveOnTorsion β) : β 0 = 0 := by
  have := h.add 1 0 0 one_pos (smul_zero _) (smul_zero _)
  rw [add_zero] at this
  simpa using this

theorem MapBijectiveOnTorsion.comp {β : A → B} {γ : B → C} (h : MapBijectiveOnTorsion β) (k : MapBijectiveOnTorsion γ) : MapBijectiveOnTorsion (γ ∘ β) := by
  refine ⟨fun n z z' hn hz hz' => ?_, fun n z hn hz => k.tor n _ hn (h.tor n z hn hz),
    fun n z hn hz e => h.inj n z hn hz (k.inj n _ hn (h.tor n z hn hz) e), fun n z hn hz => ?_⟩
  · show γ (β (z + z')) = γ (β z) + γ (β z')
    rw [h.add n z z' hn hz hz', k.add n _ _ hn (h.tor n z hn hz) (h.tor n z' hn hz')]
  · obtain ⟨y, hy, e⟩ := k.surj n z hn hz
    obtain ⟨x, hx, e'⟩ := h.surj n y hn hy
    exact ⟨x, hx, by show γ (β x) = z; rw [e', e]⟩

theorem AddHomBijectiveOnTorsion.inj' {f : A →+ B} (h : AddHomBijectiveOnTorsion f) {n m : ℕ} {z z' : A} (hn : 0 < n) (hm : 0 < m) (hz : n • z = 0)
    (hz' : m • z' = 0) (e : f z = f z') : z = z' := by
  have a : (n * m) • z = 0 := by rw [mul_comm, mul_smul, hz, smul_zero]
  have b : (n * m) • z' = 0 := by rw [mul_smul, hz', smul_zero]
  have h1 : (n * m) • (z - z') = 0 := by rw [smul_sub, a, b, sub_zero]
  exact sub_eq_zero.1 (h.inj _ _ (Nat.mul_pos hn hm) h1 (by rw [map_sub, e, sub_self]))

open Classical in
def ginv (f : A →+ B) (h : AddHomBijectiveOnTorsion f) (z : B) : A :=
  if hz : ∃ n : ℕ, 0 < n ∧ n • z = 0 then (h.surj _ z hz.choose_spec.1 hz.choose_spec.2).choose else 0

theorem torsionInv_spec {f : A →+ B} (h : AddHomBijectiveOnTorsion f) {n : ℕ} {z : B} (hn : 0 < n) (hz : n • z = 0) :
    n • ginv f h z = 0 ∧ f (ginv f h z) = z := by
  have hz' : ∃ n : ℕ, 0 < n ∧ n • z = 0 := ⟨n, hn, hz⟩
  have e : ginv f h z = (h.surj _ z hz'.choose_spec.1 hz'.choose_spec.2).choose := by rw [ginv, dif_pos hz']
  obtain ⟨h1, h2⟩ := (h.surj _ z hz'.choose_spec.1 hz'.choose_spec.2).choose_spec
  rw [← e] at h1 h2
  refine ⟨?_, h2⟩
  refine h.inj' hz'.choose_spec.1 one_pos (z' := 0) ?_ (smul_zero _) ?_
  · rw [smul_comm, h1, smul_zero]
  · rw [map_nsmul, h2, hz, map_zero]

theorem torsionInv_apply {f : A →+ B} (h : AddHomBijectiveOnTorsion f) {n : ℕ} {z : A} (hn : 0 < n) (hz : n • z = 0) :
    ginv f h (f z) = z := by
  have hfz : n • f z = 0 := by rw [← map_nsmul, hz, map_zero]
  obtain ⟨h1, h2⟩ := torsionInv_spec h hn hfz
  exact h.inj' hn hn h1 hz h2

theorem MapBijectiveOnTorsion.ginv {f : A →+ B} (h : AddHomBijectiveOnTorsion f) : MapBijectiveOnTorsion (ginv f h) := by
  refine ⟨fun n z z' hn hz hz' => ?_, fun n z hn hz => (torsionInv_spec h hn hz).1, fun n z hn hz e => ?_,
    fun n z hn hz => ⟨f z, by rw [← map_nsmul, hz, map_zero], torsionInv_apply h hn hz⟩⟩
  · have hs : n • (z + z') = 0 := by rw [smul_add, hz, hz', add_zero]
    obtain ⟨a1, a2⟩ := torsionInv_spec h hn hs
    obtain ⟨b1, b2⟩ := torsionInv_spec h hn hz
    obtain ⟨c1, c2⟩ := torsionInv_spec h hn hz'
    refine h.inj' hn hn a1 (by rw [smul_add, b1, c1, add_zero]) ?_
    rw [a2, map_add, b2, c2]
  · rw [← (torsionInv_spec h hn hz).2, e, map_zero]

theorem TorsCm.of_hom {f : A →+ B} {f' : A' →+ B'} {φ : A →+ A'} {φ' : B →+ B'} (e : ∀ z, φ' (f z) = f' (φ z)) :
    TorsCm f f' φ φ' := fun _ z _ _ => e z

theorem TorsCm.comp {β : A → B} {β' : A' → B'} {γ : B → C} {γ' : B' → C'} {φ : A →+ A'} {φ' : B →+ B'}
    {φ'' : C →+ C'} (h : TorsCm β β' φ φ') (k : TorsCm γ γ' φ' φ'') (hb : MapBijectiveOnTorsion β) : TorsCm (γ ∘ β) (γ' ∘ β') φ φ'' := by
  intro n z hn hz
  show φ'' (γ (β z)) = γ' (β' (φ z))
  rw [k n _ hn (hb.tor n z hn hz), h n z hn hz]

theorem TorsCm.ginv {f : A →+ B} {f' : A' →+ B'} {φ : A →+ A'} {φ' : B →+ B'} (hf : AddHomBijectiveOnTorsion f) (hf' : AddHomBijectiveOnTorsion f')
    (e : ∀ z, φ' (f z) = f' (φ z)) : TorsCm (ginv f hf) (ginv f' hf') φ' φ := by
  intro n z hn hz
  obtain ⟨h1, h2⟩ := torsionInv_spec hf hn hz
  have hz' : n • φ' z = 0 := by rw [← map_nsmul, hz, map_zero]
  obtain ⟨k1, k2⟩ := torsionInv_spec hf' hn hz'
  refine hf'.inj' hn hn (by rw [← map_nsmul, h1, map_zero]) k1 ?_
  rw [← e, h2, k2]


section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Ord IsIsog isogOf_holds lieEx_holds bcPt_holds)
open _root_.UnitaryShimuraModels.AbS

variable {T : Type} [CommRing T] {g : ℕ}

theorem tors_ord [IsNoetherianRing T] [IsLocalRing T] (Y : AbS T g) (n : ℕ) (hn : 0 < n) :
    ∃ d, Ord Y (fun _ _ _ x => n • x = 0) d := by
  have hi : IsIsog (n • Hom.id Y) :=
    (isogOf_holds T g Y Y (n • Hom.id Y) (Hom.id Y) n hn (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
  obtain ⟨d, hd⟩ := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.ord_ker _ hi
  refine ⟨d, ?_⟩
  simpa only [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id] using hd

def HomBij {A B : Type} [CommRing A] [Algebra T A] [CommRing B] [Algebra T B] (f : A →ₐ[T] B) : Prop :=
  ∀ (𝒯 : Type) [CommRing 𝒯] [Algebra T 𝒯], Module.Finite T 𝒯 →
    Function.Bijective (fun h : 𝒯 →ₐ[T] A => f.comp h)

theorem bijectiveOnTorsion_map_of_homBij [IsNoetherianRing T] [IsLocalRing T] {A B : Type} [CommRing A] [Algebra T A] [CommRing B]
    [Algebra T B] {f : A →ₐ[T] B} (hf : HomBij f) (Y : AbS T g) : AddHomBijectiveOnTorsion (P.map Y f) := by
  constructor
  · intro n z hn hz h0
    obtain ⟨d, 𝒯, _, _, x₀, hfin, -, -, hrep⟩ := tors_ord Y n hn
    obtain ⟨h, rfl⟩ := ((hrep A z).1).1 hz
    obtain ⟨h', e'⟩ := ((hrep A 0).1).1 (smul_zero n)
    have e : f.comp h = f.comp h' := (hrep B 0).2 _ _ (by
      rw [← _root_.UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, ← _root_.UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp, h0, e', map_zero])
    rw [(hf 𝒯 hfin).1 e, e']
  · intro n z hn hz
    obtain ⟨d, 𝒯, _, _, x₀, hfin, -, -, hrep⟩ := tors_ord Y n hn
    obtain ⟨k, rfl⟩ := ((hrep B z).1).1 hz
    obtain ⟨h, rfl⟩ := (hf 𝒯 hfin).2 k
    exact ⟨P.map Y h x₀, ((hrep A _).1).2 ⟨h, rfl⟩, _root_.UnitaryShimuraModels.FiniteSubgroupOrder.pmap_comp Y h f x₀⟩

theorem bijectiveOnTorsion_reduction [IsNoetherianRing T] [IsLocalRing T] [Algebra ℚ T] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (V : ValuationSubring Ω) [Algebra T V] (Y : AbS T g) :
    AddHomBijectiveOnTorsion (P.map Y (IsScalarTower.toAlgHom T V (ResidueField V))) := by
  constructor
  · intro n z hn hz h0
    obtain ⟨⟨d⟩, -⟩ := lieEx_holds T g Y
    have hi : IsIsog (n • Hom.id Y) :=
      (isogOf_holds T g Y Y (n • Hom.id Y) (Hom.id Y) n hn (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
    have hu : IsUnit (n : T) := by
      have := (IsUnit.mk0 (n : ℚ) (by exact_mod_cast hn.ne')).map (algebraMap ℚ T)
      rwa [map_natCast] at this
    have hb : Function.Bijective ((n : T) • LinearMap.id : d.V →ₗ[T] d.V) := by
      obtain ⟨u, hu⟩ := hu
      rw [← hu]
      exact MulAction.bijective u
    refine _root_.UnitaryShimuraModels.SpecialisationMapLemmas.ker_inj d d _ hi _ (MiddleDegreeVanishing.SpecializationMapInjectivity.lie_isD_nsmul_id d n) hb
      (IsScalarTower.toAlgHom T V (ResidueField V)) z ?_ h0
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id]
    exact hz
  · intro n z hn hz
    obtain ⟨d, ho⟩ := tors_ord Y n hn
    exact _root_.UnitaryShimuraModels.SpecialisationMapLemmas.lift_ord Y V _ d ho z hz

theorem homBij_of_integral_mem_range {A B : Type} [CommRing A] [Algebra T A] [CommRing B] [Algebra T B] (f : A →ₐ[T] B)
    (hf : Function.Injective f) (hr : ∀ y : B, IsIntegral T y → y ∈ f.range) : HomBij f := by
  intro 𝒯 _ _ hfin
  haveI := hfin
  haveI : Algebra.IsIntegral T 𝒯 := Algebra.IsIntegral.of_finite T 𝒯
  refine ⟨fun h h' e => AlgHom.ext fun x => hf (DFunLike.congr_fun e x), fun k => ?_⟩
  have hm : ∀ x, k x ∈ f.range := fun x => hr _ ((Algebra.IsIntegral.isIntegral x).map k)
  refine ⟨(AlgEquiv.ofInjective f hf).symm.toAlgHom.comp (k.codRestrict f.range hm), AlgHom.ext fun x => ?_⟩
  have := congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply (k.codRestrict f.range hm x))
  exact this

theorem homBij_valuationSubring {Ω : Type} [Field Ω] (V : ValuationSubring Ω) [Algebra T V] [Algebra T Ω]
    [IsScalarTower T V Ω] : HomBij (IsScalarTower.toAlgHom T V Ω) := by
  refine homBij_of_integral_mem_range _ (IsFractionRing.injective V Ω) fun y hy => ?_
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hy.tower_top (A := V))
  exact ⟨a, ha⟩

theorem homBij_of_isAlgClosed {K B : Type} [Field K] [IsAlgClosed K] [Algebra T K] [Field B] [Algebra T B] (f : K →ₐ[T] B) :
    HomBij f := by
  refine homBij_of_integral_mem_range f f.toRingHom.injective fun y hy => ?_
  letI : Algebra K B := f.toRingHom.toAlgebra
  obtain ⟨p, hp, hpy⟩ := hy
  have hK : IsIntegral K y := ⟨p.map (algebraMap T K), hp.map _, by
    rw [Polynomial.eval₂_map]
    convert hpy using 2
    exact RingHom.ext fun t => f.commutes t⟩
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hK)
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K y h1
  exact ⟨a, ha⟩

theorem res_bij (Y : AbS T g) {S : SmallScheme₄} {t t' : S ⟶ Sp T} (h : 𝟙 S ≫ t = t') :
    Function.Bijective (Pt.res Y (𝟙 S) h) := by
  refine ⟨fun x y e => Subtype.ext ?_, fun y => ⟨⟨y.1, by rw [y.2, ← h, Category.id_comp]⟩, Subtype.ext ?_⟩⟩
  · have := congrArg Subtype.val e
    simpa using this
  · exact Category.id_comp _

theorem exists_baseChange_points_bijective {A : Type} [Field A] [Algebra T A] {Y : AbS T g} {Y' : AbS A g} {gY : Y'.A ⟶ Y.A}
    (hY : IsBC (algebraMap T A) Y Y' gY) :
    ∃ b : Y'.P A →+ Y.P A, Function.Bijective b ∧ ∀ x, (b x).1 = x.1 ≫ gY := by
  obtain ⟨e, he⟩ := bcPt_holds T A (algebraMap T A) g Y Y' gY hY (Sp A) (spm (algebraMap A A))
  have h : 𝟙 (Sp A) ≫ spm (algebraMap A A) ≫ spm (algebraMap T A) = spm (algebraMap T A) := by
    rw [Category.id_comp, ← _root_.UnitaryShimuraModels.SpecialisationMapLemmas.specMap_comp₂₄, Algebra.algebraMap_self, RingHom.id_comp]
  refine ⟨(Pt.res Y (𝟙 _) h).comp e.toAddMonoidHom, (res_bij Y h).comp e.bijective, fun x => ?_⟩
  show 𝟙 _ ≫ (e x).1 = _
  rw [Category.id_comp, he]

end

end TorsionBijectiveMaps
end UnitaryVanishing
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace BaseChangeChainMap
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS TorsionBijectiveMaps

variable {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra ℚ T] {g g' : ℕ}
  {Ω₁ Ω₂ K : Type} [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [Field K] [IsAlgClosed K] [Algebra T Ω₁]
  [Algebra T Ω₂] [Algebra T K] (V : ValuationSubring Ω₁) [Algebra T V] [IsScalarTower T V Ω₁]
  (k₁ : K →ₐ[T] ResidueField V) (k₂ : K →ₐ[T] Ω₂)

def chainMap (Y : AbS T g) : Y.P Ω₁ → Y.P Ω₂ :=
  P.map Y k₂ ∘ ginv (P.map Y k₁) (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₁) Y) ∘
    P.map Y (IsScalarTower.toAlgHom T V (ResidueField V)) ∘
    ginv (P.map Y (IsScalarTower.toAlgHom T V Ω₁)) (bijectiveOnTorsion_map_of_homBij (homBij_valuationSubring V) Y)

theorem torsF_chainMap (Y : AbS T g) : MapBijectiveOnTorsion (chainMap V k₁ k₂ Y) :=
  (((MapBijectiveOnTorsion.ginv (bijectiveOnTorsion_map_of_homBij (homBij_valuationSubring V) Y)).comp (MapBijectiveOnTorsion.of_hom (bijectiveOnTorsion_reduction V Y))).comp
    (MapBijectiveOnTorsion.ginv (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₁) Y))).comp (MapBijectiveOnTorsion.of_hom (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₂) Y))

theorem chainMap_comm_hom {Y : AbS T g} {Y' : AbS T g'} (φ : Hom Y Y') :
    TorsCm (chainMap V k₁ k₂ Y) (chainMap V k₁ k₂ Y') (Hom.app φ _) (Hom.app φ _) := by
  have c1 := TorsCm.ginv (bijectiveOnTorsion_map_of_homBij (homBij_valuationSubring V) Y) (bijectiveOnTorsion_map_of_homBij (homBij_valuationSubring V) Y') (φ := Hom.app φ _) (φ' := Hom.app φ _)
    (fun z => _root_.UnitaryShimuraModels.SpecialisationMapLemmas.app_pmap φ _ z)
  have t1 := MapBijectiveOnTorsion.ginv (bijectiveOnTorsion_map_of_homBij (homBij_valuationSubring V) Y)
  have c2 := c1.comp (TorsCm.of_hom (φ' := Hom.app φ _) (fun z => _root_.UnitaryShimuraModels.SpecialisationMapLemmas.app_pmap φ
    (IsScalarTower.toAlgHom T V (ResidueField V)) z)) t1
  have t2 := t1.comp (MapBijectiveOnTorsion.of_hom (bijectiveOnTorsion_reduction V Y))
  have c3 := c2.comp (TorsCm.ginv (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₁) Y) (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₁) Y') (φ := Hom.app φ _)
    (fun z => _root_.UnitaryShimuraModels.SpecialisationMapLemmas.app_pmap φ k₁ z)) t2
  have t3 := t2.comp (MapBijectiveOnTorsion.ginv (bijectiveOnTorsion_map_of_homBij (homBij_of_isAlgClosed k₁) Y))
  exact c3.comp (TorsCm.of_hom (φ' := Hom.app φ _) (fun z => _root_.UnitaryShimuraModels.SpecialisationMapLemmas.app_pmap φ k₂ z)) t3

theorem hom_app_baseChange_points {A : Type} [Field A] [Algebra T A] {Y Z : AbS T g} {Y' Z' : AbS A g} {gY : Y'.A ⟶ Y.A}
    {gZ : Z'.A ⟶ Z.A} {b : Y'.P A →+ Y.P A} {c : Z'.P A →+ Z.P A} (hb : ∀ x, (b x).1 = x.1 ≫ gY)
    (hc : ∀ x, (c x).1 = x.1 ≫ gZ) {φ : Hom Y Z} {φ' : Hom Y' Z'} (e : Hom.m φ' ≫ gZ = gY ≫ Hom.m φ)
    (z : Y'.P A) : Hom.app φ _ (b z) = c (Hom.app φ' _ z) := by
  apply Subtype.ext
  rw [Hom.app_val, hb, hc, Hom.app_val, Category.assoc, Category.assoc, e]




def baseChangeComparison₂ {Y : AbS T g} {Y₁ : AbS Ω₁ g} {Y₂ : AbS Ω₂ g} (b₁ : Y₁.P Ω₁ →+ Y.P Ω₁) (b₂ : Y₂.P Ω₂ →+ Y.P Ω₂)
    (hb₂ : Function.Bijective b₂) : Y₁.P Ω₁ → Y₂.P Ω₂ :=
  ginv b₂ (AddHomBijectiveOnTorsion.of_bij hb₂) ∘ chainMap V k₁ k₂ Y ∘ b₁

theorem torsF_bcChain {Y : AbS T g} {Y₁ : AbS Ω₁ g} {Y₂ : AbS Ω₂ g} {b₁ : Y₁.P Ω₁ →+ Y.P Ω₁}
    {b₂ : Y₂.P Ω₂ →+ Y.P Ω₂} (hb₁ : Function.Bijective b₁) (hb₂ : Function.Bijective b₂) :
    MapBijectiveOnTorsion (baseChangeComparison₂ V k₁ k₂ b₁ b₂ hb₂) :=
  ((MapBijectiveOnTorsion.of_hom (AddHomBijectiveOnTorsion.of_bij hb₁)).comp (torsF_chainMap V k₁ k₂ Y)).comp (MapBijectiveOnTorsion.ginv (AddHomBijectiveOnTorsion.of_bij hb₂))

theorem torsCm_bcChain {Y Z : AbS T g} {Y₁ Z₁ : AbS Ω₁ g} {Y₂ Z₂ : AbS Ω₂ g} {gY₁ : Y₁.A ⟶ Y.A} {gZ₁ : Z₁.A ⟶ Z.A}
    {gY₂ : Y₂.A ⟶ Y.A} {gZ₂ : Z₂.A ⟶ Z.A} {b₁ : Y₁.P Ω₁ →+ Y.P Ω₁} {c₁ : Z₁.P Ω₁ →+ Z.P Ω₁}
    {b₂ : Y₂.P Ω₂ →+ Y.P Ω₂} {c₂ : Z₂.P Ω₂ →+ Z.P Ω₂} (hb₁ : Function.Bijective b₁)
    (hb₂ : Function.Bijective b₂) (hc₂ : Function.Bijective c₂) (eb₁ : ∀ x, (b₁ x).1 = x.1 ≫ gY₁)
    (ec₁ : ∀ x, (c₁ x).1 = x.1 ≫ gZ₁) (eb₂ : ∀ x, (b₂ x).1 = x.1 ≫ gY₂) (ec₂ : ∀ x, (c₂ x).1 = x.1 ≫ gZ₂)
    (φ : Hom Y Z) (φ₁ : Hom Y₁ Z₁) (φ₂ : Hom Y₂ Z₂) (e₁ : Hom.m φ₁ ≫ gZ₁ = gY₁ ≫ Hom.m φ)
    (e₂ : Hom.m φ₂ ≫ gZ₂ = gY₂ ≫ Hom.m φ) :
    TorsCm (baseChangeComparison₂ V k₁ k₂ b₁ b₂ hb₂) (baseChangeComparison₂ V k₁ k₂ c₁ c₂ hc₂) (Hom.app φ₁ _) (Hom.app φ₂ _) := by
  have t1 := MapBijectiveOnTorsion.of_hom (AddHomBijectiveOnTorsion.of_bij hb₁)
  have c1 := (TorsCm.of_hom (f := b₁) (f' := c₁) (φ' := Hom.app φ _) (hom_app_baseChange_points eb₁ ec₁ e₁)).comp
    (chainMap_comm_hom V k₁ k₂ φ) t1
  exact c1.comp (TorsCm.ginv (AddHomBijectiveOnTorsion.of_bij hb₂) (AddHomBijectiveOnTorsion.of_bij hc₂) (hom_app_baseChange_points eb₂ ec₂ e₂)) (t1.comp (torsF_chainMap V k₁ k₂ Y))


end BaseChangeChainMap

open _root_.UnitaryShimuraModels.AbS TorsionBijectiveMaps BaseChangeChainMap
theorem specialisation_bijective_on_torsion (h : ModuliProblemHypotheses) : TorsionBijectionExistence.TorsionBijectionOverClosedPoint := by
  intro c I _ T _ _ _ _ u u' Φ N s x hx hN hψ Ω₁ Ω₂ _ _ _ _ _ _ σ₁ σ₂ u₁ u₂ u₁' u₂' g₁ g₂ g₁' g₂' Φ₁ Φ₂
    hk h₁ h₂ h₁' h₂'
  letI : Algebra T Ω₁ := σ₁.toAlgebra
  letI : Algebra T Ω₂ := σ₂.toAlgebra
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing σ₁
  letI : Algebra T V := (σ₁.codRestrict V.toSubring hV).toAlgebra
  haveI : IsScalarTower T V Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalHom (algebraMap T V) := hloc
  haveI : IsAlgClosed (ResidueField V) := ValuationSubring.isAlgClosed_residueField V
  haveI : IsLocalHom σ₂ := ⟨fun a ha => by
    by_contra hna
    have h0 : a ∈ RingHom.ker σ₂ := by rw [hk]; exact (IsLocalRing.mem_maximalIdeal a).2 hna
    rw [RingHom.mem_ker] at h0
    rw [h0] at ha
    exact not_isUnit_zero ha⟩
  letI : Algebra (ResidueField T) Ω₂ := (ResidueField.lift σ₂).toAlgebra
  haveI : IsScalarTower T (ResidueField T) Ω₂ := IsScalarTower.of_algebraMap_eq fun a =>
    (ResidueField.lift_residue_apply σ₂ a).symm
  let k₁ : AlgebraicClosure (ResidueField T) →ₐ[T] ResidueField V :=
    (IsAlgClosed.lift : AlgebraicClosure (ResidueField T) →ₐ[ResidueField T] ResidueField V).restrictScalars T
  let k₂ : AlgebraicClosure (ResidueField T) →ₐ[T] Ω₂ :=
    (IsAlgClosed.lift : AlgebraicClosure (ResidueField T) →ₐ[ResidueField T] Ω₂).restrictScalars T
  obtain ⟨b₁, hb₁, eb₁⟩ := exists_baseChange_points_bijective (A := Ω₁) h₁.1
  obtain ⟨b₂, hb₂, eb₂⟩ := exists_baseChange_points_bijective (A := Ω₂) h₂.1
  choose c₁ hc₁ ec₁ using fun i => exists_baseChange_points_bijective (A := Ω₁) (h₁' i).1
  choose c₂ hc₂ ec₂ using fun i => exists_baseChange_points_bijective (A := Ω₂) (h₂' i).1
  have tf := torsF_bcChain V k₁ k₂ hb₁ hb₂
  refine ⟨baseChangeComparison₂ V k₁ k₂ b₁ b₂ hb₂, ⟨tf.add, fun b n z hn hz => ?_, tf.tor, fun n z hn hz i => ?_, tf.inj,
    tf.surj, fun i z hz => ?_, fun i z hz => ?_⟩⟩
  · exact (torsCm_bcChain V k₁ k₂ hb₁ hb₂ hb₂ eb₁ eb₁ eb₂ eb₂ _ _ _ (h₁.2.1 b) (h₂.2.1 b) n z hn hz).symm
  · have hc := torsCm_bcChain V k₁ k₂ hb₁ hb₂ (hc₂ i) eb₁ (ec₁ i) eb₂ (ec₂ i) (Φ i) (Φ₁ i) (Φ₂ i) (h₁' i).2
      (h₂' i).2 n z hn hz
    have tf' := torsF_bcChain V k₁ k₂ (hc₁ i) (hc₂ i)
    rw [hc]
    have ht : n • Hom.app (Φ₁ i) _ z = 0 := by rw [← map_nsmul, hz, map_zero]
    exact ⟨tf'.inj n _ hn ht, fun e => by rw [e, tf'.zero]⟩
  · obtain ⟨ψ, hψ'⟩ := hψ i
    have e1 : Hom.app (Φ i) _ (b₁ z) = 0 := by rw [hom_app_baseChange_points eb₁ (ec₁ i) (h₁' i).2, hz, map_zero]
    have e2 : N • b₁ z = 0 := by
      have := congrArg (fun φ => Hom.app φ _ (b₁ z)) hψ'
      simp only [Hom.comp_app, e1, map_zero, _root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom,
        _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id] at this
      exact this.symm
    exact hb₁.1 (by rw [map_nsmul, e2, map_zero])
  · obtain ⟨ψ, hψ'⟩ := hψ i
    have e1 : Hom.app (Φ i) _ (b₂ z) = 0 := by rw [hom_app_baseChange_points eb₂ (ec₂ i) (h₂' i).2, hz, map_zero]
    have e2 : N • b₂ z = 0 := by
      have := congrArg (fun φ => Hom.app φ _ (b₂ z)) hψ'
      simp only [Hom.comp_app, e1, map_zero, _root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom,
        _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id] at this
      exact this.symm
    exact hb₂.1 (by rw [map_nsmul, e2, map_zero])

end UnitaryVanishing
end
end
