import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.DescentToInvariants
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.IntermediateStatements
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.RelativeNormalisation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Matching
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.LinearFormProducts
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.ActionOnSections
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace GenericPointSections

structure NormSt (Z : SmallScheme₂) : Prop where
  ln : IsLocallyNoetherian Z
  st : ∀ x : Z, IsDomain (Z.presheaf.stalk x) ∧ IsIntegrallyClosed (Z.presheaf.stalk x)

section aff
variable {Z : SmallScheme₂} {W : Z.Opens} (hW : IsAffineOpen W)
include hW

theorem memD (y : PrimeSpectrum Γ(Z, W)) (a : Γ(Z, W)) :
    hW.fromSpec y ∈ Z.basicOpen a ↔ a ∉ y.asIdeal := by
  change y ∈ hW.fromSpec ⁻¹ᵁ Z.basicOpen a ↔ _
  rw [hW.fromSpec_preimage_basicOpen a]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem mem_primeIdealOf_iff_notMem_basicOpen (x : Z) (hx : x ∈ W) (a : Γ(Z, W)) :
    a ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ↔ x ∉ Z.basicOpen a := by
  have h := memD hW (hW.primeIdealOf ⟨x, hx⟩) a
  rw [hW.fromSpec_primeIdealOf] at h
  rw [h, not_not]

theorem specializes_of_forall_basicOpen (x y : Z) (hy : y ∈ W)
    (H : ∀ a : Γ(Z, W), y ∈ Z.basicOpen a → x ∈ Z.basicOpen a) : x ⤳ y := by
  rw [specializes_iff_forall_open]
  intro s hs hys
  obtain ⟨f, hf1, hf2⟩ := hW.exists_basicOpen_le (V := ⟨s, hs⟩) ⟨y, hys⟩ hy
  exact hf1 (H f hf2)

end aff

section geo
variable {Z : SmallScheme₂} (h : NormSt Z)
include h

theorem isLocallyNoetherian_holds : IsLocallyNoetherian Z := h.ln

theorem stDom (x : Z) : IsDomain (Z.presheaf.stalk x) ∧ IsIntegrallyClosed (Z.presheaf.stalk x) := h.st x

theorem openV {U : Z.Opens} {G : Finset Γ(Z, U)} (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (ζ : Z) (hg : ∀ z : Z, z ⤳ ζ → z = ζ)
    (z : Z) (hz : z ∈ U) (hζz : ζ ⤳ z) : ∃ O : Z.Opens, z ∈ O ∧ O ≤ U ∧ ∀ w ∈ O, ζ ⤳ w := by
  classical
  have := isLocallyNoetherian_holds h
  have hzU : z ∈ ⨆ g ∈ G, Z.basicOpen g := by rw [hq.2]; exact hz
  simp only [TopologicalSpace.Opens.mem_iSup] at hzU
  obtain ⟨g, hgG, hzg⟩ := hzU
  have hW : IsAffineOpen (Z.basicOpen g) := hq.1 g hgG
  have hWU : Z.basicOpen g ≤ U := Z.basicOpen_le g
  have : IsNoetherianRing Γ(Z, Z.basicOpen g) := IsLocallyNoetherian.component_noetherian ⟨_, hW⟩
  have hζW : ζ ∈ Z.basicOpen g := hζz.mem_open (Z.basicOpen g).isOpen hzg
  have := (stDom h z).1
  let _ : Algebra Γ(Z, Z.basicOpen g) (Z.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨z, hzg⟩
  have := hW.isLocalization_stalk ⟨z, hzg⟩
  set q := (hW.primeIdealOf ⟨z, hzg⟩).asIdeal with hqdef
  set p := (hW.primeIdealOf ⟨ζ, hζW⟩).asIdeal with hpdef
  set r := RingHom.ker (algebraMap Γ(Z, Z.basicOpen g) (Z.presheaf.stalk z)) with hrdef
  have hr : r.IsPrime := RingHom.ker_isPrime _
  have hrle : ∀ m : Ideal Γ(Z, Z.basicOpen g), m.IsPrime → m ≤ q → r ≤ m := by
    intro m hm hmq a ha
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Z.presheaf.stalk z) a).1 ha
    exact (hm.mem_or_mem (hs ▸ m.zero_mem)).resolve_left (fun h' => s.2 (hmq h'))
  have hpq : p ≤ q := fun a ha => by
    rw [mem_primeIdealOf_iff_notMem_basicOpen hW] at ha ⊢
    exact fun h' => ha (hζz.mem_open (Z.basicOpen a).isOpen h')
  have hrp : r ≤ p := hrle p (hW.primeIdealOf _).2 hpq
  have hpr : p ≤ r := by
    have hy := memD hW ⟨r, hr⟩
    have hyW : hW.fromSpec ⟨r, hr⟩ ∈ Z.basicOpen g := by
      rw [← SetLike.mem_coe, ← hW.range_fromSpec]; exact ⟨_, rfl⟩
    have hsp : hW.fromSpec ⟨r, hr⟩ ⤳ ζ := specializes_of_forall_basicOpen hW _ _ hζW fun a ha => by
      rw [hy]; intro har; exact (mem_primeIdealOf_iff_notMem_basicOpen hW ζ hζW a).1 (hrp har) ha
    have he := hg _ hsp
    intro a ha
    rw [mem_primeIdealOf_iff_notMem_basicOpen hW] at ha
    by_contra har
    have h2 := (hy a).2 har
    rw [he] at h2
    exact ha h2
  have hmin : ∀ m ∈ minimalPrimes Γ(Z, Z.basicOpen g), m ≠ r → ¬ m ≤ q := by
    intro m hm hne hmq
    have h1 := hrle m hm.1.1 hmq
    exact hne (le_antisymm (hm.2 ⟨hr, bot_le⟩ h1) h1)
  let S := (minimalPrimes.finite_of_isNoetherianRing Γ(Z, Z.basicOpen g)).toFinset.filter (· ≠ r)
  have hJ : ¬ S.inf id ≤ q := by
    rw [Ideal.IsPrime.inf_le' (hW.primeIdealOf _).2]
    rintro ⟨m, hm, hmq⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
    exact hmin m hm.1 hm.2 hmq
  obtain ⟨t, htJ, htq⟩ := Set.not_subset.1 hJ
  refine ⟨Z.basicOpen t, ?_, (Z.basicOpen_le t).trans hWU, fun w hw => ?_⟩
  · by_contra hc
    exact htq ((mem_primeIdealOf_iff_notMem_basicOpen hW z hzg t).2 hc)
  · have hwW : w ∈ Z.basicOpen g := Z.basicOpen_le t hw
    obtain ⟨m, hm, hmw⟩ := Ideal.exists_minimalPrimes_le (I := ⊥)
      (J := (hW.primeIdealOf ⟨w, hwW⟩).asIdeal) bot_le
    have hmr : m = r := by
      by_contra hne
      have : t ∈ m := Finset.inf_le (f := id)
        (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hm, hne⟩) htJ
      exact (mem_primeIdealOf_iff_notMem_basicOpen hW w hwW t).1 (hmw this) hw
    exact specializes_of_forall_basicOpen hW ζ w hwW fun a ha => by
      by_contra hc
      exact (mem_primeIdealOf_iff_notMem_basicOpen hW w hwW a).1 (hmw (hmr ▸ hpr ((mem_primeIdealOf_iff_notMem_basicOpen hW ζ hζW a).2 hc))) ha

end geo

section main
variable {Z : SmallScheme₂} (h : NormSt Z)
include h

theorem germ_zero {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (ζ : Z) (hζ : ζ ∈ U)
    (hV : ∀ w ∈ V, ζ ⤳ w) (c : Γ(Z, U)) (w : Z) (hw : w ∈ V) :
    Z.presheaf.germ U w (hVU hw) c = 0 ↔ (Z.evaluation U ζ hζ).hom c = 0 := by
  have evz : (Z.evaluation U ζ hζ).hom c = 0 ↔ ζ ∉ Z.basicOpen c :=
    Z.evaluation_eq_zero_iff_notMem_basicOpen ζ hζ c
  rw [evz]
  constructor
  · intro h0
    obtain ⟨O, hwO, iU, iV, he⟩ := Z.presheaf.germ_eq w (hVU hw) (hVU hw) c 0 (by rw [h0, map_zero])
    have hζO : ζ ∈ O := (hV w hw).mem_open O.isOpen hwO
    rw [Scheme.mem_basicOpen _ _ _ hζ]
    have h1 : Z.presheaf.germ U ζ hζ c = 0 := by
      rw [← Z.presheaf.germ_res_apply iU ζ hζO, he, map_zero, map_zero]
    have := (stDom h ζ).1
    rw [h1]; exact not_isUnit_zero
  · intro h0
    have : IsReduced Z := by
      have : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x => by
        have := (stDom h x).1; infer_instance
      exact isReduced_of_isReduced_stalk Z
    have hb : Z.basicOpen (Z.presheaf.map (homOfLE hVU).op c) = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hvV : v ∈ V := Z.basicOpen_le _ hv
      have hζ' := (hV v hvV).mem_open (Z.basicOpen _).isOpen hv
      rw [Scheme.basicOpen_res] at hζ'
      exact absurd hζ'.2 h0
    rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at hb
    rw [← Z.presheaf.germ_res_apply (homOfLE hVU) w hw, hb, map_zero]

end main

section loc
variable {Z : SmallScheme₂}

theorem locSec {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (a b : Γ(Z, U)) (w : Z) (hw : w ∈ V)
    (y : Z.presheaf.stalk w) (hy : y * Z.presheaf.germ U w (hVU hw) b = Z.presheaf.germ U w (hVU hw) a) :
    ∃ (W : Z.Opens) (hWV : W ≤ V) (_ : w ∈ W) (s : Γ(Z, W)), ∀ v (hv : v ∈ W),
      Z.presheaf.germ W v hv s * Z.presheaf.germ U v (hVU (hWV hv)) b =
        Z.presheaf.germ U v (hVU (hWV hv)) a := by
  obtain ⟨W₁, hw₁, s₁, hs₁⟩ := Z.presheaf.exists_germ_eq y
  have hw₂ : w ∈ W₁ ⊓ V := ⟨hw₁, hw⟩
  let i₁ : W₁ ⊓ V ⟶ W₁ := homOfLE inf_le_left
  let iU : W₁ ⊓ V ⟶ U := homOfLE (inf_le_right.trans hVU)
  have hg : Z.presheaf.germ (W₁ ⊓ V) w hw₂ (Z.presheaf.map i₁.op s₁ * Z.presheaf.map iU.op b) =
      Z.presheaf.germ (W₁ ⊓ V) w hw₂ (Z.presheaf.map iU.op a) := by
    rw [map_mul, Z.presheaf.germ_res_apply, Z.presheaf.germ_res_apply, Z.presheaf.germ_res_apply, hs₁, hy]
  obtain ⟨W₃, hw₃, j₁, j₂, he⟩ := Z.presheaf.germ_eq w hw₂ hw₂ _ _ hg
  refine ⟨W₃, j₁.le.trans inf_le_right, hw₃, Z.presheaf.map (j₁ ≫ i₁).op s₁, fun v hv => ?_⟩
  have := congrArg (Z.presheaf.germ W₃ v hv) he
  simp only [map_mul, TopCat.Presheaf.germ_res_apply] at this ⊢
  exact this

end loc

section main2
variable {Z : SmallScheme₂} (h : NormSt Z)
include h

theorem stalkInt {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (ζ : Z) (hζ : ζ ∈ U)
    (hV : ∀ w ∈ V, ζ ⤳ w) (a b : Γ(Z, U))
    (hbb : Ideal.Quotient.mk (RingHom.ker (Z.evaluation U ζ hζ).hom) b ∈ nonZeroDivisors _)
    (hx : IsIntegral (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom)
      (IsLocalization.mk' (FractionRing (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom))
        (Ideal.Quotient.mk _ a) (⟨_, hbb⟩ : nonZeroDivisors _)))
    (w : Z) (hw : w ∈ V) :
    ∃ y : Z.presheaf.stalk w, y * Z.presheaf.germ U w (hVU hw) b = Z.presheaf.germ U w (hVU hw) a := by
  set P := RingHom.ker (Z.evaluation U ζ hζ).hom with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hd, hic⟩ := stDom h w
  have gz := fun c => germ_zero h V hVU ζ hζ hV c w hw
  let φ : Γ(Z, U) ⧸ P →+* Z.presheaf.stalk w :=
    Ideal.Quotient.lift P (Z.presheaf.germ U w (hVU hw)).hom (fun c hc => (gz c).2 (RingHom.mem_ker.1 hc))
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((gz c).1 hu))
  let F := FractionRing (Z.presheaf.stalk w)
  have hinj : Function.Injective ((algebraMap (Z.presheaf.stalk w) F).comp φ) :=
    (IsFractionRing.injective _ F).comp hφ
  have hunit : ∀ u : nonZeroDivisors (Γ(Z, U) ⧸ P),
      IsUnit (((algebraMap (Z.presheaf.stalk w) F).comp φ) u) := fun u =>
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero u.2))
  let ψ : FractionRing (Γ(Z, U) ⧸ P) →+* F := IsLocalization.lift hunit
  have hψ : (algebraMap (Z.presheaf.stalk w) F).comp φ =
      ψ.comp (algebraMap (Γ(Z, U) ⧸ P) (FractionRing (Γ(Z, U) ⧸ P))) :=
    (IsLocalization.lift_comp hunit).symm
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).1 hic (hx.map_of_comp_eq φ ψ hψ)
  refine ⟨y, IsFractionRing.injective _ F ?_⟩
  have e1 : ∀ c, ψ (algebraMap _ _ (Ideal.Quotient.mk P c)) =
      algebraMap _ F (Z.presheaf.germ U w (hVU hw) c) := fun c => (RingHom.congr_fun hψ _).symm
  have hs := congrArg ψ (IsLocalization.mk'_spec (FractionRing (Γ(Z, U) ⧸ P)) (Ideal.Quotient.mk P a)
    (⟨_, hbb⟩ : nonZeroDivisors _))
  rw [map_mul, e1, e1] at hs
  rw [map_mul, hy]
  exact hs

end main2

section fin
variable {Z : SmallScheme₂} (h : NormSt Z)
include h

theorem isIntegrallyClosed_quotient_ker_evaluation {U : Z.Opens} {G : Finset Γ(Z, U)} (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (_hN : IsNoetherianRing Γ(Z, U)) (ζ : Z)
    (hζ : ζ ∈ U) (hg : ∀ z : Z, z ⤳ ζ → z = ζ) :
    IsIntegrallyClosed (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom) := by
  classical
  set P := RingHom.ker (Z.evaluation U ζ hζ).hom with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  let V : Z.Opens := ⟨{w | w ∈ U ∧ ζ ⤳ w}, isOpen_iff_forall_mem_open.2 fun w hw => by
      obtain ⟨O, hwO, hOU, hO⟩ := openV h hq ζ hg w hw.1 hw.2
      exact ⟨O, fun v hv => ⟨hOU hv, hO v hv⟩, O.isOpen, hwO⟩⟩
  have hVU : V ≤ U := fun w hw => hw.1
  have hVs : ∀ w ∈ V, ζ ⤳ w := fun w hw => hw.2
  let V' : Z.Opens := U ⊓ ⟨(closure {ζ})ᶜ, isClosed_closure.isOpen_compl⟩
  have hV'U : V' ≤ U := inf_le_left
  have hV's : ∀ w ∈ V', ¬ ζ ⤳ w := fun w hw hs =>
    (TopologicalSpace.Opens.mem_inf.1 hw).2 (specializes_iff_mem_closure.1 hs)
  rw [isIntegrallyClosed_iff (FractionRing (Γ(Z, U) ⧸ P))]
  intro x hx
  obtain ⟨⟨ab, ⟨bb, hbb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Γ(Z, U) ⧸ P)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bb
  have hbP : (Z.evaluation U ζ hζ).hom b ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hbb (Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 h0))
  have loc : ∀ w (hw : w ∈ V), ∃ (W : Z.Opens) (hWV : W ≤ V) (_ : w ∈ W) (s : Γ(Z, W)), ∀ v (hv : v ∈ W),
      Z.presheaf.germ W v hv s * Z.presheaf.germ U v (hVU (hWV hv)) b =
        Z.presheaf.germ U v (hVU (hWV hv)) a := fun w hw => by
    obtain ⟨y, hy⟩ := stalkInt h V hVU ζ hζ hVs a b hbb hx w hw
    exact locSec V hVU a b w hw y hy
  choose Wf hWV hwW sf hsf using loc
  let Wi : Option V → Z.Opens := fun i => i.elim V' (fun w => Wf w.1 w.2)
  let Si : ∀ i, Γ(Z, Wi i) := fun i => Option.rec (motive := fun i => Γ(Z, Wi i)) 0 (fun w => sf w.1 w.2) i
  have hWU : ∀ i, Wi i ≤ U := fun i => match i with
    | none => hV'U
    | some w => (hWV w.1 w.2).trans hVU
  let Gd : ∀ v : Z, v ∈ U → Z.presheaf.stalk v → Prop := fun v hv y =>
    (ζ ⤳ v → y * Z.presheaf.germ U v hv b = Z.presheaf.germ U v hv a) ∧ (¬ ζ ⤳ v → y = 0)
  have uniq : ∀ v (hv : v ∈ U) y₁ y₂, Gd v hv y₁ → Gd v hv y₂ → y₁ = y₂ := by
    intro v hv y₁ y₂ h₁ h₂
    by_cases hs : ζ ⤳ v
    · have hvV : v ∈ V := ⟨hv, hs⟩
      have := (stDom h v).1
      have hb0 : Z.presheaf.germ U v hv b ≠ 0 := fun h0 =>
        hbP ((germ_zero h V hVU ζ hζ hVs b v hvV).1 h0)
      exact mul_right_cancel₀ hb0 ((h₁.1 hs).trans (h₂.1 hs).symm)
    · rw [h₁.2 hs, h₂.2 hs]
  have good : ∀ i v (hv : v ∈ Wi i), Gd v (hWU i hv) (Z.presheaf.germ (Wi i) v hv (Si i)) := by
    intro i v hv
    cases i with
    | none => exact ⟨fun hs => absurd hs (hV's v hv), fun _ => map_zero _⟩
    | some w => exact ⟨fun _ => hsf w.1 w.2 v hv, fun hs => absurd (hWV w.1 w.2 hv).2 hs⟩
  have hcompat : TopCat.Presheaf.IsCompatible Z.sheaf.1 Wi Si := by
    intro i j
    apply TopCat.Presheaf.section_ext Z.sheaf
    intro v hv
    have hv' := TopologicalSpace.Opens.mem_inf.1 hv
    have e1 := uniq v (hWU i hv'.1) _ _ (good i v hv'.1) (good j v hv'.2)
    exact (Z.presheaf.germ_res_apply _ v hv _).trans (e1.trans (Z.presheaf.germ_res_apply _ v hv _).symm)
  have hcover : U ≤ iSup Wi := by
    intro z hz
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hs : ζ ⤳ z
    · exact ⟨some ⟨z, hz, hs⟩, hwW z ⟨hz, hs⟩⟩
    · exact ⟨none, TopologicalSpace.Opens.mem_inf.2 ⟨hz, fun hc => hs (specializes_iff_mem_closure.2 hc)⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Γ(Z, U), ∀ i, Z.presheaf.map (homOfLE (hWU i)).op s = Si i := by
    obtain ⟨s, hs, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' Z.sheaf Wi U (fun i => homOfLE (hWU i)) hcover Si hcompat
    exact ⟨s, hs⟩
  have hζV : ζ ∈ V := ⟨hζ, specializes_rfl⟩
  have hgζ := good (some ⟨ζ, hζV⟩) ζ (hwW ζ hζV)
  have e2 : Z.presheaf.germ (Wi (some ⟨ζ, hζV⟩)) ζ (hwW ζ hζV) (Si (some ⟨ζ, hζV⟩)) =
      Z.presheaf.germ U ζ hζ s := by
    rw [← hs (some ⟨ζ, hζV⟩)]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hgs := hgζ.1 specializes_rfl
  rw [e2] at hgs
  refine ⟨Ideal.Quotient.mk P s, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
  have hq' : Ideal.Quotient.mk P s * Ideal.Quotient.mk P b = Ideal.Quotient.mk P a := by
    rw [← map_mul, Ideal.Quotient.eq, RingHom.mem_ker]
    change (Z.residue ζ).hom (Z.presheaf.germ U ζ hζ (s * b - a)) = 0
    rw [map_sub, map_mul, hgs, sub_self, map_zero]
  exact (map_mul _ _ _).symm.trans (congrArg _ hq')

end fin

end GenericPointSections
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace GenericPointSections

structure CoverFinitenessProperties {Y Z : SmallScheme₂} (π : Y ⟶ Z) : Prop where
  qc : QuasiCompact π
  gz : GeneralizingMap π
  red : IsReduced Y
  ln : IsLocallyNoetherian Y
  fin : ∀ η : Y, (π.residueFieldMap η).hom.Finite
  sep : ∀ (η : Y) (x : Y.residueField η), ∃ p : Polynomial (Z.residueField (π η)), p.Separable ∧
    p.eval₂ (π.residueFieldMap η).hom x = 0

theorem affineOpen_covered_by_basicOpen_one {Z : SmallScheme₂} {U : Z.Opens} (hU : IsAffineOpen U) : UniformisedCompactification.IsAffineBasicOpenCover U {1} := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hg, Scheme.basicOpen_of_isUnit _ isUnit_one]; exact hU
  · simp [Scheme.basicOpen_of_isUnit _ isUnit_one]

section geo
variable {Z Y : SmallScheme₂} {π : Y ⟶ Z} (hc : CoverFinitenessProperties π) {U : Z.Opens} (hU : IsAffineOpen U)
open IntegralClosureFiniteCriterion (evU aff_sep aff_gen)

include hc hU in
theorem cptU : IsCompact (π ⁻¹ᵁ U : Set Y) := by
  haveI := hc.qc
  exact QuasiCompact.isCompact_preimage (f := π) _ U.isOpen hU.isCompact

include hc hU in
theorem gens :
    ∃ (n : ℕ) (η : Fin n → Y) (hη : ∀ j, η j ∈ π ⁻¹ᵁ U), (∀ j, ∀ x : Y, x ⤳ η j → x = η j) ∧
      ∀ y : Γ(Y, π ⁻¹ᵁ U), (∀ j, evU π U (η j) (hη j) y = 0) → y = 0 := by
  classical
  haveI := hc.red
  haveI := hc.ln
  let ι := {V : Y.Opens // IsAffineOpen V ∧ V ≤ π ⁻¹ᵁ U}
  obtain ⟨t, ht⟩ := (cptU hc hU).elim_finite_subcover (fun i : ι => (i.1 : Set Y)) (fun i => i.1.isOpen)
    (by
      intro x hx
      obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := π ⁻¹ᵁ U) hx
      exact Set.mem_iUnion.2 ⟨⟨V, hV, hVW⟩, hxV⟩)
  let S : Set Y := ⋃ i ∈ t, (fun p : PrimeSpectrum Γ(Y, i.1) => i.2.1.fromSpec p) ''
    {p | p.asIdeal ∈ minimalPrimes Γ(Y, i.1)}
  have hSf : S.Finite := Set.Finite.biUnion t.finite_toSet fun i _ => Set.Finite.image _ (by
    haveI := IsLocallyNoetherian.component_noetherian ⟨i.1, i.2.1⟩
    exact (minimalPrimes.finite_of_isNoetherianRing _).preimage (fun a _ b _ e => PrimeSpectrum.ext e))
  have hS : ∀ x ∈ S, ∃ i ∈ t, ∃ p : PrimeSpectrum Γ(Y, i.1), p.asIdeal ∈ minimalPrimes Γ(Y, i.1) ∧
      i.2.1.fromSpec p = x := by
    intro x hx
    simp only [S, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at hx
    obtain ⟨i, hi, p, hp, rfl⟩ := hx
    exact ⟨i, hi, p, hp, rfl⟩
  have hSW : ∀ x ∈ S, x ∈ π ⁻¹ᵁ U := by
    intro x hx
    obtain ⟨i, -, p, -, rfl⟩ := hS x hx
    exact i.2.2 (show i.2.1.fromSpec p ∈ (i.1 : Set Y) from i.2.1.range_fromSpec ▸ ⟨p, rfl⟩)
  have hSg : ∀ x ∈ S, ∀ z : Y, z ⤳ x → z = x := by
    intro x hx z hz
    obtain ⟨i, -, p, hp, rfl⟩ := hS x hx
    exact aff_gen i.2.1 p hp z hz
  have hsep : ∀ y : Γ(Y, π ⁻¹ᵁ U), (∀ x ∈ S, x ∉ Y.basicOpen y) → y = 0 := by
    intro y hy
    refine (basicOpen_eq_bot_iff y).1 (eq_bot_iff.2 fun z hz => ?_)
    have hzW : z ∈ (π ⁻¹ᵁ U : Set Y) := Y.basicOpen_le y hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (ht hzW)
    have hres : Y.presheaf.map (homOfLE i.2.2).op y = 0 := aff_sep i.2.1 _ fun p hp hmem => by
      rw [Scheme.basicOpen_res] at hmem
      exact hy _ (Set.mem_iUnion₂.2 ⟨i, hi, ⟨p, hp, rfl⟩⟩) hmem.2
    have hz' : z ∈ Y.basicOpen (Y.presheaf.map (homOfLE i.2.2).op y) := by
      rw [Scheme.basicOpen_res]; exact ⟨hzi, hz⟩
    rw [hres, Scheme.basicOpen_zero] at hz'
    exact hz'
  let l := hSf.toFinset.toList
  have hl : ∀ x, x ∈ l ↔ x ∈ S := fun x => by simp [l]
  refine ⟨l.length, fun j => l.get j, fun j => hSW _ ((hl _).1 (l.get_mem j)), fun j z hz =>
    hSg _ ((hl _).1 (l.get_mem j)) z hz, fun y hy => hsep y fun x hx hxb => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((hl x).2 hx)
  exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ y).1 (hy j) hxb


theorem ker_eq (η : Y) (hη : η ∈ π ⁻¹ᵁ U) :
    RingHom.ker ((evU π U η hη).comp (π.app U).hom) = RingHom.ker (Z.evaluation U (π η) hη).hom := by
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  have e := Scheme.evaluation_naturality_apply π η (show π η ∈ U from hη) a
  rw [show (Y.evaluation (π ⁻¹ᵁ U) η hη).hom ((π.app U).hom a) = _ from e.symm]
  exact map_eq_zero_iff _ (π.residueFieldMap η).hom.injective

include hc in
theorem gen_img (η : Y) (hg : ∀ x : Y, x ⤳ η → x = η) : ∀ z : Z, z ⤳ π η → z = π η := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hc.gz hz
  rw [hg x hx]

include hc hU in
theorem norm (hZ : NormSt Z) (hN : IsNoetherianRing Γ(Z, U)) (η : Y) (hη : η ∈ π ⁻¹ᵁ U)
    (hg : ∀ x : Y, x ⤳ η → x = η) :
    IsIntegrallyClosed (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)) := by
  rw [ker_eq]
  exact isIntegrallyClosed_quotient_ker_evaluation hZ (affineOpen_covered_by_basicOpen_one hU) hN (π η) hη (gen_img hc η hg)

include hc hU in
theorem residueField_finite_separable_at_generic_point (η : Y)
    (hη : η ∈ π ⁻¹ᵁ U) (hg : ∀ x : Y, x ⤳ η → x = η) :
    haveI := RingHom.ker_isPrime ((evU π U η hη).comp (π.app U).hom)
    letI := (IsFractionRing.lift (K := FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
      (RingHom.kerLift_injective ((evU π U η hη).comp (π.app U).hom))).toAlgebra
    FiniteDimensional (FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
        (Y.residueField η) ∧
      Algebra.IsSeparable (FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
        (Y.residueField η) := by
  have hf : (evU π U η hη).comp (π.app U).hom =
      (π.residueFieldMap η).hom.comp (Z.evaluation U (π η) hη).hom :=
    RingHom.ext fun a => (Scheme.evaluation_naturality_apply π η (show π η ∈ U from hη) a).symm
  rw [hf]
  obtain ⟨h1, h2⟩ := And.intro (hc.fin η) (hc.sep η)
  exact IntegralClosureFiniteCriterion.fd_sep _ _ h1 h2 (GenericPointResidueFinite.fracAff hU (π η) hη)

include hc hU in
theorem integralClosure_finite_of_noetherian (hZ : NormSt Z) (hN : IsNoetherianRing Γ(Z, U)) : (toIntegralClosure₂ (π.app U).hom).Finite := by
  obtain ⟨n, η, hη, hg, hsep⟩ := gens hc hU
  exact IntegralClosureFiniteCriterion.assemble (π.app U).hom hN n (fun j => Y.residueField (η j)) (fun j => evU π U (η j) (hη j))
    hsep (fun j => norm hc hU hZ hN (η j) (hη j) (hg j)) (fun j => residueField_finite_separable_at_generic_point hc hU (η j) (hη j) (hg j))

end geo
end GenericPointSections
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace UnitaryCusps
namespace GenericPointSections
open EtaleCohomologyTheory (SmallScheme₂)

theorem etFin {Z Y : SmallScheme₂} (π : Y ⟶ Z) [Etale π] (η : Y) : (π.residueFieldMap η).hom.Finite := by
  algebraize [(π.stalkMap η).hom]
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η)) :=
    inferInstanceAs <| IsLocalHom (π.stalkMap η).hom
  have : Algebra.EssFiniteType (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap π η
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap π η
  have hfin : Module.Finite (IsLocalRing.ResidueField (Z.presheaf.stalk (π η)))
      (IsLocalRing.ResidueField (Y.presheaf.stalk η)) := inferInstance
  have h2 := RingHom.finite_algebraMap.mpr hfin
  have heq : (π.residueFieldMap η).hom = algebraMap (IsLocalRing.ResidueField (Z.presheaf.stalk (π η)))
      (IsLocalRing.ResidueField (Y.presheaf.stalk η)) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  rw [heq]
  exact h2

theorem etSep {Z Y : SmallScheme₂} (π : Y ⟶ Z) [Etale π] (η : Y) (x : Y.residueField η) :
    ∃ p : Polynomial (Z.residueField (π η)), p.Separable ∧ p.eval₂ (π.residueFieldMap η).hom x = 0 := by
  letI : Algebra (Z.residueField (π η)) (Y.residueField η) := (π.residueFieldMap η).hom.toAlgebra
  haveI : Algebra.IsSeparable (Z.residueField (π η)) (Y.residueField η) := inferInstance
  exact ⟨minpoly _ x, Algebra.IsSeparable.isSeparable _ x, minpoly.aeval _ x⟩

theorem resSurj {X Y : SmallScheme₂} (g : X ⟶ Y) [SurjectiveOnStalks g] (x : X) :
    Function.Surjective (g.residueFieldMap x).hom := by
  intro y
  obtain ⟨y, rfl⟩ := X.residue_surjective x y
  obtain ⟨z, rfl⟩ := g.stalkMap_surjective x y
  exact ⟨Y.residue (g x) z, by
    rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply]⟩

end GenericPointSections

namespace NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

theorem nFin : NormalisationInCoverFinite := by
  intro k _ w X S₀ S f f₀ j₀ c _ _ hf _ hpb hc
  obtain ⟨hcf, hce⟩ := hc
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  haveI : Smooth f₀ := MorphismProperty.of_isPullback hpb hf
  have hZ : GenericPointSections.NormSt X := ⟨LocallyOfFiniteType.isLocallyNoetherian f,
    fun x => Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing (LocalizedIntegers w) f x⟩
  have hpre : IsPreimmersion (spectrumMap₂ (LocalizedIntegers.toK w)) :=
    IsPreimmersion.of_isLocalization (R := LocalizedIntegers w) (S := k) (nonZeroDivisors (LocalizedIntegers w))
  have hfl : Flat (spectrumMap₂ (LocalizedIntegers.toK w)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat k (nonZeroDivisors (LocalizedIntegers w)))
  haveI : IsPreimmersion j₀ := MorphismProperty.of_isPullback hpb.flip hpre
  haveI : Flat j₀ := MorphismProperty.of_isPullback hpb.flip hfl
  have hcv : GenericPointSections.CoverFinitenessProperties (c ≫ j₀) := {
    qc := inferInstance
    gz := Flat.generalizingMap (c ≫ j₀)
    red := isReduced_of_smooth_of_field (c ≫ f₀)
    ln := LocallyOfFiniteType.isLocallyNoetherian (c ≫ f₀)
    fin := fun η => by
      rw [Scheme.residueFieldMap_comp]
      exact (GenericPointSections.etFin c η).comp (RingHom.Finite.of_surjective _ (GenericPointSections.resSurj j₀ (c η)))
    sep := fun η x => by
      rw [Scheme.residueFieldMap_comp]
      show ∃ p : Polynomial (X.residueField (j₀ (c η))), p.Separable ∧
        p.eval₂ ((c.residueFieldMap η).hom.comp (j₀.residueFieldMap (c η)).hom) x = 0
      obtain ⟨p, hp, hpx⟩ := GenericPointSections.etSep c η x
      let σ := (j₀.residueFieldMap (c η)).hom
      let e := RingEquiv.ofBijective σ ⟨σ.injective, GenericPointSections.resSurj j₀ (c η)⟩
      refine ⟨p.map e.symm.toRingHom, hp.map, ?_⟩
      rw [Polynomial.eval₂_map]
      convert hpx using 2
      refine RingHom.ext fun y => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      congr 1
      exact e.apply_symm_apply y }
  refine RelativeNormalisationCover.fin_from (c ≫ j₀) (fun U : X.affineOpens => U.1) (fun U => U.2) ?_ fun U => ?_
  · exact iSup_affineOpens_eq_top X
  · haveI := hZ.ln
    exact GenericPointSections.integralClosure_finite_of_noetherian hcv U.2 hZ (IsLocallyNoetherian.component_noetherian U)
end NormalisationTower
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
namespace LocalBijectionIso
open UnitaryCusps.RelativeNormalisationCover
variable {Xb Y : Scheme.{0}} (f : Y ⟶ Xb) [QuasiCompact f] [QuasiSeparated f]
set_option backward.isDefEq.respectTransparency false in
lemma iso_from {M : Type} (Ub : M → Xb.Opens) (ha : ∀ i, IsAffineOpen (Ub i)) (hs : ⨆ i, Ub i = ⊤)
    (hf : ∀ i, Function.Bijective (toIntegralClosure₂ (f.app (Ub i)).hom)) : IsIso f.fromNormalization := by
  suffices H : MorphismProperty.isomorphisms Scheme f.fromNormalization from H
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hs]
  intro i
  let U : Xb.affineOpens := ⟨Ub i, ha i⟩
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ U.1).ι (f.normalizationOpenCover.f U)
      (by simpa using congr($(f.fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms Scheme) e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.isomorphisms Scheme) _ U.2.isoSpec.hom]
  letI := (f.app (Ub i)).hom.toAlgebra
  have hb : Function.Bijective (f.normalizationDiagramMap.app (.op U.1)).hom := by
    have e1 : (f.normalizationDiagramMap.app (.op U.1)).hom = (eqv (f.app (Ub i)).hom).symm.toRingHom.comp
      (toIntegralClosure₂ (f.app (Ub i)).hom) := rfl
    rw [e1]
    exact (eqv _).symm.bijective.comp (hf i)
  haveI : IsIso (f.normalizationDiagramMap.app (.op U.1)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have hI : MorphismProperty.isomorphisms Scheme (Spec.map (f.normalizationDiagramMap.app (.op U.1))) :=
    (inferInstance : IsIso _)
  convert! hI
  rw [← cancel_mono U.2.fromSpec]
  rw [Category.assoc, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, morphismRestrict_ι,
    ← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac, Scheme.Hom.ι_fromNormalization, IsAffineOpen.isoSpec_inv_ι]

lemma bij_loc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ρ : A →+* C) (ψ : C ≃+* B)
    (hφ : φ = ψ.toRingHom.comp ρ) (t : A) (hl : letI := ρ.toAlgebra; IsLocalization.Away t C)
    (htf : ∀ x : A, t * x = 0 → x = 0) (hred : IsReduced (A ⧸ Ideal.span {t})) :
    Function.Bijective (toIntegralClosure₂ φ) := by
  letI := ρ.toAlgebra
  have inj : Function.Injective ρ := IsLocalization.injective C (M := Submonoid.powers t) (by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff.2 ⟨fun z hz => EichlerShimuraIwahori.IntegralClosureLocalization.pow_cancel htf n z (by simpa [mul_comm] using hz),
      fun z hz => EichlerShimuraIwahori.IntegralClosureLocalization.pow_cancel htf n z (by simpa [mul_comm] using hz)⟩)
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · have h' : φ a = φ b := congrArg Subtype.val h
    rw [hφ] at h'
    exact inj (ψ.injective h')
  · obtain ⟨p, hp, hpy⟩ := y.2
    have hx : IsIntegral A (ψ.symm y.1) := by
      refine ⟨p, hp, ?_⟩
      have e1 : ψ.symm.toRingHom.comp φ = algebraMap A C := by
        rw [hφ]; ext a; simp [RingHom.algebraMap_toAlgebra]
      have e2 := Polynomial.hom_eval₂ p φ ψ.symm.toRingHom y.1
      rw [e1] at e2
      have e3 : ψ.symm.toRingHom (Polynomial.eval₂ φ y.1 p) = 0 := by
        change ψ.symm _ = 0
        rw [show Polynomial.eval₂ φ y.1 p = 0 from hpy, map_zero]
      exact e2.symm.trans e3
    obtain ⟨r, hr⟩ := EichlerShimuraIwahori.IntegralClosureLocalization.exists_algebraMap_eq_of_isIntegral_away_of_reduced t htf hred _ hx
    refine ⟨r, Subtype.ext ?_⟩
    change φ r = y.1
    have e4 : φ r = ψ (algebraMap A C r) := by rw [hφ]; rfl
    rw [e4, hr, RingEquiv.apply_symm_apply]

section geo
open CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}

lemma rangeK [IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w))] (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) :
    (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange = (Sp (LocalizedIntegers w)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ) := by
  letI := EichlerShimuraIwahori.DominantMapLocalisationInjective.localRingFractionAlgebra w
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.away w ϖ hϖ
  rw [basicOpen_eq_of_affine]
  exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range k ϖ)

variable {X S₀ : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} {f₀ : S₀ ⟶ Sp k} {j₀ : S₀ ⟶ X}

lemma isOpenImmersion_genericFibre (hpb : IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w))) : IsOpenImmersion j₀ := by
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.isOpenImmersion_genericPoint w
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance

lemma range_j [IsOpenImmersion j₀] (hpb : IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w))) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) :
    j₀.opensRange = X.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ)) := by
  haveI := EichlerShimuraIwahori.DominantMapLocalisationInjective.isOpenImmersion_genericPoint w
  have e1 : j₀.opensRange = (pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w))).opensRange := by
    have h := Scheme.Hom.opensRange_comp_of_isIso hpb.isoPullback.hom (pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w)))
    simp only [hpb.isoPullback_hom_fst] at h
    exact h
  rw [e1, Scheme.Hom.opensRange_pullbackFst, ← Scheme.preimage_basicOpen_top, rangeK ϖ hϖ]

end geo

section loc
open CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}
variable {X S₀ : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} {f₀ : S₀ ⟶ Sp k} {j₀ : S₀ ⟶ X}

set_option backward.isDefEq.respectTransparency false in
lemma bij_U (hpb : IsPullback j₀ f₀ f (spectrumMap₂ (LocalizedIntegers.toK w))) (hs : Smooth f) (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (toIntegralClosure₂ (j₀.app U).hom) := by
  haveI := isOpenImmersion_genericFibre hpb
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  set r := f.appTop ((Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv ϖ) with hr
  set t : Γ(X, U) := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r with ht
  have hW : X.basicOpen t = j₀ ''ᵁ (j₀ ⁻¹ᵁ U) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, range_j hpb ϖ hϖ, ht, Scheme.basicOpen_res, inf_comm]
  let s : LocalizedIntegers w →+* Γ(X, U) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv.hom)
  have hsm : s.Smooth := by
    have h1 := HasRingHomProperty.appLE @Smooth f hs ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).inv.hom.Smooth :=
      RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (CommRingCat.of (LocalizedIntegers w))).symm.commRingCatIsoToRingEquiv.bijective
    have h3 := RingHom.Smooth.comp h2 h1
    exact h3
  letI := s.toAlgebra
  haveI : Algebra.Smooth (LocalizedIntegers w) Γ(X, U) := hsm
  have hst : algebraMap (LocalizedIntegers w) Γ(X, U) ϖ = t := rfl
  have htf : ∀ x : Γ(X, U), t * x = 0 → x = 0 := by
    rw [← hst]; exact EichlerShimuraIwahori.ReducedFibreVanishing.torsion_eq_zero_of_algebraMap_mul_eq_zero ϖ hϖ.ne_zero
  have hred : IsReduced (Γ(X, U) ⧸ Ideal.span {t}) := by
    rw [← hst]; exact EichlerShimuraIwahori.ReducedFibreVanishing.redFib ϖ (PrincipalIdealRing.isMaximal_of_irreducible hϖ)
  let ψ : Γ(X, X.basicOpen t) ≃+* Γ(S₀, j₀ ⁻¹ᵁ U) :=
    (X.presheaf.mapIso (eqToIso hW.symm).op ≪≫ j₀.appIso (j₀ ⁻¹ᵁ U)).commRingCatIsoToRingEquiv
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le t)).op
  have e : j₀.app U = ρ ≫ (X.presheaf.mapIso (eqToIso hW.symm).op).hom ≫ (j₀.appIso (j₀ ⁻¹ᵁ U)).hom := by
    rw [← cancel_mono (j₀.appIso (j₀ ⁻¹ᵁ U)).inv, Scheme.Hom.app_appIso_inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapIso_hom, ρ, ← Functor.map_comp]
    rfl
  refine bij_loc _ ρ.hom ψ ?_ t (hU.isLocalization_basicOpen t) htf hred
  rw [e]; rfl
end loc
end LocalBijectionIso
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower

theorem nSelf : NormalisationInGenericFibreSelf := by
  intro k _ w X S₀ f f₀ j₀ _ _ hs _ hpb
  exact UnitaryCusps.LocalBijectionIso.iso_from j₀ (fun U : X.affineOpens => U.1) (fun U => U.2) (iSup_affineOpens_eq_top X)
    (fun U => UnitaryCusps.LocalBijectionIso.bij_U hpb hs U.1 U.2)

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura
namespace SpecMapCompatibility

theorem specMap_comp_specMap₆ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    spectrumMap₂ ψ ≫ spectrumMap₂ φ = spectrumMap₂ (ψ.comp φ) := by
  rw [spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end SpecMapCompatibility

open SpecMapCompatibility in
theorem ptLift : PtLift := by
  intro k _ w v Z f hfl hft z
  haveI : Flat f := hfl
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  have hgen := ((UnitaryShimuraModels.clos_holds (LocalizedIntegers w) k).2 Z (pullback f (spectrumMap₂ (algebraMap (LocalizedIntegers w) k))) f
    (pullback.snd _ _) (pullback.fst _ _) (IsPullback.of_hasPullback _ _)).2.1
  letI alg : Algebra (LocalizedIntegers w) Qb := (LocalizedIntegers.toQ w).toAlgebra
  have hinj : Function.Injective (algebraMap (LocalizedIntegers w) Qb) :=
    (algebraMap k Qb).injective.comp (UnitaryShimuraModels.GenericFibreUniqueness.toK_injective₃ w)
  haveI : FaithfulSMul (LocalizedIntegers w) Qb := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Algebra.IsAlgebraic (LocalizedIntegers w) Qb := by
    have h1 : Algebra.IsAlgebraic ℤ Qb :=
      (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Qb)).2 inferInstance
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := h1.isAlgebraic x
    refine ⟨p.map (Int.castRingHom (LocalizedIntegers w)),
      (Polynomial.map_ne_zero_iff (Int.castRingHom (LocalizedIntegers w)).injective_int).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap (LocalizedIntegers w) Qb).comp (Int.castRingHom (LocalizedIntegers w)) = algebraMap ℤ Qb from RingHom.ext_int _ _,
      ← Polynomial.aeval_def, hpx]
  let e := UnitaryShimuraModels.GenericFibreUniqueness.opE v.P
  let ι : LocalizedIntegers w →+* UnitaryShimuraModels.GenericFibreUniqueness.opV v.P := e.toRingHom.comp v.toO
  have hl0 : IsLocalHom v.toO := by unfold UnitarySimilitudeShimura.Over.toO; infer_instance
  haveI hloc : IsLocalHom ι := ⟨fun a ha => by
    have h1 : IsUnit (v.toO a) := by
      have := ha.map e.symm.toRingHom
      simpa [ι] using this
    exact isUnit_of_map_unit v.toO a h1⟩
  have hι : (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P).subtype.comp ι = algebraMap (LocalizedIntegers w) Qb :=
    RingHom.ext fun x => RingHom.congr_fun (UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂ v) x
  let eR : primeResidueField v.P ≃+* ResidueField (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) := ResidueField.mapEquiv e
  have hres1 : (residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P)).comp ι = eR.toRingHom.comp v.toRes := by
    ext a; rfl
  have hres2 : (residue (ClosureValuationRing v.P)).comp e.symm.toRingHom = eR.symm.toRingHom.comp (residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P)) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    change residue (ClosureValuationRing v.P) (e.symm (e b)) = eR.symm (residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) (e b))
    rw [RingEquiv.symm_apply_apply,
      show residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) (e b) = eR (residue (ClosureValuationRing v.P) b) from rfl, RingEquiv.symm_apply_apply]
  let z' : Sp (ResidueField (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P)) ⟶ Z := spectrumMap₂ eR.toRingHom ≫ z.1
  have hz' : z' ≫ f = spectrumMap₂ ((residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P)).comp ι) := by
    rw [Category.assoc, z.2, specMap_comp_specMap₆, hres1]
  obtain ⟨y0, hsp, hg0⟩ := hgen (z'.base (closedPoint _))
  obtain ⟨y, hy1, hy2⟩ := UnitaryShimuraModels.specL_holds (LocalizedIntegers w) Qb (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) ι hι Z f z' hz' ⟨y0, hsp, hg0⟩
  have hy1' : y ≫ f = spectrumMap₂ ι := hy1
  have hy2' : spectrumMap₂ (residue (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P)) ≫ y = z' := hy2
  refine ⟨⟨spectrumMap₂ e.symm.toRingHom ≫ y, ?_⟩, ?_⟩
  · rw [Category.assoc, hy1', specMap_comp_specMap₆]
    congr 2
    ext a
    simp [ι]
  · show spectrumMap₂ (residue (ClosureValuationRing v.P)) ≫ spectrumMap₂ e.symm.toRingHom ≫ y = z.1
    rw [← Category.assoc, specMap_comp_specMap₆, hres2, ← specMap_comp_specMap₆, Category.assoc, hy2', ← Category.assoc, specMap_comp_specMap₆]
    rw [show eR.symm.toRingHom.comp eR.toRingHom = RingHom.id _ from RingHom.ext fun a => eR.symm_apply_apply a,
      spectrumMap₂, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace QuotientEtale

theorem span_top (k Ω A : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (f : A →+* A) (hf : ∀ x : A →ₐ[k] Ω, (x : A →+* Ω).comp f ≠ x) :
    Ideal.span (Set.range fun y => f y - y) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsAlgebraic k (A ⧸ m) := Algebra.IsIntegral.isAlgebraic
  let x : A →ₐ[k] Ω := (IsAlgClosed.lift : (A ⧸ m) →ₐ[k] Ω).comp (Ideal.Quotient.mkₐ k m)
  apply hf x
  ext y
  have hy : f y - y ∈ m := hle (Ideal.subset_span ⟨y, rfl⟩)
  have : Ideal.Quotient.mk m (f y) = Ideal.Quotient.mk m y := Ideal.Quotient.eq.2 hy
  simp only [RingHom.coe_comp, Function.comp_apply, x, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [this]

theorem etale_inv (k Ω A R : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing R] (G : Type) [Group G] (a : G → A →+* A) (one : a 1 = RingHom.id A)
    (mul : ∀ g h, a (g * h) = (a h).comp (a g)) (fin : (Set.range a).Finite) (p : R →+* A)
    (pinj : Function.Injective p) (pinv : ∀ g r, a g (p r) = p r) (prange : ∀ y, (∀ g, a g y = y) → ∃ r, p r = y)
    (free : ∀ g (x : A →ₐ[k] Ω), (x : A →+* Ω).comp (a g) = x → a g = RingHom.id A) : p.Etale := by
  classical
  have inv1 : ∀ g, (a g⁻¹).comp (a g) = RingHom.id A := fun g => by rw [← mul, mul_inv_cancel, one]
  have inv2 : ∀ g, (a g).comp (a g⁻¹) = RingHom.id A := fun g => by rw [← mul, inv_mul_cancel, one]
  let e : G → (A ≃+* A) := fun g => RingEquiv.ofRingHom (a g) (a g⁻¹) (inv2 g) (inv1 g)
  have he : ∀ g x, e g x = a g x := fun _ _ => rfl
  let ρ : G →* (A ≃+* A)ᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op (e g)
      map_one' := by
        apply MulOpposite.unop_injective
        ext x; simp [he, one]
      map_mul' := fun g h => by
        apply MulOpposite.unop_injective
        ext x; simp [he, mul, RingAut.mul_apply] }
  let Δ := ρ.range
  let a' : Δ → A →+* A := fun δ => (δ.1.unop : A →+* A)
  have ha' : ∀ g, a' ⟨ρ g, g, rfl⟩ = a g := fun g => by ext x; rfl
  have : Finite Δ := by
    have : Finite (Set.range a) := fin.to_subtype
    refine Finite.of_injective (β := Set.range a) (fun δ => ⟨a' δ, ?_⟩) ?_
    · obtain ⟨g, hg⟩ := δ.2
      exact ⟨g, by rw [← ha']; congr 1; exact Subtype.ext hg⟩
    · intro δ δ' h
      have h' : a' δ = a' δ' := congrArg Subtype.val h
      apply Subtype.ext; apply MulOpposite.unop_injective
      ext x; exact DFunLike.congr_fun h' x
  have act : UniformisedCompactification.IsAct ⊤ a' := by
    refine ⟨?_, fun δ _ δ' _ => ?_⟩
    · ext x; rfl
    · ext x; rfl
  have hinv : ∀ y, y ∈ UniformisedCompactification.invariantSubring₂ ⊤ a' ↔ ∀ g, a g y = y := fun y => by
    rw [UniformisedCompactification.NormalisationOpenImmersion.mem_invariantSubring₃]
    refine ⟨fun h g => by rw [← ha']; exact h _ trivial, fun h δ _ => ?_⟩
    obtain ⟨g, hg⟩ := δ.2
    have : δ = ⟨ρ g, g, rfl⟩ := Subtype.ext hg.symm
    rw [this, ha']; exact h g
  have hfree : ∀ δ ∈ (⊤ : Subgroup Δ), δ ≠ 1 → Ideal.span (Set.range fun y => a' δ y - y) = ⊤ := by
    intro δ _ hδ
    obtain ⟨g, hg⟩ := δ.2
    have hd : δ = ⟨ρ g, g, rfl⟩ := Subtype.ext hg.symm
    rw [hd, ha']
    apply span_top k Ω A
    intro x hx
    apply hδ
    rw [hd]
    apply Subtype.ext; apply MulOpposite.unop_injective
    ext y
    show a g y = y
    rw [free g x hx]; rfl
  have het := UniformisedCompactification.rFree_holds Δ A ⊤ a' act hfree
  let p' : R →+* UniformisedCompactification.invariantSubring₂ ⊤ a' := p.codRestrict _ fun r => (hinv _).2 fun g => pinv g r
  have hbij : Function.Bijective p' := by
    refine ⟨fun r r' h => pinj (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨r, hr⟩ := prange y ((hinv y).1 y.2)
    exact ⟨r, Subtype.ext hr⟩
  have hp : p = (UniformisedCompactification.invariantSubring₂ ⊤ a').subtype.comp (RingEquiv.ofBijective p' hbij).toRingHom := by ext r; rfl
  rw [hp]
  exact RingHom.Etale.respectsIso.2 _ _ het

end QuotientEtale
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace QuotientEtale
open UnitarySimilitudeShimura

lemma appLE_id {Y : SmallScheme₃} (f : Y ⟶ Y) (W : Y.Opens) (e) (h : f = 𝟙 Y) : f.appLE W W e = 𝟙 _ := by
  subst h
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  show Y.presheaf.map (homOfLE e).op = _
  exact Y.presheaf.map_id _

lemma appLE_mul {Y : SmallScheme₃} (f₁ f₂ f₃ : Y ⟶ Y) (W : Y.Opens) (h : f₃ = f₁ ≫ f₂) (e₁ e₂ e₃) :
    f₃.appLE W W e₃ = f₂.appLE W W e₂ ≫ f₁.appLE W W e₁ := by
  subst h; rw [Scheme.Hom.appLE_comp_appLE]

lemma app_inv {Y Q : SmallScheme₃} (f : Y ⟶ Y) (q q' : Y ⟶ Q) (V : Q.Opens) (h : f ≫ q = q') (e e') :
    q.app V ≫ f.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) e = q'.appLE V (q ⁻¹ᵁ V) e' := by
  subst h; rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

theorem keyR (k Ω : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {Y Q : SmallScheme₃}
    (q : Y ⟶ Q) (G : Type) [Group G] (σ : G → (Y ⟶ Y)) (hA : Act q G σ) (hI : IsQuotientOnSections q σ)
    (V : Q.Opens) (hW : IsAffineOpen (q ⁻¹ᵁ V)) (φ : k →+* Γ(Y, q ⁻¹ᵁ V)) (hft : φ.FiniteType)
    (free : ∀ (x : Γ(Y, q ⁻¹ᵁ V) →+* Ω) a, x.comp φ = algebraMap k Ω →
      Spec.map (CommRingCat.ofHom x) ≫ hW.fromSpec ≫ σ a = Spec.map (CommRingCat.ofHom x) ≫ hW.fromSpec →
      σ a = 𝟙 Y) : (q.app V).hom.Etale := by
  classical
  let _ : Algebra k Γ(Y, q ⁻¹ᵁ V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(Y, q ⁻¹ᵁ V) := hft
  have he : ∀ a : G, q ⁻¹ᵁ V ≤ σ a ⁻¹ᵁ (q ⁻¹ᵁ V) := fun a => by
    rw [← Scheme.Hom.comp_preimage, hA.ovr a]
  let a : Gᵐᵒᵖ → Γ(Y, q ⁻¹ᵁ V) →+* Γ(Y, q ⁻¹ᵁ V) := fun b => ((σ b.unop).appLE _ _ (he b.unop)).hom
  refine etale_inv k Ω Γ(Y, q ⁻¹ᵁ V) Γ(Q, V) Gᵐᵒᵖ a ?_ ?_ ?_ (q.app V).hom (hI.inj V) ?_ ?_ ?_
  · show ((σ 1).appLE _ _ (he 1)).hom = _
    rw [appLE_id _ _ _ hA.one]; rfl
  · intro b c
    show ((σ (c.unop * b.unop)).appLE _ _ (he _)).hom = _
    rw [appLE_mul (σ c.unop) (σ b.unop) _ _ (hA.mul _ _) (he _) (he _)]; rfl
  · refine (hA.fin.image fun f : Y ⟶ Y => if h : q ⁻¹ᵁ V ≤ f ⁻¹ᵁ (q ⁻¹ᵁ V) then (f.appLE _ _ h).hom
      else RingHom.id _).subset ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨σ b.unop, ⟨_, rfl⟩, by simp only [dif_pos (he b.unop)]; rfl⟩
  · intro b r
    have := app_inv (σ b.unop) q q V (hA.ovr b.unop) (he b.unop) le_rfl
    have h2 := congrArg (fun m => m.hom r) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    rw [h2, ← Scheme.Hom.app_eq_appLE]
  · intro y hy
    exact hI.desc V y fun b => hy (MulOpposite.op b)
  · intro b x hx
    have hfix : Spec.map (CommRingCat.ofHom (x : Γ(Y, q ⁻¹ᵁ V) →+* Ω)) ≫ hW.fromSpec ≫ σ b.unop =
        Spec.map (CommRingCat.ofHom (x : Γ(Y, q ⁻¹ᵁ V) →+* Ω)) ≫ hW.fromSpec := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec (σ b.unop) hW hW (he b.unop), ← Category.assoc,
        ← Spec.map_comp]
      congr 2
      ext y
      exact DFunLike.congr_fun hx y
    show ((σ b.unop).appLE _ _ (he _)).hom = _
    rw [appLE_id _ _ _ (free x b.unop (RingHom.ext fun c => x.commutes c) hfix)]; rfl

end QuotientEtale
end UnitaryCusps.NormalisationTower
end
end
