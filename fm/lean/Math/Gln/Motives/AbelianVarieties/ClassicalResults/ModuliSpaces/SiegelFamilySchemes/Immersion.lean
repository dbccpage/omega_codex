import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Filter Topology
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (valueAt Analytic specAlong)
open VersalFamily (sp PP IsCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace UniformisationImmersion

theorem sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    sp g ≫ sp f = sp (g.comp f) := by
  rw [← Spec.map_comp]; rfl

theorem specMap_injective₁₆ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem specMap_surjective {A B : Type} [CommRing A] [CommRing B] (u : Spec (.of B) ⟶ Spec (.of A)) : ∃ f : A →+* B, sp f = u := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective u
  exact ⟨f.hom, rfl⟩

theorem exists_dual {A : Type} [CommRing A] (f : A → ℂ → ℂ) (hf : ∀ᶠ t in 𝓝 0, ∃ e : A →+* ℂ, ∀ a, f a t = e a)
    (hd : ∀ a, DifferentiableAt ℂ (f a) 0) : ∃ δ : A →+* DualNumber ℂ, ∀ a, (δ a).fst = f a 0 ∧ (δ a).snd = deriv (f a) 0 := by
  have h1 : f 1 =ᶠ[𝓝 0] fun _ => 1 := hf.mono fun t ⟨e, he⟩ => by simp only [he, map_one]
  have h0 : f 0 =ᶠ[𝓝 0] fun _ => 0 := hf.mono fun t ⟨e, he⟩ => by simp only [he, map_zero]
  have hm : ∀ a b, f (a * b) =ᶠ[𝓝 0] f a * f b := fun a b => hf.mono fun t ⟨e, he⟩ => by simp only [he, map_mul, Pi.mul_apply]
  have ha : ∀ a b, f (a + b) =ᶠ[𝓝 0] f a + f b := fun a b => hf.mono fun t ⟨e, he⟩ => by simp only [he, map_add, Pi.add_apply]
  refine ⟨{ toFun := fun a => (f a 0, deriv (f a) 0)
            map_one' := TrivSqZeroExt.ext h1.self_of_nhds (h1.deriv_eq.trans (deriv_const _ _))
            map_zero' := TrivSqZeroExt.ext h0.self_of_nhds (h0.deriv_eq.trans (deriv_const _ _))
            map_add' := fun a b => TrivSqZeroExt.ext (ha a b).self_of_nhds ((ha a b).deriv_eq.trans (deriv_add (hd a) (hd b)))
            map_mul' := fun a b => TrivSqZeroExt.ext (hm a b).self_of_nhds
              (((hm a b).deriv_eq.trans (deriv_mul (hd a) (hd b))).trans ?_) }, fun a => ⟨rfl, rfl⟩⟩
  exact add_comm _ _

variable {G : Scheme.{0}}

def ev (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(G, U) →+* ℂ := (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

open Classical in
def val (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (s : Γ(G, U)) : ℂ := if h : ⊤ ≤ x ⁻¹ᵁ U then ev x U h s else 0

theorem val_eq {x : Spec (.of ℂ) ⟶ G} {U : G.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(G, U)) : val x U s = ev x U h s := dite_eq_left h

theorem val_comp {H : Scheme.{0}} (x : Spec (.of ℂ) ⟶ G) (t : G ⟶ H) (U : H.Opens) (s : Γ(H, U)) :
    val (x ≫ t) U s = val x (t ⁻¹ᵁ U) (t.app U s) := by
  by_cases h : ⊤ ≤ (x ≫ t) ⁻¹ᵁ U
  · rw [val_eq h, val_eq (U := t ⁻¹ᵁ U) h, ev, Scheme.Hom.comp_appLE]
    rfl
  · have h' : ¬ ⊤ ≤ x ⁻¹ᵁ (t ⁻¹ᵁ U) := h
    rw [val, val, dite_eq_right h, dite_eq_right h']

theorem val_res {x : Spec (.of ℂ) ⟶ G} {U W : G.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (i : U ≤ W) (s : Γ(G, W)) :
    val x W s = val x U (G.presheaf.map (homOfLE i).op s) := by
  rw [val_eq h, val_eq (U := W) (h.trans (x.preimage_mono i)), ev, ← Scheme.Hom.map_appLE x h (homOfLE i).op]
  rfl

def chart {U : G.Opens} (hU : IsAffineOpen U) : Spec (.of Γ(G, U)) ⟶ G := hU.fromSpec

instance {U : G.Opens} (hU : IsAffineOpen U) : Mono (chart hU) := inferInstanceAs (Mono hU.fromSpec)

theorem sp_ev_comp_chart {U : G.Opens} (hU : IsAffineOpen U) (x : Spec (.of ℂ) ⟶ G) (h : ⊤ ≤ x ⁻¹ᵁ U) : sp (ev x U h) ≫ chart hU = x := by
  change Spec.map (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫ hU.fromSpec = x
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

theorem exists_affine (x : Spec (.of ℂ) ⟶ G) {W : G.Opens} (h : ⊤ ≤ x ⁻¹ᵁ W) : ∃ U : G.Opens, IsAffineOpen U ∧ ⊤ ≤ x ⁻¹ᵁ U ∧ U ≤ W := by
  obtain ⟨U, hU, h1, h2⟩ := exists_isAffineOpen_mem_and_subset (x := x (IsLocalRing.closedPoint ℂ)) (U := W) (h trivial)
  exact ⟨U, hU, (Scheme.preimage_eq_top_of_closedPoint_mem (R := .of ℂ) x h1).ge, h2⟩

def Holo (p : ℂ → (Spec (.of ℂ) ⟶ G)) : Prop := ∀ (U : G.Opens) (t₀ : ℂ), ⊤ ≤ p t₀ ⁻¹ᵁ U →
  (∀ᶠ t in 𝓝 t₀, ⊤ ≤ p t ⁻¹ᵁ U) ∧ ∀ s, DifferentiableAt ℂ (fun t => val (p t) U s) t₀

theorem holo {g : ℕ} {e : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)} (he : Analytic e) {q : ℂ → Fin g → ℂ} (hq : Differentiable ℂ q) :
    Holo fun t => e (q t) := by
  intro U t₀ h
  have h1 : {v | ⊤ ≤ e v ⁻¹ᵁ U} ∈ 𝓝 (q t₀) := (he U 0).1.mem_nhds h
  have h2 : ∀ᶠ t in 𝓝 t₀, ⊤ ≤ e (q t) ⁻¹ᵁ U := hq.continuous.continuousAt.preimage_mem_nhds h1
  refine ⟨h2, fun s => ?_⟩
  obtain ⟨-, F, hF, hv⟩ := he U s
  exact ((hF.differentiableAt h1).comp t₀ (hq t₀)).congr_of_eventuallyEq
    (h2.mono fun t ht => (val_eq ht s).trans (hv _ ht).symm)

theorem deriv_eq_zero (hC : VersalFamily.LCoords) {R : Type} [CommRing R] {n : ℕ} (φ : R →+* ℂ) (b : G ⟶ Spec (.of ℂ)) (m : G ⟶ PP R n)
    (hm : m ≫ ProjSpace.π R n = b ≫ sp φ) (ext : ∀ (T : Scheme.{0}) (y y' : T ⟶ G), y ≫ m = y' ≫ m → y ≫ b = y' ≫ b → y = y')
    {p : ℂ → (Spec (.of ℂ) ⟶ G)} (hp : Holo p) (hb : ∀ t, p t ≫ b = sp (RingHom.id ℂ)) {θ : ℂ → Fin (n + 1) → ℂ} {c : ℂ}
    (hθ : HasDerivAt θ (c • θ 0) 0) (hco : ∀ t, IsCoords (p t ≫ m) (θ t)) (W : G.Opens) (h : ⊤ ≤ p 0 ⁻¹ᵁ W) (s : Γ(G, W)) :
    deriv (fun t => val (p t) W s) 0 = 0 := by
  obtain ⟨i, ψ₀, hψ₀, hi, -⟩ := hco 0
  let ch := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) one_pos
  have h' : ⊤ ≤ p 0 ⁻¹ᵁ (W ⊓ m ⁻¹ᵁ ch.opensRange) := fun x hx => ⟨h hx, sp ψ₀ x, by
    change (sp ψ₀ ≫ ch) x = (p 0 ≫ m) x
    rw [hψ₀]⟩
  obtain ⟨U, hU, h0, hle⟩ := exists_affine (p 0) h'
  obtain ⟨hev, hd⟩ := hp U 0 h0
  have h2 : Set.range (chart hU ≫ m) ⊆ Set.range ch := by
    rintro _ ⟨z, rfl⟩
    exact (hle (hU.range_fromSpec.le ⟨z, rfl⟩)).2
  obtain ⟨ψ, hψ⟩ := specMap_surjective (IsOpenImmersion.lift ch (chart hU ≫ m) h2)
  obtain ⟨r, hr, hri⟩ : ∃ r, IsCoords (chart hU ≫ m) r ∧ r i = 1 := by
    refine ⟨fun j => ψ (ProjSpace.ratio R n i j), ⟨i, ψ, ?_, ?_, fun j => ?_⟩, ?_⟩
    · rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
    · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
    · simp only [ProjSpace.ratio_self, map_one, _root_.mul_one]
    · simp only [ProjSpace.ratio_self, map_one]
  obtain ⟨κ, hκ⟩ := specMap_surjective (chart hU ≫ b)
  obtain ⟨δ, hδ⟩ := exists_dual (fun s t => val (p t) U s) (hev.mono fun t ht => ⟨ev (p t) U ht, val_eq ht⟩) hd
  let δ₀ : Γ(G, U) →+* DualNumber ℂ := (algebraMap ℂ (DualNumber ℂ)).comp (ev (p 0) U h0)
  have key : ∀ a, deriv (fun t => val (p t) U a) 0 = 0 → δ a = δ₀ a := fun a ha =>
    TrivSqZeroExt.ext ((hδ a).1.trans (val_eq h0 a)) ((hδ a).2.trans ha)
  have e1 : δ.comp κ = δ₀.comp κ := RingHom.ext fun a => key _ (by
    have : (fun t => val (p t) U (κ a)) =ᶠ[𝓝 0] fun _ => a := hev.mono fun t ht => by
      have : (ev (p t) U ht).comp κ = RingHom.id ℂ := specMap_injective₁₆ (by rw [← sp_comp, hκ, ← Category.assoc, sp_ev_comp_chart, hb])
      exact (val_eq ht _).trans (RingHom.congr_fun this a)
    exact this.deriv_eq.trans (deriv_const _ _))
  have e2 : δ ∘ r = δ₀ ∘ r := funext fun j => key _ (by
    have h3 : (fun t => val (p t) U (r j)) =ᶠ[𝓝 0] (fun t => θ t j) / fun t => θ t i := hev.mono fun t ht => by
      have h4 := (hC R _ n).2.1 ℂ (ev (p t) U ht) _ r hr
      rw [← Category.assoc, sp_ev_comp_chart] at h4
      obtain ⟨u, hu⟩ := ((hC R ℂ n).2.2.2 _ _ _ _ (hco t) h4 rfl).1 rfl
      simp only [val_eq ht, Pi.div_apply, hu, Pi.smul_apply, Function.comp_apply, hri, map_one, smul_eq_mul, _root_.mul_one]
      rw [mul_div_cancel_left₀ _ u.ne_zero]
    rw [h3.deriv_eq, (((hasDerivAt_pi.1 hθ) j).div ((hasDerivAt_pi.1 hθ) i) hi.ne_zero).deriv]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring)
  have e3 : (sp δ ≫ chart hU) ≫ b = (sp δ₀ ≫ chart hU) ≫ b := by
    rw [Category.assoc, Category.assoc, ← hκ, sp_comp, sp_comp, e1]
  have e4 : sp δ ≫ chart hU ≫ m = sp δ₀ ≫ chart hU ≫ m := by
    refine ((hC R _ n).2.2.2 _ _ _ _ ((hC R _ n).2.1 _ δ _ r hr) ((hC R _ n).2.1 _ δ₀ _ r hr) ?_).2 ⟨1, by rw [e2, Units.val_one, one_smul]⟩
    simp only [Category.assoc, hm] at e3 ⊢
    rw [reassoc_of% e3]
  have e5 : δ = δ₀ := specMap_injective₁₆ ((cancel_mono (chart hU)).1 (ext _ _ _ (by simpa only [Category.assoc] using e4) e3))
  have h5 : (fun t => val (p t) W s) =ᶠ[𝓝 0] fun t => val (p t) U (G.presheaf.map (homOfLE (hle.trans inf_le_left)).op s) :=
    hev.mono fun t ht => val_res ht _ s
  rw [h5.deriv_eq, ← (hδ _).2, e5]
  rfl

theorem eventually_eq {p : ℂ → (Spec (.of ℂ) ⟶ G)} (hp : Holo p) (hT : ∀ a, ∃ T : G ⟶ G, ∀ t, p t ≫ T = p (t + a))
    (h0 : ∀ (W : G.Opens), ⊤ ≤ p 0 ⁻¹ᵁ W → ∀ s, deriv (fun t => val (p t) W s) 0 = 0) : ∀ᶠ t in 𝓝 0, p t = p 0 := by
  obtain ⟨U, hU, hU0, -⟩ := exists_affine (p 0) (W := ⊤) le_rfl
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hp U 0 hU0).1
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
  rw [← sp_ev_comp_chart hU (p t) (hb ht), ← sp_ev_comp_chart hU (p 0) hU0]
  congr 2
  ext s
  rw [← val_eq, ← val_eq]
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := fun t => val (p t) U s) (convex_ball _ _).isPreconnected
    (fun a ha => ((hp U a (hb ha)).2 s).differentiableWithinAt) (fun a ha => ?_) ht (Metric.mem_ball_self hr)
  obtain ⟨T, hT⟩ := hT a
  have h1 : ⊤ ≤ (p 0 ≫ T) ⁻¹ᵁ U := by
    rw [hT, zero_add]
    exact hb ha
  have h2 := h0 (T ⁻¹ᵁ U) h1 (T.app U s)
  simp only [← val_comp, hT] at h2
  rw [deriv_comp_add_const (fun t => val (p t) U s), zero_add] at h2
  exact h2

theorem exists_translation {k : Type} [Field k] (B : VersalFamily.AV k) (x : B.Pt) : ∃ T : B.X ⟶ B.X, ∀ y : B.Pt, y ≫ T = y * x := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
  let s : B.X ⟶ specAlong (algebraMap k k) := Over.homMk B.X.hom ((congrArg (B.X.hom ≫ ·) h).trans (Category.comp_id _))
  refine ⟨𝟙 _ * (s ≫ x), fun y => ?_⟩
  have h1 : y ≫ s = 𝟙 _ := Over.OverMorphism.ext ((Over.w y).trans h)
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, h1, Category.id_comp]

theorem eq_zero {a : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, ∃ k : ℤ, t * a = k) : a = 0 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t * a| < 1 := by
    have : ContinuousAt (fun t : ℝ => |t * a|) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  obtain ⟨t, ⟨⟨k, hk⟩, h2⟩, ht⟩ := (((h.and h1).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  rw [hk, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h2
  rw [h2, Int.cast_zero] at hk
  exact (mul_eq_zero.1 hk).resolve_left ht

end UniformisationImmersion

open UniformisationImmersion in
theorem uniformisationEmbeddingImmersion_of_inputs (hW : VersalFamilyInputs) : UniformisationEmbeddingImmersion := by
  intro ℓ _ g d U ζ ε C φ θ hθ hco z v c h
  have := U.𝒜.frame_isClosedImmersion
  have hF := (C.fc φ).isBase.isPullback
  let p : ℂ → (Spec (.of ℂ) ⟶ (C.fc φ).B.X.left) := fun t => ((C.unif φ).e (.ofAdd (z + t • v))).left
  have hp : Holo p := holo (C.unif φ).analytic (q := fun t => z.ofLp + t • v.ofLp) (by fun_prop)
  have hl : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    rw [one_smul] at this
    exact this
  have hd : HasDerivAt (fun t : ℂ => θ (z + t • v)) (c • θ (z + (0 : ℂ) • v)) 0 := by
    have := (hθ (z + (0 : ℂ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hl
    simp only [zero_smul, add_zero, h] at this ⊢
    exact this
  let pr : (C.fc φ).B.X.left ⟶ U.𝒜.A := (C.fc φ).pr
  have h0 := deriv_eq_zero hW.1 φ (C.fc φ).B.X.hom (pr ≫ U.𝒜.frame.toProj)
    (by rw [Category.assoc, U.𝒜.frame.toProj_π]; exact hF.w)
    (fun T y y' h1 h2 => hF.hom_ext (by rwa [← Category.assoc, ← Category.assoc, cancel_mono] at h1) h2) hp
    (fun t => Over.w ((C.unif φ).e (.ofAdd (z + t • v)))) hd (fun t => by
      rw [← Category.assoc]
      exact hco (z + t • v))
  have h1 := eventually_eq hp (fun a => by
    obtain ⟨T, hT⟩ := exists_translation (C.fc φ).B ((C.unif φ).e (.ofAdd (a • v)))
    refine ⟨T.left, fun t => ?_⟩
    have := hT ((C.unif φ).e (.ofAdd (z + t • v)))
    rw [← map_mul, ← ofAdd_add, add_assoc, ← add_smul] at this
    exact congrArg (·.left) this) h0
  obtain ⟨a, rfl⟩ := (C.unif φ).period.surjective v
  have h2 : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 rfl
  have h3 : a = 0 := funext fun i => eq_zero ((h2.eventually h1).mono fun t ht => by
    have h4 : (C.unif φ).e (.ofAdd (z + (t : ℂ) • (C.unif φ).period a)) = (C.unif φ).e (.ofAdd (z + (0 : ℂ) • (C.unif φ).period a)) :=
      Over.OverMorphism.ext ht
    rw [zero_smul, add_zero, ofAdd_add, map_mul, mul_eq_left, Complex.coe_smul, ← map_smul] at h4
    exact ((C.unif φ).ker _).1 h4 i)
  rw [h3, map_zero]

end AbelianMotives.ClassicalResults₂.SiegelFamily
