import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix Filter Topology
open MainClauses.AbelianCuspForms (Analytic LieData specAlongRingHom specAlong)
open MainClauses.AbelianCuspForms.GroupSchemeLieAlgebra
open VersalFamily (AV Unif E)

namespace LieAnalyticAlgebraicTangent

section
variable {G G' : Scheme.{0}}

def ev (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(G, U) →+* ℂ := (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

theorem spec_ev (x : Spec (.of ℂ) ⟶ G) {U : G.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (ev x U h)) ≫ hU.fromSpec = x := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem ev_comp (x : Spec (.of ℂ) ⟶ G) (Φ : G ⟶ G') (x' : Spec (.of ℂ) ⟶ G') (hx : x' = x ≫ Φ) {U : G.Opens} {V : G'.Opens} (e : U ≤ Φ ⁻¹ᵁ V)
    (h : ⊤ ≤ x ⁻¹ᵁ U) (h' : ⊤ ≤ x' ⁻¹ᵁ V) (s : Γ(G', V)) : ev x U h (Φ.appLE V U e s) = ev x' V h' s := by
  subst hx
  rw [ev, ev, ← Scheme.Hom.appLE_comp_appLE x Φ V U ⊤ e h]
  rfl

theorem mem_iff (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) : ⊤ ≤ x ⁻¹ᵁ U ↔ x (IsLocalRing.closedPoint ℂ) ∈ U :=
  top_le_iff.trans (IsLocalRing.closed_point_mem_iff (R := ℂ)).symm

theorem exists_affine (x : Spec (.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : ∃ V : G.Opens, IsAffineOpen V ∧ ⊤ ≤ x ⁻¹ᵁ V ∧ V ≤ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, hle⟩ := G.isBasis_affineOpens.exists_subset_of_mem_open ((mem_iff x U).1 h) U.isOpen
  exact ⟨V, hV, (mem_iff x V).2 hx, hle⟩

variable {g : ℕ} {p : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)} {p' : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G')}

open Classical in
def val (p : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)) (U : G.Opens) (s : Γ(G, U)) (v : Fin g → ℂ) : ℂ :=
  if h : ⊤ ≤ p v ⁻¹ᵁ U then ev (p v) U h s else 0

theorem val_eq {U : G.Opens} (s : Γ(G, U)) {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) : val p U s v = ev (p v) U h s := dite_eq_left h

theorem near (hp : Analytic p) {U : G.Opens} {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) : ∀ᶠ x in 𝓝 v, ⊤ ≤ p x ⁻¹ᵁ U :=
  (hp U 0).1.mem_nhds h

theorem diff (hp : Analytic p) {U : G.Opens} (s : Γ(G, U)) {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) : DifferentiableAt ℂ (val p U s) v := by
  obtain ⟨-, F, hF, hv⟩ := hp U s
  refine (hF.differentiableAt (near hp h)).congr_of_eventuallyEq ((near hp h).mono fun x hx => ?_)
  rw [val_eq s hx, hv x hx]
  rfl

theorem der_const (hp : Analytic p) {U : G.Opens} (s : Γ(G, U)) {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) (c : ℂ)
    (hc : ∀ x hx, ev (p x) U hx s = c) : fderiv ℂ (val p U s) v = 0 := by
  have : val p U s =ᶠ[𝓝 v] fun _ => c := (near hp h).mono fun x hx => (val_eq s hx).trans (hc x hx)
  rw [this.fderiv_eq, fderiv_const_apply]

theorem der_add (hp : Analytic p) {U : G.Opens} (s t : Γ(G, U)) {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) :
    fderiv ℂ (val p U (s + t)) v = fderiv ℂ (val p U s) v + fderiv ℂ (val p U t) v := by
  have : val p U (s + t) =ᶠ[𝓝 v] val p U s + val p U t := (near hp h).mono fun x hx => by
    rw [Pi.add_apply, val_eq _ hx, val_eq _ hx, val_eq _ hx, map_add]
  rw [this.fderiv_eq, fderiv_add (diff hp s h) (diff hp t h)]

theorem der_mul (hp : Analytic p) {U : G.Opens} (s t : Γ(G, U)) {v : Fin g → ℂ} (h : ⊤ ≤ p v ⁻¹ᵁ U) :
    fderiv ℂ (val p U (s * t)) v = ev (p v) U h s • fderiv ℂ (val p U t) v + ev (p v) U h t • fderiv ℂ (val p U s) v := by
  have : val p U (s * t) =ᶠ[𝓝 v] val p U s * val p U t := (near hp h).mono fun x hx => by
    rw [Pi.mul_apply, val_eq _ hx, val_eq _ hx, val_eq _ hx, map_mul]
  rw [this.fderiv_eq, fderiv_mul (diff hp s h) (diff hp t h), val_eq _ h, val_eq _ h]

variable {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

def jet (hp : Analytic p) (U : G.Opens) (v : Fin g → ℂ) (h : ⊤ ≤ p v ⁻¹ᵁ U) (l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) : Γ(G, U) →+* DualNumber S where
  toFun s := (algebraMap ℂ S (ev (p v) U h s), l (fderiv ℂ (val p U s) v))
  map_one' := TrivSqZeroExt.ext (by change algebraMap ℂ S _ = 1; rw [map_one, map_one])
    (by change l _ = 0; rw [der_const hp 1 h 1 fun _ _ => map_one _, map_zero])
  map_mul' s t := TrivSqZeroExt.ext (by change algebraMap ℂ S _ = algebraMap ℂ S _ * algebraMap ℂ S _; rw [map_mul, map_mul]) (by
    refine Eq.trans ?_ (DualNumber.snd_mul _ _).symm
    change l _ = algebraMap ℂ S _ * l _ + l _ * algebraMap ℂ S _
    rw [der_mul hp s t h, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, mul_comm (l _)])
  map_zero' := TrivSqZeroExt.ext (by change algebraMap ℂ S _ = 0; rw [map_zero, map_zero])
    (by change l _ = 0; rw [der_const hp 0 h 0 fun _ _ => map_zero _, map_zero])
  map_add' s t := TrivSqZeroExt.ext (by change algebraMap ℂ S _ = algebraMap ℂ S _ + algebraMap ℂ S _; rw [map_add, map_add])
    (by change l _ = l _ + l _; rw [der_add hp s t h, map_add])

def tangent (hp : Analytic p) {U : G.Opens} (hU : IsAffineOpen U) (v : Fin g → ℂ) (h : ⊤ ≤ p v ⁻¹ᵁ U) (l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) :
    Spec (.of (DualNumber S)) ⟶ G := Spec.map (CommRingCat.ofHom (jet hp U v h l)) ≫ hU.fromSpec

theorem tangent_comp_of_le (hp : Analytic p) (hp' : Analytic p') (Φ : G ⟶ G') (T : (Fin g → ℂ) → Fin g → ℂ) (T' : (Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (hT : ∀ x, p' (T x) = p x ≫ Φ) {v v' : Fin g → ℂ} (hv : T v = v') (hd : HasFDerivAt T T' v) {U : G.Opens} {V : G'.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : U ≤ Φ ⁻¹ᵁ V) (h : ⊤ ≤ p v ⁻¹ᵁ U) (h' : ⊤ ≤ p' v' ⁻¹ᵁ V) (l l' : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S)
    (hl : ∀ f, l' f = l (f.comp T')) : tangent hp hU v h l ≫ Φ = tangent hp' hV v' h' l' := by
  subst hv
  rw [tangent, tangent, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec Φ hV hU e, ← Category.assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun s => TrivSqZeroExt.ext (congrArg (algebraMap ℂ S) (ev_comp _ Φ _ (hT v) e h h' s)) ?_)
  change l (fderiv ℂ (val p U (Φ.appLE V U e s)) v) = l' (fderiv ℂ (val p' V s) (T v))
  have : val p U (Φ.appLE V U e s) =ᶠ[𝓝 v] val p' V s ∘ T := by
    filter_upwards [near hp h, hd.continuousAt.eventually (near hp' h')] with x hx hx'
    rw [Function.comp_apply, val_eq _ hx, val_eq _ hx', ev_comp _ Φ _ (hT x) e hx hx' s]
  rw [hl, this.fderiv_eq, ((diff hp' s h').hasFDerivAt.comp v hd).fderiv]

theorem tangent_comp (hp : Analytic p) (hp' : Analytic p') (Φ : G ⟶ G') (T : (Fin g → ℂ) → Fin g → ℂ) (T' : (Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (hT : ∀ x, p' (T x) = p x ≫ Φ) {v v' : Fin g → ℂ} (hv : T v = v') (hd : HasFDerivAt T T' v) {U : G.Opens} {V : G'.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : ⊤ ≤ p v ⁻¹ᵁ U) (h' : ⊤ ≤ p' v' ⁻¹ᵁ V) (l l' : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S)
    (hl : ∀ f, l' f = l (f.comp T')) : tangent hp hU v h l ≫ Φ = tangent hp' hV v' h' l' := by
  obtain ⟨W, hW, hw, hle⟩ := exists_affine (p v) (U ⊓ Φ ⁻¹ᵁ V) (by
    rw [← hv, hT] at h'
    exact (mem_iff _ _).2 ⟨(mem_iff _ _).1 h, (mem_iff _ _).1 h'⟩)
  rw [← tangent_comp_of_le hp hp (𝟙 G) id (.id ℂ _) (fun _ => (Category.comp_id _).symm) (v' := v) rfl (hasFDerivAt_id v) hW hU (hle.trans inf_le_left) hw h l l
    fun _ => rfl, Category.comp_id]
  exact tangent_comp_of_le hp hp' Φ T T' hT hv hd hW hV (hle.trans inf_le_right) hw h' l l' hl

variable (hp : Analytic p) {U : G.Opens} (hU : IsAffineOpen U) (v : Fin g → ℂ) (h : ⊤ ≤ p v ⁻¹ᵁ U)

theorem tangent_over (π : G ⟶ Spec (.of ℂ)) (hπ : ∀ x, p x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) (l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) :
    tangent hp hU v h l ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber S))) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ π)
  have hc : ∀ c x hx, ev (p x) U hx (φ c) = c := fun c x hx => by
    have := hπ x
    rw [← spec_ev (p x) hU hx, Category.assoc, ← hφ, ← Spec.map_comp] at this
    exact congr(($(Spec.map_injective this)).hom c)
  rw [tangent, Category.assoc, ← hφ, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => TrivSqZeroExt.ext (congrArg (algebraMap ℂ S) (hc c v h)) ?_)
  change l (fderiv ℂ (val p U (φ c)) v) = 0
  rw [der_const hp _ h c (hc c), map_zero]

theorem fst_tangent (l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ S S).toRingHom) ≫ tangent hp hU v h l =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) ≫ p v := by
  conv_rhs => rw [← spec_ev (p v) hU h]
  rw [tangent, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem dual_tangent (a : S →ₐ[ℂ] S') (c : S') (l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) :
    Spec.map (CommRingCat.ofHom (dualMap a c)) ≫ tangent hp hU v h l = tangent hp hU v h (c • (a.toLinearMap ∘ₗ l)) := by
  rw [tangent, tangent, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun s => TrivSqZeroExt.ext (a.commutes _) rfl)

theorem tangent_inj (l l' : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] S) (e : tangent hp hU v h l = tangent hp hU v h l') (s : Γ(G, U)) :
    l (fderiv ℂ (val p U s) v) = l' (fderiv ℂ (val p U s) v) :=
  congr((($(Spec.map_injective ((cancel_mono hU.fromSpec).1 e))).hom s).snd)
end

theorem exists_linear {R : Type} [CommRing R] {X : Over (Spec (.of R))} [GrpObj X] {Ω N : Type} [AddCommGroup Ω] [Module R Ω] [AddCommGroup N] [Module R N]
    (𝔇 : LieData X Ω) (y : ∀ (S : Type) [CommRing S] [Algebra R S], (N →ₗ[R] S) → (specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X))
    (h0 : ∀ (S : Type) [CommRing S] [Algebra R S] (L), originSpec R S ≫ y S L = 1)
    (hy : ∀ (S S' : Type) [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S'] (a : S →ₐ[R] S') (c : S') (L),
      dualSpec a c ≫ y S L = y S' (c • (a.toLinearMap ∘ₗ L))) :
    ∃ q : Ω →ₗ[R] N, ∀ (S : Type) [CommRing S] [Algebra R S] (L : N →ₗ[R] S), 𝔇.i S (L ∘ₗ q) = y S L := by
  letI : Module Rᵐᵒᵖ N := Module.compHom N ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ := (mem_range 𝔇 _).2 (h0 (TrivSqZeroExt R N) (TrivSqZeroExt.inrHom R N))
  refine ⟨TrivSqZeroExt.sndHom R N ∘ₗ m, fun S _ _ L => ?_⟩
  obtain ⟨l, hl⟩ := (mem_range 𝔇 _).2 (h0 S L)
  let L' : N →ₗ[R] DualNumber S := (TrivSqZeroExt.inrHom S S).restrictScalars R ∘ₗ L
  let a : TrivSqZeroExt R N →ₐ[R] DualNumber S := TrivSqZeroExt.liftEquivOfComm ⟨L', fun x y => TrivSqZeroExt.inr_mul_inr S (L x) (L y)⟩
  have ha : ∀ z, (a z).snd = L z.snd := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_def, TrivSqZeroExt.algebraMap_eq_inl']
  have ha' : ∀ x, a (TrivSqZeroExt.inr x) = TrivSqZeroExt.inr (L x) := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply]
  let b : S →ₐ[R] DualNumber S := IsScalarTower.toAlgHom R S (DualNumber S)
  have hb : ∀ s, (DualNumber.eps : DualNumber S) * b s = TrivSqZeroExt.inr s := fun s => by
    change DualNumber.eps * TrivSqZeroExt.inl s = _
    ext <;> simp
  have e : dualSpec a 1 ≫ 𝔇.i _ m = dualSpec b DualNumber.eps ≫ 𝔇.i S l := by
    rw [hm, hl, hy, hy]
    congr 1
    refine LinearMap.ext fun w => ?_
    change 1 * a (TrivSqZeroExt.inr w) = DualNumber.eps * b (L w)
    rw [_root_.one_mul, ha', hb]
  rw [← i_natural, ← i_natural] at e
  rw [← hl]
  congr 1
  refine LinearMap.ext fun w => ?_
  have e' : 1 * a (m w) = DualNumber.eps * b (l w) := LinearMap.congr_fun (𝔇.inj _ e) w
  rw [_root_.one_mul, hb] at e'
  exact (ha (m w)).symm.trans (congrArg TrivSqZeroExt.snd e')

def along {g : ℕ} (w : Fin g → ℂ) : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ w).toLinearMap

theorem exists_translation (B : AV ℂ) (x : B.Pt) : ∃ t : B.X ⟶ B.X, ∀ y : B.Pt, y ≫ t = x * y := by
  let c : B.X ⟶ specAlong (algebraMap ℂ ℂ) := Over.homMk B.X.hom ((congrArg (B.X.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))
  refine ⟨(c ≫ x) * 𝟙 _, fun y => ?_⟩
  have : y ≫ c = 𝟙 _ := Over.OverMorphism.ext ((Over.w y).trans (Spec.map_id _))
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, this, Category.id_comp]

theorem eq_zero_of_segment {g : ℕ} {B : AV ℂ} (u : Unif B g) (w : E g) (h : ∀ᶠ t in 𝓝 (0 : ℝ), u.e (.ofAdd (t • w)) = 1) : w = 0 := by
  obtain ⟨a, rfl⟩ := u.period.surjective w
  rw [u.period.map_eq_zero_iff]
  funext i
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |t * a i| < 1 :=
    (by fun_prop : Continuous fun t : ℝ => |t * a i|).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := (((h.and h1).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk⟩ := (u.ker (t • a)).1 (by rw [map_smul]; exact ht) i
  replace hk : t * a i = k := hk
  rw [hk] at ht1
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht1)
  exact (mul_eq_zero.1 (hk.trans Int.cast_zero)).resolve_left ht0

theorem const_along {G : Scheme.{0}} {g : ℕ} {p : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ G)} (hp : Analytic p) {U : G.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ p 0 ⁻¹ᵁ U) (w : Fin g → ℂ) (hd : ∀ v, ⊤ ≤ p v ⁻¹ᵁ U → ∀ s, fderiv ℂ (val p U s) v w = 0) : ∀ᶠ t in 𝓝 (0 : ℝ), p (t • w) = p 0 := by
  have hc : Continuous fun z : ℂ => z • w := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ⊤ ≤ p (z • w) ⁻¹ᵁ U := (hc.tendsto' 0 0 (zero_smul _ _)).eventually (near hp h)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ z ∈ Metric.ball (0 : ℂ) r, p (z • w) = p 0 := fun z hz => by
    have h3 : ev (p (z • w)) U (hb z hz) = ev (p 0) U h := RingHom.ext fun s => by
      have h4 : ∀ x ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun x : ℂ => val p U s (x • w)) 0 x := fun x hx => by
        have h7 : HasDerivAt (fun x : ℂ => x • w) ((1 : ℂ) • w) x := (hasDerivAt_id x).smul_const w
        have := (diff hp s (hb x hx)).hasFDerivAt.comp_hasDerivAt x h7
        rw [one_smul, hd _ (hb x hx)] at this
        exact this
      have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
        (fun x hx => (h4 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h4 x hx).deriv) hz (Metric.mem_ball_self hr)
      rwa [zero_smul, val_eq s (hb z hz), val_eq s h] at h5
    exact (spec_ev _ hU (hb z hz)).symm.trans (h3 ▸ spec_ev _ hU h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [← Complex.coe_smul]
  exact h2 t (by simpa using ht)

theorem eq_zero_of_tangent {g : ℕ} {B : AV ℂ} (u : Unif B g) {p : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ B.X.left)} (hp : Analytic p)
    (hu : ∀ v, p v = (u.e (.ofAdd (WithLp.toLp 2 v))).left) {U : B.X.left.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ p 0 ⁻¹ᵁ U) (w : E g)
    (e : tangent hp hU 0 h (along w.ofLp) = tangent hp hU 0 h 0) : w = 0 := by
  have hd : ∀ v, ⊤ ≤ p v ⁻¹ᵁ U → ∀ s, fderiv ℂ (val p U s) v w.ofLp = 0 := fun v hv s => by
    obtain ⟨t, ht⟩ := exists_translation B (u.e (.ofAdd (WithLp.toLp 2 v)))
    have hT : ∀ x, p (v + x) = p x ≫ t.left := fun x => by
      rw [hu, hu, WithLp.toLp_add, ofAdd_add, map_mul, ← ht]
      rfl
    have key : ∀ l : ((Fin g → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ℂ, tangent hp hU 0 h l ≫ t.left = tangent hp hU v hv l := fun l =>
      tangent_comp hp hp t.left (fun x => v + x) (.id ℂ _) hT (add_zero v) ((hasFDerivAt_id 0).const_add v) hU hU h hv l l fun _ => rfl
    exact tangent_inj hp hU v hv (along w.ofLp) 0 (by rw [← key, ← key, e]) s
  refine eq_zero_of_segment u w ((const_along hp hU h _ hd).mono fun t ht => ?_)
  rw [hu, hu, WithLp.toLp_smul, WithLp.toLp_zero, ofAdd_zero, map_one] at ht
  exact Over.OverMorphism.ext ht

end LieAnalyticAlgebraicTangent
open LieAnalyticAlgebraicTangent

theorem lLie : LieAnalyticAlgebraicTangentSpace := by
  intro g B u Φ L 𝔇 D _ _ hL hD
  let p := fun v : Fin g → ℂ => (u.e (.ofAdd (WithLp.toLp 2 v))).left
  have hp : Analytic p := u.analytic
  obtain ⟨U, hU, h, -⟩ := exists_affine (p 0) ⊤ le_rfl
  have h0 : p 0 = (1 : B.Pt).left := congrArg (·.left) (map_one u.e)
  obtain ⟨q, hq⟩ := exists_linear 𝔇 (fun S _ _ l => Over.homMk (tangent hp hU 0 h l) (tangent_over hp hU 0 h B.X.hom (fun _ => Over.w _) l))
    (fun S _ _ l => Over.OverMorphism.ext (((fst_tangent hp hU 0 h l).trans (congrArg (_ ≫ ·) h0)).trans
      (congrArg Over.Hom.left (MonObj.comp_one (M := B.X) (specHom (f := algebraMap ℂ ℂ) (g := algebraMap ℂ S) (algebraMap ℂ S) rfl)))))
    fun S S' _ _ _ _ a c l => Over.OverMorphism.ext (dual_tangent hp hU 0 h a c l)
  have hq' : ∀ l, (𝔇.i ℂ (l ∘ₗ q)).left = tangent hp hU 0 h l := fun l => congrArg (·.left) (hq ℂ l)
  let T : (Fin g → ℂ) →L[ℂ] Fin g → ℂ := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).toLinearMap ∘ₗ L ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).symm.toLinearMap)
  have hT : ∀ w : E g, along (L w).ofLp ∘ₗ q = (along w.ofLp ∘ₗ q) ∘ₗ toLin' D := fun w => 𝔇.inj ℂ (by
    rw [hD]
    refine Over.OverMorphism.ext ?_
    refine ((hq' _).trans ?_).trans (congrArg (· ≫ Φ.left) (hq' _).symm)
    exact (tangent_comp hp hp Φ.left T T (fun x => congrArg (·.left) (hL (WithLp.toLp 2 x))) (map_zero T) T.hasFDerivAt hU hU h h _ _ fun _ => rfl).symm)
  let β : E g →ₗ[ℂ] (Fin g → ℂ) :=
    (LinearMap.pi fun j => (q (Pi.single j 1)).toLinearMap) ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).toLinearMap
  have hβ : ∀ w j, β w j = (along w.ofLp ∘ₗ q) (Pi.single j 1) := fun _ _ => rfl
  have hi : Function.Injective β := (injective_iff_map_eq_zero β).2 fun w hw => eq_zero_of_tangent u hp (fun _ => rfl) hU h w (by
    refine ((hq' _).symm.trans ?_).trans (hq' 0)
    congr 2
    refine (Pi.basisFun ℂ (Fin g)).ext fun j => ?_
    rw [Pi.basisFun_apply, ← hβ, hw]
    rfl)
  let β' : E g ≃ₗ[ℂ] (Fin g → ℂ) := β.linearEquivOfInjective hi (by simp)
  have hc : β'.conj L = toLin' Dᵀ := LinearMap.ext fun x => by
    obtain ⟨w, rfl⟩ := β'.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    funext j
    change β (L w) j = ∑ i, D i j * β w i
    have : toLin' D (Pi.single j 1) = ∑ i, D i j • (Pi.single i 1 : Fin g → ℂ) := by
      funext k
      simp [Pi.single_apply]
    rw [hβ, hT, LinearMap.comp_apply, this, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [← β'.charpoly_conj L, hc, charpoly_toLin', charpoly_transpose]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
