import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm
open scoped Real

namespace WeilAux

variable {A : Scheme.{0}} {g : ℕ}

theorem homEv_comp {𝓛 𝓜 𝓝 : A.Modules} (j : 𝓛 ⟶ 𝓜) (k : 𝓜 ⟶ 𝓝) (ε : SectionEvaluation₂ 𝓝) :
    homEv (j ≫ k) ε = homEv j (homEv k ε) := rfl

theorem homEv_smul {𝓛 𝓜 : A.Modules} (j : 𝓛 ⟶ 𝓜) (c : ℂ) (ε : SectionEvaluation₂ 𝓜) : homEv j (c • ε) = c • homEv j ε := rfl

theorem smul_cancel {𝓛 : A.Modules} {x : CPt A} {ε : SectionEvaluation₂ 𝓛} (h : IsEv x 𝓛 ε) {c d : ℂ} (e : c • ε = d • ε) : c = d := by
  by_contra hne
  refine h.ne (funext fun U => funext fun s => ?_)
  have h1 : c * ε U s = d * ε U s := congrFun (congrFun e U) s
  have h2 : (c - d) * ε U s = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

theorem val_res (x : CPt A) (U : A.Opens) (h : In x U) (s : Γ(A, ⊤)) :
    val x U (A.presheaf.map (homOfLE (le_top (a := U))).op s) = val x ⊤ s := by
  have ht : In x ⊤ := le_top
  rw [val, val, dite_eq_left h, dite_eq_left ht]
  congr 1
  exact congrArg (fun k => k.hom s) (Scheme.Hom.map_appLE x h (homOfLE (le_top (a := U))).op)

theorem homEv_const (h4 : StUnif) {X : AV g} {𝓛 : X.A.Modules} {σ : 𝓛 ⟶ 𝓛} {c : ℂ} (hσ : IsConstScalar X.f σ c)
    (x : Pt X.f) {ε : SectionEvaluation₂ 𝓛} (h : IsEv x.1 𝓛 ε) : homEv σ ε = c • ε := by
  funext U s
  change ε U (σ.app U s) = c * ε U s
  rw [hσ U s, h.smul]
  by_cases hx : In x.1 U
  · rw [val_res _ _ hx]
    congr 1
    refine Eq.trans ?_ (h4.const x c)
    congr 1
    exact (congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      (Scheme.Hom.appLE_eq_app X.f (U := ⊤))).symm
  · have h0 : ε U s = 0 := by
      have := h.smul U 1 s
      rwa [one_smul, val, dite_eq_right hx, zero_mul] at this
    rw [h0, mul_zero, mul_zero]

theorem scalar (h1 : StLine) (h2 : StPull) {t φ : A ⟶ A} (h : t ≫ φ = φ) {𝓛 𝓜 : A.Modules} (hL : IsInvertible 𝓛)
    (hM : IsInvertible 𝓜) (β : pb φ 𝓜 ≅ pb φ 𝓛) {x : CPt A} {ε : SectionEvaluation₂ 𝓛} {η : SectionEvaluation₂ 𝓜} (hε : IsEv (x ≫ φ) 𝓛 ε)
    (hη : IsEv (x ≫ φ) 𝓜 η) {p q c : ℂ} (hq0 : q ≠ 0) (hp : homEv β.hom (pullEv φ x ε) = p • pullEv φ x η)
    (hq : homEv β.hom (pullEv φ (x ≫ t) ε) = q • pullEv φ (x ≫ t) η)
    (hc : homEv (β.symm ≪≫ (transportIso h 𝓜).symm ≪≫ (Scheme.Modules.pullback t).mapIso β ≪≫ transportIso h 𝓛).hom
      (pullEv φ x ε) = c • pullEv φ x ε) : c * p = q := by
  have hx : (x ≫ t) ≫ φ = x ≫ φ := by rw [Category.assoc, h]
  have hε' : IsEv ((x ≫ t) ≫ φ) 𝓛 ε := hx ▸ hε
  have hη' : IsEv ((x ≫ t) ≫ φ) 𝓜 η := hx ▸ hη
  have e : (transportIso h 𝓜).hom ≫ β.hom ≫ (β.symm ≪≫ (transportIso h 𝓜).symm ≪≫
      (Scheme.Modules.pullback t).mapIso β ≪≫ transportIso h 𝓛).hom =
      (Scheme.Modules.pullback t).map β.hom ≫ (transportIso h 𝓛).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Functor.mapIso_hom]
  have e1 := congrArg (fun j => homEv j (pullEv φ x ε)) e
  simp only [homEv_comp (transportIso h 𝓜).hom, homEv_comp β.hom, homEv_comp ((Scheme.Modules.pullback t).map β.hom)] at e1
  rw [hc, homEv_smul, hp, smul_smul, homEv_smul, h2.transport h hL hε,
    h2.map t β (hM.pullback φ) (hL.pullback φ) (h2.pull φ hL hε').1, hq,
    (h2.pull t (hM.pullback φ) (h2.pull φ hM hη').1).2.2 q hq0, ← h2.transport h hM hη] at e1
  exact smul_cancel (h1.iso (transportIso h 𝓜) (h2.pull φ hM hη).1) e1

theorem lat_nsmul (Ω : Period g) (n : ℕ) (a : HomologyBasisIndex g → ℤ) : lat Ω (n • a) = n • lat Ω a := by
  rw [lat, lat, ← map_nsmul Ω]; congr 1; funext i; simp

theorem nsmul_div (Ω : Period g) {n : ℕ} (hn : 0 < n) (a : HomologyBasisIndex g → ℤ) :
    n • (Ω fun i => (a i : ℝ) / n) = lat Ω a := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [lat, ← map_nsmul Ω]; congr 1; funext i
  rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ hn']

theorem fac_add (T : E g →L[ℂ] E g) (w z y : E g) : fac T w (z + y) = fac T w z * exp (π * inner ℂ w (T y)) := by
  rw [fac, fac, ← exp_add, map_add, inner_add_right]; congr 1; ring

theorem inner_nsmul_left (n : ℕ) (x y : E g) : inner ℂ (n • x) y = n * inner ℂ x y := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, inner_smul_left, map_natCast]

theorem inner_nsmul_right (T : E g →L[ℂ] E g) (n : ℕ) (x y : E g) : inner ℂ x (T (n • y)) = n * inner ℂ x (T y) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, T.map_smul, inner_smul_right]

theorem herm_swap {T : E g →L[ℂ] E g} (hT : Herm T) (x y : E g) :
    inner ℂ y (T x) = (starRingEnd ℂ) (inner ℂ x (T y)) := by
  rw [← hT, inner_conj_symm]

theorem ratio_shift (al : StLiouville) (Ω : Period g) {T : E g →L[ℂ] E g} (hT : Herm T) (μ : E g) {B : E g → ℂ}
    (hB : Differentiable ℂ B) (hs : ∀ a v, B (v + lat Ω a) * exp (π * inner ℂ (lat Ω a) (T μ)) = B v) (w : E g) :
    B w * exp (π * inner ℂ μ (T w)) = B 0 := by
  have hd : Differentiable ℂ fun v => B v * exp (π * inner ℂ μ (T v)) :=
    hB.mul ((((innerSL ℂ μ).comp T).differentiable.const_mul (π : ℂ)).cexp)
  have := al g Ω _ hd (fun a v => by
    have hn : ‖exp (π * inner ℂ μ (T (lat Ω a)))‖ = ‖exp (π * inner ℂ (lat Ω a) (T μ))‖ := by
      rw [norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul, herm_swap hT, conj_re]
    rw [← hs a v, map_add, inner_add_right, mul_add, exp_add]
    simp only [norm_mul]
    rw [hn]; ring) w 0
  simpa using this

variable {X : AV g}

theorem e_lat (u : Unif X) (v : E g) (a : HomologyBasisIndex g → ℤ) : u.e (v + lat u.Ω a) = u.e v :=
  congrArg Subtype.val ((u.eq_iff _ _).2 ⟨a, rfl⟩)

theorem triv_lift (h1 : StLine) (h2 : StPull) (u : Unif X) {𝓛 : X.A.Modules} (hL : IsInvertible 𝓛) {τ : E g → SectionEvaluation₂ 𝓛}
    (hτ : TrivOn Set.univ u.e 𝓛 τ) (φ : X.A ⟶ X.A) {k : E g → E g} (hk : Differentiable ℂ k)
    (hφ : ∀ v, u.e v ≫ φ = u.e (k v)) : TrivOn Set.univ u.e (pb φ 𝓛) fun v => pullEv φ (u.e v) (τ (k v)) := by
  refine h2.triv_pull φ (τ := fun v => τ (k v)) hL isOpen_univ u.hol ?_
  have e : (fun v => u.e v ≫ φ) = u.e ∘ k := funext hφ
  rw [e]
  exact h1.triv_comp hτ hk

theorem value (h1 : StLine) (h2 : StPull) (h4 : StUnif) (al : StLiouville) (u : Unif X) {𝓛 : X.A.Modules} {T χ τ}
    (H : IsAppellHumbertTrivialisation u 𝓛 T χ τ) {n : ℕ} (hn : 0 < n) {a b : HomologyBasisIndex g → ℤ} {x y : E g} (hx : n • x = lat u.Ω a)
    (hy : n • y = lat u.Ω b) {c : ℂ} (hc : IsLevelPairingValue X.f X.L 𝓛 n (u.pt x) (u.pt y) c) :
    c = exp (2 * π * I * (inner ℂ (lat u.Ω a) (T (lat u.Ω b))).im / n) := by
  obtain ⟨h, β, hc⟩ := hc
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hL := H.inv
  have hf : ∀ a v, χ a * fac T (lat u.Ω a) v ≠ 0 := fun a v =>
    mul_ne_zero (norm_ne_zero_iff.1 (by rw [H.norm]; exact one_ne_zero)) (exp_ne_zero _)
  have hM : IsInvertible (pb (translation X.f X.L (u.pt y)) 𝓛) := hL.pullback _
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ : E g → SectionEvaluation₂ (pb (translation X.f X.L (u.pt y)) 𝓛), TrivOn Set.univ u.e _ ρ ∧
      ∀ a v, ρ (v + lat u.Ω a) = (χ a * fac T (lat u.Ω a) (v + y)) • ρ v := by
    refine ⟨_, triv_lift h1 h2 u hL H.triv _ (k := fun v => v + y) (differentiable_id.add_const y)
      (fun v => h4.translate u v y), fun a v => ?_⟩
    have he : IsEv (u.e v ≫ translation X.f X.L (u.pt y)) 𝓛 (τ (v + y)) := by
      rw [h4.translate]; exact H.triv.isEv _ trivial
    rw [e_lat, add_right_comm, H.shift]
    exact (h2.pull _ hL he).2.2 _ (hf _ _)
  have hd : Differentiable ℂ fun v : E g => n • v := differentiable_id.const_smul n
  have t1 := triv_lift h1 h2 u hL H.triv _ hd (h4.nsmul u n)
  have t2 := triv_lift h1 h2 u hM hρ _ hd (h4.nsmul u n)
  obtain ⟨B, hB, hB'⟩ := h1.ratio (hM.pullback _) isOpen_univ u.hol t2 (h1.triv_iso β t1)
  have hτe : ∀ v, IsEv (u.e v ≫ X.L.schemeNsmul n) 𝓛 (τ (n • v)) := fun v => by
    rw [h4.nsmul]; exact H.triv.isEv _ trivial
  have hρe : ∀ v, IsEv (u.e v ≫ X.L.schemeNsmul n) _ (ρ (n • v)) := fun v => by
    rw [h4.nsmul]; exact hρ.isEv _ trivial
  have key : ∀ (a : HomologyBasisIndex g → ℤ) (v w : E g), n • w = lat u.Ω a →
      homEv β.hom (pullEv (X.L.schemeNsmul n) (u.e (v + w)) (τ (n • v))) =
        (B (v + w) * exp (π * inner ℂ (lat u.Ω a) (T y))) • pullEv (X.L.schemeNsmul n) (u.e (v + w)) (ρ (n • v)) := by
    intro a v w hw
    have he : u.e (v + w) ≫ X.L.schemeNsmul n = u.e (n • v) := by rw [h4.nsmul, smul_add, hw, e_lat]
    have e1 : IsEv (u.e (v + w) ≫ X.L.schemeNsmul n) 𝓛 (τ (n • v)) := by rw [he]; exact H.triv.isEv _ trivial
    have e2 : IsEv (u.e (v + w) ≫ X.L.schemeNsmul n) _ (ρ (n • v)) := by rw [he]; exact hρ.isEv _ trivial
    have e : homEv β.hom (pullEv (X.L.schemeNsmul n) (u.e (v + w)) (τ (n • (v + w)))) =
        B (v + w) • pullEv (X.L.schemeNsmul n) (u.e (v + w)) (ρ (n • (v + w))) := (hB' (v + w) trivial).2
    rw [smul_add, hw, H.shift, hρs, (h2.pull _ hL e1).2.2 _ (hf _ _), (h2.pull _ hM e2).2.2 _ (hf _ _), homEv_smul,
      smul_smul, fac_add] at e
    refine smul_right_injective _ (hf a (n • v)) ?_
    beta_reduce
    rw [e, smul_smul]
    congr 1
    ring
  have hs : ∀ a v, B (v + lat u.Ω a) * exp (π * inner ℂ (lat u.Ω a) (T (lat u.Ω b))) = B v := by
    intro a v
    have e := key (n • a) v (lat u.Ω a) (lat_nsmul _ _ _).symm
    rw [e_lat, lat_nsmul, inner_nsmul_left, ← inner_nsmul_right, hy] at e
    exact smul_cancel (h2.pull _ hM (hρe v)).1 (e.symm.trans (hB' v trivial).2)
  have hr := ratio_shift al u.Ω H.herm _ (differentiableOn_univ.1 hB) hs x
  have hq := key a 0 x hx
  rw [← h4.translate] at hq
  have hk := scalar h1 h2 h hL hM β (hτe 0) (hρe 0) (mul_ne_zero (hB' _ trivial).1 (exp_ne_zero _)) (hB' 0 trivial).2 hq
    (homEv_const h4 hc (u.pt 0) (h2.pull _ hL (hτe 0)).1)
  rw [zero_add, ← hr] at hk
  have hk' : c * exp (π * inner ℂ (lat u.Ω b) (T x)) = exp (π * inner ℂ (lat u.Ω a) (T y)) := by
    apply mul_left_cancel₀ (hB' x trivial).1
    linear_combination hk
  rw [eq_div_of_mul_eq (exp_ne_zero _) hk', ← exp_sub]
  congr 1
  have a1 : (n : ℂ) * inner ℂ (lat u.Ω a) (T y) = inner ℂ (lat u.Ω a) (T (lat u.Ω b)) := by
    rw [← inner_nsmul_right, hy]
  have a2 : (n : ℂ) * inner ℂ (lat u.Ω b) (T x) = (starRingEnd ℂ) (inner ℂ (lat u.Ω a) (T (lat u.Ω b))) := by
    rw [← inner_nsmul_right, hx, herm_swap H.herm]
  have a3 := sub_conj (inner ℂ (lat u.Ω a) (T (lat u.Ω b)))
  push_cast at a3
  rw [eq_div_iff hn']
  linear_combination (π : ℂ) * a1 - π * a2 + π * a3

theorem torsion (h4 : StUnif) (u : Unif X) {n : ℕ} {a : HomologyBasisIndex g → ℤ} {x : E g} (hx : n • x = lat u.Ω a) :
    n • (RelativeGroupLaw.AlgPoints.ofPoint (u.pt x) : X.L.AlgPoints X.comm ℂ) = 0 := by
  rw [← RelativeGroupLaw.AlgPoints.ofPoint_nsmul, ← h4.nsmul_pt, hx, (u.eq_iff _ 0).2 ⟨a, (zero_add _).symm⟩, h4.zero,
    RelativeGroupLaw.AlgPoints.ofPoint_one]

end WeilAux
open WeilAux

theorem weilRiemann (h1 : StLine) (h2 : StPull) (h4 : StUnif) (al : StLiouville) : WeilRiemann := by
  intro g X u 𝓛 T χ τ n a b c H hn
  have hx := nsmul_div u.Ω hn a
  have hy := nsmul_div u.Ω hn b
  refine ⟨value h1 h2 h4 al u H hn hx hy, fun hc => ?_⟩
  obtain ⟨c', hc₀, -⟩ := existsUnique_isLevelPairingValue ℂ X.f X.L X.comm X.bundle 𝓛 H.inv n
    (Nat.cast_ne_zero.2 hn.ne') _ _ (torsion h4 u hx) (torsion h4 u hy)
  have hc' : IsLevelPairingValue X.f X.L 𝓛 n (u.pt (u.Ω fun i => (a i : ℝ) / n)) (u.pt (u.Ω fun i => (b i : ℝ) / n)) c' :=
    hc₀
  rw [hc, ← value h1 h2 h4 al u H hn hx hy hc']
  exact hc'

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
