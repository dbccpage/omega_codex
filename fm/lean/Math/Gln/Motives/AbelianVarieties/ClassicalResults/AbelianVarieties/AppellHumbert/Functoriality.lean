import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Real Classical

namespace FunctorAux

variable {g : ℕ}

theorem lat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]
  congr 1
  funext i
  simp

theorem lat_neg (Ω : Period g) (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a := by
  rw [lat, lat, ← map_neg]
  congr 1
  funext i
  simp

theorem lat_nsmul (Ω : Period g) (n : ℕ) (a : HomologyBasisIndex g → ℤ) : lat Ω (n • a) = n • lat Ω a := by
  rw [lat, lat, ← map_nsmul]
  congr 1
  funext i
  simp

theorem fac_ne (T : E g →L[ℂ] E g) (w z : E g) : fac T w z ≠ 0 := exp_ne_zero _

theorem fac_add (T T' : E g →L[ℂ] E g) (w z : E g) : fac (T + T') w z = fac T w z * fac T' w z := by
  rw [fac, fac, fac, ← Complex.exp_add]
  congr 1
  simp only [_root_.add_apply, inner_add_right]
  ring

theorem fac_pow (T : E g →L[ℂ] E g) (n : ℕ) (w z : E g) : fac ((n : ℂ) • T) w z = fac T w z ^ n := by
  rw [fac, fac, ← Complex.exp_nat_mul]
  congr 1
  simp only [_root_.smul_apply, inner_smul_right]
  ring

theorem fac_neg (T : E g →L[ℂ] E g) (w z : E g) : fac T (-w) (-z) = fac T w z := by
  simp only [fac, map_neg, inner_neg_neg]

theorem fac_nsmul (T : E g →L[ℂ] E g) (n : ℕ) (w z : E g) :
    fac T (n • w) (n • z) = fac ((n ^ 2 : ℂ) • T) w z := by
  rw [fac, fac, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  simp only [_root_.smul_apply, T.map_smul, inner_smul_right, inner_smul_left, map_natCast]
  ring

theorem fac_diff (T : E g →L[ℂ] E g) (w : E g) : Differentiable ℂ (fac T w) := by
  have h : Differentiable ℂ fun z : E g => inner ℂ w (T z) := ((innerSL ℂ w).comp T).differentiable
  exact ((h.const_mul _).add_const _).cexp

theorem herm_add {T T' : E g →L[ℂ] E g} (h : Herm T) (h' : Herm T') : Herm (T + T') := fun x y => by
  simp only [_root_.add_apply, inner_add_left, inner_add_right, h x y, h' x y]

theorem herm_sub {T T' : E g →L[ℂ] E g} (h : Herm T) (h' : Herm T') : Herm (T - T') := fun x y => by
  simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, h x y, h' x y]

theorem herm_smul {T : E g →L[ℂ] E g} (h : Herm T) {c : ℂ} (hc : (starRingEnd ℂ) c = c) : Herm (c • T) := fun x y => by
  simp only [_root_.smul_apply, inner_smul_left, inner_smul_right, h x y, hc]

theorem herm_eq_zero {T : E g →L[ℂ] E g} (h : Herm T) (h0 : ∀ v, (inner ℂ v (T v)).re = 0) : T = 0 := by
  have h1 : (T : E g →ₗ[ℂ] E g) = 0 := by
    refine (inner_map_self_eq_zero _).1 fun v => ?_
    have e : inner ℂ (T v) v = inner ℂ v (T v) := h v v
    have e' : (starRingEnd ℂ) (inner ℂ v (T v)) = inner ℂ v (T v) := by rw [inner_conj_symm, e]
    change inner ℂ (T v) v = 0
    rw [e]
    exact Complex.ext (h0 v) (conj_eq_iff_im.1 e')
  exact ContinuousLinearMap.coe_injective h1

variable {X : AV g} {u : Unif X}

theorem e_shift (u : Unif X) (a : HomologyBasisIndex g → ℤ) (v : E g) : u.e (v + lat u.Ω a) = u.e v :=
  congrArg Subtype.val ((u.eq_iff _ _).2 ⟨a, rfl⟩)

variable {𝓛 : X.A.Modules} {T T' : E g →L[ℂ] E g} {χ χ' : (HomologyBasisIndex g → ℤ) → ℂ} {τ τ' : E g → SectionEvaluation₂ 𝓛}

theorem chi_ne (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (a : HomologyBasisIndex g → ℤ) : χ a ≠ 0 := by
  intro h0
  have := h.norm a
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem factor_ne (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (a : HomologyBasisIndex g → ℤ) (w v : E g) : χ a * fac T w v ≠ 0 :=
  mul_ne_zero (chi_ne h a) (fac_ne _ _ _)

theorem cancel (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (v : E g) {c c' : ℂ} (e : c • τ v = c' • τ v) : c = c' :=
  smul_left_injective ℂ (h.triv.isEv v trivial).ne e

theorem ratio (h1 : StLine) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (h' : IsAppellHumbertTrivialisation u 𝓛 T' χ' τ') :
    ∃ b : E g → ℂ, Differentiable ℂ b ∧ (∀ v, b v ≠ 0) ∧ (∀ v, τ' v = b v • τ v) ∧
      ∀ a v, b (v + lat u.Ω a) * χ a = χ' a * (fac (T' - T) (lat u.Ω a) v * b v) := by
  obtain ⟨b, hb, hb'⟩ := h1.ratio h.inv isOpen_univ u.hol h.triv h'.triv
  refine ⟨b, differentiableOn_univ.1 hb, fun v => (hb' v trivial).1, fun v => (hb' v trivial).2, fun a v => ?_⟩
  have e := h'.shift a v
  rw [(hb' _ trivial).2, (hb' v trivial).2, h.shift, smul_smul, smul_smul] at e
  have e1 := cancel h v e
  have e2 : fac T' (lat u.Ω a) v = fac (T' - T) (lat u.Ω a) v * fac T (lat u.Ω a) v := by
    rw [← fac_add, sub_add_cancel]
  rw [e2] at e1
  apply mul_right_cancel₀ (fac_ne T (lat u.Ω a) v)
  linear_combination e1

theorem form_le (h1 : StLine) (ap : StPositive) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (h' : IsAppellHumbertTrivialisation u 𝓛 T' χ' τ') (v : E g) :
    0 ≤ (inner ℂ v ((T' - T) v)).re := by
  obtain ⟨b, hb, hb0, -, hs⟩ := ratio h1 h h'
  refine ap g u.Ω _ b (herm_sub h'.herm h.herm) hb (fun e => hb0 0 (congrFun e 0)) (fun a w => ?_) v
  have := congrArg norm (hs a w)
  rwa [norm_mul, norm_mul, h.norm, h'.norm, mul_one, one_mul] at this

theorem form_eq (h1 : StLine) (ap : StPositive) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (h' : IsAppellHumbertTrivialisation u 𝓛 T' χ' τ') : T = T' := by
  refine sub_eq_zero.1 (herm_eq_zero (herm_sub h.herm h'.herm) fun v => le_antisymm ?_ (form_le h1 ap h' h v))
  have := form_le h1 ap h h' v
  simp only [_root_.sub_apply, inner_sub_right, sub_re] at this ⊢
  linarith

theorem unique (h1 : StLine) (al : StLiouville) (ap : StPositive) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (h' : IsAppellHumbertTrivialisation u 𝓛 T' χ' τ') :
    T = T' ∧ χ = χ' ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ v, τ' v = c • τ v := by
  obtain rfl := form_eq h1 ap h h'
  obtain ⟨b, hb, hb0, hτ, hs⟩ := ratio h1 h h'
  have hs' : ∀ a v, b (v + lat u.Ω a) * χ a = χ' a * b v := fun a v => by
    rw [hs, sub_self]
    simp [fac]
  have hc := al g u.Ω b hb fun a v => by
    have := congrArg norm (hs' a v)
    rwa [norm_mul, norm_mul, h.norm, h'.norm, mul_one, one_mul] at this
  refine ⟨rfl, funext fun a => ?_, b 0, hb0 0, fun v => by rw [hτ, hc v 0]⟩
  have e := hs' a 0
  rw [hc _ 0, mul_comm] at e
  exact mul_right_cancel₀ (hb0 0) e

theorem isFactor (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) : IsFactor u.Ω fun a v => χ a * fac T (lat u.Ω a) v where
  diff _ := (fac_diff T _).const_mul _
  ne a v := factor_ne h a _ v
  add a b v := by
    refine cancel h v ?_
    rw [← h.shift, mul_smul, ← h.shift, ← h.shift, lat_add, add_assoc, add_comm (lat u.Ω b)]

theorem pull (h1 : StLine) (h2 : StPull) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (φ : X.A ⟶ X.A) (α : E g → E g)
    (β : (HomologyBasisIndex g → ℤ) → HomologyBasisIndex g → ℤ) (hα : Differentiable ℂ α) (hφ : ∀ v, u.e v ≫ φ = u.e (α v)) (hT : Herm T')
    (hβ : ∀ a v, α (v + lat u.Ω a) = α v + lat u.Ω (β a))
    (hf : ∀ a v, fac T (lat u.Ω (β a)) (α v) = fac T' (lat u.Ω a) v) :
    IsAppellHumbertTrivialisation u (pb φ 𝓛) T' (fun a => χ (β a)) fun v => pullEv φ (u.e v) (τ (α v)) := by
  have ht : TrivOn Set.univ (fun v => u.e v ≫ φ) 𝓛 fun v => τ (α v) := by
    have e : (fun v => u.e v ≫ φ) = u.e ∘ α := funext hφ
    rw [e]
    exact h1.triv_comp h.triv hα
  refine ⟨h.inv.pullback φ, hT, fun a => h.norm _, h2.triv_pull φ h.inv isOpen_univ u.hol ht, fun a v => ?_⟩
  rw [e_shift, hβ, h.shift, (h2.pull φ h.inv (ht.isEv v trivial)).2.2 _ (factor_ne h _ _ _), hf]

end FunctorAux

open FunctorAux in
theorem functor (h1 : StLine) (h2 : StPull) (h3 : StTensor) (h4 : StUnif) (al : StLiouville) (ap : StPositive)
    (as : StSemi) : StFunctor where
  semi h := as _ _ _ _ h.herm (isFactor h)
  unique h h' := unique h1 al ap h h'
  smul h hc := ⟨h.inv, h.herm, h.norm, h1.triv_smul h.triv (differentiableOn_const _) fun _ _ => hc, fun a v => by
    rw [h.shift, smul_comm]⟩
  iso j h := ⟨⟨fun x => by
      obtain ⟨U, hU, ⟨e⟩⟩ := h.inv.1 x
      exact ⟨U, hU, ⟨(Scheme.Modules.pullback U.ι).mapIso j ≪≫ e⟩⟩⟩, h.herm, h.norm, h1.triv_iso j h.triv,
    fun a v => by rw [h.shift]; rfl⟩
  tensor {g X u 𝓛 T χ τ 𝓜 T' χ' τ'} h h' := by
    refine ⟨h.inv.tensor_monoidalV2 h'.inv, herm_add h.herm h'.herm, fun a => ?_,
      h3.triv_tensor h.inv h'.inv isOpen_univ u.hol h.triv h'.triv, fun a v => ?_⟩
    · rw [Pi.mul_apply, norm_mul, h.norm, h'.norm, mul_one]
    · rw [e_shift, h.shift, h'.shift, (h3.tensor h.inv h'.inv (h.triv.isEv v trivial) (h'.triv.isEv v trivial)).2.2 _ _
        (factor_ne h _ _ _) (factor_ne h' _ _ _), fac_add, Pi.mul_apply, mul_mul_mul_comm]
  pow {g X u 𝓛 T χ τ} n h := by
    refine ⟨h.inv.tensorPow_monoidalV2 n, herm_smul h.herm (map_natCast _ n), fun a => ?_,
      h3.triv_pow n h.inv isOpen_univ u.hol h.triv, fun a v => ?_⟩
    · rw [Pi.pow_apply, norm_pow, h.norm, one_pow]
    · rw [e_shift, h.shift, (h3.pow n h.inv (h.triv.isEv v trivial)).2.2 _ (factor_ne h _ _ _), fac_pow, Pi.pow_apply,
        mul_pow]
  neg {g X u 𝓛 T χ τ} h := pull h1 h2 h _ (fun v => -v) (fun a => -a) differentiable_id.neg (h4.neg u) h.herm
    (fun a v => by rw [lat_neg, neg_add]) fun a v => by rw [lat_neg, fac_neg]
  nsmul {g X u 𝓛 T χ τ} n h := pull h1 h2 h _ (fun v => n • v) (fun a => n • a) (differentiable_id.const_smul n)
    (h4.nsmul u n) (herm_smul h.herm (by rw [map_pow, map_natCast]))
    (fun a v => by rw [lat_nsmul, smul_add]) fun a v => by rw [lat_nsmul, fac_nsmul]
  theta {g X u 𝓛 T χ τ} s h := by
    refine ⟨differentiableOn_univ.1 ((h.triv.diff ⊤ s).mono fun v _ => ⟨trivial, ?_⟩), fun a v => ?_⟩
    · exact fun _ _ => trivial
    · rw [h.shift]; rfl

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
