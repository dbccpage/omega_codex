import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix
open SiegelFamily (sym siegel)

variable {g : ℕ}

theorem intMat_vec (γ : Mx g ℤ) (j : ℕ) (a : HomologyBasisIndex g → ℤ) : intMat ℝ γ *ᵥ vec ℝ (j, a) = vec ℝ (j, γ *ᵥ a) := by
  funext i
  simp only [vec, mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem half_eq_vec (η : HomologyBasisIndex g → Fin 2) : half η = vec ℝ (0 + 1, fun i => ((η i : ℕ) : ℤ)) := by
  funext i; simp [vec, half]

theorem two_vec (j : ℕ) (a : HomologyBasisIndex g → ℤ) (η : HomologyBasisIndex g → Fin 2) :
    2 • vec ℝ (j, a) + half η = vec ℝ (j + 1, fun i => 4 * a i + 2 ^ j * ((η i : ℕ) : ℤ)) := by
  funext i
  simp only [vec, half, Pi.add_apply, two_nsmul]
  push_cast; field_simp; ring

theorem two_vec' (j : ℕ) (a : HomologyBasisIndex g → ℤ) (η : HomologyBasisIndex g → Fin 2) :
    2 • vec ℝ (j + 1 + 1, a) + half η = vec ℝ (j + 1, fun i => a i + 2 ^ j * ((η i : ℕ) : ℤ)) := by
  funext i
  simp only [vec, half, Pi.add_apply, two_nsmul]
  push_cast; field_simp; ring

theorem vec_one (a : HomologyBasisIndex g → ℤ) : ∃ (η : HomologyBasisIndex g → Fin 2) (n : HomologyBasisIndex g → ℤ), vec ℝ (0 + 1, a) = half η + fun i => (n i : ℝ) := by
  have h (m : ℤ) : ∃ (e : Fin 2) (n : ℤ), m = (e : ℕ) + 2 * n := by
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · exact ⟨0, m / 2, by simp only [Fin.val_zero]; omega⟩
    · exact ⟨1, m / 2, by simp only [Fin.val_one]; omega⟩
  choose e n h using h
  refine ⟨fun i => e (a i), fun i => n (a i), funext fun i => ?_⟩
  have : (a i : ℝ) = ((e (a i) : ℕ) : ℝ) + 2 * n (a i) := by exact_mod_cast h (a i)
  simp only [vec, half, Pi.add_apply]
  rw [this]; ring

theorem eval_homogeneous {ι : Type} [Fintype ι] {q : MvPolynomial ι ℂ} {k : ℕ} (hq : q.IsHomogeneous k) (c : ℂ) (v : ι → ℂ) :
    q.eval (fun i => c * v i) = c ^ k * q.eval v := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hq (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

namespace Sys
variable {D : Datum g} (S : Sys D) (η₀ : HomologyBasisIndex g → Fin 2)

theorem mem_siegel {x : Fin S.n → ℂ} (hx : x ∈ S.B) : S.κ x ∈ siegel g := (S.bij.mapsTo hx).1

theorem analyticOnNhd_thetaNull₂ (hq : StQuasi) (a : HomologyBasisIndex g → ℝ) : AnalyticOnNhd ℂ (fun x => th (S.κ x) a) S.B :=
  (hq g a).1.comp S.analytic fun _ hx => S.mem_siegel hx

def U : Type := {x // x ∈ S.B ∧ th (S.κ x) (half η₀) ≠ 0}

def y (a : HomologyBasisIndex g → ℝ) : S.U η₀ → ℂ := fun x => th (S.κ x.1) a / th (S.κ x.1) (half η₀)

def A : Subalgebra ℂ (S.U η₀ → ℂ) := Algebra.adjoin ℂ (Set.range fun a : DyadicVector g => S.y η₀ (vec ℝ (a.1 + 1, a.2)))

theorem y_mem (j : ℕ) (a : HomologyBasisIndex g → ℤ) : S.y η₀ (vec ℝ (j + 1, a)) ∈ S.A η₀ := Algebra.subset_adjoin ⟨(j, a), rfl⟩

def mv (γ : D.Γ) (x : S.U η₀) : S.U η₀ :=
  ⟨S.act γ x.1, S.maps γ x.2.1, by rw [S.null γ η₀ _ x.2.1]; exact mul_ne_zero (S.ne γ _ x.2.1) x.2.2⟩

theorem mv_one (x : S.U η₀) : S.mv η₀ 1 x = x := Subtype.ext (S.one _ x.2.1)

theorem mv_mul (γ γ' : D.Γ) (x : S.U η₀) : S.mv η₀ (γ * γ') x = S.mv η₀ γ (S.mv η₀ γ' x) := Subtype.ext (S.mul _ _ _ x.2.1)

def pull (γ : D.Γ) : (S.U η₀ → ℂ) →ₐ[ℂ] (S.U η₀ → ℂ) where
  toFun f := fun x => f (S.mv η₀ γ⁻¹ x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pull_eq {γ : D.Γ} {f f' : S.U η₀ → ℂ} (h : ∀ x, f' (S.mv η₀ γ x) = f x) : S.pull η₀ γ f = f' := by
  funext x
  have := h (S.mv η₀ γ⁻¹ x)
  rw [← mv_mul, mul_inv_cancel, mv_one] at this
  exact this.symm

theorem pull_y (γ : D.Γ) (a : HomologyBasisIndex g → ℝ) : S.pull η₀ γ (S.y η₀ a) = S.y η₀ (intMat ℝ γ.1.1 *ᵥ a) :=
  S.pull_eq η₀ fun x => by
    change th (S.κ (S.act γ x.1)) _ / th (S.κ (S.act γ x.1)) _ = _
    rw [S.move γ a _ x.2.1, S.null γ η₀ _ x.2.1, mul_div_mul_left _ _ (S.ne γ _ x.2.1)]; rfl

theorem pull_half (γ : D.Γ) (η : HomologyBasisIndex g → Fin 2) : S.pull η₀ γ (S.y η₀ (half η)) = S.y η₀ (half η) :=
  S.pull_eq η₀ fun x => by
    change th (S.κ (S.act γ x.1)) _ / th (S.κ (S.act γ x.1)) _ = _
    rw [S.null γ η _ x.2.1, S.null γ η₀ _ x.2.1, mul_div_mul_left _ _ (S.ne γ _ x.2.1)]; rfl

theorem pull_mem (γ : D.Γ) {f : S.U η₀ → ℂ} (hf : f ∈ S.A η₀) : S.pull η₀ γ f ∈ S.A η₀ := by
  have : S.A η₀ ≤ (S.A η₀).comap (S.pull η₀ γ) := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    change S.pull η₀ γ (S.y η₀ _) ∈ S.A η₀
    rw [pull_y, intMat_vec]
    exact S.y_mem η₀ _ _)
  exact this hf

def thetaNullRingPullback (γ : D.Γ) : S.A η₀ →ₐ[ℂ] S.A η₀ :=
  ((S.pull η₀ γ).comp (Subalgebra.val _)).codRestrict _ fun f => S.pull_mem η₀ γ f.2

theorem thetaNullRingPullback_one : S.thetaNullRingPullback η₀ 1 = AlgHom.id ℂ _ :=
  AlgHom.ext fun f => Subtype.ext (S.pull_eq η₀ fun x => by rw [mv_one]; rfl)

theorem thetaNullRingPullback_mul (γ γ' : D.Γ) : S.thetaNullRingPullback η₀ (γ * γ') = (S.thetaNullRingPullback η₀ γ).comp (S.thetaNullRingPullback η₀ γ') :=
  AlgHom.ext fun f => Subtype.ext (funext fun x => by
    change f.1 (S.mv η₀ (γ * γ')⁻¹ x) = f.1 (S.mv η₀ γ'⁻¹ (S.mv η₀ γ⁻¹ x))
    rw [_root_.mul_inv_rev, mv_mul])

def thetaNullRingAction : D.Γ →* (S.A η₀ ≃ₐ[ℂ] S.A η₀) where
  toFun γ := AlgEquiv.ofAlgHom (S.thetaNullRingPullback η₀ γ) (S.thetaNullRingPullback η₀ γ⁻¹) (by rw [← thetaNullRingPullback_mul, mul_inv_cancel, thetaNullRingPullback_one])
    (by rw [← thetaNullRingPullback_mul, inv_mul_cancel, thetaNullRingPullback_one])
  map_one' := AlgEquiv.ext fun f => AlgHom.congr_fun (S.thetaNullRingPullback_one η₀) f
  map_mul' γ γ' := AlgEquiv.ext fun f => AlgHom.congr_fun (S.thetaNullRingPullback_mul η₀ γ γ') f

theorem thetaNullRingAction_val (γ : D.Γ) (f : S.A η₀) : (S.thetaNullRingAction η₀ γ f).1 = S.pull η₀ γ f.1 := rfl

def ev (x : S.U η₀) : S.A η₀ →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (Subalgebra.val _)

theorem ev_apply (x : S.U η₀) (f : S.A η₀) : S.ev η₀ x f = f.1 x := rfl

theorem ev_ext {f f' : S.A η₀} (h : ∀ x, S.ev η₀ x f = S.ev η₀ x f') : f = f' := Subtype.ext (funext h)

def t (η : HomologyBasisIndex g → Fin 2) : S.A η₀ := ⟨S.y η₀ (half η), by rw [half_eq_vec]; exact S.y_mem η₀ _ _⟩

theorem exists_num (hq : StQuasi) {f : S.U η₀ → ℂ} (hf : f ∈ S.A η₀) : ∃ (e : ℕ) (G : (Fin S.n → ℂ) → ℂ),
    AnalyticOnNhd ℂ G S.B ∧ ∀ x : S.U η₀, G x.1 = f x * th (S.κ x.1) (half η₀) ^ e := by
  have h0 := S.analyticOnNhd_thetaNull₂ hq (half η₀)
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    exact ⟨1, _, S.analyticOnNhd_thetaNull₂ hq (vec ℝ (a.1 + 1, a.2)), fun x => by rw [pow_one]; exact (div_mul_cancel₀ _ x.2.2).symm⟩
  | algebraMap r => exact ⟨0, fun _ => r, analyticOnNhd_const, fun x => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨e, G, hG, h⟩ := h
    obtain ⟨e', G', hG', h'⟩ := h'
    refine ⟨e + e', fun x => G x * th (S.κ x) (half η₀) ^ e' + G' x * th (S.κ x) (half η₀) ^ e,
      (hG.mul (h0.pow e')).add (hG'.mul (h0.pow e)), fun x => ?_⟩
    simp only [h x, h' x, Pi.add_apply]; ring
  | mul f f' _ _ h h' =>
    obtain ⟨e, G, hG, h⟩ := h
    obtain ⟨e', G', hG', h'⟩ := h'
    refine ⟨e + e', fun x => G x * G' x, hG.mul hG', fun x => ?_⟩
    simp only [h x, h' x, Pi.mul_apply]; ring

theorem exists_general (hg : StGeneral) (hq : StQuasi) (x₀ : S.U η₀) {ι : Type} [Countable ι] (G : ι → (Fin S.n → ℂ) → ℂ)
    (hG : ∀ i, AnalyticOnNhd ℂ (G i) S.B) : ∃ x : S.U η₀, ∀ i, G i x.1 = 0 → ∀ z ∈ S.B, G i z = 0 := by
  obtain ⟨x, hx, h⟩ := hg S.n S.B (Option ι) (fun i => i.elim (fun x => th (S.κ x) (half η₀)) G) S.isOpen
    S.convex.isPreconnected ⟨_, x₀.2.1⟩ (by rintro (_ | i); exacts [S.analyticOnNhd_thetaNull₂ hq _, hG i])
  exact ⟨⟨x, hx, fun h0 => x₀.2.2 (h none h0 _ x₀.2.1)⟩, fun i => h (some i)⟩

theorem zero_of_zero (hg : StGeneral) (hq : StQuasi) (x₀ : S.U η₀) {G : (Fin S.n → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G S.B)
    (h : ∀ x : S.U η₀, G x.1 = 0) : ∀ z ∈ S.B, G z = 0 := by
  obtain ⟨x, hx⟩ := S.exists_general η₀ hg hq x₀ (fun _ : Unit => G) fun _ => hG
  exact hx () (h x)

theorem integral (hq : StQuasi) (h4 : StFour) (f : S.A η₀) : IsIntegral (Algebra.adjoin ℂ (Set.range (S.t η₀))) f := by
  let N : Subalgebra ℂ (S.A η₀) := (integralClosure (Algebra.adjoin ℂ (Set.range (S.t η₀))) (S.A η₀)).restrictScalars ℂ
  have ht (η) : S.t η₀ η ∈ N :=
    isIntegral_algebraMap (R := Algebra.adjoin ℂ (Set.range (S.t η₀))) (x := ⟨S.t η₀ η, Algebra.subset_adjoin ⟨η, rfl⟩⟩)
  have hy (j : ℕ) : ∀ a, (⟨_, S.y_mem η₀ j a⟩ : S.A η₀) ∈ N := by
    induction j with
    | zero =>
      intro a
      obtain ⟨η, n, h⟩ := vec_one a
      obtain ⟨k, hk⟩ : ∃ k : ℂ, ∀ τ ∈ siegel g, th τ (half η + fun i => (n i : ℝ)) = k * th τ (half η) :=
        ⟨_, fun τ hτ => (hq g (half η)).2 τ hτ n⟩
      have : (⟨_, S.y_mem η₀ 0 a⟩ : S.A η₀) = k • S.t η₀ η := Subtype.ext (funext fun x => by
        change th _ _ / _ = k * (th _ _ / _)
        rw [h, hk _ (S.mem_siegel x.2.1), mul_div_assoc])
      rw [this]; exact N.smul_mem (ht η) k
    | succ j ih =>
      intro a
      obtain ⟨k, hk⟩ := h4 g (vec ℝ (j + 1 + 1, a))
      have : (⟨_, S.y_mem η₀ (j + 1) a⟩ : S.A η₀) ^ 4 = ∑ η, k η •
          ((⟨_, S.y_mem η₀ j fun i => a i + 2 ^ j * ((η 0 i : ℕ) : ℤ)⟩ : S.A η₀) * S.t η₀ (η 1) * S.t η₀ (η 2) * S.t η₀ (η 3)) :=
        S.ev_ext η₀ (fun x => by
          simp only [map_pow, map_sum, map_smul, map_mul]
          simp only [ev_apply, t, y, smul_eq_mul]
          rw [div_pow, hk _ (S.mem_siegel x.2.1), Finset.sum_div]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [two_vec']; ring)
      refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
      rw [this]
      exact N.sum_mem fun η _ => N.smul_mem (N.mul_mem (N.mul_mem (N.mul_mem (ih _) (ht _)) (ht _)) (ht _)) _
  obtain ⟨f, hf⟩ := f
  change (⟨f, hf⟩ : S.A η₀) ∈ N
  induction hf using Algebra.adjoin_induction with
  | mem f hf => obtain ⟨a, rfl⟩ := hf; exact hy _ _
  | algebraMap r => exact N.algebraMap_mem r
  | add f f' _ _ h h' => exact N.add_mem h h'
  | mul f f' _ _ h h' => exact N.mul_mem h h'

end Sys
end AbelianMotives.ClassicalResults₂.HalfTwist₂
