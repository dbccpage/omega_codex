import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm
open scoped Real

namespace Kernel
variable {g : ℕ} {X : AV g}

theorem nsmul_eq_one_iff (h4 : StUnif) (u : Unif X) (n : ℕ) (x : HomologyBasisIndex g → ℝ) :
    X.L.nsmul _ n (u.pt (u.Ω x)) = X.L.one _ ↔ ∃ a : HomologyBasisIndex g → ℤ, ∀ i, n * x i = a i := by
  rw [← h4.nsmul_pt, ← h4.zero u, u.eq_iff]
  refine exists_congr fun a => ?_
  rw [zero_add, lat, ← map_nsmul u.Ω, u.Ω.injective.eq_iff, funext_iff]
  simp only [Pi.smul_apply, nsmul_eq_mul]

theorem nsmul_div (h4 : StUnif) (u : Unif X) {n : ℕ} (hn : 0 < n) (a : HomologyBasisIndex g → ℤ) :
    X.L.nsmul _ n (u.pt (u.Ω fun i => (a i : ℝ) / n)) = X.L.one _ :=
  (nsmul_eq_one_iff h4 u n _).2 ⟨a, fun i => by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp⟩

theorem exists_div (h4 : StUnif) (u : Unif X) {n : ℕ} (hn : 0 < n) {y : Pt X.f} (hy : X.L.nsmul _ n y = X.L.one _) :
    ∃ a : HomologyBasisIndex g → ℤ, y = u.pt (u.Ω fun i => (a i : ℝ) / n) := by
  obtain ⟨w, rfl⟩ := u.surj y
  obtain ⟨x, rfl⟩ := u.Ω.surjective w
  obtain ⟨a, ha⟩ := (nsmul_eq_one_iff h4 u n x).1 hy
  refine ⟨a, ?_⟩
  congr 2
  funext i
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← ha i]; field_simp

theorem alg_nsmul_iff (n : ℕ) (P : X.L.AlgPoints X.comm ℂ) :
    n • P = 0 ↔ X.L.nsmul _ n (RelativeGroupLaw.AlgPoints.toPoint P) = X.L.one _ := by
  rw [← RelativeGroupLaw.AlgPoints.toPoint_injective.eq_iff, RelativeGroupLaw.AlgPoints.toPoint_nsmul,
    RelativeGroupLaw.AlgPoints.toPoint_zero]

theorem exp_eq_one_iff_int (r : ℝ) : exp (2 * π * I * r) = 1 ↔ ∃ m : ℤ, r = m := by
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  rw [mul_comm (m : ℂ), mul_right_inj' two_pi_I_ne_zero]
  exact_mod_cast Iff.rfl

theorem exp_div_iff (r : ℝ) {n : ℕ} (hn : 0 < n) : 1 = exp (2 * π * I * r / n) ↔ ∃ m : ℤ, r = n * m := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : 2 * π * I * r / n = 2 * π * I * ((r / n : ℝ) : ℂ) := by push_cast; ring
  rw [eq_comm, this, exp_eq_one_iff_int]
  refine exists_congr fun m => ?_
  rw [div_eq_iff h, mul_comm]

theorem im_smul (r : ℝ) (T : E g →L[ℂ] E g) (x y : E g) :
    (inner ℂ x (((r : ℂ) • T) y)).im = r * (inner ℂ x (T y)).im := by
  rw [_root_.smul_apply, inner_smul_right, im_ofReal_mul]

theorem torsion (h4 : StUnif) (H2 : WeilRiemann) {u : Unif X} {𝓛 T χ τ} (n : ℕ) (b : HomologyBasisIndex g → ℤ) (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ)
    (hn : 0 < n) : Nonempty (pb (translation X.f X.L (u.pt (u.Ω fun i => (b i : ℝ) / n))) 𝓛 ≅ 𝓛) ↔
      ∀ a, ∃ m : ℤ, (inner ℂ (lat u.Ω a) (T (lat u.Ω b))).im = n * m := by
  have key := forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso ℂ X.f X.L X.comm X.bundle 𝓛 h.inv g X.dim n
    (by exact_mod_cast hn.ne') (RelativeGroupLaw.AlgPoints.ofPoint (u.pt (u.Ω fun i => (b i : ℝ) / n)))
    ((alg_nsmul_iff n _).2 (by rw [RelativeGroupLaw.AlgPoints.toPoint_ofPoint]; exact nsmul_div h4 u hn b))
  refine key.symm.trans ⟨fun H a => ?_, fun H P hP => ?_⟩
  · have := H (RelativeGroupLaw.AlgPoints.ofPoint (u.pt (u.Ω fun i => (a i : ℝ) / n)))
      ((alg_nsmul_iff n _).2 (by rw [RelativeGroupLaw.AlgPoints.toPoint_ofPoint]; exact nsmul_div h4 u hn a))
    exact (exp_div_iff _ hn).1 ((H2 g X u 𝓛 T χ τ n a b 1 h hn).1 this)
  · obtain ⟨a, ha⟩ := exists_div h4 u hn ((alg_nsmul_iff n P).1 hP)
    have := (H2 g X u 𝓛 T χ τ n a b 1 h hn).2 ((exp_div_iff _ hn).2 (H a))
    rw [← ha] at this
    exact this

theorem integral_of_iso (h1 : StLine) (h2 : StPull) (h4 : StUnif) (al : StLiouville) {u : Unif X} {𝓛 T χ τ}
    (h : IsAppellHumbertTrivialisation u 𝓛 T χ τ) (w : E g) (j : pb (translation X.f X.L (u.pt w)) 𝓛 ≅ 𝓛) (a : HomologyBasisIndex g → ℤ) :
    ∃ m : ℤ, (inner ℂ (lat u.Ω a) (T w)).im = m := by
  have hd : Differentiable ℂ fun v : E g => v + w := differentiable_id.add_const w
  have t1 : TrivOn Set.univ (u.e ∘ fun v => v + w) 𝓛 (τ ∘ fun v => v + w) := h1.triv_comp h.triv hd
  have t2 := h2.triv_push (translation X.f X.L (u.pt w)) h.inv (h1.triv_iso j h.triv)
  have he : (fun v => u.e v ≫ translation X.f X.L (u.pt w)) = u.e ∘ fun v => v + w := funext fun v => h4.translate u v w
  rw [he] at t2
  obtain ⟨b, hb, hb'⟩ := h1.ratio h.inv isOpen_univ (h1.hol_comp u.hol hd) t2 t1
  rw [differentiableOn_univ] at hb
  have hlin : ∀ (c : ℂ) (ε : SectionEvaluation₂ 𝓛), pushEv (translation X.f X.L (u.pt w)) (homEv j.hom (c • ε)) =
      c • pushEv (translation X.f X.L (u.pt w)) (homEv j.hom ε) := fun _ _ => rfl
  have hs : ∀ a v, b (v + lat u.Ω a) = exp (π * inner ℂ (lat u.Ω a) (T w)) * b v := by
    intro a v
    have e1 := (hb' (v + lat u.Ω a) trivial).2
    have e2 := (hb' v trivial).2
    simp only [Function.comp] at e1 e2
    rw [add_right_comm, h.shift, h.shift, hlin, e2, smul_smul, smul_smul] at e1
    have e3 := smul_left_injective ℂ (t2.isEv v trivial).ne e1
    have hχ : χ a ≠ 0 := fun h0 => by simpa [h0] using h.norm a
    have hf : fac T (lat u.Ω a) (v + w) = fac T (lat u.Ω a) v * exp (π * inner ℂ (lat u.Ω a) (T w)) := by
      rw [fac, fac, ← exp_add, map_add, inner_add_right]; congr 1; ring
    have hf0 : fac T (lat u.Ω a) v ≠ 0 := exp_ne_zero _
    apply mul_right_cancel₀ (mul_ne_zero hχ hf0)
    rw [← e3, hf]; ring
  let B : E g → ℂ := fun v => b v * exp (-(π * inner ℂ (T w) v))
  have hB : Differentiable ℂ B :=
    hb.mul (((innerSL ℂ (T w)).differentiable.const_mul (π : ℂ)).neg.cexp)
  have hBs : ∀ a v, B (v + lat u.Ω a) = exp (2 * π * I * ((inner ℂ (lat u.Ω a) (T w)).im : ℝ)) * B v := by
    intro a v
    have : 2 * π * I * ((inner ℂ (lat u.Ω a) (T w)).im : ℝ) =
        π * inner ℂ (lat u.Ω a) (T w) + -(π * inner ℂ (T w) (lat u.Ω a)) := by
      rw [← inner_conj_symm (T w), ← sub_eq_add_neg, ← mul_sub, Complex.sub_conj]; push_cast; ring
    simp only [B]
    rw [hs, this, inner_add_right, mul_add, neg_add, exp_add, exp_add]; ring
  have hc := al g u.Ω B hB (fun a v => by
    rw [hBs, norm_mul, show 2 * π * I * ((inner ℂ (lat u.Ω a) (T w)).im : ℝ) =
      ((2 * π * (inner ℂ (lat u.Ω a) (T w)).im : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul])
    (0 + lat u.Ω a) 0
  have hB0 : B 0 ≠ 0 := mul_ne_zero (hb' 0 trivial).1 (exp_ne_zero _)
  rw [hBs] at hc
  exact (exp_eq_one_iff_int _).1 (mul_right_cancel₀ hB0 (hc.trans (one_mul _).symm))

end Kernel
open Kernel

theorem kernel (h4 : StUnif) (h7 : StFunctor) (H2 : WeilRiemann) : StKernel where
  torsion n b h hn := torsion h4 H2 n b h hn
  unimodular {g X u 𝓛 T χ τ} d h hd hK := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    refine ⟨fun a b => ?_, fun n b hn H => ?_⟩
    · obtain ⟨m, hm⟩ := (torsion h4 H2 d b h hd).1 ((hK _).2 (nsmul_div h4 u hd b)) a
      exact ⟨m, by rw [hc, im_smul, hm]; field_simp⟩
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hi := (torsion h4 H2 (d * n) b h (Nat.mul_pos hd hn)).2 fun a => by
        obtain ⟨m, hm⟩ := H a
        rw [hc, im_smul, inv_mul_eq_iff_eq_mul₀ hd'] at hm
        exact ⟨m, by rw [hm]; push_cast; ring⟩
      obtain ⟨c, hc⟩ := (nsmul_eq_one_iff h4 u d _).1 ((hK _).1 hi)
      refine ⟨c, funext fun i => ?_⟩
      have : (b i : ℝ) = n * c i := by rw [← hc i]; push_cast; field_simp
      rw [Pi.smul_apply, nsmul_eq_mul]
      exact_mod_cast this

theorem kernelIs (h1 : StLine) (h2 : StPull) (h4 : StUnif) (h7 : StFunctor) (h8 : StKernel) (al : StLiouville) :
    StKernelIs := by
  rintro g X u 𝓛 d χ τ hd ⟨ψ, hψ, hΩ⟩ h y
  have him : ∀ (a : HomologyBasisIndex g → ℤ) (x : HomologyBasisIndex g → ℝ), (inner ℂ (lat u.Ω a) (((d : ℂ) • (1 : E g →L[ℂ] E g)) (u.Ω x))).im =
      d * ((fun i => (a i : ℝ)) ⬝ᵥ intMat ℝ ψ *ᵥ x) := fun a x => by
    rw [← ofReal_natCast, im_smul, one_apply_eq_self, lat, hΩ]
  refine ⟨fun ⟨j⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨w, rfl⟩ := u.surj y
    obtain ⟨x, rfl⟩ := u.Ω.surjective w
    have H : ∀ i, ∃ m : ℤ, d * x i = m := fun i => by
      obtain ⟨m, hm⟩ := integral_of_iso h1 h2 h4 al h _ j (ψ.adjugate i)
      refine ⟨m, ?_⟩
      rw [← hm, him]
      have e : intMat ℝ ψ.adjugate * intMat ℝ ψ = 1 := by
        have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul ψ)
        rw [hψ, one_smul, map_mul, map_one] at this
        exact this
      have e' : (intMat ℝ ψ.adjugate *ᵥ intMat ℝ ψ *ᵥ x) i = x i := by rw [mulVec_mulVec, e, one_mulVec]
      exact congrArg (fun r => (d : ℝ) * r) e'.symm
    choose a ha using H
    exact (nsmul_eq_one_iff h4 u d x).2 ⟨a, ha⟩
  · obtain ⟨b, rfl⟩ := exists_div h4 u hd hy
    refine (h8.torsion d b h hd).2 fun a => ⟨a ⬝ᵥ ψ *ᵥ b, ?_⟩
    refine (him a _).trans ?_
    simp [dotProduct, mulVec]

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
