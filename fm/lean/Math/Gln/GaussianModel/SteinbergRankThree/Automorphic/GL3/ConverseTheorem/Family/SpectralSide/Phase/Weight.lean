import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.LocalFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.AsaiResidue

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {σ : F.Form}
  {T : Finset (Option (Place k))} {𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)} {φ : G k n → ℂ}
open Classical
open scoped ComplexOrder

theorem map_sum_cusp {ι : Type} [Fintype ι] (l : (G k n → ℂ) → ℂ) (smul : ∀ (c : ℂ) φ, l (c • φ) = c * l φ)
    (add : ∀ φ ∈ cusp k n, ∀ φ' ∈ cusp k n, l (φ + φ') = l φ + l φ') (c : ι → ℂ) {χ : ι → G k n → ℂ}
    (h : ∀ i, χ i ∈ cusp k n) : l (∑ i, c i • χ i) = ∑ i, c i * l (χ i) := by
  let L : cuspSpace k n →ₗ[ℂ] ℂ := ⟨⟨fun φ => l φ, fun φ φ' => add _ φ.2 _ φ'.2⟩, fun c φ => smul c φ⟩
  have e (φ) : L φ = l φ := rfl
  have (x : ι → cuspSpace k n) : l (∑ i, c i • (x i).1) = ∑ i, c i * l (x i) := by
    simpa only [e, Submodule.coe_sum, Submodule.coe_smul, smul] using map_sum L (fun i => c i • x i) .univ
  exact this fun i => ⟨χ i, h i⟩

theorem eqv_none (hψ : IsChar p₀ ψ) : (eqv ψ p₀ q {none} : Submodule ℂ (G k n → ℂ)) = ⊤ := eq_top_iff.2 fun φ _ a ha hA g => by
  obtain rfl : a = 1 := by rw [← mem_At_iff_part.1 hA, part_none, ha.1.1, map_one]
  simp [affine_of_real hψ (one_mem _)]

theorem Setting.exists_weight (S : Setting p₀ q ψ F V σ T 𝒲) (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hσ : F.IsRegular σ)
    (ram : ∀ v : Place k, some v ∈ T → bar v = v → (below v : ℤ) ∣ discr k) (Λ : (G k n → ℂ) →ₗ[ℂ] ℂ)
    (hφ : φ ∈ V n σ) (he : φ ∈ eqv ψ p₀ q .univ) (ne : φ ≠ 0)
    (hΛ : ∀ χ ∈ V n σ, χ ∈ eqv ψ p₀ q .univ → petersson φ χ = conj (Λ fun g => whittaker ψ χ (part {none} g))) :
    IsHilbert none (𝒲 none) ∧ ∃ (m : ℕ) (W : Fin m → G k n → ℂ), (∀ i, W i ∈ 𝒲 none) ∧ ∀ z,
      (fun i => ∫ g, W i g ∂periodMeasure 0, z) ∈ Submodule.span ℂ (pairings none (𝒲 none) Λ W) →
        ∃ w : ℂ, 0 ≤ w ∧ period φ = z * w := by
  obtain ⟨m, a, W, χ, hW, hχ, sum⟩ := S.exists_sum hφ he
  have mem (i) (v) (hv : v ∈ T) : W i v ∈ 𝒲 v := (hW i v hv).1
  obtain ⟨i₀, ne₀⟩ : ∃ i, ∀ v ∈ T, W i v ≠ 0 := by
    by_contra! h
    refine ne (sum.trans (Finset.sum_eq_zero fun i _ => ?_))
    obtain ⟨v, hv, z⟩ := h i
    rw [S.eq_zero (φ := χ i) (Finset.prod_eq_zero hv z ▸ hχ i), smul_zero]
  have hilb (v) (hv : v ∈ T) : IsHilbert v (𝒲 v) := ⟨S.model.memLp v hv, fun _ => S.definite (mem i₀) ne₀ hv⟩
  have inf := S.outside.infinite
  refine ⟨hilb _ inf, m, (W · none), (mem · _ inf), fun z hz => ?_⟩
  let l (v : Option (Place k)) : (G k n → ℂ) → ℂ := v.elim Λ fun _ => (· 1)
  let P (v) := pairings v (𝒲 v ⊓ eqv ψ p₀ q {v}) (l v) (W · v)
  have factor : ∀ p ∈ T.image under, ∃ y : ℂ, (if p = 0 then y = z else 0 ≤ y) ∧
      (fun i => ∫ g, ∏ v ∈ T with under v = p, W i v g ∂periodMeasure p, y) ∈ ∏ v ∈ T with under v = p, Submodule.span ℂ (P v) := by
    rw [Finset.forall_mem_image]
    rintro (_ | v) hv
    · refine ⟨z, by simp [under], ?_⟩
      simp only [S.fibre_none, Finset.prod_singleton, P, eqv_none S.char, inf_top_eq]
      exact hz
    have u : under (some v) = below v := Option.elim_some ..
    simp only [u.trans_ne (prime_below v).ne_zero, ↓reduceIte]
    by_cases hb : bar v = v
    · have one : {w ∈ T | under w = under (some v)} = {some v} := by simpa [hb] using S.fibre_some hv
      obtain ⟨m', e, he, h⟩ := ((hilb _ hv).inf (eqv ψ p₀ q {some v})).exists_pairing
        (fun _ hf => S.integrable_single hv one hf.1) (· 1) (W · (some v)) (hW · _ hv)
      simp only [one, Finset.prod_singleton]
      have int (j) := S.integrable_single hv one (he j).1
      rw [u] at h int ⊢
      refine ⟨_, Finset.sum_nonneg fun j _ => ?_, h _ id⟩
      obtain ⟨c, hc, eq⟩ := (S.isSpherical hF (mem i₀) ne₀ (S.meaning.rank ((Submodule.ne_bot_iff _).2 ⟨φ, hφ, ne⟩)) hv hb
        (he j)).period_nonneg (by have := S.three_le; omega) (ram v hv hb) (by rw [← hσ.selfDual, hb])
        (fun z hz => by simpa [hF.tempered σ hσ] using hF.bound σ v z hz) (int j) S.char.real
      rw [eq, mul_assoc]
      exact mul_nonneg (Complex.zero_le_real.2 hc) (mul_star_self_nonneg _)
    · have ne : some v ≠ some (bar v) := by simpa using Ne.symm hb
      simp only [S.fibre_some hv, Finset.prod_pair ne]
      rw [u]
      exact S.exists_split hv hb (hilb _ hv) (W · (some v)) (W · (some (bar v))) (hW · _ hv) (mem · _ (S.outside.full _ hv (some (bar v)) (below_bar v)))
  choose! y sign hy using factor
  obtain ⟨c, hc, inner⟩ := S.model.inner
  let R : (Fin m → ℂ) × ℂ →ₗ[ℂ] ℂ := ∑ i, (a i * c) • (LinearMap.proj i ∘ₗ LinearMap.fst ℂ _ ℂ)
  have hR (x) : x ∈ LinearMap.eqLocus R (LinearMap.snd ℂ _ ℂ) ↔ ∑ i, a i * (c * x.1 i) = x.2 := by simp [R, mul_assoc]
  have rel := prod_mem_of_fibres T under P (LinearMap.eqLocus R (LinearMap.snd ℂ _ ℂ)) (fun x hx => by
    choose! e he eq using hx
    obtain ⟨χ', h'⟩ := S.model.pure e fun v hv => (he v hv).1
    have w : (fun g => whittaker ψ χ' (part {none} g)) = (∏ v ∈ T.erase none, e v 1) • e none := by
      rw [← slice_prod (fun v hv => S.loc v hv _ (he v hv).1) inf]
      exact funext fun g => by
        rw [slice_apply, map_one, one_mul]
        exact h'.2.2 (At_mono (by simpa using inf) (part_mem_At {none} g))
    have := hΛ χ' h'.1 (S.eqv_of_pure he h')
    rw [sum, map_sum_cusp (petersson · χ') (petersson_smul_left · · _) (fun _ h _ h'' => petersson_add_left h h'' (S.cusp _ h'.1))
      a fun i => S.cusp _ (hχ i).1, w] at this
    simp only [fun i => inner (W i) (mem i) e (fun v hv => (he v hv).1) (χ i) (hχ i).1 χ' h'.1 (hχ i).2 h'.2] at this
    rw [hR, ← Finset.prod_congr rfl eq]
    simp only [Prod.fst_prod, Prod.snd_prod, Finset.prod_apply]
    rw [this, ← map_prod, map_smul, ← Finset.prod_erase_mul _ _ inf]
    refine congrArg (fun t => conj (t * Λ (e none))) (Finset.prod_congr rfl ?_)
    rintro (_ | v) hv
    exacts [by simp at hv, rfl]) _ hy
  rw [hR] at rel
  simp only [Prod.fst_prod, Prod.snd_prod, Finset.prod_apply] at rel
  choose Q hQ using fun p : Nat.Primes => exists_below k p.2
  obtain ⟨c', ρ, hc', res, per⟩ := S.model.period Q hQ
  rw [← Finset.mul_prod_erase _ y (show 0 ∈ T.image under from Finset.mem_image_of_mem under inf),
    show y 0 = z by simpa using sign 0 (Finset.mem_image_of_mem under inf)] at rel
  refine ⟨(c' / c : ℝ) * ρ * ∏ p ∈ (T.image under).erase 0, y p, mul_nonneg (mul_nonneg
    (Complex.zero_le_real.2 (by positivity)) (residue_nonneg hF hσ _ res)) (Finset.prod_nonneg fun p hp => ?_), ?_⟩
  · simpa [Finset.ne_of_mem_erase hp] using sign p (Finset.mem_of_mem_erase hp)
  rw [sum, map_sum_cusp period period_smul (fun _ h _ => period_add h) a fun i => S.cusp _ (hχ i).1, mul_left_comm, ← rel,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c : ℂ) ≠ 0 := mod_cast hc.ne'
  rw [per (W i) (mem i) (χ i) (hχ i).1 (hχ i).2]
  push_cast
  field_simp

end AutomorphicGLn.Family.Spectral.Phase
