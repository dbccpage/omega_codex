import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Adjoint
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.RegularForms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Level
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {f : G k n → ℂ} {σ τ : F.Form} {H q : ℕ}

namespace Expansion

section
omit [IsImaginaryQuadratic k]

theorem isArch_of_isGround (h : IsGround ψ H f) : IsArch ψ f where
  smooth := h.smooth
  isLocal := h.isLocal
  whittaker u hu g := by rw [h.whittaker u hu.1, ← part_none, mem_At_iff_part.1 hu.2]
  support a ne := by simpa only [infPart_atInfinity] using h.support _ ne

theorem regular_of_arch (hF : F.ImaginaryQuadraticCuspFormHypotheses) (odd : Odd n) (hn : 3 ≤ n) {h : ℤ} (ne : h ≠ 0)
    (e : F.arch σ = Finset.univ.val.map fun i : Fin n => (2 * (h * (i.1 + 1)), 0))
    (dual : ∀ v, F.α σ (bar v) = (F.α σ v).map conj) :
    F.IsRegular σ ∧ F.IsNormalised σ ∧ F.rank σ = n ∧ F.archConductor σ ≤ (2 + |(h : ℝ)| * n) ^ (2 * n) := by
  have rank : F.rank σ = n := by simp [← hF.card_arch, e]
  refine ⟨⟨rank ▸ odd, rank ▸ hn, dual, Finset.univ.val.map fun i : Fin n => h * (i.1 + 1),
    Finset.univ.nodup.map fun i j eq => Fin.ext (by simpa [ne] using eq), by rw [e, Multiset.map_map]; rfl⟩, ?_, rank, ?_⟩
  · rw [Forms.IsNormalised, e, Multiset.map_map, Finset.sum_map_val]; exact Finset.sum_const_zero
  · rw [Forms.archConductor, e, Multiset.map_map, Finset.prod_map_val, pow_mul, ← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by dsimp; positivity) fun i _ => ?_
    have : ‖((2 * (h * (i.1 + 1)) : ℤ) : ℂ)‖ / 2 ≤ |(h : ℝ)| * n := by
      rw [Complex.norm_intCast]
      push_cast
      rw [abs_mul, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero, abs_of_pos (a := (i.1 + 1 : ℝ)) (by positivity)]
      gcongr
      exact_mod_cast i.2
    simp only [Function.comp, zero_add, zero_sub, norm_neg, sq]
    gcongr

theorem mean_sum_single {ι : Type*} (s : Finset ι) (σ : ι → F.Form) (w : ι → ℝ) (B : Poly k) :
    mean F (∑ i ∈ s, .single (σ i) (w i)) B = ∑ i ∈ s, w i * MvPolynomial.eval (F.seq (σ i)) B := by
  change Finsupp.sum _ (fun σ (x : ℝ) => x * MvPolynomial.eval (F.seq σ) B) = _
  rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  simp

end

variable (n ψ) in
def seeds : Submodule ℂ (G k n → ℂ) where
  carrier := {f | IsSeed ψ f}
  zero_mem' := IsSeed.zero
  add_mem' := IsSeed.add
  smul_mem' c _ h := IsSeed.smul h c

theorem exists_poincare (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) : ∃ M : Module.End ℂ (G k n → ℂ), ∀ f, IsSeed ψ f → M f = poincare f :=
  exists_linear (seeds n ψ) poincare (fun _ h _ h' => poincare_add hψ hn h h') fun c f _ => poincare_smul c f

theorem omits_poincare (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (hq : q ≠ 0) (hf : IsArch ψ f) {l} (h : Omits l f) :
    Omits l (poincare (f * simple ψ p₀ q)) := by
  obtain ⟨M, hM⟩ := exists_poincare hψ hn
  have seed := hf.isSeed hψ hn hq
  rw [← hM _ seed]
  refine omits_map (omits_map h (.mulRight ℂ (simple ψ p₀ q)) fun a => funext fun g => ?_) M fun a => ?_
  · simp [right, simple_mul_atInfinity hψ hn]
  · rw [LinearMap.mulRight_apply, hM _ seed, hM _ (seed.right _), poincare_right]

open scoped Pointwise in
theorem exists_tame_box (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ (q H J d : ℕ) (A : ℝ) (f : G k n → ℂ), q ≠ 0 →
    IsArch ψ f → Tame d A ((box H)^[J] f) → Tame d (C * A) ((box H)^[J] (poincare (f * simple ψ p₀ q))) := by
  obtain ⟨M, hM⟩ := exists_poincare hψ hn
  obtain ⟨K, hK, cover⟩ := exists_compact_supp (k := k) (n := n) 0
  obtain ⟨C, pos, hC⟩ := Poincare.exists_norm_le (by omega) hK
  refine ⟨C, pos, fun q H J d A f hq hf tame L hL => ?_⟩
  have seed := hf.isSeed hψ hn hq
  have stable (f) (h : f ∈ seeds n ψ) (L) : derivs L f ∈ seeds n ψ := IsSeed.derivs h L
  have seed' : IsSeed ψ ((box H)^[J] _) := box_iterate_mem stable seed J
  let S : Submodule ℂ (G k n → ℂ) := .pi (↑(Uni k n) * K)ᶜ fun _ => ⊥
  have iff (f) : f ∈ S ↔ Function.support f ⊆ ↑(Uni k n) * K := Function.support_subset_iff'.symm
  have stable' (f) (h : f ∈ S) (L) : derivs L f ∈ S :=
    (iff _).2 (support_derivs_subset (isClosed_Uni.mul_right_of_isCompact hK) ((iff _).1 h) L)
  have mem : f * simple ψ p₀ q ∈ S := (iff _).2 fun g hg =>
    have ⟨u, hu, h⟩ := cover g (hf.support_mul_simple hg)
    ⟨u⁻¹, inv_mem hu, _, h, inv_mul_cancel_left u g⟩
  rw [← hM _ seed, ← map_box_iterate stable (fun L f h => by rw [hM _ (stable f h L), hM f h, derivs_poincare hψ hn h]) seed,
    hM _ seed', derivs_poincare hψ hn seed']
  refine hC _ (fun g hg => ?_) A fun g => ?_
  · obtain ⟨u, hu, x, hx, rfl⟩ := (iff _).1 (stable' _ (box_iterate_mem stable' mem J) L) hg
    exact ⟨u⁻¹, inv_mem hu, by rwa [inv_mul_cancel_left]⟩
  have := map_box_iterate (H := H) (S := ⊤) (M := .mulRight ℂ (simple ψ p₀ q)) (φ := f) (fun _ _ _ => trivial)
    (fun L _ _ => (derivs_mul_simple hψ hn L).symm) trivial J
  simp only [LinearMap.mulRight_apply] at this
  rw [← this, derivs_mul_simple hψ hn, ← mul_one A]
  exact norm_mul_le_of_le (tame L hL g) (norm_simple_le g)

theorem exists_weights (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (h₁ : Splits k p₁)
    (ne : p₀ ≠ p₁) (odd : Odd n) (hn : 3 ≤ n) : ∃ (d m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h J j : ℕ) (A : ℝ) (f : G k n → ℂ), 3 * n ≤ h →
      IsGround ψ (2 * h) f → Tame d A ((box (2 * h))^[J] f) → ∃ (w : F.Form →₀ ℝ) (ζ : ℂ), (∀ σ, 0 ≤ w σ) ∧
      (∀ σ ∈ w.support, F.IsRegular σ ∧ F.rank σ = n ∧ Ideal.absNorm (F.cond σ) ∣ (p₀ ^ (n * 2) * p₁ ^ j) ^ 2 ∧
        F.archConductor σ ≤ (2 + h * n) ^ (2 * n)) ∧
      ∀ (B : Poly k) (y : ℝ), (∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ below x.1 ≠ p₁) → HasDegreeLE y B →
        ‖period (act B (poincare (f * simple ψ p₀ (p₁ ^ j)))) - ζ * mean F w B‖ ≤
          C * 3 ^ J * ((p₁ : ℝ) ^ j) ^ m * (mass B * Real.exp ((2 * n + 1) * y) * A) := by
  classical
  obtain ⟨pr, hpr⟩ := hV.decomposition n (by omega)
  obtain ⟨d, c, c0, tail⟩ := exists_tail hV hpr (by omega)
  obtain ⟨m, level⟩ := exists_level n h₀ h₁
  obtain ⟨C, C0, hC⟩ := exists_tame_box hψ hn
  have prime₀ := prime_of_splits h₀
  have prime₁ := prime_of_splits h₁
  refine ⟨d, m * d, c * ((p₀ : ℝ) ^ 2) ^ (m * d) * C, by positivity, fun h J j A f hh ground tame => ?_⟩
  have hf := isArch_of_isGround ground
  have hq : p₁ ^ j ≠ 0 := pow_ne_zero _ prime₁.ne_zero
  have tame' := hC _ _ J d A f hq hf tame
  obtain ⟨ζ, phase⟩ := exists_phase hF hV hpr hψ h₀ h₁ ne hn hf j (topArch n (2 * h))
  have hP := hf.poincare_mem_cusp hψ h₀ hn (q := p₁ ^ j) fun d => ne (Nat.prime_eq_prime_of_dvd_pow prime₀ prime₁ d)
  have om (l) (no) := omits_poincare hψ hn hq hf (ground.omits l no)
  have aff : IsAffine ψ p₀ (p₁ ^ j) (poincare (f * simple ψ p₀ (p₁ ^ j))) := fun a ha => by
    rw [← poincare_right, hf.right_mul_simple hψ hn ha, poincare_smul]
  generalize poincare (f * simple ψ p₀ (p₁ ^ j)) = P at *
  have cond (σ) (ne' : period (pr σ P) ≠ 0) := absNorm_cond_dvd (j := j) hV hψ h₀ h₁ ne hn (hpr.mem σ P hP).2
    (fun e => by simp [e, period] at ne') (fun a ha => by rw [← hpr.right σ a P hP, aff a ha, map_smul]) (hF.cond_ne σ)
  have dual (σ) (ne' : period (pr σ P) ≠ 0) := (hV.selfDual n σ odd ⟨_, hpr.mem σ P hP, ne'⟩).1
  have reg (σ) (ne' : period (pr σ P) ≠ 0) (e : F.arch σ = topArch n (2 * h)) :=
    regular_of_arch (h := h) hF odd hn (by omega) (by simp only [e, topArch, Nat.cast_mul, mul_assoc]; rfl) (dual σ ne')
  obtain ⟨S, hS⟩ : ∃ S : Finset F.Form, ∀ σ, σ ∈ S ↔ period (pr σ P) ≠ 0 ∧ F.arch σ = topArch n (2 * h) := by
    obtain ⟨_, count⟩ := hF.count n
    obtain ⟨Y, ⟨fin, -⟩, hY⟩ := (count.and (Filter.eventually_ge_atTop
      ((((p₀ ^ (n * 2) * p₁ ^ j) ^ 2 : ℕ) : ℝ) * (2 + |((h : ℤ) : ℝ)| * n) ^ (2 * n)))).exists
    refine (fin.subset (t := {σ | period (pr σ P) ≠ 0 ∧ F.arch σ = topArch n (2 * h)}) fun σ ⟨ne', e⟩ => ?_).exists_finset
    obtain ⟨-, normal, rank, le⟩ := reg σ ne' e
    have := prime₀.pos
    exact ⟨normal, rank.le, (mul_le_mul_of_nonneg (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) (cond σ ne'))) le
      (by positivity) (by positivity)).trans hY⟩
  choose! w w0 hw using fun σ (hσ : σ ∈ S) => phase σ (reg σ ((hS σ).1 hσ).1 ((hS σ).1 hσ).2).1 ((hS σ).1 hσ).2
  choose du dcond dα darch using hF.dual
  refine ⟨∑ σ ∈ S, .single (du σ) (w σ), ζ,
    show (0 : F.Form →₀ ℝ) ≤ _ from Finset.sum_nonneg fun σ hσ => Finsupp.single_nonneg.2 (w0 σ hσ), fun τ hτ => ?_, fun B y hB hy => ?_⟩
  · obtain ⟨σ, hσ, hτ⟩ := Finsupp.mem_support_finsetSum _ hτ
    obtain rfl := ((Finsupp.mem_support_single _ _ _).1 hτ).1
    obtain ⟨ne', e⟩ := (hS σ).1 hσ
    obtain ⟨reg, -, rank, le⟩ := regular_of_arch (σ := du σ) (h := -h) hF odd hn (by omega)
      (by rw [darch, e, topArch, Multiset.map_map]; congr 1; ext i : 1; simp [mul_assoc]) fun v => by rw [dα, dα, dual σ ne']
    exact ⟨reg, rank, dcond σ ▸ cond σ ne', by simpa using le⟩
  obtain ⟨e, -, he, norm⟩ := level j
  have fix : Fixed (PrincipalCongruenceAdelic k n (p₀ ^ 2 * p₁ ^ j)) P := aff.fixed fun a => mem_iwahori_of_mem_principalCongruenceAdelic hψ hn
  have coprime (x) (hx : x ∈ B.vars) : ¬below x.1 ∣ p₀ ^ 2 * p₁ ^ j := fun d => ((prime_below x.1).dvd_mul.1 d).elim
    (fun d => (hB x hx).1 (Nat.prime_eq_prime_of_dvd_pow (prime_below _) prime₀ d))
    fun d => (hB x hx).2 (Nat.prime_eq_prime_of_dvd_pow (prime_below _) prime₁ d)
  have eigen (σ) : pr σ (act B P) = MvPolynomial.eval (F.seq (du σ)) B • pr σ P := by
    rw [projection_act hpr hP, act_eq_smul hV (by omega) (hpr.mem σ P hP).1 (hpr.mem σ P hP).2, Forms.seq, funext (dα σ)]
    exact fun x hx a ha => fixed_projection hpr hP fix σ a (Cong_le_principalCongruenceAdelic (S := {x.1}) (by simpa using coprime x hx) ha)
  have stable (φ) (h : φ ∈ cuspSpace k n) (L) : derivs L φ ∈ cuspSpace k n := derivs_mem_cusp h L
  have hP' : (box (2 * h))^[J] P ∈ cusp k n := box_iterate_mem stable hP J
  have sum : ζ * mean F (∑ σ ∈ S, .single (du σ) (w σ)) B = ∑ σ ∈ S, period (pr σ (act B P)) := by
    rw [mean_sum_single, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ => by rw [eigen, period_smul, hw σ hσ]; ring
  rw [sum]
  refine (tail _ (act_mem hP B) _ ((cuspSpace k n).smul_mem (3 ^ J) (act_mem hP' B)) e
    (fun σ a ha g => by simp only [eigen, Pi.smul_apply, fixed_projection hpr hP fix σ a (he ▸ ha)]) _
    ((tame'.act hP'.1.toIsSmooth hy).smul _) S fun σ hσ ne' => ?_).trans ?_
  · rw [eigen, period_smul] at ne'
    replace ne' := right_ne_zero_of_mul ne'
    have big := (dichotomy hV odd (by omega) (hpr.mem σ P hP) ne' fun l no =>
      omits_map (om l no) _ fun a => hpr.right σ _ P hP).resolve_left fun e => hσ ((hS σ).2 ⟨ne', e⟩)
    have one : 1 ≤ ‖(3 * boxValue n (2 * h) (F.arch σ)) ^ J‖ := by
      rw [norm_pow, norm_mul, Complex.norm_ofNat]; exact one_le_pow₀ (by linarith)
    refine ⟨((3 * boxValue n (2 * h) (F.arch σ)) ^ J)⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ one, ?_⟩
    rw [eq_inv_smul_iff₀ (norm_pos_iff.1 (one_pos.trans_le one)), map_smul, projection_act hpr hP, projection_act hpr hP',
      map_box_iterate stable (hpr.derivs σ) hP, box_iterate_eq hV (hpr.mem σ P hP).2, act_smul_right, smul_smul, mul_pow]
  · have := levelNorm_nonneg e
    have := mass_nonneg B
    have := tame.nonneg
    grw [norm]
    rw [norm_pow, Complex.norm_ofNat]
    exact le_of_eq (by ring)

end Expansion

end AutomorphicGLn.Family.Spectral
