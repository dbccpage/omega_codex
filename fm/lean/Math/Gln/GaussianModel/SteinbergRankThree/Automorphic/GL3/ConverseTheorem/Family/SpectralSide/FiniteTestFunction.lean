import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction.Iwahori
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q : ℕ} {f : G k n → ℂ} {a b : G k n}

theorem mem_iwahori_of_mem_lastRow (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) {v : Place k} {j : ℕ} (hv : bar v ≠ v) (ne : below v ≠ p₀)
    (ha : a ∈ lastRow n v j) : a ∈ iwahori k n p₀ (below v ^ j) ∧ affine ψ p₀ a = 1 := by
  have h : a ∈ PrincipalCongruenceAdelic k n (p₀ ^ 2) := Cong_le_principalCongruenceAdelic (S := {v}) (e := 0) (by
    rintro _ rfl h
    exact ne ((Nat.prime_dvd_prime_iff_eq (prime_below _) hψ.prime).1 ((prime_below _).dvd_of_dvd_pow h))) ha.1
  have h' := principalCongruenceAdelic_le_Iwahori (dvd_pow_self p₀ two_ne_zero) (one_dvd _) h
  refine ⟨⟨h'.1, h'.2.1, fun i l hi w => ?_⟩, affine_of_mem_principalCongruenceAdelic hψ hn h⟩
  by_cases e : w = v
  · subst e
    refine (ha.2 i l hi).trans_eq ?_
    rw [Nat.cast_pow, Prod.pow_snd, fin_pow_apply, map_pow, val_below_of_unramified (not_dvd_discr_of_split hv),
      ← WithZero.exp_nsmul]
    simp
  · have : ((a.1 - 1) i l).2 w = 0 := sub_eq_zero.2 (ha.1.1 (some w) (by simpa using e) i l)
    rw [this]
    simp

omit [IsImaginaryQuadratic k]

theorem affine_mul (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ iwahori k n p₀ q) (hb : b ∈ iwahori k n p₀ q) :
    affine ψ p₀ (a * b) = affine ψ p₀ a * affine ψ p₀ b := affine_mul_Iwahori hψ hn ha hb

theorem mem_iwahori_of_mem_principalCongruenceAdelic (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ PrincipalCongruenceAdelic k n (p₀ ^ 2 * q)) :
    a ∈ iwahori k n p₀ q ∧ affine ψ p₀ a = 1 :=
  ⟨principalCongruenceAdelic_le_Iwahori ((dvd_pow_self p₀ two_ne_zero).mul_right q) (dvd_mul_left _ _) ha,
    affine_of_mem_principalCongruenceAdelic hψ hn (principalCongruenceAdelic_mono (dvd_mul_right _ _) ha)⟩

theorem simple_mul (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ iwahori k n p₀ q) (g : G k n) :
    simple ψ p₀ q (g * a) = affine ψ p₀ a * simple ψ p₀ q g := by
  simpa using simple_translate (q := q) hψ hn 1 (one_mem _) (map_one _) ha g

theorem norm_simple_le (g : G k n) : ‖simple ψ p₀ q g‖ ≤ 1 := by
  unfold simple
  split_ifs <;> simp [norm_affine_eq_one]

theorem derivs_mul_simple (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (L : List (Lie n)) :
    derivs L (f * simple ψ p₀ q) = derivs L f * simple ψ p₀ q := by
  rw [mul_comm, derivs_mul_of_fixed L (simple_mul_atInfinity hψ hn), mul_comm]

theorem IsArch.eq_of_infPart (hf : IsArch ψ f) (h : infPart a = infPart b) : f a = f b :=
  hf.isLocal a b (agree_none_iff.2 h)

theorem IsArch.support_mul_simple (hf : IsArch ψ f) : Function.support (f * simple ψ p₀ q) ⊆ supp k n 0 := by
  intro g hg
  obtain ⟨h, h'⟩ := mul_ne_zero_iff.1 hg
  obtain ⟨c, u, κ, hu, hu', hκ, rfl⟩ := exists_of_simple_ne_zero h'
  rw [(commute_atInfinity c hu').left_comm, Uni_mul_mem_supp hu, mul_maximalCompact_mem_supp_iff (principalCongruence_le_maximalCompact _ hκ.1)]
  exact hf.support c fun e => h ((hf.eq_of_infPart (by simp [hu', hκ.1.1])).trans e)

theorem IsArch.isSeed (hf : IsArch ψ f) (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (hq : q ≠ 0) : IsSeed ψ (f * simple ψ p₀ q) := by
  refine ⟨fun u hu g => ?_, hf.smooth.mul ?_, ?_⟩
  · have h1 := part_mem_Uni {none} hu
    have h2 := part_mem_Uni {none}ᶜ hu
    have h3 := mem_At_finite_iff.1 (part_mem_At _ u)
    rw [← part_mul_part_compl {none} u, generic_mul h1 h2, mul_assoc, Pi.mul_apply, hf.whittaker _ ⟨h1, part_mem_At _ u⟩,
      hf.eq_of_infPart (b := g) (by simp [h3]), part_none, simple_atInfinity_mul hψ hn, simple_Uni_mul hψ hn h2 h3, Pi.mul_apply]
    ring
  · obtain ⟨e, he⟩ := (exists_hasLevel_iff (φ := simple (n := n) ψ p₀ q)).2 ⟨p₀ ^ 2 * q,
      mul_ne_zero (pow_ne_zero _ hψ.prime.ne_zero) hq, fun a ha g => by
        obtain ⟨h, e⟩ := mem_iwahori_of_mem_principalCongruenceAdelic hψ hn ha
        rw [simple_mul hψ hn h, e, one_mul]⟩
    exact isSmooth_of_fixed he (simple_mul_atInfinity hψ hn)
  · obtain ⟨C, hC, h⟩ := exists_compact_supp (k := k) (n := n) 0
    exact ⟨C, hC, fun g hg => h g (hf.support_mul_simple hg)⟩

theorem IsArch.right_mul_simple (hf : IsArch ψ f) (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ iwahori k n p₀ q) :
    right a (f * simple ψ p₀ q) = affine ψ p₀ a • (f * simple ψ p₀ q) := by
  ext g
  simp only [right, Pi.mul_apply, Pi.smul_apply, simple_mul hψ hn ha, smul_eq_mul]
  rw [hf.eq_of_infPart (b := g) (by simp [ha.1.1])]
  ring

end AutomorphicGLn.Family.Spectral
