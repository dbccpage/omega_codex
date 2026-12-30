import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.MaximalRingAlgebra
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Thickenings

set_option maxHeartbeats 200000

open Polynomial PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.MaxRing

variable {p : ℕ} [Fact p.Prime]

theorem p_mul_u0 (B : Pf p) : (p : B.M0) * (1 - B.u0) =
    algebraMap (WittVector p B.T) B.M0 (p - WittVector.teichmuller p (B.s (pb p))) := by
  have h : (p : B.M0) * B.u0 = algebraMap (WittVector p B.T) B.M0 (WittVector.teichmuller p (B.s (pb p))) :=
    Subtype.ext (G.pu B)
  rw [mul_sub, mul_one, map_sub, map_natCast, h]

theorem p_mul_M (B : Pf p) : (p : B.M) * (1 - G.ι B B.u0) =
    algebraMap (WittVector p B.T) B.M (p - WittVector.teichmuller p (B.s (pb p))) := by
  rw [mul_sub, mul_one, map_sub, map_natCast, CrystallinePoincareLemma.AmaxBasis.p_mul_teichmullerDivP]

theorem dvd_of_dvd (B : Pf p) (hB : B.IsTiltParameterTorsionFree) (y : B.M) (h : (p : B.M) ∣ (1 - G.ι B B.u0) * y) : (p : B.M) ∣ y := by
  rw [← pow_one (p : B.M), ← G.amaxModPow_mk_eq_zero_iff] at h ⊢
  obtain ⟨P, hP⟩ := G.evalModP_surjective B (B.mq 1 y)
  have hk : RingHom.ker B.ev1 = (Ideal.span {(p : WittVector p B.T), WittVector.teichmuller p (B.s (pb p))}).map C := by
    rw [G.ker_evalModP B hB, Ideal.map_span, Set.image_pair]
  have hX : B.ev1 X = B.mq 1 (G.ι B B.u0) := by
    rw [G.evalModP_eq, Pf.ev, aeval_X]
  rw [← hP, ← RingHom.mem_ker, hk]
  refine mem_map_C _ _ ?_
  rw [← hk, RingHom.mem_ker, map_mul, map_sub, map_one, hX, hP]
  rwa [map_mul, map_sub, map_one] at h

theorem regular (B : Pf p) (hB : B.IsTiltParameterTorsionFree) (n : ℕ) (y : B.AmaxModPow n) (h : (1 - G.ι (Pf.O p) (Pf.O p).u0 : AmaxRing p) • y = 0) : y = 0 := by
  obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n y
  rw [← map_smul, Algebra.smul_def, map_sub, map_one, CrystallinePoincareLemma.AmaxBasis.alg_u, G.amaxModPow_mk_eq_zero_iff] at h
  exact (G.amaxModPow_mk_eq_zero_iff B n y).2 (pow_dvd_of_dvd (G.amax_eq_zero_of_p_mul_eq_zero B) (dvd_of_dvd B hB) n y h)

theorem mem_span_W (B : Pf p) (k n : ℕ) (ξ : WittVector p B.T) (hξ : ξ = p - WittVector.teichmuller p (B.s (pb p)))
    (reg : ∀ b, ξ ^ k ∣ p * b → ξ ^ k ∣ b) (a : WittVector p B.T)
    (h : algebraMap (WittVector p B.T) B.M a ∈ Ideal.span {(1 - G.ι B B.u0) ^ k, (p : B.M) ^ n}) :
    (p : WittVector p B.T) ^ k * a ∈ Ideal.span {ξ ^ k, (p : WittVector p B.T) ^ n} := by
  obtain ⟨y, z, e⟩ := descend (G.ι B) p (G.near B) (G.amax_eq_zero_of_p_mul_eq_zero B) (G.ι_dvd B) n (algebraMap (WittVector p B.T) B.M0 a) ((1 - B.u0) ^ k)
    (by rwa [map_pow, map_sub, map_one, CrystallinePoincareLemma.AmaxBasis.ι_alg])
  exact mem_span p ξ B.u0 (G.ev_surj B) (hξ ▸ p_mul_u0 B) (fun _ _ e => G.wp_inj B (congrArg Subtype.val e)) k n reg a y z e

theorem xi_reg (k : ℕ) (b : Ainf p) (h : xi p ^ k ∣ p * b) : xi p ^ k ∣ b := by
  refine (ai (p := p)).reg _ _ ?_ h
  change c0 (xi p ^ k) ≠ 0
  rw [map_pow, c0_xi]
  refine pow_ne_zero _ (neg_ne_zero.2 fun h0 => ?_)
  have h1 := ((fl1 (p := p)).zero _).2 h0
  rw [nF, (fl1 (p := p)).pb, norm_eq_zero] at h1
  exact p_ne_O (Subtype.ext h1)

theorem exists_mul_eq_prime_sub_mul_xi : ∃ c d : Ainf p, mu1 p * c = p - d * xi p := by
  have h := (fl1 (p := p)).ep
  rw [← theta_teichmuller_eq_untilt₂, ← theta_teichmuller_eq_untilt₂, tiltTeichmuller_pow, map_pow] at h
  obtain ⟨c, hc⟩ := sub_one_dvd p _ h.1 h.2
  obtain ⟨c, rfl⟩ := (ai (p := p)).surj c
  obtain ⟨d, hd⟩ := (xi_dvd ((p : Ainf p) - mu1 p * c)).2 (by rw [map_sub, map_mul, map_natCast, mu1, map_sub, map_one, ← hc, sub_self])
  exact ⟨c, d, by linear_combination -hd⟩

theorem mem_span_Ainf (k e n : ℕ) (b : Ainf p)
    (h : algebraMap (Ainf p) (AmaxRing p) (mu1 p ^ e * b) ∈ Ideal.span {(1 - G.ι (Pf.O p) (Pf.O p).u0 : AmaxRing p) ^ k, (p : AmaxRing p) ^ n}) :
    (p : Ainf p) ^ (k * e + k) * b ∈ RingHom.ker (θ p) ^ k ⊔ Ideal.span {(p : Ainf p) ^ n} := by
  have h1 : (p : Ainf p) ^ k * (mu1 p ^ e * b) ∈ Ideal.span {xi p ^ k, (p : Ainf p) ^ n} :=
    mem_span_W (Pf.O p) k n (xi p) rfl (xi_reg k) _ h
  obtain ⟨c, d, hc⟩ := exists_mul_eq_prime_sub_mul_xi (p := p)
  rw [ker_θ, Ideal.span_singleton_pow, ← Ideal.span_insert, pow_add, mul_assoc]
  exact cancel hc _ k e (Ideal.subset_span (Set.mem_insert _ _)) _ (by rwa [mul_left_comm])

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.MaxRing
