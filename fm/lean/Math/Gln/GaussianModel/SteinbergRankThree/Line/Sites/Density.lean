import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Equidistribution
import Gln.GaussianModel.Foundations.Hecke.Characters
import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Ideles Filter Topology NumberField mixedEmbedding
open _root_.Automorphic.Tate (psi tr psi_algebraMap psi_integral sum_tr_smul exists_denominator exists_eq_of_psi)
open Away (adele proj)
open scoped Classical FourierTransform
variable {K : Type} [Field K] [NumberField K] {v : Place K} {r : ℤ}

theorem exists_frequency (χ : AddChar (mixedSpace K) Circle) (c : Continuous χ) : ∃ η, ∀ y, χ y = 𝐞 (tr (η * y)) := by
  obtain ⟨l, e⟩ := HeckeCharacters₂.exists_linear χ c
  refine ⟨(2 * Real.pi)⁻¹ • ∑ i, l (mixedEmbedding K ((integralBasis K).traceDual i)) • mixedEmbedding K (integralBasis K i), fun y => ?_⟩
  rw [e, Real.fourierChar_apply', smul_mul_assoc, map_smul, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  conv_lhs => rw [← sum_tr_smul y]
  simp only [Finset.sum_mul, map_sum l, map_sum tr, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (l _)]

theorem exists_conductor (χ : AddChar (Away v) Circle) (c : Continuous χ) :
    ∃ N ≠ 0, ∀ z ∈ Ideles.multiples K N, χ (proj v z) = χ (realAddr v (arch z)) := by
  obtain ⟨N, n, s⟩ := exists_small_subset ((c.comp Away.continuous_proj).continuousAt.preimage_mem_nhds (x := 0)
    ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds ⟨0, by simp [Real.pi_pos], by simp⟩))
  refine ⟨N, n, fun z m => div_eq_one.1 (Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => ?_)⟩
  rw [← χ.map_sub_eq_div, ← χ.map_nsmul_eq_pow, ← Away.proj_adele (realAddr v (arch z)), ← map_sub, ← map_nsmul, adele_realAddr]
  exact s ⟨by simp, nsmul_mem (by simpa [Ideles.mem_multiples] using m) k⟩

theorem exists_eq_psi (χ : AddChar (Away v) Circle) (c : Continuous χ) (h : ∀ a ∈ disc v r, χ (addr v a) = 1) :
    ∃ ξ, ∀ u, χ u = psi (adele (addr v ξ * u)) := by
  obtain ⟨η, (e : ∀ y, χ (realAddr v y) = _)⟩ := exists_frequency (χ.compAddMonoidHom (realAddr v)) (c.comp continuous_realAddr)
  obtain ⟨N, n, k⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ (u : Away v) a, ∀ z ∈ Ideles.integral K, adele u + algebraMap K _ a = (N : Adele K) * z → χ u = 𝐞 (tr (arch z * ((N : mixedSpace K) * η))) := by
    obtain ⟨N, n, k⟩ := exists_conductor χ c
    obtain ⟨M, m, s⟩ := exists_nat_small {v} fun _ => zpow_pos (pnorm_pos v) r
    refine ⟨N * M, mul_ne_zero n m, fun u a z i q => ?_⟩
    have i : adele u + algebraMap K _ a ∈ Ideles.multiples K (N * M) := fun w => by grw [q, map_mul, norm_mul, i w, mul_one, map_natCast]
    have d : a ∈ disc v r := mem_disc_iff_norm.2 (le_trans (by simpa using multiples_le (dvd_mul_left M N) i v) (s v (by simp)).le)
    have k := k _ (multiples_le (dvd_mul_right N M) i)
    rw [map_add, χ.map_add_eq_mul, Away.proj_adele, Away.proj_algebraMap, h a d, mul_one] at k
    rw [k, e, q, arch.map_mul, map_natCast]; congr 2; ring
  obtain ⟨D, d, den⟩ := exists_denominator K
  obtain ⟨b, e, i⟩ := den (N * η) fun a => by simpa using (k 0 (N * a) _ (algebraMap_mem_integral a) (by simp)).symm
  refine ⟨b / N, fun u => ?_⟩
  obtain ⟨z, q⟩ := ((Nat.cast_ne_zero (R := K).2 (mul_ne_zero n d)).isUnit.map (algebraMap K (Adele K))).dvd (a := adele u)
  obtain ⟨a, m⟩ := exists_add_integral z
  have : adele (addr v (b / N) * u) + algebraMap K _ (D * b * a) = D * algebraMap K _ b * (z + algebraMap K _ a) := by
    rw [show adele (addr v (b / N) * u) = algebraMap K _ (b / N) * adele u from adele_ext (v := v) (by simp) (by simp), q, ← mul_assoc, ← map_mul,
      show b / N * (N * D : ℕ) = D * b by push_cast; field_simp]
    simp only [map_mul, map_natCast, mul_add]
  rw [k u (N * D * a) _ (mul_mem (natCast_mem _ D) m) (by simp only [q, Nat.cast_mul, map_mul, map_natCast]; ring), ← mul_one (psi _),
    ← psi_algebraMap (D * b * a), ← psi.map_add_eq_mul, this, psi_integral (mul_mem i m), ← e]
  congr 2; simp only [map_mul, map_natCast, arch_algebraMap]; ring

theorem exists_char {H : AddSubgroup (Away v)} (h : ∀ a ∈ disc v r, addr v a ∈ H) {x} (n : x ∉ closure (H : Set (Away v))) :
    ∃ χ : AddChar (Away v) Circle, Continuous χ ∧ (∀ u ∈ H, χ u = 1) ∧ χ x ≠ 1 := by
  have := H.isClosed_topologicalClosure
  let π := QuotientAddGroup.mk' H.topologicalClosure
  have e {y} (m : y ∈ H) : π y = 0 := (QuotientAddGroup.eq_zero_iff _).2 (subset_closure m)
  obtain ⟨γ, g⟩ := v.valuation_surjective K (WithZero.exp r)
  lift γ to Kˣ using ((v.valuation K).ne_zero_iff.1 (by simp [g])).isUnit
  have : CompactSpace (_ ⧸ H.topologicalClosure) := ⟨((isCompact_closure_square.smul (principal v γ)).image (f := π) continuous_quot_mk).of_isClosed_subset
    isClosed_univ <| (QuotientAddGroup.mk'_surjective _).forall.2 fun y _ => by
      obtain ⟨a, d, m⟩ := (existsUnique_square (v := v) ((principal v γ)⁻¹ • y)).exists
      exact ⟨_, Set.smul_mem_smul_set (subset_closure m), by
        rw [smul_add, smul_inv_smul, ← addr_mulVec, map_add, e (h _ (zero_add r ▸ (mul_mem_disc g).2 d)), add_zero]⟩⟩
  have : T2Space (Multiplicative (_ ⧸ H.topologicalClosure)) := inferInstanceAs (T2Space (_ ⧸ H.topologicalClosure))
  obtain ⟨χ, n⟩ := HeckeCharacters₂.exists_char (a := Multiplicative.ofAdd (π x)) fun e => n ((QuotientAddGroup.eq_zero_iff x).1 e)
  exact ⟨⟨fun y => χ (.ofAdd (π y)), by simp, by simp⟩, χ.continuous.comp continuous_quot_mk, fun u m => by simp [e m], n⟩

theorem dense_sites {t : (Away v)ˣ} (n : ∀ a, t.1 ≠ addr v a) (r) : Dense {u | ∃ a ∈ disc v r, ∃ a' ∈ disc v r, addr v a - t • addr v a' = u} := by
  let f : K × K →+ Away v := .mk' (fun a => addr v a.1 - t • addr v a.2) fun _ _ => by simp; abel
  refine .mono (s₁ := ((disc v r).prod (disc v r)).map f) (by rintro _ ⟨a, d, e⟩; exact ⟨_, d.1, _, d.2, e⟩) fun x => by_contra fun m => ?_
  have i a (d : a ∈ disc v r) : addr v a ∈ ((disc v r).prod (disc v r)).map f := ⟨(a, 0), ⟨d, zero_mem _⟩, by simp [f]⟩
  obtain ⟨χ, c, h, z⟩ := exists_char i m
  obtain ⟨a, p⟩ := exists_eq_psi χ c fun a d => h _ (i a d)
  obtain ⟨b, (q : ∀ u, χ (t.1 * u) = _)⟩ := exists_eq_psi (r := r) (χ.mulShift t.1) (c.comp (continuous_const_mul _)) fun a d =>
    h _ ⟨(0, -a), ⟨zero_mem _, (disc v r).neg_mem d⟩, by simp [f, Units.smul_def]⟩
  obtain ⟨e, k⟩ := exists_eq_of_psi (z := adele (addr v a * t.1 - addr v b)) fun e => by
    rw [← div_eq_one.2 ((p _).symm.trans (q (addr v e))), ← psi.map_sub_eq_div]
    exact congrArg psi (adele_ext (v := v) (by simp; ring) (by simp))
  have k : addr v e = addr v a * t.1 - addr v b := (congrArg (proj v) k).trans (Away.proj_adele _)
  have z : a ≠ 0 := fun e => z (by simp [p, e])
  exact n (a⁻¹ * (e + b)) (by rw [map_mul, map_add, k, sub_add_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ z, map_one, one_mul])

end SteinbergRankThree.Line
