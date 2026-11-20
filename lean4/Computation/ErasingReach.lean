import Computation.CertificateVerifier

/-! Bit length of certificates for the fixed rule deleting a zero in any context. -/
namespace OmegaCodex.Computation.ErasingReach

open Rewriting ReachCertificate CertificateVerifier

def rules : Rules := [([0], [])]

private theorem pairs_append (c d : List Move) :
    encPairs (c ++ d) = encPairs c ++ encPairs d := by
  induction c with
  | nil => rfl
  | cons m c ih => simp [encPairs, ih, List.append_assoc]

/-- Each deletion removes a letter and requires at most the initial length
plus two bits for the rule number and offset together. -/
theorem trace_budget {s t : Word} (h : Reach (inRules rules) s t) :
    ∃ c, run rules s c = some t ∧ c.length + t.length = s.length ∧
      (encPairs c).length ≤ c.length * (s.length + 2) := by
  induction h with
  | refl => exact ⟨[], rfl, by simp, by simp [encPairs]⟩
  | @tail b t _ step ih =>
    obtain ⟨c, hc, hlen, hbits⟩ := ih
    obtain ⟨u,v,l,r,hmem,hb,ht⟩ := step
    simp [inRules, rules] at hmem
    obtain ⟨rfl,rfl⟩ := hmem
    have hm : applyMove rules b (0,u.length) = some t := by
      subst b t
      simp [applyMove, rules, List.append_assoc, stripPrefix]
    have hsize : b.length = u.length + 1 + v.length := by simp [hb]; omega
    refine ⟨c ++ [(0,u.length)], ?_, ?_, ?_⟩
    · rw [run_append, hc]
      simp [run, hm]
    · simp [ht] at *
      omega
    · rw [pairs_append]
      simp only [List.length_append, encPairs, encNat_length, List.length_nil,
        List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega

/-- Every reachable target for this single, fixed, unbounded-input rule list
has a DER-12902 accepted witness of quadratic bit length in the encoded instance. -/
theorem short_certificate {s t : Word} (h : Reach (inRules rules) s t) :
    ∃ c, check rules s t c = true ∧
      (encCert c).length ≤ ((encInstance rules s t).length + 2)^2 := by
  obtain ⟨c,hc,hlen,hbits⟩ := trace_budget h
  refine ⟨c, (check_true_iff ..).mpr hc, ?_⟩
  have hs : s.length ≤ (encInstance rules s t).length := by
    simp [encInstance, encList, encNat_length]
    omega
  have hlen' : c.length ≤ s.length := by omega
  have h1 := Nat.mul_le_mul_right (s.length + 2) hlen'
  have h3 := Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) 2
  simp only [encCert, List.length_append, encNat_length]
  apply Nat.le_trans _ h3
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
  omega

theorem reachable_has_short_witness {s t : Word} (h : Reach (inRules rules) s t) :
    HasShortWitness (encInstance rules s t) := by
  obtain ⟨c,hc,hbits⟩ := short_certificate h
  refine ⟨encCert c, ?_, (verify_iff_check rules s t c).mpr hc⟩
  apply Nat.le_trans hbits
  generalize (encInstance rules s t).length = n
  have h1 : n + 2 ≤ 2 * (n + 1) := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := Nat.pow_le_pow_right (by omega : 0 < n + 1) (by decide : 2 ≤ 3)
  rw [Nat.mul_pow] at h2
  omega

end OmegaCodex.Computation.ErasingReach
