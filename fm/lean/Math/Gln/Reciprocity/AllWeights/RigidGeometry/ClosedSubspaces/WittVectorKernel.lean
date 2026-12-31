import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.UniversalArrows
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Stalks

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion

variable {p : ℕ} [Fact p.Prime]

theorem map_t {c c' : PerfectTestObject p} (a : c ⟶ c') : a.f.f c.t = c'.t := RingHom.congr_fun a.f.hs _

theorem ker_eq (c : PerfectTestObject p) : RingHom.ker c.θ = Ideal.span {(p : WittVector p c.T) - WittVector.teichmuller p c.t} :=
  c.ker.trans (congrArg (fun x => Ideal.span {x}) (Pf.xi_eq c.toPf))

theorem split_ker {c c' : PerfectTestObject p} (a : c ⟶ c') (w : WittVector p c.T) (hw : WittVector.map a.f.f w = 0) :
    ∃ x y, a.f.f x = 0 ∧ WittVector.map a.f.f y = 0 ∧ w = WittVector.teichmuller p x + (p : WittVector p c.T) * y := by
  obtain ⟨y, hy⟩ := Pf.W_split c.toPf w
  have hx : a.f.f (w.coeff 0) = 0 := by rw [← WittVector.map_coeff, hw, WittVector.zero_coeff]
  replace hy : w = WittVector.teichmuller p (w.coeff 0) + (p : WittVector p c.T) * y := hy
  refine ⟨w.coeff 0, y, hx, Pf.wittVector_eq_zero_of_p_mul_eq_zero₂ c'.toPf _ ?_, hy⟩
  have := congrArg (WittVector.map a.f.f) hy
  rw [hw, map_add, map_mul, map_natCast, WittVector.map_teichmuller, hx, WittVector.teichmuller_zero, zero_add] at this
  exact this.symm

theorem ker_closed {c c' : PerfectTestObject p} (a : c ⟶ c') (𝔞 : Ideal c.A) (surj : Function.Surjective a.f.f)
    (h : ∀ x, a.f.f x = 0 → ∀ m : ℕ, ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧ c.t ^ m ∣ (1 - ε) * x)
    (k n : ℕ) (w : WittVector p c.T)
    (hw : WittVector.map a.f.f w ∈ RingHom.ker c'.θ ^ k ⊔ Ideal.span {(p : WittVector p c'.T) ^ n}) :
    ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧
      (1 - WittVector.teichmuller p ε) * w ∈ RingHom.ker c.θ ^ k ⊔ Ideal.span {(p : WittVector p c.T) ^ n} := by
  rw [ker_eq c]
  refine ker_mod (WittVector.teichmuller p) c.θ (WittVector.map a.f.f) (WittVector.map_surjective _ surj) (fun x => a.f.f x = 0)
    𝔞 p c.t p (fun e he => Pf.teichmuller_one_sub_idempotent c.toPf he) (split_ker a) h k n w ?_
  rwa [map_sub, map_natCast, WittVector.map_teichmuller, map_t, ← ker_eq c']

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion
