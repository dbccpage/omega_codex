import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Rational

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Data
open Filter Gluing

variable {ℓ : ℕ} [Fact ℓ.Prime] [Chebotarev] {M : Moduli ℓ} {V : WeightOne ℓ} {e : Qbar →+* ℂ} (D : Data M V e)

def Seeds (W : HeightedPlaceSystem) {I : Index} (a : I → D.primes) {g : ℕ} (hg : 0 < g) (C : ℕ) : Prop :=
  ∃ (s : I → Seed (Option (HomologyBasisIndex g × HomologyBasisIndex g)) V.O (M.theta hg)) (ν : I → ℝ), I.Negligible ν ∧
    ((M.theta hg).Small fun i => (s i).x) ∧ Fits (M.rational hg) W (Shtuka.Z W (fun _ => V.base) 1) V.base.conj s ∧
    ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, (s i).v.p = a i ∧ (s i).Ok (M.rational hg) V.H C ∧
      ∃ c ε, V.traced.Acts (n i) (ν i) c ε ∧
        ∀ μ, entry ((s i).c none) μ = c.map μ ∧ ∀ k, entry ((s i).c (some k)) μ = μ 1 • ε k

end ShtukaTheory.Abelian.Reference.Data
