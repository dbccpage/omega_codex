import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TorusCohomology.CocycleIdentity

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {d q : ℕ} {S : Type} [CommRing S]

abbrev Sub (d q : ℕ) : Type := {J : Finset (Fin d) // J.card = q}

def kappa (J : Fin q → Fin d) (γ : Fin (q + 1) → Fin d → ℤ_[p]) : ℤ_[p] := ∏ m, (γ m.succ (J m) - γ m.castSucc (J m))

def Sub.e (J : Sub d q) : Fin q → Fin d := J.1.orderEmbOfFin J.2

theorem kappa_smul (J : Fin q → Fin d) (t : ℤ_[p]) (γ : Fin (q + 1) → Fin d → ℤ_[p]) : kappa J (t • γ) = t ^ q * kappa J γ :=
  Kappa.dprod_smul J t γ

theorem exists_cocycle (z : ℤ_[p] →+* S) (N : Sm.{0} S (Fin d → ℤ_[p])) (J : Fin q → Fin d) (x : N.N) {n : ℕ} (kill : (p : S) ^ n • x = 0)
    (fix : ∀ g, N.ρ g x = x) : ∃ φ : N.HomogeneousLocallyConstantCochains q, (∀ γ, φ.1 γ = z (kappa J γ) • x) ∧ N.cont.d q φ = 0 := by
  let φ : N.HomogeneousLocallyConstantCochains q := ⟨⟨_, Kappa.isLocallyConstant_dprod z J x kill⟩, fun g y => by
    change z (Kappa.dprod J fun i => g + y i) • x = N.ρ (.ofAdd g) (z (Kappa.dprod J y) • x)
    rw [Kappa.dprod_add, map_smul, fix]⟩
  have h : ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • N.F q i φ = 0 :=
    Kappa.sum_zsmul_eq_zero (N.HomogeneousLocallyConstantCochains (q + 1)) (fun i : Fin (q + 2) => (-1 : ℤ) ^ (i : ℕ)) (fun i => N.F q i φ)
      fun γ => Kappa.alt_smul z x J γ
  exact ⟨φ, fun _ => rfl, (Cx.alt_d N.F N.ff q φ).trans h⟩

theorem kv_kappa_eq_ite (J : Sub d q) : ∃ s : ℤˣ, ∀ (N : Type) [AddCommGroup N] (v : ℤ_[p] →+ N) (I : Finset (Fin d)),
    kv q I (fun γ : Fin (q + 1) → Fin d → ℤ_[p] => v (kappa J.e γ)) = if I = J.1 then s • v 1 else 0 := by
  obtain ⟨s, hs⟩ := Kappa.isUnit_sprod (d := d) (σ := sgn)
    (fun j I => (isUnit_one : IsUnit (1 : ℤ)).neg.pow (I.filter (· < j)).card) q J.e
  refine ⟨s, fun N _ v I => ?_⟩
  have h := Kappa.cube_dprod (R := ℤ_[p]) (d := d) (N := N) (σ := sgn) (K := kv) (fun _ _ => rfl) (fun _ _ _ => rfl) q J.e
    (J.1.orderEmbOfFin J.2).injective v I
  rw [← hs, show Finset.univ.image J.e = J.1 from Kappa.image_orderEmbOfFin J.1 J.2] at h
  exact h

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
