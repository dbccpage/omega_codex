import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Twists

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {v : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ v.k v.P (PadicAlgCl ℓ) r}
  {H : Subgroup CharactersWithLocalConditions.G} [Fintype (CharactersWithLocalConditions.G ⧸ H)] [DecidableEq (CharactersWithLocalConditions.G ⧸ H)] {p : Nat.Primes} {𝔓 : PrimeAbove CharactersWithLocalConditions.Qb p} {x : CharactersWithLocalConditions.G} {bad : Finset ℕ}

local notation "𝕜" => PadicAlgCl ℓ

theorem IsExtended.exists_block (hM : IsExtended H M) (isOpen : IsOpen (H : Set CharactersWithLocalConditions.G)) (le : CharactersWithLocalConditions.Gal v.k ≤ H) (a : AtEll.IsAdmissible hM.induced)
    (ar : IsArithmetic bad ⊤ w fun g => (hM.induced g).trace) (h : IsFontaine v M V) (carries : 𝔓.ideal = x • v.P) (eq : (p : ℕ) = ℓ) :
    ∃ (E : AtEll.Embedding ℓ 𝔓) (F : Frame (hM.induced.comp (Periods.restrict E.e))),
      ∀ (g : v.W) (j : ℕ) (φ : 𝔓.group), 0 < j → HasDegree j φ → x⁻¹ * φ * x = g →
        partialTrace F (projector 𝕜 (Fin r) (x : CharactersWithLocalConditions.G ⧸ H)) j (E.lift φ) = (V.ρ g).trace ∧
        ∀ (σ : 𝕜 →+* ℂ) (k : ℕ) (α : 𝕜) y, y ≠ 0 → V.ρ g *ᵥ y = α • y → V.N ^ (k + 1) *ᵥ y = 0 → ‖σ α‖ ^ 2 ≤ (((p : ℕ) : ℝ) ^ j) ^ (w + k) := by
  obtain ⟨e, A, h⟩ := exists_isPeriodsOf h
  have mem (z : CharactersWithLocalConditions.Zb) : z ∈ 𝔓.ideal ↔ x⁻¹ • z ∈ v.P := by rw [carries, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨E, hE⟩ : ∃ E : AtEll.Embedding ℓ 𝔓, ∀ z, E.e z = e (x⁻¹ z) :=
    ⟨⟨e.comp x⁻¹.toRingHom, eq, fun z => (mem z).trans (h.mem_iff _)⟩, fun _ => rfl⟩
  have conj (g) : x⁻¹ * Periods.restrict E.e g * x = Periods.restrict e g := AlgEquiv.ext fun z => e.injective <| by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hE, Periods.restrict_apply, Periods.restrict_apply, hE, AlgEquiv.aut_inv, x.symm_apply_apply]
  have comm {g} (m : Periods.restrict e g ∈ CharactersWithLocalConditions.Gal v.k) :
      hM.induced.comp (Periods.restrict E.e) g * into H M x = into H M x * M (Periods.restrict e g) := by
    rw [← conj] at m ⊢
    exact hM.induced_mul_into (le m)
  obtain ⟨F⟩ := a.nonempty_frame E.e
  obtain ⟨B⟩ := F.nonempty_basis
  have smooth : IsSmooth (hM.induced.comp (Periods.restrict E.e)) (up (into H M x) * A) := h.smooth.mono fun g k => k.2.mul_left (comm k.1).symm
  have zero (y) (k : B.coords (up (into H M x) * A) *ᵥ y = 0) : y = 0 := by
    obtain ⟨η, const, val, kills⟩ := (smooth.mul_up (replicateCol Unit y)).exists_smul_eq_zero B
      (by rw [coords_mul_up, ← replicateCol_mulVec, k]; rfl)
    refine h.free η const val y ?_
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← up_mul, hM.onto_mul_into, up_one, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (up (onto H M x) * ·) kills
  have power (k : ℕ) : B.N ^ k * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.N ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, ← smooth.coords_der, map_up_mul, h.der_eq, ← Matrix.mul_assoc, coords_mul_up, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  refine ⟨E, F, fun g j φ pos deg same => ?_⟩
  have lifts : Periods.restrict e (E.lift φ) = g := by rw [← conj, E.restrict_lift, same]
  have degree (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ j ∈ v.P := by
    simpa only [← same, eq, _root_.mul_inv_rev, inv_inv, mul_smul, smul_sub, smul_pow', inv_smul_smul] using (mem _).1 (deg (x • z))
  have action : B.mat j (E.lift φ) * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.ρ g := by
    rw [← smooth.coords_weil B (E.isWeil deg), map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul,
      comm (lifts ▸ (Subgroup.closure_le _).2 (fun _ k => k.1) g.2), up_mul, Matrix.mul_assoc, h.weil_eq g _ j lifts degree, ← Matrix.mul_assoc, coords_mul_up]
  refine ⟨smooth.partialTrace_eq F B ((injective_iff_map_eq_zero (mulVecLin _)).2 zero) (projector_mul_self _) (trace_projector _)
    (hM.eventually_comm isOpen E.e _) (by rw [← Matrix.mul_assoc, ← up_mul, hM.projector_mul_into]) (E.isWeil deg) action, fun σ k α y ne eigen nil => ?_⟩
  refine (B.norm_sq_le a ar pos (E.isWeil deg) (i := k + 1) (mt (zero y) ne) (by rw [mulVec_mulVec, action, ← mulVec_mulVec, eigen, mulVec_smul])
    (by rw [mulVec_mulVec, power, ← mulVec_mulVec, nil, mulVec_zero]) σ).trans_eq ?_
  rw [eq, Nat.cast_pow, ← zpow_natCast _ (w + k)]
  congr 1; omega

end FontaineMazurTheory.Automorphy.CMFields.Above
