import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Block

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll
open scoped Pointwise

theorem ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {Φ N : Matrix n n (PadicAlgCl ℓ)} {Q w : ℕ}
    (h : FontaineMazurTheory.Local.Monodromy.HasBounds Φ N Q w) : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w := by
  have eq (m : ℤ) : ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q m = FontaineMazurTheory.Local.Monodromy.weightPart Φ Q m :=
    le_antisymm (iSup₂_le fun _ hα => h.le_weightPart hα) (iSup₂_le fun α hα => le_iSup₂_of_le α hα.2 le_rfl)
  simp only [ReciprocityAllWeights.WeightMonodromy₂.IsPure, eq, sub_eq_add_neg]
  exact ⟨h.iSup_eq_top, h.bijOn (nonempty_complexEmbedding ℓ).some⟩

namespace FontaineMazurTheory.Automorphy.CMFields.Above

theorem IsExtended.projector_comm_of_fixed {G k n : Type} [Group G] [Field k] [Fintype n] [DecidableEq n] {H : Subgroup G} {M : G → Matrix n n k}
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (h : IsExtended H M) {g : G} {y : G ⧸ H} (fixes : g • y = y) :
    projector k n y * h.induced g = h.induced g * projector k n y := by
  ext a b
  rw [projector, diagonal_mul, mul_diagonal, h.induced_apply]
  by_cases e : a.1 = g • b.1
  · have : a.1 = y ↔ b.1 = y := by
      rw [e]
      exact ⟨fun k => smul_left_cancel g (k.trans fixes.symm), fun k => k ▸ fixes⟩
    simp only [this, mul_comm]
  · rw [h.apply_of_smul_ne e, Matrix.zero_apply, mul_zero, zero_mul]

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {v : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ v.k v.P (PadicAlgCl ℓ) r}
  {H : Subgroup CharactersWithLocalConditions.G} [Fintype (CharactersWithLocalConditions.G ⧸ H)] [DecidableEq (CharactersWithLocalConditions.G ⧸ H)] {p : Nat.Primes} {𝔓 : PrimeAbove CharactersWithLocalConditions.Qb p} {x : CharactersWithLocalConditions.G} {bad : Finset ℕ}

theorem IsExtended.isPure_block (hM : IsExtended H M) (isOpen : IsOpen (H : Set CharactersWithLocalConditions.G)) (le : CharactersWithLocalConditions.Gal v.k ≤ H) (a : AtEll.IsAdmissible hM.induced)
    (ar : IsArithmetic bad ⊤ w fun g => (hM.induced g).trace) (h : IsFontaine v M V) (carries : 𝔓.ideal = x • v.P) (eq : (p : ℕ) = ℓ)
    (g : v.W) (j : ℕ) (φ : 𝔓.group) (pos : 0 < j) (deg : HasDegree j φ) (same : x⁻¹ * φ * x = g) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ g) V.N (ℓ ^ j) w := by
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
  have power : B.N * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.N := by
    rw [← smooth.coords_der, map_up_mul, h.der_eq, ← Matrix.mul_assoc, coords_mul_up]
  have lifts : Periods.restrict e (E.lift φ) = g := by rw [← conj, E.restrict_lift, same]
  have degree (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ j ∈ v.P := by
    simpa only [← same, eq, _root_.mul_inv_rev, inv_inv, mul_smul, smul_sub, smul_pow', inv_smul_smul] using (mem _).1 (deg (x • z))
  have inside : g.val ∈ CharactersWithLocalConditions.Gal v.k := (Subgroup.closure_le _).2 (fun _ k => k.1) g.2
  have action : B.mat j (E.lift φ) * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.ρ g := by
    rw [← smooth.coords_weil B (E.isWeil deg), map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul,
      comm (lifts ▸ inside), up_mul, Matrix.mul_assoc, h.weil_eq g _ j lifts degree, ← Matrix.mul_assoc, coords_mul_up]
  have near := hM.eventually_comm isOpen E.e (x : CharactersWithLocalConditions.G ⧸ H)
  have fixes : projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) * hM.induced.comp (Periods.restrict E.e) (E.lift φ) =
      hM.induced.comp (Periods.restrict E.e) (E.lift φ) * projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) := by
    refine hM.projector_comm_of_fixed ?_
    rw [E.restrict_lift]
    exact (QuotientGroup.eq.2 (show x⁻¹ * (φ.val * x) ∈ H by rw [← mul_assoc, same]; exact le inside)).symm
  have idem := projector_mul_self (k := PadicAlgCl ℓ) (n := Fin r) (x : CharactersWithLocalConditions.G ⧸ H)
  have rank := trace_projector (k := PadicAlgCl ℓ) (n := Fin r) (x : CharactersWithLocalConditions.G ⧸ H)
  have keeps : up (projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H)) * (up (into H M x) * A) = up (into H M x) * A := by
    rw [← Matrix.mul_assoc, ← up_mul, hM.projector_mul_into]
  generalize projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) = P at near fixes idem rank keeps
  have basis : IsSmooth (hM.induced.comp (Periods.restrict E.e)) B.A := B.eventually_left
  have trace : (up P).trace = algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ) P.trace := (AddMonoidHom.map_trace (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)) P).symm
  obtain ⟨U, W, factor, -⟩ := exists_factor (n := Fin r) (e := B.coords (up P * B.A))
    (by rw [← (basis.up_mul near).coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, idem])
    (by rw [trace_coords B (trace ▸ Subalgebra.algebraMap_mem ..), trace, value_algebraMap, rank])
  obtain ⟨m, bounds⟩ := B.exists_hasBounds a ar pos (E.isWeil deg)
  have pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure (B.mat j (E.lift φ)) B.N (ℓ ^ j) w :=
    .of_smul (M := m) bounds.ne_zero (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds bounds)
  refine pure.of_projector (U := U) (V := W) ?_ ((injective_iff_map_eq_zero (mulVecLin _)).2 zero) action power ?_ ?_ <;> rw [factor]
  · rw [← smooth.coords_up_mul B near, keeps]
  · rw [← (basis.up_mul near).coords_weil B (E.isWeil deg), PeriodBasis.mat, ← (basis.weil j (E.lift φ)).coords_up_mul B near, map_mul_alg, map_up,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← up_mul, ← up_mul, fixes]
  · rw [← (basis.up_mul near).coords_der, map_up_mul, ← B.N_eq, ← Matrix.mul_assoc, coords_mul_up]

end FontaineMazurTheory.Automorphy.CMFields.Above
