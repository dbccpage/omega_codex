import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

open SymmetricPowerDeduction.Loc (IsTemperedParameter₂ Unr sat)

section

variable {x : WeilDeligneTheory.Pt} {Y : Multiset ℂ}

private theorem deg_inertia {g : CharactersWithLocalConditions.G} (h : g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) : WeilDeligneTheory.deg x.k x.P g = 0 := (WeilDeligneTheory.weil.ker x g ((WeilDeligneTheory.weil.le x).1 h)).1.2 h

variable (x) in
private theorem exists_unramified_character {y : ℂ} (unit : ‖y‖ = 1) : ∃ θ : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P, ∀ g ∈ x.W, θ.1 g = y ^ (-WeilDeligneTheory.deg x.k x.P g) := by
  have ne : y ≠ 0 := by rintro rfl; simp at unit
  let ρ : x.W →* WeilDeligneTheory.Mat 1 ℂ := ⟨⟨fun g => y ^ (-WeilDeligneTheory.deg x.k x.P g) • 1, by simp [deg_inertia (one_mem _)]⟩, fun g h => by
    simp only [Subgroup.coe_mul, WeilDeligneTheory.weil.mul x g g.2 h h.2, neg_add, zpow_add₀ ne, smul_mul_smul_comm, one_mul]⟩
  refine ⟨⟨WeilDeligneTheory.ch ρ, 1, ρ, ⟨⊥, inferInstance, fun g h _ => by simp [ρ, deg_inertia h]⟩,
    ⟨one_pos, (fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V)⟩,
    ⟨1, fun g i j => by simp [ρ, Subsingleton.elim i j, unit]⟩, rfl⟩, fun g mem => (dif_pos mem).trans (by simp [ρ])⟩

variable (x) in
private theorem exists_unramified (unit : ∀ y ∈ Y, ‖y‖ = 1) :
    ∃ ψ : WeilDeligneTheory.Par x, Unr ψ ∧ sat ψ = Y ∧ ∀ g ∈ x.W, WeilDeligneTheory.chP x ψ g = (Y.map (· ^ (-WeilDeligneTheory.deg x.k x.P g))).sum := by
  have : Nonempty (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) := ⟨WeilDeligneTheory.trivialIrreducibleWeilCharacter ..⟩
  choose! θ eq using fun y mem => exists_unramified_character x (unit y mem)
  refine ⟨Y.map fun y => ((θ y, 0), 0),
    Multiset.forall_mem_map_iff.2 fun y mem => ⟨rfl, fun g h => (eq y mem g ((WeilDeligneTheory.weil.le x).1 h)).trans (by simp [deg_inertia h])⟩,
    (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun y mem => ?_).trans Y.map_id), fun g h => ?_⟩
  · change (θ y).1 (WeilDeligneTheory.Phi x.k x.P) * _ ^ (-((0 : ℝ) : ℂ)) = y
    simp [eq y mem _ (WeilDeligneTheory.weil.phi x).1, (WeilDeligneTheory.weil.phi x).2.1]
  · refine (Pi.multiset_sum_apply ..).trans (congrArg Multiset.sum ((Multiset.map_map ..).trans ((Multiset.map_map ..).trans
      (Multiset.map_congr rfl fun y mem => ?_))))
    change (θ y).1 g * WeilDeligneTheory.seg x 0 (0 : ℝ) g = _
    simp [eq y mem g h, WeilDeligneTheory.seg, WeilDeligneTheory.nrm]

theorem unr_of_traces {φ : WeilDeligneTheory.Par x} (tempered : IsTemperedParameter₂ φ) (unit : ∀ y ∈ Y, ‖y‖ = 1)
    (trace : ∀ g ∈ x.W, ∀ m : ℕ, 0 < m → WeilDeligneTheory.deg x.k x.P g = -m → WeilDeligneTheory.chP x φ g = (Y.map (· ^ m)).sum) : Unr φ ∧ sat φ = Y := by
  obtain ⟨ψ, unr, satake, eq⟩ := exists_unramified x unit
  suffices φ = ψ from this ▸ ⟨unr, satake⟩
  obtain ⟨V, -, par⟩ := WeilDeligneTheory.P.parFacts.surj x ψ
  have character (g : x.W) {m : ℕ} (deg : WeilDeligneTheory.deg x.k x.P g = -m) : (V.ρ g).trace = (Y.map (· ^ m)).sum := by
    have := congrFun (WeilDeligneTheory.P.character_par V) g
    rw [par, eq g g.2, deg] at this
    simpa [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃] using this.symm
  obtain ⟨Φ, one⟩ : ∃ Φ : x.W, WeilDeligneTheory.deg x.k x.P Φ = -1 := ⟨⟨_, (WeilDeligneTheory.weil.phi x).1⟩, (WeilDeligneTheory.weil.phi x).2.1⟩
  have roots : (V.ρ Φ).charpoly.roots = Y := Linear.eq_of_powerSums fun m => by
    rw [← Linear.trace_pow, ← map_pow]
    refine character _ ?_
    induction m with
    | zero => exact deg_inertia (one_mem _)
    | succ m ih => rw [pow_succ, Subgroup.coe_mul, WeilDeligneTheory.weil.mul x _ (Φ ^ m).2 _ Φ.2, ih, one]; omega
  refine (shift_par_eq V tempered 0 (fun g neg => ?_) ⟨Φ, by omega, fun k α y ne eigen _ => ?_⟩).symm.trans (by simp [SymmetricPowerDeduction.Loc.shift, par])
  · obtain ⟨m, deg⟩ := Int.exists_eq_neg_ofNat neg.le
    simp [trace g g.2 m (by omega) deg, character g deg, WeilDeligneTheory.nrm]
  have mem : α ∈ Y := by
    rw [← roots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, ne, by simp [Matrix.sub_mulVec, eigen]⟩
  rw [unit α mem, one_pow, one, neg_neg, zpow_one]
  exact one_le_pow₀ (mod_cast (WeilDeligneTheory.weil.phi x).2.2.1.le)

theorem extendedTrace_weil {F : Type} [Field F] [NumberField F] [Algebra F CharactersWithLocalConditions.Qb] {ℓ r m : ℕ} [Fact ℓ.Prime] {S Q} {𝔭 : Place F}
    {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasPolynomials S ρ Q) (good : 𝔭 ∉ S) (range : CharactersWithLocalConditions.Gal x.k ≤ (inclusion CharactersWithLocalConditions.Qb F).range)
    (lies : x.P.LiesOver 𝔭.asIdeal) (norm : x.q = Ideal.absNorm 𝔭.asIdeal) {g : CharactersWithLocalConditions.G} (mem : g ∈ x.W) (deg : WeilDeligneTheory.deg x.k x.P g = -m) :
    extendedTrace ρ g = ((Q 𝔭).roots.map (· ^ m)).sum := by
  obtain ⟨inertia, polynomial⟩ := h 𝔭 good x.P x.max lies
  obtain ⟨Φ, inside, one⟩ : ∃ Φ ∈ x.W, WeilDeligneTheory.deg x.k x.P Φ = 1 := by
    obtain ⟨mem, deg, -⟩ := WeilDeligneTheory.weil.phi x
    have := WeilDeligneTheory.weil.mul x _ mem _ (inv_mem mem)
    rw [mul_inv_cancel, deg_inertia (one_mem _), deg] at this
    exact ⟨_, inv_mem mem, by omega⟩
  obtain ⟨fixes, frobenius⟩ := (WeilDeligneTheory.weil.ker x Φ inside).2.1 one
  obtain ⟨φ, rfl⟩ := range fixes
  obtain ⟨γ, rfl, eq⟩ : ∃ γ, inclusion CharactersWithLocalConditions.Qb F γ = g ∧ ρ γ = ρ φ⁻¹ ^ m := by
    induction m generalizing g with
    | zero =>
      obtain ⟨k, fixes⟩ := (WeilDeligneTheory.weil.ker x g mem).1.1 deg
      obtain ⟨γ, rfl⟩ := range fixes
      exact ⟨γ, rfl, inertia γ k⟩
    | succ m ih =>
      obtain ⟨γ, e, eq⟩ := ih (mul_mem mem inside) (by rw [WeilDeligneTheory.weil.mul x g mem _ inside, deg, one]; omega)
      exact ⟨γ * φ⁻¹, by rw [map_mul, map_inv, e, mul_inv_cancel_right], by rw [map_mul, eq, pow_succ]⟩
  rw [extendedTrace_inclusion, eq, Units.val_pow_eq_pow_val, Linear.trace_pow, polynomial φ (norm ▸ frobenius)]

end

theorem hasSatake_of_unr [Correspondence] {F : CharactersWithLocalConditions.Fld} [NumberField F] {π : AutomorphicRepresentationsGL.UC F} {v : Place F} (unr : Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) :
    Equations.HasSatake v π.1.2 (sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) := by
  obtain ⟨good, -, iff, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F _ π.1.2 v
  have facts := LocalLanglandsCorrespondence.recs.locP Correspondence.supercuspidal
  obtain ⟨α, hecke⟩ := iff.1 ((facts.cas (WeilDeligneTheory.ptV F v) _ _ good).2 unr)
  exact ⟨α, hecke, (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf facts (x := WeilDeligneTheory.ptV F v) good hecke).2.symm⟩

end FontaineMazurTheory.Automorphy.CMFields
