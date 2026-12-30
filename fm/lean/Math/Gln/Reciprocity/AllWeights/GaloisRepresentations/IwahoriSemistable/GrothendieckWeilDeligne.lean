import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnipotentMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent

open Matrix IsDedekindDomain NumberField

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Away

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {v : HeightOneSpectrum (𝓞 F)} {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {M : CharactersWithLocalConditions.G → WeilDeligneTheory.Mat r (PadicAlgCl ℓ)}

set_option maxHeartbeats 400000

section

variable {x : WeilDeligneTheory.Pt} {W : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}

theorem eq_one_iff (a : WeilDeligneTheory.AlgebraicWeilDeligne M W) (g : x.W) (mem : g.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) : W.ρ g = 1 ↔ IsNilpotent (M g - 1) := by
  obtain ⟨c, eq⟩ := a.w g
  rw [eq]
  refine ⟨fun h => by rw [h, one_mul]; exact (W.nil.smul c).isNilpotent_exp_sub_one, fun h => ?_⟩
  have comm : Commute (W.ρ g) W.N := by
    have := W.rel g
    rwa [(WeilDeligneTheory.weil.ker x g g.2).1.2 mem, zpow_zero, one_smul] at this
  obtain ⟨N, fin, smooth⟩ := W.smooth
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal N) := Subgroup.quotient_finite_of_isOpen _ N.fixingSubgroup_isOpen
  obtain ⟨m, pos, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := CharactersWithLocalConditions.Gal N) Subgroup.index_ne_zero_of_finite g.val
  exact eq_one_of_pow pos ((map_pow W.ρ g m).symm.trans (smooth (g ^ m) (pow_mem mem m) hm))
    (unipotent_of_mul_exp (comm.smul_right c) (W.nil.smul c) h)

theorem trace_eq_trace (a : WeilDeligneTheory.AlgebraicWeilDeligne M W) (g : x.W) : (M g).trace = (W.ρ g).trace := by
  obtain ⟨c, eq⟩ := a.w g
  rw [eq]
  exact trace_mul_exp (by rw [mul_smul_comm, W.rel g, smul_mul_assoc, smul_comm]) (W.nil.smul c)

end

variable (hM : ∀ g : Gal(CharactersWithLocalConditions.Qb/F), M (g.restrictScalars ℚ) = (R g).val) (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P M V)
include hM hV

theorem trivial_iff_chosen :
    (∀ s : WeilDeligneTheory.WW (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P, (s : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P → V.ρ s = 1)
    ↔ ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ∈ (WeilDeligneTheory.ptV F v).P) → IsNilpotent ((R g).val - 1) := by
  have a := WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV
  refine ⟨fun u g hg => ?_, fun h s mem => (eq_one_iff a s mem).2 ?_⟩
  · have mem : g.restrictScalars ℚ ∈ WeilDeligneTheory.LocalInertiaGroup F (WeilDeligneTheory.ptV F v).P := ⟨hg, fun a => g.commutes a⟩
    rw [← hM g]
    exact (eq_one_iff a ⟨_, (WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV F v)).1 mem⟩ mem).1 (u _ mem)
  · obtain ⟨g, hg⟩ : ∃ g : Gal(CharactersWithLocalConditions.Qb/F), g.restrictScalars ℚ = s.val := ⟨AlgEquiv.ofRingEquiv (f := s.val.toRingEquiv) fun a => mem.2 a, rfl⟩
    rw [← hg] at mem ⊢
    rw [hM]
    exact h g mem.1

theorem roots_eq_roots {s : Gal(CharactersWithLocalConditions.Qb/F)} {Φ : (WeilDeligneTheory.ptV F v).W} (eq : s.restrictScalars ℚ = Φ.val) :
    ((R s).val.charpoly.map σ.toRingHom).roots = ((V.ρ Φ).charpoly.map σ.toRingHom).roots := by
  have pow (k : ℕ) : (s ^ k).restrictScalars ℚ = (Φ ^ k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Subgroup.coe_mul, ← ih, ← eq]; rfl
  have tr (A : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (k : ℕ) : ((A.map σ.toRingHom) ^ k).trace = σ.toRingHom (A ^ k).trace :=
    (congrArg trace (map_pow σ.toRingHom.mapMatrix A k).symm).trans (AddMonoidHom.map_trace σ.toRingHom (A ^ k)).symm
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, tr, tr, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow,
    ← hM, pow]
  exact congrArg _ (trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV) (Φ ^ k))

variable {𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb)} {γ : Gal(CharactersWithLocalConditions.Qb/F)} (hγ : ∀ x : 𝓞 CharactersWithLocalConditions.Qb, γ • x ∈ 𝔓 ↔ x ∈ (WeilDeligneTheory.ptV F v).P)
include hγ

theorem trivial_iff : (∀ s : WeilDeligneTheory.WW (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P, (s : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P → V.ρ s = 1) ↔
    ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), IsNilpotent ((R g).val - 1) := by
  rw [trivial_iff_chosen hM hV]
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · have := unipotent_conj (R γ)
      (h (γ⁻¹ * g * γ) fun x => (hγ _).1 (by rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]; exact hg (γ • x)))
    rwa [← map_inv, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g by group] at this
  · have := unipotent_conj (R γ⁻¹) (h (γ * g * γ⁻¹) fun x => by
      have k := (hγ _).2 (hg (γ⁻¹ • x))
      rw [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at k
      exact k)
    rwa [← map_inv, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show γ⁻¹ * (γ * g * γ⁻¹) * γ⁻¹⁻¹ = g by group] at this

theorem exists_roots_eq {g : Gal(CharactersWithLocalConditions.Qb/F)} (frob : ∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) :
    ∃ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 ∧
      ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = ((V.ρ Φ).charpoly.map σ.toRingHom).roots := by
  have moved (x : 𝓞 CharactersWithLocalConditions.Qb) : (γ⁻¹ * g * γ) • x - x ^ Ideal.absNorm v.asIdeal ∈ (WeilDeligneTheory.ptV F v).P :=
    (hγ _).1 (by rw [smul_sub, mul_smul, mul_smul, smul_inv_smul, smul_pow']; exact frob (γ • x))
  have isFrob : CharactersWithLocalConditions.IsFrob F (WeilDeligneTheory.ptV F v).P ((γ⁻¹ * g * γ).restrictScalars ℚ) := ⟨fun a => (γ⁻¹ * g * γ).commutes a, fun x => by
    rw [show (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = v.asIdeal from (WeilDeligneTheory.ptV F v).ov]
    exact moved x⟩
  have := (WeilDeligneTheory.ptV F v).max
  refine ⟨⟨_, inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob isFrob)⟩, (WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob isFrob)).trans (congrArg _ (WeilDeligneTheory.deg_frob isFrob)), ?_⟩
  refine .trans ?_ (roots_eq_roots hM hV (s := (γ⁻¹ * g * γ)⁻¹) rfl)
  rw [show (γ⁻¹ * g * γ)⁻¹ = γ⁻¹ * (g⁻¹ * γ) by group, map_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← map_mul,
    mul_inv_cancel_right]

end ReciprocityAllWeights.LocalGlobalCompatibility.Away
