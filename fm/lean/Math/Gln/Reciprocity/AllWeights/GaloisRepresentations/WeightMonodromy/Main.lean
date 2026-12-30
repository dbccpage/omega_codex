import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.ArithmeticTateTwist
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.InductionSummand
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Main

set_option synthInstance.maxHeartbeats 200000

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters Above

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w r : ℕ} [Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {v : Place F} {bad : Finset ℕ}

open Local.Monodromy Matrix in
theorem isPureWeilDeligne_of_residueChar_ne {V} (ar : IsArithmetic bad (galois F) w (extendedTrace ρ)) (ne : v.residueChar ≠ ℓ)
    (h : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ) V) : ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne (x := WeilDeligneTheory.ptV F v) V w := by
  intro g neg
  have := (WeilDeligneTheory.ptV F v).max
  have awd := WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) h
  obtain ⟨t, N, finite, near, -⟩ := awd.t
  have one : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P (g⁻¹).val = 1 := (WeilDeligneTheory.deg_inv g.2).trans (neg_eq_iff_eq_neg.2 neg)
  have frob := (WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ (g⁻¹).2).2.1 one
  obtain ⟨a, ha⟩ := (galois_eq F).ge frob.1
  have size : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = v.residueChar ^ residueDegree v := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2.trans (pow_residueDegree v).symm
  obtain ⟨c, same₁⟩ : ∃ c : PadicAlgCl ℓ, (ρ a).val = V.ρ g⁻¹ * IsNilpotent.exp (c • V.N) := by
    rw [← matrixOf_inclusion, ha]
    exact awd.w g⁻¹
  obtain ⟨d, same₂⟩ : ∃ d : PadicAlgCl ℓ, (ρ a⁻¹).val = V.ρ g * IsNilpotent.exp (d • V.N) := by
    rw [← matrixOf_inclusion, map_inv, ha, Subgroup.coe_inv, inv_inv]
    exact awd.w g
  have rel₁ : V.ρ g⁻¹ * V.N = ((v.residueChar ^ residueDegree v : ℕ) : PadicAlgCl ℓ) • (V.N * V.ρ g⁻¹) :=
    (V.rel g⁻¹).trans (congrArg (· • (V.N * V.ρ g⁻¹)) ((congrArg₂ (fun (q : ℕ) (m : ℤ) => (q : PadicAlgCl ℓ) ^ m) size one).trans (zpow_one _)))
  have rel₂ : V.ρ g * V.N = ((v.residueChar ^ residueDegree v : ℕ) : PadicAlgCl ℓ)⁻¹ • (V.N * V.ρ g) :=
    (V.rel g).trans (congrArg (· • (V.N * V.ρ g)) ((congrArg₂ (fun (q : ℕ) (m : ℤ) => (q : PadicAlgCl ℓ) ^ m) size neg).trans (_root_.zpow_neg_one _)))
  have embedding := isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F
  have setting : Setting ℓ v.residueChar (WeilDeligneTheory.ptV F v).P := ⟨Local.eigenvalueBound _ ℓ, v.residueChar_prime, ne, (WeilDeligneTheory.ptV F v).max,
    map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) v.residueChar ▸ (WeilDeligneTheory.ptV F v).ov.ge ((Completion.natCast_mem_iff v _).2 dvd_rfl)⟩
  have bounds : HasBounds (ρ a⁻¹).val V.N (v.residueChar ^ residueDegree v) w := by
    refine setting.hasBounds (σ := a) (ρ := (Units.coeHom _).comp ρ) embedding (residueDegree_pos v).ne'
      (by rw [ha, ← size]; exact frob.2) ⟨_, _, ar, extendedTrace_inclusion ρ⟩ ⟨V.nil, ?_, ?_⟩
    · filter_upwards [(N.fixingSubgroup_isOpen.preimage embedding.continuous).mem_nhds (x := 1) N.fixingSubgroup.one_mem] with ι small inertia
      exact ⟨_, (matrixOf_inclusion ρ ι).symm.trans (near _ ⟨inertia, (galois_eq F).le ⟨ι, rfl⟩⟩ small)⟩
    · change (ρ a).val * _ * (ρ a⁻¹).val = _
      have rel : (ρ a).val * V.N = ((v.residueChar ^ residueDegree v : ℕ) : PadicAlgCl ℓ) • (V.N * (ρ a).val) := by
        rw [same₁]
        exact ReciprocityAllWeights.WeightMonodromy₂.mul_exp_rel V.nil rel₁ c
      rw [rel, smul_mul_assoc, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
  rw [same₂] at bounds
  have pure := (ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds bounds).of_mul_exp V.nil bounds.two_le rel₂
  rwa [pow_residueDegree] at pure

theorem isPureWeilDeligne_of_residueChar_eq (ar : IsArithmetic bad (galois F) w (extendedTrace ρ))
    (deRham : ∀ i j (a b : CharactersWithLocalConditions.G), (fun g => matrixOf ρ (a * g * b) i j) ∈ AtEll.functions ℓ CharactersWithLocalConditions.Qb) (eq : v.residueChar = ℓ) :
    (∃ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ρ) V) ∧ ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ρ) V → ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w := by
  rw [extendedTrace_eq_trace] at ar
  have := ar.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ galois F)
  have hM := isExtended_matrixOf ρ
  have le := (galois_eq F).ge
  have a : AtEll.IsAdmissible hM.induced := fun y z => deRham y.2 z.2 y.1.out⁻¹ z.1.out
  refine ⟨exists_isFontaine _ ?_ a (hM.onto_mul_into 1) (fun g m => hM.onto_mul_induced (le m)) fun g m => ?_, fun V hV g neg => ?_⟩
  · exact map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV F v).ov.ge ((Completion.natCast_mem_iff v ℓ).2 eq.dvd)
  · have := hM.induced_mul_into (x := 1) (g := g)
    rw [inv_one, one_mul, mul_one] at this
    exact this (le m)
  obtain ⟨x, carries⟩ := exists_carries_place v
  have norm := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
  obtain ⟨j, φ, pos, deg, same, size, -⟩ := carries.exists_degree g.2 (neg.trans_lt (by decide))
  have pure := hM.isPure_block (v := WeilDeligneTheory.ptV F v) ar.isOpen le a (hM.trace_induced ▸ ar.induce) hV carries eq g j φ pos deg same
  have power : ℓ ^ j = Ideal.absNorm v.asIdeal := by
    have size : ((WeilDeligneTheory.ptV F v).q : ℝ) ^ (-(-1) : ℤ) = (v.residueChar : ℝ) ^ j :=
      (congrArg (fun m : ℤ => ((WeilDeligneTheory.ptV F v).q : ℝ) ^ (-m)) neg).symm.trans size
    rw [neg_neg, zpow_one, eq] at size
    exact (show ℓ ^ j = (WeilDeligneTheory.ptV F v).q by exact_mod_cast size.symm).trans norm
  rwa [power] at pure

open DeRham.Purity in
theorem matrixOf_tateTwist (t : ℕ) (g : CharactersWithLocalConditions.G) : matrixOf (tateTwist ρ t) g = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ t • matrixOf ρ g := by
  rcases em (g ∈ galois F) with ⟨g, rfl⟩ | no
  · rw [matrixOf_inclusion, matrixOf_inclusion]; rfl
  · rw [(isExtended_matrixOf _).zero g no, (isExtended_matrixOf _).zero g no, smul_zero]

open DeRham.Purity in
theorem _root_.ReciprocityAllWeights.WeightMonodromy₂.weightMonodromy : ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy := by
  intro F _ i ℓ prime r ρ cont pos ramified deRham h
  have coefficients : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    refine ⟨f, mem, fun g s k => ?_⟩
    have := eq g (i.autCongr s) fun x => by simpa using k (i.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  obtain ⟨t, bad, w, ar⟩ := ReciprocityAllWeights.WeightMonodromy₂.exists_isArithmetic cont pos ramified coefficients h
  have above (v : Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)
  refine ⟨t, w, tateTwist ρ t, fun g => ?_, fun v => ⟨fun k => ⟨exists_isWeilDeligne_of_ne_residueChar (continuous_tateTwist t cont) (mt (above v).2 k),
    fun V => isPureWeilDeligne_of_residueChar_ne ar (mt (above v).2 k)⟩, fun k => isPureWeilDeligne_of_residueChar_eq ar (fun a b x y => ?_) ((above v).1 k)⟩⟩
  · rw [val_tateTwist, ← map_units_inv]; rfl
  · have own := entry_mem (f := (matrixOf ρ · a b)) cont coefficients (fun g => congrFun₂ (matrixOf_inclusion ρ g) _ _)
      (fun g no => congrFun₂ ((isExtended_matrixOf ρ).zero g no) _ _) x y
    convert (AtEll.functions ℓ CharactersWithLocalConditions.Qb).smul_mem (mul_mem (pow_mem AtEll.cyclotomic_mem t) own)
      ((inverseCyclotomic CharactersWithLocalConditions.Qb ℓ x * inverseCyclotomic CharactersWithLocalConditions.Qb ℓ y) ^ t) using 1
    funext g
    simp only [matrixOf_tateTwist, map_mul, Matrix.smul_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    ring

example (x : WeilDeligneTheory.Pt) : ∃ Φ : x.W, WeilDeligneTheory.deg x.k x.P Φ = -1 := ⟨⟨_, (WeilDeligneTheory.weil.phi x).1⟩, (WeilDeligneTheory.weil.phi x).2.1⟩

end FontaineMazurTheory.Automorphy.CMFields
