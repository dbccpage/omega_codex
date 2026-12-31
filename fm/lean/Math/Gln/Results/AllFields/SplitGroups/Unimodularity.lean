import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters NumberField IsDedekindDomain MeasureTheory Matrix

section
variable {Γ : Type} [Group Γ] (U J : Subgroup Γ)

structure Contracts (g : Γ) : Prop where
  up : ∀ u ∈ U, g * u * g⁻¹ ∈ U
  down : ∀ u ∈ U, g⁻¹ * u * g ∈ U
  into : ∀ u ∈ U, u ∈ J → g * u * g⁻¹ ∈ J

def idx (g : Γ) : ℕ := (J.comap (MulAut.conj g⁻¹).toMonoidHom).relIndex (U ⊓ J)

variable {U J} {g h : Γ}

theorem Contracts.one : Contracts U J 1 := ⟨by simp, by simp, by simp⟩

theorem Contracts.mul (p : Contracts U J g) (q : Contracts U J h) : Contracts U J (g * h) :=
  ⟨fun u m => by simpa [mul_assoc] using p.up _ (q.up u m), fun u m => by simpa [mul_assoc] using q.down _ (p.down u m),
    fun u m k => by simpa [mul_assoc] using p.into _ (q.up u m) (q.into u m k)⟩

theorem Contracts.map_le (p : Contracts U J g) : (U ⊓ J).map (MulAut.conj g).toMonoidHom ≤ U ⊓ J := by
  rintro _ ⟨u, m, rfl⟩
  exact ⟨p.up u m.1, p.into u m.1 m.2⟩

theorem Contracts.idx_eq (p : Contracts U J g) : idx U J g = ((U ⊓ J).map (MulAut.conj g).toMonoidHom).relIndex (U ⊓ J) := by
  rw [idx, ← Subgroup.inf_relIndex_right]
  congr 1
  refine le_antisymm (fun x m => ⟨g⁻¹ * x * g, ⟨p.down x m.2.1, by simpa using m.1⟩, by simp [mul_assoc]⟩) (le_inf ?_ p.map_le)
  rintro _ ⟨u, m, rfl⟩
  simpa [mul_assoc] using m.2

theorem Contracts.idx_mul (p : Contracts U J g) (q : Contracts U J h) : idx U J (g * h) = idx U J g * idx U J h := by
  have e : (U ⊓ J).map (MulAut.conj (g * h)).toMonoidHom = ((U ⊓ J).map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext x
    simp [mul_assoc]
  rw [(p.mul q).idx_eq, p.idx_eq, q.idx_eq, e, ← Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono q.map_le) p.map_le,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective, mul_comm]

theorem Contracts.pow (p : Contracts U J g) (N : ℕ) : Contracts U J (g ^ N) ∧ idx U J (g ^ N) = idx U J g ^ N := by
  induction N with
  | zero =>
    refine ⟨by simpa using .one, ?_⟩
    rw [pow_zero, pow_zero, idx, Subgroup.relIndex_eq_one]
    intro x m
    simpa using m.2
  | succ N ih => rw [pow_succ, pow_succ, ih.1.idx_mul p, ih.2]; exact ⟨ih.1.mul p, rfl⟩

theorem idx_central (c : ∀ x, Commute h x) : idx U J (g * h) = idx U J g := by
  unfold idx
  congr 2
  ext x
  have := (c (g⁻¹ * x * g)).inv_mul_cancel
  simpa [mul_assoc] using this

theorem modularCharacter_central [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] (c : ∀ x, Commute h x) :
    Measure.modularCharacter h = 1 := by
  borelize Γ
  have e : Measure.map (· * h) (Measure.haar (G := Γ)) = Measure.haar := by
    simp only [← (c _).eq]
    exact map_mul_left_eq_self _ h
  change Measure.modularCharacterFun h = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor .haar]
  simp only [e, Measure.haarScalarFactor_self]

end

variable {ι κ n m E R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] [CommRing R] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

theorem root_dot_coroots (z : ι → ℤ) (j : ι) : D.root j ⬝ᵥ ∑ i, z i • D.coroot i = C.A j ⬝ᵥ z := by
  rw [Split.dot_coroots]
  simp only [D.pairing]

variable (D) in
theorem exists_multiple (μ : κ → ℤ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ (z : ι → ℤ) (ζ : κ → ℤ), (∀ i, D.root i ⬝ᵥ ζ = 0) ∧ N • μ = ∑ i, z i • D.coroot i + ζ := by
  obtain ⟨N, det⟩ := Int.eq_ofNat_of_zero_le C.finite.det_pos.le
  refine ⟨N, by simpa [det] using C.finite.det_pos.ne', C.A.adjugate *ᵥ fun j => D.root j ⬝ᵥ μ, N • μ - _, fun j => ?_, (add_sub_cancel _ _).symm⟩
  rw [dotProduct_sub, dotProduct_smul, root_dot_coroots, Spectrum.Induce.dot_adjugate, det]
  simp

theorem commute_central {ζ : κ → ℤ} (zero : ∀ i, D.root i ⬝ᵥ ζ = 0) (t : Rˣ) (x : G.points R) : Commute (G.tor (t ^ ζ ·)) x := by
  have comm : G.points R ≤ .centralizer {(G.tor (t ^ ζ ·)).1} := (Subgroup.closure_le _).2 fun y m => by
    refine Subgroup.mem_centralizer_singleton_iff.2 (Units.ext ?_)
    obtain ⟨z, rfl⟩ | ⟨i, c, e | e⟩ := m
    · exact commute_diagonal _ _
    all_goals simp [Split.coe_tor, e, Split.torus_mul_e, Split.torus_mul_f, zero]
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (comm x.2)).symm

theorem tor_add (t : Rˣ) (μ ν : κ → ℤ) : G.tor (t ^ (μ + ν) ·) = G.tor (t ^ μ ·) * G.tor (t ^ ν ·) := by
  rw [← map_mul]
  exact congrArg _ (funext fun k => _root_.zpow_add t (μ k) (ν k))

theorem tor_nsmul (t : Rˣ) (μ : κ → ℤ) (N : ℕ) : G.tor (t ^ (N • μ) ·) = G.tor (t ^ μ ·) ^ N := by
  induction N with
  | zero => rw [zero_nsmul]; exact (congrArg G.tor (funext fun _ => zpow_zero t)).trans ((map_one G.tor).trans (pow_zero _).symm)
  | succ N ih => rw [succ_nsmul, tor_add, ih, pow_succ]

theorem hom_eq_one (f : ℚ →+* R) (χ : G.points R →* NNReal) (c : ∀ h, (∀ x, Commute h x) → χ h = 1) (a : G.points R) : χ a = 1 := by
  classical
  have p (s) : χ (G.proj C.standard s) = 1 := (G.cover C.standard).hom_eq_one f (χ.comp (G.proj C.standard)) s
  have q (t : Rˣ) (μ : κ → ℤ) : χ (G.tor (t ^ μ ·)) = 1 := by
    obtain ⟨N, ne, z, ζ, zero, e⟩ := exists_multiple D μ
    refine (pow_eq_one_iff_of_nonneg zero_le ne).1 ?_
    rw [← map_pow, ← tor_nsmul, e, tor_add, map_mul, ← G.proj_cochar C.standard, p, c _ (commute_central G zero t), one_mul]
  obtain ⟨z, s, rfl⟩ := G.exists_factors C.standard a
  have e : z = ∏ k, fun l => z k ^ (Pi.single k 1 : κ → ℤ) l := by
    ext l
    simp [Finset.prod_apply, Pi.single_apply]
  rw [map_mul, p, mul_one, e]
  exact (map_prod (χ.comp G.tor) _ _).trans (Finset.prod_eq_one fun k _ => q _ _)

instance locallyCompact_points : LocallyCompactSpace (G.points (v.adicCompletion E)) := by
  classical
  obtain ⟨J, c, o⟩ := Ramified.Tempered.exists_compact C.standard v G
  exact c.locallyCompactSpace_of_mem_nhds_of_group (o.mem_nhds J.one_mem)

omit [DecidableEq κ] in
instance secondCountable_local : SecondCountableTopology (G.points (v.adicCompletion E)) :=
  have : SecondCountableTopology (Matrix n n (v.adicCompletion E)) := inferInstanceAs (SecondCountableTopology (n → n → v.adicCompletion E))
  have := (MulOpposite.opHomeomorph (M := Matrix n n (v.adicCompletion E))).symm.secondCountableTopology
  have : SecondCountableTopology (GL n (v.adicCompletion E)) := Units.isEmbedding_embedProduct.secondCountableTopology
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem unimodular (a : G.points (v.adicCompletion E)) : Measure.modularCharacter a = 1 :=
  hom_eq_one G (Rat.castHom _) Measure.modularCharacter (fun _ => modularCharacter_central) a

end SectionsAndComplements.Close.SplitReductiveGroups
