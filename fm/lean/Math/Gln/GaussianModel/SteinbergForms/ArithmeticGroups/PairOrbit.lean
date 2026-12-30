import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Orbits.SparseSets
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMooreMixing

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

section

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)} {K L H : Type} [NontriviallyNormedField K] [NontriviallyNormedField L] [Group H] [TopologicalSpace H]

def Split.factor (s : Split B (Away S) K) (f : Gamma B →* H) : SplitFactor K ((NormOneGroup.of (Away S)).prod f) :=
  ⟨DirectFactor.fst.trans s.directFactor, s.val.comp (algebraMap F _), s.mat.comp (Alg.of _), by simp, fun _ => rfl⟩

@[simp] theorem Split.factor_incl (s : Split B (Away S) K) (f : Gamma B →* H) (u) : (s.factor f).incl u = (s.sl u, 1) := rfl

def Split.Central (s : Split B (Away S) K) (h : (Alg B (Away S))ˣ) : Prop := ∃ z, s.mat h = algebraMap K _ z

theorem Split.near_iff (s : Split B (Away S) K) (f : Gamma B →* H) {δ x y} :
    (s.factor f).Near δ x y ↔ s.Central (y.1.1⁻¹ * Alg.unitOf _ δ * x.1.1) := by
  have e (x) : (s.factor f).gl x = s.glAt x.1 := Units.ext rfl
  rw [SplitFactor.Near, e, e, show (s.factor f).unit δ = s.glAt (Alg.unitOf _ δ) from rfl, ← map_inv, ← map_mul, ← map_mul]; rfl

theorem Split.central_iff {s : Split B (Away S) K} {h} : s.Central h ↔ ∀ u, Commute h (s.sl u).1 := by
  refine ⟨fun ⟨z, e⟩ u => s.commute_gl (.units_of_val (by rw [val_glAt, e]; exact Algebra.commutes ..)),
    fun c => scalar_of_bounded (isCompact_singleton (x := s.mat h)) fun u => ?_⟩
  have := ((c u).symm.map s.glAt).inv_mul_cancel
  rw [val_sl, glAt_gl] at this
  exact congrArg Units.val this

theorem SplitPrime.pairs {p : ℕ} [Fact p.Prime] (P : SplitPrime B p) [ProperSpace K] (s : Split B P.Scal K) {C}
    (i : Orbits.Invariant P.diag (s.factor P.toSL).1 C) (ne : C ≠ .univ) {V} (v : IsCompact V) :
    ∃ T : Set Bˣ, T.Finite ∧ ∀ q ∈ V ∩ C, ∃ δ ∈ T, ∀ (L : Type) [NontriviallyNormedField L] (t : Split B P.Scal L),
      (∀ u, (q.1 * (t.sl u, 1), q.2 * (t.sl u, 1)) ∈ C) → t.Central (q.2.1.1⁻¹ * P.unitAddr δ * q.1.1.1) :=
  ((s.factor _).exists_finite i (DirectFactor.mixing _ _) ne v).imp fun _ h => ⟨h.1, fun q m => (h.2 q m).imp fun _ h => ⟨h.1, fun _ _ t k =>
    (t.near_iff P.toSL).1 ((s.factor _).near_of_near i (DirectFactor.mixing _ _) ne (t.factor _) h.2 k)⟩⟩

end

variable [Datum] {K : Type} [NontriviallyNormedField K] (s : Split D' Scal K)

theorem exists_finiteSplit : ∃ (v : Place F) (s : Split D' Scal (v.adicCompletion F)), s.IsAt v :=
  have := SteinbergRankThree.Example.infinite_places F
  (eventually_split D' lams).exists.imp fun _ => .imp fun _ h r => congrArg norm (h.1 r)

theorem Split.pairs [ProperSpace K] {O : Set (AllPlacesGroup × AllPlacesGroup)} (o : IsOpen O) (ne : O.Nonempty) {V : Set G} (v : IsCompact V) :
    ∃ T : Set D'ˣ, T.Finite ∧ ∀ g ∈ V, ∀ g' ∈ V, (∃ u γ γ', ((Γ.toG γ * g * s.sl u, Γ.toSL γ), (Γ.toG γ' * g' * s.sl u, Γ.toSL γ')) ∈ O) ∨
      ∃ δ ∈ T, s.Central (g'.1⁻¹ * unitAddr δ * g) := by
  let P := s.factor Γ.toSL
  let C : Set (AllPlacesGroup × AllPlacesGroup) := {p | ∀ u γ γ', (Γ.diag γ * p.1 * P.incl u, Γ.diag γ' * p.2 * P.incl u) ∉ O}
  have i : Orbits.Invariant Γ.diag P.1 C := ⟨by
      simp only [C, Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => o.isClosed_compl.preimage (by fun_prop),
    fun a b _ _ h u γ γ' => by simpa only [map_mul, mul_assoc] using h u (γ * a) (γ' * b),
    fun a _ _ h u => by simpa only [map_mul, mul_assoc] using h (a * u)⟩
  have c := v.prod (isCompact_singleton (x := (1 : LocalSL)))
  refine (P.exists_finite i (DirectFactor.mixing _ _) (fun e => ne.elim fun p m => e.ge (Set.mem_univ p) 1 1 1 (by simpa only [map_one, one_mul, mul_one])) (c.prod c)).imp fun T h =>
    ⟨h.1, fun g a g' b => or_iff_not_imp_left.2 fun no => ?_⟩
  exact (h.2 ((g, 1), g', 1) ⟨⟨⟨a, rfl⟩, b, rfl⟩, fun u γ γ' m => no ⟨u, γ, γ', by simpa [P] using m⟩⟩).imp fun _ => .imp_right (s.near_iff _).1

theorem Split.exists_nhds_central {V₀ : Set Addrˣ} (v : IsCompact V₀) (h : ∀ x ∈ V₀, s.Central x) {C : Set LocalGL₂} (c : IsCompact C) :
    ∃ V ∈ 𝓝ˢ V₀, ∀ g δ, g⁻¹ * unitAddr δ * g ∈ V → unitMat δ ∈ C → ∃ a, δ.1 = algebraMap F D' a := by
  obtain ⟨W, w, sub⟩ := exists_compact_superset v
  let φ (x : Addrˣ) := reducedNorm₂ (x.1 - (algebraMap F Scal (n : F)⁻¹ * trd x.1) • 1)
  have t : Continuous φ := by fun_prop
  have f := finite_addr (w.image ((continuous_algebraMap Scal Addr).comp t)) ((c.image continuous_flipGL).image
    (f := fun x i => ((x i).1 - (embL i (n : F)⁻¹ * (x i).1.trace) • 1).det • (1 : Mat ℚ_[ℓ])) (by fun_prop))
  have k : ∀ᶠ x in 𝓝ˢ V₀, ∀ a ∈ (f.toFinset : Set D') \ {0}, s.mat (algebraMap Scal Addr (φ x)) ≠ s.mat (addr a) := f.toFinset.finite_toSet.sdiff.eventually_all.2 fun a z =>
    eventually_nhdsSet_iff_forall.2 fun x m => ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) <| (h x m).elim fun r e =>
      Ne.symm (((map_ne_zero (s.mat.comp addr)).2 z.2).trans_eq (by
        have : s.val (algebraMap F Scal (n : F)⁻¹) * n = 1 := by
          rw [← map_natCast (s.val.comp (algebraMap F Scal)) n, ← RingHom.comp_apply, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n_ne_zero), map_one]
        rw [s.mat_algebraMap, ← s.det_mat, map_sub, s.mat_smul, map_mul, ← s.trace_mat, e, Algebra.algebraMap_eq_smul_one r, Matrix.trace_smul,
          Matrix.trace_one, Fintype.card_fin, mul_smul_comm, this]; simp))
  refine ⟨_, k.and (subset_interior_iff_mem_nhdsSet.1 sub), fun g δ p q => ⟨(n : F)⁻¹ * baseReducedTrace δ.1, sub_eq_zero.1 (baseReducedNorm_eq_zero.1 (by_contra fun z => ?_))⟩⟩
  have e : algebraMap Scal Addr (φ (g⁻¹ * unitAddr δ * g)) = addr (algebraMap F D' (baseReducedNorm (δ.1 - algebraMap F D' ((n : F)⁻¹ * baseReducedTrace δ.1)))) := by
    rw [Alg.of_algebraMap, ← reducedNorm_of₂, ← one_mul (reducedNorm₂ (Alg.of Scal (_ : D'))), ← map_one (reducedNorm₂ (B := D') (R := Scal)), ← g.inv_mul, map_mul reducedNorm₂, mul_right_comm (reducedNorm₂ _), ← map_mul reducedNorm₂, ← map_mul reducedNorm₂]
    simp only [φ, Units.val_mul]
    rw [reducedTrace_mul_comm, g.mul_inv_cancel_left, map_sub (Alg.of Scal), Alg.of_algebraMap, Algebra.algebraMap_eq_smul_one (algebraMap F Scal _)]
    simp only [mul_sub, sub_mul, val_unitAddr, reducedTrace_of₂, map_mul, mul_smul_comm, smul_mul_assoc, mul_one, g.inv_mul]
  refine p.1 _ ⟨f.mem_toFinset.2 ⟨⟨_, p.2, e⟩, _, ⟨_, q, flipGL_involutive _⟩, funext fun i => ?_⟩, (map_ne_zero _).2 z⟩ (congrArg _ e)
  rw [matL_algebraMap, ← det_matL, map_sub, matL_algebraMap]
  simp only [Algebra.algebraMap_eq_smul_one, MonoidHom.pi_apply, SplitPrime.val_unitMat, atL_mat, trace_matL, map_mul, smul_mul_smul_comm, mul_one]

end SteinbergForms
