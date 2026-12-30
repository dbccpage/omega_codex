import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.Main
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace QuadraticTowerSteps₂
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
structure StepData {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  rc : Pi.IsRegularAlgebraicConjSelfDual
  wt : Pi.Wt a
  rep : IsRep (Gal k) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  fr : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ}
theorem StepData.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a} (S : StepData ι n r T Pi a)
    (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.fr w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem exists_stepData_spherical (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : StepData ι n r T Pi a) (q : IsQuadraticStep k R T X e k' m δ η) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), StepData ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := bcw q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss, ?_⟩, fun w hw => (hbc w hw).1⟩
  intro w v ho
  obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
  obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
  obtain ⟨s2, e2⟩ := hbc w s1
  refine ⟨s2, ?_⟩
  rw [e2]
  exact frob_up h S.rep.1 v u hu (hu ▸ f1)
theorem exists_real_quadratic_step_split {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : StepData ι n r T Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      StepData ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q k k') ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := exists_stepData_spherical hL hT S q
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, fun Q hQ hp => q.at' _ (q.spl p (by simp) Fact.out Q hQ hp), ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
end


theorem StepData.congr {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {k : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a b : (k →+* ℂ) → Fin (n + 1) → ℤ} (S : StepData ι n r T Pi a) (e : ∀ φ, a φ = b φ) :
    StepData ι n r T Pi b := (funext e : a = b) ▸ S

section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ}
theorem comp_incl {k k' k'' : Fld} (h : k ≤ k') (h' : k' ≤ k'') (φ : k'' →+* ℂ) :
    (φ.comp (AutomorphicRepresentationsGL.incl h')).comp (AutomorphicRepresentationsGL.incl h) = φ.comp (AutomorphicRepresentationsGL.incl (h.trans h')) := RingHom.ext fun _ => rfl
theorem start (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}
    (rc : Pi.IsRegularAlgebraicConjSelfDual) (wt : Pi.Wt a) (at' : IsAttachedAlmostEverywhere ι Pi r) (M : ℕ) :
    ∃ (T : Finset ℕ) (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (E₀ : Fld) (Pi' : Cusp k' (Fin (n + 1)))
      (h : k ≤ k'), (∀ l ∈ T, l.Prime) ∧ StepData ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ M p ∧
      SphIn Pi' := by
  have hb := (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pi).and at'.2.2
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have S : StepData ι n r T Pi a := ⟨rc, wt, at'.1, at'.2.1, fun w' v' ho => by
    have := not_not.1 (hT3 w' v' ho)
    exact ⟨this.1, this.2 v'⟩⟩
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY at'.1
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := exists_stepData_spherical hL hT1 S q
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) M p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  exact ⟨T, k', i1, i2, _, Pi', hle, hT1, S', gd, sph⟩
theorem iter (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {M : ℕ} (j : ℕ) : ∀ {k E₀ : Fld} [NumberField k]
    [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}, StepData ι n r T Pi a → Gd k E₀ M p → SphIn Pi →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      StepData ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ M p ∧ SphIn Pi' ∧
      2 ^ (j + 1) * Module.finrank ℚ k ≤ Module.finrank ℚ k' := by
  induction j with
  | zero =>
    intro k E₀ _ _ Pi a S G s
    obtain ⟨k', i1, i2, Pi', h, S', G', s', d, -⟩ := exists_real_quadratic_step_split hL hQF hT S G s
    exact ⟨k', i1, i2, Pi', h, S', G', s', by rw [d]; norm_num⟩
  | succ j ih =>
    intro k E₀ _ _ Pi a S G s
    obtain ⟨k', i1, i2, Pi', h, S', G', s', d⟩ := ih S G s
    obtain ⟨k'', j1, j2, Pi'', h', S'', G'', s'', d', -⟩ := exists_real_quadratic_step_split hL hQF hT S' G' s'
    have e : (fun φ : k'' →+* ℂ => (fun ψ : k' →+* ℂ => a (ψ.comp (AutomorphicRepresentationsGL.incl h))) (φ.comp (AutomorphicRepresentationsGL.incl h'))) =
        fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl (h.trans h'))) := funext fun φ => by simp only [comp_incl]
    refine ⟨k'', j1, j2, Pi'', h.trans h', e ▸ S'', G'', s'', ?_⟩
    rw [d', pow_succ]
    calc 2 ^ (j + 1) * 2 * Module.finrank ℚ k = 2 * (2 ^ (j + 1) * Module.finrank ℚ k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 d
end

section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)}
theorem phaseA (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a}
    (rc : Pi.IsRegularAlgebraicConjSelfDual) (wt : Pi.Wt a) (at' : IsAttachedAlmostEverywhere ι Pi r) (M D : ℕ) :
    ∃ (T : Finset ℕ) (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (Pi' : Cusp K (Fin (n + 1)))
      (h : k ≤ K), (∀ l ∈ T, l.Prime) ∧ StepData ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd K E₀ M p ∧
      SphIn Pi' ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) ∧ D ≤ Module.finrank ℚ K ∧
      ∀ w ∈ ovP K p, ∃ w₁ ∈ ovP K p, w₁ ≠ w ∧ w₁ ≠ cP w := by
  obtain ⟨T, k1, i1, i2, E₀, P1, h1, hT, S1, G1, s1⟩ := start hL hQF rc wt at' M
  obtain ⟨k2, j1, j2, P2, h2, S2, G2, s2, d2⟩ := iter hL hQF hT D S1 G1 s1
  have S2' := S2.congr fun φ => congrArg a (comp_incl h1 h2 φ)
  obtain ⟨k3, l1, l2, P3, h3, S3, G3, s3, d3, rq, spl, σ, hσ, hn⟩ := exists_real_quadratic_step_split hL hQF hT S2' G2 s2
  refine ⟨T, k3, l1, l2, E₀, P3, (h1.trans h2).trans h3, hT, S3.congr fun φ => congrArg a (comp_incl _ h3 φ), G3, s3, rq,
    ?_, fun w hw => ?_⟩
  · have f1 : 0 < Module.finrank ℚ k1 := Module.finrank_pos
    have t1 : D < 2 ^ D := Nat.lt_two_pow_self
    have t2 : 2 ^ D ≤ 2 ^ (D + 1) * Module.finrank ℚ k1 := by
      calc 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (D + 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ f1
    rw [d3]; omega
  · let v := Classical.choice ((hL.2.2.1 k3).2.2.1 w)
    have hp : (p : Zb) ∈ v.P := ((hL.2.2.1 k3).2.2.2.1 w v p).1 hw
    have hs : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 k3 E₀ w v G3.iq G3.le).1 (G3.spl p Fact.out (Or.inr rfl) v.P v.max hp)
    exact third hL h3 G2.le v.max (spl v.P v.max hp) hσ hn hp v rfl hs
end
end QuadraticTowerSteps₂
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace BaseChangePlaces
section base
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}
theorem pt_place {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) : (PolarisedDeformation.pt K v.P v.max).v = w := HeightOneSpectrum.ext v.ov.symm
def overUnderPlace (P : Ideal Zb) (hP : P.IsMaximal) : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
def twistedFrobeniusEigenvalues (π : Cusp K (Fin n)) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map fun α =>
    (SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v : ℂ) ^ (((n : ℂ) - 1) / 2) * α else 0
variable [IsCMField K]
theorem ae_of (hL : UnitaryTraceFormula.PlaceSplittingProperties) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)}
    (h : ∀ᶠ w in cofinite, (π.loc w).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over K w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π.loc w)))) :
    AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (PolarisedDeformation.Sph π) ∧ AutomorphicRepresentationsGL.HasFr K ι (gen r) (twistedFrobeniusEigenvalues π) := by
  obtain ⟨T, -, -, hT⟩ := (hL.2.2.1 K).2.2.2.2 _ (Filter.eventually_cofinite.1 h)
  have key : ∀ P (m : P.IsMaximal), Off T P → (π.loc (PolarisedDeformation.pt K P m).v).Sph ∧
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P r (UnitaryTraceFormula.NormalizedHeckePolynomial n (PolarisedDeformation.pt K P m).v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P m).v))) := fun P m o => by
    have := not_not.1 (hT _ (overUnderPlace P m) o)
    exact ⟨this.1, this.2 (overUnderPlace P m)⟩
  refine ⟨⟨T, fun P m o => ⟨m, (key P m o).1⟩⟩, T, fun P m o => ⟨PolarisedDeformation.ka.unram_gen.2 (key P m o).2.1, fun φ hφ => ?_⟩⟩
  rw [(key P m o).2.2 φ hφ]
  simp only [twistedFrobeniusEigenvalues, m, dite_true, UnitaryTraceFormula.NormalizedHeckePolynomial, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def]

section tz
variable {K' : Fld}
lemma tr_zero' (fd' : FiniteDimensional ℚ K') {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (hn : 0 < n)
    (r : IsRep (Gal K) R) (s : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (PolarisedDeformation.Sph π)) (f : AutomorphicRepresentationsGL.HasFr K ι (gen R) (twistedFrobeniusEigenvalues π))
    {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K} (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η)
    (ht : π.tw η = π) : ∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0 := by
  have cl : IsClopen (Gal K' : Set G) :=
    ⟨Subgroup.isClosed_of_isOpen _ (isOpen_Gal K'), isOpen_Gal K'⟩
  have c0 : ContinuousOn (fun g => (gen R g).val.trace) (Gal K) := continuous_id.matrix_trace.comp_continuousOn r.2
  have c1 : ContinuousOn (fun g => if g ∈ Gal K' then (gen R g).val.trace else 0) (Gal K) :=
    ContinuousOn.if (fun a ha => by
      have := ha.2; rw [show {a | a ∈ Gal K'} = (Gal K' : Set G) from rfl, cl.frontier_eq] at this
      exact absurd this (Set.notMem_empty _)) (c0.mono Set.inter_subset_left) continuousOn_const
  intro g hg hg'
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob PolarisedDeformation.ka.cheb inferInstance c0 c1 (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f s)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fd')) fun P m hP φ hφ => ?_) hg
  · simpa [hg'] using this
  have fr := hP.1.1.2
  have sp : (π.loc (PolarisedDeformation.pt K P m).v).Sph := hP.1.2.2
  by_cases hK : φ⁻¹ ∈ Gal K'
  · simp [hK]
  simp only [hK, if_false]
  have hφK : φ ∉ Gal K' := fun h => hK (inv_mem h)
  have t1 := PolarisedDeformation.ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (fr φ hφ) 1
  simp only [pow_one] at t1
  refine ι.toRingHom.injective (t1.trans ?_)
  rw [map_zero]
  have ef := PolarisedDeformation.ka.eta_frob fd' hχ a m (fun x hx => hP.2 hx.1) hφ
  have st := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob π hn η sp (by rw [ht]; exact sp)
  rw [ht] at st
  have st := st.trans (congrArg (fun c : ℂˣ => Multiset.map (fun x => x * (c : ℂ)) (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P m).v))) ef)
  have z1 : ((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) ≠ 1 := fun e => hφK ((hχ _).1 (inv_eq_one.1 e))
  have hS : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P m).v)).sum = 0 := by
    have := congrArg Multiset.sum st
    rw [Multiset.sum_map_mul_right, Multiset.map_id'] at this
    have z2 : (((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) : ℂ) ≠ 1 := fun e => z1 (Units.ext e)
    by_contra hne
    exact z2 ((mul_eq_left₀ hne).1 this.symm)
  simp only [twistedFrobeniusEigenvalues, m, dite_true, Multiset.map_map, Function.comp_def]
  rw [Multiset.sum_map_mul_left, Multiset.map_id', hS, mul_zero]
lemma no_tw' {b c K₁ X : Fld} {R : Rep n (Ol l)} (h1 : Gal K₁ ≤ Gal c) (h2 : Gal c ≤ Gal b) (h3 : Gal b ≤ Gal K)
    (dis : LinearlyDisjointFromGalois K K₁ X) (hX : ∀ x ∈ Gal K, x ∈ Gal X → (gen R x).val.trace ≠ 0) {s : G} (hs : s ∈ Gal b)
    (hs' : s ∉ Gal c) (t : ∀ g ∈ Gal b, g ∉ Gal c → (gen R g).val.trace = 0) : False := by
  obtain ⟨h, hh, hx⟩ := dis s (h3 hs)
  have hb : h⁻¹ * s ∈ Gal b := mul_mem (inv_mem (h2 (h1 hh))) hs
  have hc : h⁻¹ * s ∉ Gal c := fun e => hs' (by simpa using mul_mem (h1 hh) e)
  exact hX _ (h3 hb) hx (t _ hb hc)
end tz
end base
section baseChangeStatement₂
open PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
theorem exists_cuspidal_baseChange_cyclic {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (st : Step d K K') {π : Cusp K (Fin n)}
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (hn : 0 < n) (u : π.Unitary) (r : IsRep (Gal K) R)
    (s : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ (PolarisedDeformation.Sph π)) (f : AutomorphicRepresentationsGL.HasFr K ι (gen R) (BaseChangePlaces.twistedFrobeniusEigenvalues π))
    (nt : (∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0) → False) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s', σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, -⟩ := BaseChangeAndInduction.Main.bcw K K' d s' σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have F := (BaseChangeAndInduction.Main.desc K K' d s' σ η C hd c1 c2).1 (AutomorphicTensorProduct.cf π hn) A' ua uA wA
  by_cases ht : AutomorphicTensorProduct.twI η {AutomorphicTensorProduct.cf π hn} = {AutomorphicTensorProduct.cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    obtain ⟨χ, hχ, a⟩ := C.eta
    have : Fact d.Prime := ⟨hd⟩
    exact nt (BaseChangePlaces.tr_zero' st.2.1.1.fd hn r s f hχ a ht')
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ht)
    have rk := PolarisedDeformation.ka.rank_eq BaseChangeAndInduction.Main.glob C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), C.le, hn, wA⟩

theorem at_up (hL : UnitaryTraceFormula.PlaceSplittingProperties) {K K' : Fld} [NumberField K] [NumberField K'] [IsCMField K] [IsCMField K'] (h : K ≤ K')
    {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} (hr : IsHom (Gal K) r) {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (hn : 0 < n)
    (w : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn})
    (A : ∀ᶠ u in cofinite, (π.loc u).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial n u (AutomorphicTensorProduct.sat (π.loc u)))) :
    ∀ᶠ x in cofinite, (π'.loc x).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over K' x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K' v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial n x (AutomorphicTensorProduct.sat (π'.loc x))) := by
  filter_upwards [w, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π', BaseChangeAndInduction.eventually_placeUnder (h := h) A] with x e s a
  refine ⟨s, fun v => ?_⟩
  obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 K K' h x v
  have e' : AutomorphicTensorProduct.sat (π'.loc x) = (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und h x))).map (· ^ AutomorphicTensorProduct.fd h x) := by simpa [AutomorphicTensorProduct.satI] using e
  rw [e']
  exact Crystallinity.ResidualFieldFrobenius.frob_up h hr v u hu (hu ▸ a.2 u)
end baseChangeStatement₂
end BaseChangePlaces
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace WeakBaseChangeTower
open PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def AtWeak {K : Fld} [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (r : Rep n (Ol l)) : Prop :=
  ∀ᶠ u in cofinite, (π.loc u).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial n u (AutomorphicTensorProduct.sat (π.loc u)))
theorem step_ne {d : ℕ} {K K' : Fld} (st : Step d K K') : ∃ s ∈ Gal K, s ∉ Gal K' := by
  obtain ⟨-, -, hd, -, ⟨ξ, -, hk, s, hs, e⟩, -⟩ := st
  refine ⟨s, hs, fun m => ?_⟩
  have h1 := (hk s hs).2 m
  rw [e] at h1
  have : Fact d.Prime := ⟨hd⟩
  exact one_ne_zero (ofAdd_eq_one.1 h1)
theorem exists_weakBaseChange_tower (hL : UnitaryTraceFormula.PlaceSplittingProperties) {K K₁ X : Fld} [NumberField K] [IsCMField K] (t : FieldTower₃ K K₁) (hK : Fd K)
    {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} (rep : IsRep (Gal K) r)
    (A : AtWeak ι π r) (dis : LinearlyDisjointFromGalois K K₁ X) (hX : ∀ x ∈ Gal K, x ∈ Gal X → (gen r x).val.trace ≠ 0) :
    ∃ (_ : NumberField K₁) (_ : IsCMField K₁) (h : K ≤ K₁) (π₁ : Cusp K₁ (Fin n)), π₁.Unitary ∧
      AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π₁ hn} ∧ AtWeak ι π₁ r := by
  have lK1 := (ke.fieldTower_isUnramifiedCMField_and_le t hK).2
  have key : ∀ c, FieldTower₃ K c → Gal K₁ ≤ Gal c → ∃ (_ : NumberField c) (_ : IsCMField c) (h : K ≤ c)
      (π₂ : Cusp c (Fin n)), π₂.Unitary ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π₂ hn} ∧ AtWeak ι π₂ r := by
    intro c tc
    induction tc with
    | refl => exact fun _ => ⟨inferInstance, inferInstance, le_rfl, π, u, AutomorphicTensorProduct.isWeakBaseChange_refl _, A⟩
    | @tail b c tb st ih =>
      intro hc
      obtain ⟨d, st⟩ := st
      have hbc : b ≤ c := st.2.2.2.1
      obtain ⟨i, ib, hKb, π₂, u₂, w₂, A₂⟩ := ih (hc.trans (Gal_anti hbc))
      have : FiniteDimensional ℚ c := st.2.1.1.fd
      have : NumberField c := NumberField.mk
      obtain ⟨-, ⟨ic, -⟩⟩ := (PolarisedDeformation.step_cyc st).1
      obtain ⟨s, hs, hs'⟩ := step_ne st
      have sf := BaseChangePlaces.ae_of hL A₂
      obtain ⟨π₃, u₃, h₃, hn₃, w₃⟩ := BaseChangePlaces.exists_cuspidal_baseChange_cyclic st hn u₂ (Crystallinity.ResidualFieldFrobenius.rep_mono rep hKb) sf.1 sf.2 fun tz =>
        BaseChangePlaces.no_tw' hc (Gal_anti hbc) (Gal_anti hKb) dis hX hs hs' tz
      exact ⟨inferInstance, ic, hKb.trans hbc, π₃, u₃, AutomorphicTensorProduct.isWeakBaseChange_trans CyclicBaseChange.Top.inn hKb hbc w₂ w₃,
        BaseChangePlaces.at_up hL hbc (Crystallinity.ResidualFieldFrobenius.rep_mono rep hKb).1 hn w₃ A₂⟩
  exact key K₁ t le_rfl
end WeakBaseChangeTower
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SphericalAscent
section tw
open PolarisedDeformation
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
variable {K K₁ : Fld} [NumberField K] [NumberField K₁] [IsCMField K] [IsCMField K₁]
theorem coh_up (hK : Fd K) (t : FieldTower₃ K K₁) (h : K ≤ K₁) {π : Cusp K (Fin N)} {π' : Cusp K₁ (Fin N)} (u : π.Unitary)
    (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (rc : π.IsRegularAlgebraicConjSelfDual) {a : (K →+* ℂ) → Fin N → ℤ} (wt : π.Wt a) :
    UnitaryTraceFormula.Coh (fun τ => a (τ.comp (AutomorphicRepresentationsGL.incl h))) π' := by
  have U := PolarisedDeformation.IsobaricInputs.up BaseChangeAndInduction.Main.inS N K K₁ π π' hK t u u' bc
  refine ⟨u', ?_, fun τ => ?_⟩
  · obtain ⟨-, hi, e⟩ := U.2.1 ⟨u, inferInstance, rc.2⟩
    exact e
  · obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext K₁ τ
    have e1 : rsC K₁ φ = τ := RingHom.ext fun x => hφ x
    have e3 : π'.inf τ = π.inf (τ.comp (AutomorphicRepresentationsGL.incl h)) := by
      rw [← e1, U.2.2.1 φ]
      rfl
    refine ⟨(wt _).1, ?_⟩
    rw [e3]
    exact (wt _).2
theorem sph_up (hL : UnitaryTraceFormula.PlaceSplittingProperties) (hK : Fd K) (t : FieldTower₃ K K₁) (h : K ≤ K₁) {π : Cusp K (Fin N)} {π' : Cusp K₁ (Fin N)}
    (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (hs : UnitaryTraceFormula.SphIn π) : UnitaryTraceFormula.SphIn π' := by
  have U := PolarisedDeformation.IsobaricInputs.up BaseChangeAndInduction.Main.inS N K K₁ π π' hK t u u' bc
  intro w hw
  let v : UnitarySimilitudeShimura.Over K₁ w := Classical.choice ((hL.2.2.1 K₁).2.2.1 w)
  obtain ⟨⟨u₀, hu⟩, -, hc⟩ := hL.2.2.2 K K₁ h w v
  have s0 := hs _ (hc.1 hw)
  have s1 : PolarisedDeformation.Sph π u₀.P := ⟨u₀.max, by rw [BaseChangePlaces.pt_place u₀]; exact s0⟩
  have s2 := ((U.2.2.2.2.2.2 u₀.P).2.1 s1)
  rw [hu] at s2
  obtain ⟨hP, s⟩ := s2
  rwa [BaseChangePlaces.pt_place v] at s
theorem fixes_iwahori_of_over₂ {π' : Cusp K₁ (Fin N)} (hI : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π' P) (hL : UnitaryTraceFormula.PlaceSplittingProperties) :
    ∀ w ∈ UnitaryTraceFormula.ovP K₁ p, AutomorphicRepresentationsGL.Fixes (π'.loc w) (AutomorphicRepresentationsGL.Iw w N) := by
  intro w hw
  let v : UnitarySimilitudeShimura.Over K₁ w := Classical.choice ((hL.2.2.1 K₁).2.2.1 w)
  obtain ⟨hP, f⟩ := hI v.P v.max (((hL.2.2.1 K₁).2.2.2.1 w v p).1 hw)
  rwa [BaseChangePlaces.pt_place v] at f
end tw
section goodf
open UnitaryTraceFormula
variable {p : ℕ} [Fact p.Prime]
theorem good_of_le_field {K K₁ E₀ : Fld} [NumberField K] [NumberField K₁] [IsCMField K] [IsCMField K₁] (h : K ≤ K₁) {M : ℕ}
    (G : Gd K E₀ M p) : Gd K₁ E₀ M p := ⟨G.iq, G.le.trans h, G.two, TotallyRealFunctoriality.QuadraticStepLifting.unr_up h G.unr, G.spl⟩
theorem good_mono₂ {K E₀ : Fld} [NumberField K] [IsCMField K] {M M' : ℕ} (G : Gd K E₀ M p) (hM : M' ≤ M) :
    Gd K E₀ M' p := ⟨G.iq, G.le, G.two, G.unr, fun l hl hor => G.spl l hl (hor.imp (fun h => by omega) id)⟩
theorem exists_third_place_of_le (hL : PlaceSplittingProperties) {K K₁ : Fld} [NumberField K] [NumberField K₁] [IsCMField K] [IsCMField K₁] (h : K ≤ K₁)
    (ho : ∀ w ∈ ovP K p, ∃ w₁ ∈ ovP K p, w₁ ≠ w ∧ w₁ ≠ cP w) :
    ∀ w ∈ ovP K₁ p, ∃ w₁ ∈ ovP K₁ p, w₁ ≠ w ∧ w₁ ≠ cP w := by
  intro w hw
  let v : UnitarySimilitudeShimura.Over K₁ w := Classical.choice ((hL.2.2.1 K₁).2.2.1 w)
  obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 K K₁ h w v
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 K₁).2.2.2.1 w v p).1 hw
  have hu' : AutomorphicTensorProduct.und h w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 _ u p).2 (hu ▸ hpv)
  obtain ⟨u₁, hu₁, n1, n2⟩ := ho _ hu'
  let v₁ : UnitarySimilitudeShimura.Over K u₁ := Classical.choice ((hL.2.2.1 K).2.2.1 u₁)
  have hp1 : (p : Zb) ∈ v₁.P := ((hL.2.2.1 K).2.2.2.1 u₁ v₁ p).1 hu₁
  have e₁ : AutomorphicTensorProduct.und h (PolarisedDeformation.pt K₁ v₁.P v₁.max).v = u₁ := by
    obtain ⟨⟨u', hu''⟩, -, -⟩ := hL.2.2.2 K K₁ h _ (BaseChangePlaces.overUnderPlace v₁.P v₁.max)
    exact (hL.2.2.1 K).2.1 _ _ u' v₁ hu''
  refine ⟨(PolarisedDeformation.pt K₁ v₁.P v₁.max).v, ((hL.2.2.1 K₁).2.2.2.1 _ (BaseChangePlaces.overUnderPlace v₁.P v₁.max) p).2 hp1,
    fun e => n1 ?_, fun e => n2 ?_⟩
  · rw [← e₁, e]
  · rw [← e₁, e]
    show AutomorphicTensorProduct.und h (AutomorphyLiftingStatement.conjPlace K₁ w) = AutomorphyLiftingStatement.conjPlace K (AutomorphicTensorProduct.und h w)
    rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, ← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, AutomorphicTensorProduct.placeBelow_conjPlace]
theorem isGoodField_of_parts (hL : PlaceSplittingProperties) {K E₀ : Fld} [NumberField K] [IsCMField K] {n M : ℕ} (ι : Ql p ≃+* ℂ) (G : Gd K E₀ M p)
    (hM : n + 1 ≤ M) (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m)
    (deg : 2 * (n + 1) + 8 ≤ Module.finrank ℚ K) (oth : ∀ w ∈ ovP K p, ∃ w₁ ∈ ovP K p, w₁ ≠ w ∧ w₁ ≠ cP w)
    (two : ∀ w ∈ ovP K p, ∃ τ τ', τ ≠ τ' ∧ NonPolarizableAndCovers.OvT ι τ w ∧ NonPolarizableAndCovers.OvT ι τ' w) : NonPolarizableAndCovers.IsGoodField K p ι (n + 1) := by
  have b1 := hL.1 K E₀ (n + 1) p Fact.out (good_mono₂ G hM) rq deg
  have b0 := hL.1 K E₀ n p Fact.out (good_mono₂ G (by omega)) rq (by omega)
  exact ⟨⟨E₀, b1⟩, b0.2.1, b1.2.2, oth, two⟩
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)}
theorem atWeak_of_stepData (hL : PlaceSplittingProperties) {K : Fld} [NumberField K] [IsCMField K] {T : Finset ℕ} (hT : ∀ l ∈ T, l.Prime)
    {Pi : Cusp K (Fin (n + 1))} {a} (S : QuadraticTowerSteps₂.StepData ι n r T Pi a) : WeakBaseChangeTower.AtWeak ι Pi r := by
  filter_upwards [(Crystallinity.ResidualFieldFrobenius.finite_places_over_primes (K := K) hT).compl_mem_cofinite] with w hw
  have off : ∀ v : UnitarySimilitudeShimura.Over K w, Off T v.P := fun v l hl _ m =>
    hw ⟨l, hl, ((hL.2.2.1 K).2.2.2.1 w v l).2 m⟩
  exact ⟨(S.fr w _ (off (Classical.choice ((hL.2.2.1 K).2.2.1 w)))).1, fun v => (S.fr w v (off v)).2⟩
theorem isAttachedAlmostEverywhere_of_atWeak {K K₁ : Fld} [NumberField K] [NumberField K₁] [IsCMField K] [IsCMField K₁] (h : K ≤ K₁)
    (rep : IsRep (Gal K) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) {π₁ : Cusp K₁ (Fin (n + 1))} (A : WeakBaseChangeTower.AtWeak ι π₁ r) :
    NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι π₁ r :=
  ⟨Crystallinity.ResidualFieldFrobenius.rep_mono rep h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p K K₁ (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen rep.1) ss,
    A.mono fun w hw => hw.2⟩
end
end goodf
end SphericalAscent
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SatakeBaseChangeRelation
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
section rel
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k''] {N : ℕ}
def IsSatakeBaseChange (h : k ≤ k') (P : Cusp k (Fin N)) (P' : Cusp k' (Fin N)) : Prop := ∀ w, (P.loc (AutomorphicTensorProduct.und h w)).Sph →
  (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w)
theorem isSatakeBaseChange_trans {h : k ≤ k'} {h' : k' ≤ k''} {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} {P'' : Cusp k'' (Fin N)}
    (R : IsSatakeBaseChange h P P') (R' : IsSatakeBaseChange h' P' P'') : IsSatakeBaseChange (h.trans h') P P'' := by
  intro w s
  rw [AutomorphicTensorProduct.placeUnder_trans h h'] at s ⊢
  obtain ⟨s1, e1⟩ := R _ s
  obtain ⟨s2, e2⟩ := R' w s1
  refine ⟨s2, ?_⟩
  rw [e2, e1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h h']
  exact Multiset.map_congr rfl fun x _ => (pow_mul x _ _).symm
theorem weakBaseChange_of_isSatakeBaseChange {h : k ≤ k'} (hN : 0 < N) {P : Cusp k (Fin N)} {P' : Cusp k' (Fin N)} (hs : ∀ᶠ v in cofinite, (P.loc v).Sph)
    (R : IsSatakeBaseChange h P P') : AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} := by
  have f0 : {v : Pl k | ¬ (P.loc v).Sph}.Finite := Filter.eventually_cofinite.1 hs
  have f1 : {w : Pl k' | ¬ (P.loc (AutomorphicTensorProduct.und h w)).Sph}.Finite := by
    refine (f0.biUnion fun v _ => (BaseChangeAndInduction.ov h v).finite_toSet).subset fun w hw => ?_
    exact Set.mem_biUnion (x := AutomorphicTensorProduct.und h w) hw (Finset.mem_coe.2 (AutomorphicTensorProduct.mem_placesOver₅.2 rfl))
  refine Filter.eventually_cofinite.2 (f1.subset fun w hw => ?_)
  intro s
  apply hw
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
  exact (R w s).2
end rel
variable {p : ℕ} [Fact p.Prime]
structure TwStep {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  rc : Pi.IsRegularAlgebraicConjSelfDual
  wt : Pi.Wt a
  rep : IsRep (Gal k) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  fr : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ}
theorem TwStep.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a} (S : TwStep ι n r T Pi a)
    (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.fr w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem exists_step_isSatakeBaseChange (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : TwStep ι n r T Pi a) (q : IsQuadraticStep k R T X e k' m δ η) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TwStep ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ IsSatakeBaseChange h Pi Pi' := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := bcw q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss, ?_⟩, hbc⟩
  intro w v ho
  obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
  obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
  obtain ⟨s2, e2⟩ := hbc w s1
  refine ⟨s2, ?_⟩
  rw [e2]
  exact frob_up h S.rep.1 v u hu (hu ▸ f1)
theorem exists_real_step_splitAt {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : TwStep ι n r T Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TwStep ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ IsSatakeBaseChange h Pi Pi' ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q k k') ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := exists_step_isSatakeBaseChange hL hT S q
  refine ⟨k', i1, i2, Pi', hle, S', sp, ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, fun Q hQ hp => q.at' _ (q.spl p (by simp) Fact.out Q hQ hp), ?_⟩
  · exact fun w hw => (sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))).1
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
theorem exists_imaginary_step_splitAt (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hCS : ConjugateSelfDualPolarisation) {k : Fld} [NumberField k] [IsCMField k] (P : Cusp k (Fin (n + 1))) a
    (rc : P.IsRegularAlgebraicConjSelfDual) (wt : P.Wt a) (hr : IsAttachedAlmostEverywhere ι P r) :
    ∃ T : Finset ℕ, (∀ l ∈ T, l.Prime) ∧ ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (E₀ : Fld)
      (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'), TwStep ι n r T Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ IsSatakeBaseChange h P Pi' ∧
      Gd k' E₀ (n + 1) p ∧ SphIn Pi' ∧ ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q k k' := by
  have hfin := (hCS k p ι (n + 1) P (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and hr.2.2
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have S : TwStep ι n r T P a := by
    refine ⟨rc, wt, hr.1, hr.2.1, fun w' v' ho => ?_⟩
    have := not_not.1 (hT3 w' v' ho)
    exact ⟨this.1, this.2 v'⟩
  refine ⟨T, hT1, ?_⟩
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY hr.1
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := exists_step_isSatakeBaseChange hL hT1 S q
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (n + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine (sp w' ?_).1
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  exact ⟨k', i1, i2, _, Pi', hle, S', sp, gd, sph, fun Q hQ hp => q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)⟩
end SatakeBaseChangeRelation
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace TowerInvariantIteration
open SatakeBaseChangeRelation (IsSatakeBaseChange TwStep)
variable {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ}
structure TwInv {k : Fld} [NumberField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (P : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {K : Fld} [NumberField K] [IsCMField K] (h : k ≤ K)
    (Pi : Cusp K (Fin (n + 1))) : Prop where
  sv : TwStep ι n r T Pi (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h)))
  rel : IsSatakeBaseChange h P Pi
  sph : SphIn Pi
  sp : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q k K
theorem tw_step {k K K' : Fld} [NumberField k] [NumberField K] [IsCMField K] [NumberField K'] [IsCMField K']
    {P : Cusp k (Fin (n + 1))} {a} {h : k ≤ K} {Pi : Cusp K (Fin (n + 1))} (W : TwInv ι n r T P a h Pi) {h' : K ≤ K'}
    {Pi' : Cusp K' (Fin (n + 1))} (S' : TwStep ι n r T Pi' (fun φ => a ((φ.comp (AutomorphicRepresentationsGL.incl h')).comp (AutomorphicRepresentationsGL.incl h))))
    (R' : IsSatakeBaseChange h' Pi Pi') (s' : SphIn Pi') (sp' : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q K K') :
    TwInv ι n r T P a (h.trans h') Pi' :=
  ⟨S', SatakeBaseChangeRelation.isSatakeBaseChange_trans W.rel R', s', fun Q hQ hp g hg => sp' Q hQ hp ⟨hg.1, W.sp Q hQ hp hg⟩⟩
theorem loop (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k : Fld} [NumberField k] {P : Cusp k (Fin (n + 1))} {a}
    {E₀ : Fld} (j : ℕ) : ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (Pi : Cusp K (Fin (n + 1))),
    TwInv ι n r T P a h Pi → Gd K E₀ (n + 1) p → 2 * (n + 1) + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ K →
    ∃ (K₀ K₂ : Fld) (_ : NumberField K₀) (_ : NumberField K₂) (_ : IsCMField K₂) (h₂ : k ≤ K₂) (Pi₂ : Cusp K₂ (Fin (n + 1))),
      TwInv ι n r T P a h₂ Pi₂ ∧ Gd K₂ E₀ (n + 1) p ∧ E₀ ≤ K₀ ∧ K₀ ≤ K₂ ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K₂ ∧ x ^ 2 = m) ∧ 2 * (n + 1) + 8 ≤ Module.finrank ℚ K₂ ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → SplitAt Q K₀ K₂) ∧ ∃ σ ∈ Gal K₀, σ ∉ Gal K₂ := by
  induction j with
  | zero =>
    intro K _ _ h Pi W hG hd
    obtain ⟨K', i1, i2, Pi', h', S', R', G', s', dg, rq, sa, σ, hσ, nσ⟩ := SatakeBaseChangeRelation.exists_real_step_splitAt hL hQF hT W.sv hG W.sph
    refine ⟨K, K', inferInstance, i1, i2, h.trans h', Pi', tw_step W S' R' s' sa, G', hG.le, h', rq, ?_, sa, σ, hσ, nσ⟩
    rw [dg]
    simpa using hd
  | succ j ih =>
    intro K _ _ h Pi W hG hd
    obtain ⟨K', i1, i2, Pi', h', S', R', G', s', dg, -, sa, -⟩ := SatakeBaseChangeRelation.exists_real_step_splitAt hL hQF hT W.sv hG W.sph
    refine ih K' (h.trans h') Pi' (tw_step W S' R' s' sa) G' ?_
    rw [dg]
    calc _ ≤ _ := hd
      _ = _ := by ring
end TowerInvariantIteration
end NonPolarizableAndCovers
end
end
