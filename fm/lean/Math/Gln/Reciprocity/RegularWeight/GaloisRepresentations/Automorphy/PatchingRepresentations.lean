import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryTraceFormula
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicPatching
def NonsphericalPlaces {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (Pi : Cusp k (Fin N)) : Set (Pl k) :=
  {w | ¬ ((Pi.loc w).Sph ∧ (Pi.loc (cP w)).Sph)}
def ConjPlaceUnderCM : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (h : k ≤ k') (w : Pl k'),
  AutomorphicTensorProduct.und h (cP w) = cP (AutomorphicTensorProduct.und h w)
def ConjPlaceUnderTotallyReal : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] (h : k ≤ k') (w : Pl k'),
  AutomorphicTensorProduct.und h (cP w) = AutomorphicTensorProduct.und h w
def RegularAlgebraicRamifiedBaseChange : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η)
  (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic → (∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) →
  ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraic ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
    (P'.loc w).Sph ∧ (AutomorphicTensorProduct.fd C.le w = 1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (AutomorphicTensorProduct.und C.le w) →
      AutomorphicTensorProduct.sat (P'.loc w) = AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w)))
def RegularAlgebraicBaseChangeToCM : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η)
  (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic → (∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) →
  ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraic ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
    (P'.loc w).Sph ∧ (AutomorphicTensorProduct.fd C.le w = 1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (AutomorphicTensorProduct.und C.le w) →
      AutomorphicTensorProduct.sat (P'.loc w) = AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w)))
def GalGr (c : ℕ → ℕ) : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N → Gd k E₀ (c N) p →
  P.IsRegularAlgebraic → SphIn P → ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ NonsphericalPlaces P) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def GaloisMatchingCMSpherical : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic →
  ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
    (P.loc w).Sph → (P.loc (cP w)).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
def GalWTr : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
  (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic → ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
def HhP {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then NormalizedHeckePolynomial N h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem hhP_eq_HP_sat (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : HhP N Pi v.P = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [HhP, dif_pos h, e]
structure QuadraticBaseChangeStep {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
    (Pi : Cusp k (Fin N)) (𝒢 : Set (Ideal Zb)) (R : Finset ℕ) (X : Fld) (k' : Fld) [NumberField k'] [IsCMField k']
    (e : ℤ) (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k) (E' : Fld) (Pi' : Cusp k' (Fin N)) (r' : Rep N (Ol p)) : Prop where
  qs : ∃ T, IsQuadraticStep k R T X e k' m δ η
  le : k ≤ k'
  iq : ImaginaryQuadratic E'
  le' : E' ≤ k'
  bc : ∀ w', (Pi.loc (AutomorphicTensorProduct.und le w')).Sph → (Pi'.loc w').Sph ∧
    (AutomorphicTensorProduct.fd le w' = 1 → SymplecticTransfer.qv w' = SymplecticTransfer.qv (AutomorphicTensorProduct.und le w') →
      AutomorphicTensorProduct.sat (Pi'.loc w') = AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w')))
  rep : AtS ι E' (ovP k' p ∪ NonsphericalPlaces Pi') (fun w => AutomorphicTensorProduct.sat (Pi'.loc w)) r'
  sp : ∀ l ∈ R, l.Prime → ∀ Q ∈ 𝒢, Q.IsMaximal → (l : Zb) ∈ Q → ∀ (w' : Pl k') (v : UnitarySimilitudeShimura.Over k' w'), v.P = Q →
    UnitarySimilitudeShimura.SplitE E' w'
section
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
  {Pi : Cusp k (Fin N)} {𝒢 : Set (Ideal Zb)} {R : Finset ℕ} {X : Fld} {k' : Fld} [NumberField k'] [IsCMField k']
  {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {E' : Fld} {Pi' : Cusp k' (Fin N)} {r' : Rep N (Ol p)}
theorem frob (hL : PlaceSplittingProperties) (hC : ConjPlaceUnderCM) (D : QuadraticBaseChangeStep ι Pi 𝒢 R X k' e m δ η E' Pi' r') {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w')
    (hsp : (Pi.loc (AutomorphicTensorProduct.und D.le w')).Sph) (hsp2 : (Pi.loc (cP (AutomorphicTensorProduct.und D.le w'))).Sph) (hp : (p : Zb) ∉ v'.P) (hE : UnitarySimilitudeShimura.SplitE E' w')
    (hsa : SplitAt v'.P k k') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r' (HhP N Pi v'.P) := by
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k' D.le w' v'
  obtain ⟨hf, hq⟩ := h2 hsa
  obtain ⟨s1, s2⟩ := D.bc w' hsp
  have s3 : (Pi'.loc (cP w')).Sph := (D.bc (cP w') (by rw [hC k k' D.le w']; exact hsp2)).1
  have hnp : w' ∉ ovP k' p ∪ NonsphericalPlaces Pi' := by
    rintro (h | h)
    · exact hp (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
    · exact h ⟨s1, s3⟩
  have h3 := D.rep.2.2 w' v' hnp hE
  have e1 : NormalizedHeckePolynomial N (AutomorphicTensorProduct.und D.le w') (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und D.le w'))) = NormalizedHeckePolynomial N w' (AutomorphicTensorProduct.sat (Pi'.loc w')) := by
    simp only [NormalizedHeckePolynomial]
    rw [s2 hf hq, hq]
  rw [← hu, hhP_eq_HP_sat hL N Pi u, hu, e1]
  exact h3
end
theorem step (hP : QuadraticPatching) (hL : PlaceSplittingProperties) (hC' : ConjPlaceUnderCM) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (N : ℕ) (Pi : Cusp k (Fin N)) (𝒢 : Set (Ideal Zb))
    (hfin : (NonsphericalPlaces Pi).Finite)
    (h𝒢 : ∀ Q ∈ 𝒢, ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph ∧ (Pi.loc (cP w)).Sph ∧ (p : Zb) ∉ Q)
    (hs : ∀ (R : Finset ℕ) (X : Fld), FiniteDimensional ℚ X → GalOver k X →
      ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (e : ℤ) (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k) (E' : Fld)
        (Pi' : Cusp k' (Fin N)) (r' : Rep N (Ol p)), QuadraticBaseChangeStep ι Pi 𝒢 R X k' e m δ η E' Pi' r') :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
      ∀ Q ∈ 𝒢, Q.IsMaximal → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k Q r (HhP N Pi Q) := by
  have hC := hL.2.2.1 k
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  obtain ⟨T₀, hT1, -, hT3⟩ := hC.2.2.2.2 _ hfin
  refine hP k p ι N (HhP N Pi) 𝒢 ?_
  intro B X hX hG
  obtain ⟨k', i1, i2, e, m, δ, η, E', Pi', r', D⟩ := hs (B.image f) X hX hG
  obtain ⟨T, q⟩ := D.qs
  have hGE : Gal k' ≤ Gal E' := IntermediateField.fixingSubgroup_antitone D.le'
  refine ⟨k', i1, r', insert p T₀, D.le, q.idx, q.dis, D.rep.1, D.rep.2.1, ?_, ?_⟩
  · intro Q hQ hOff hDec
    obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' D.le w' v'
    have hsp : (Pi.loc (AutomorphicTensorProduct.und D.le w')).Sph ∧ (Pi.loc (cP (AutomorphicTensorProduct.und D.le w'))).Sph := by
      have h0 := hT3 _ u (by
        rw [hu]
        exact fun l hl hlp => hOff l (Finset.mem_insert_of_mem hl) hlp)
      exact not_not.1 h0
    exact frob hL hC' D v' hsp.1 hsp.2 (hOff p (Finset.mem_insert_self _ _) Fact.out)
      ((hL.2.1 k' E' w' v' D.iq D.le').1 (hDec.trans hGE)) (inf_le_left.trans hDec)
  · intro Q hB hG' hQ
    obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' D.le w' v'
    have h1 := h𝒢 _ hG' _ u hu
    have hsa : SplitAt v'.P k k' :=
      q.at' _ (q.spl _ (Finset.mem_image_of_mem f hB) (hf _ hQ).1 _ hQ (hf _ hQ).2)
    exact ⟨hsa, frob hL hC' D v' h1.1 h1.2.1 h1.2.2 (D.sp _ (Finset.mem_image_of_mem f hB) (hf _ hQ).1 _ hG' hQ (hf _ hQ).2 _ v' rfl) hsa⟩
theorem baseChange_quadratic_spherical (hB : RegularAlgebraicRamifiedBaseChange) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraic) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraic ∧ ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ (AutomorphicTensorProduct.fd h w = 1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (AutomorphicTensorProduct.und h w) →
      AutomorphicTensorProduct.sat (Pi'.loc w) = AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h2⟩ := hB k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h2⟩
end RegularAlgebraicPatching
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryTraceFormula
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicPatching
def GsP {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (Pi : Cusp k (Fin N)) (p : ℕ) (A : Pl k → Prop) : Set (Ideal Zb) :=
  {Q | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q ∧ (Pi.loc w).Sph ∧ (Pi.loc (cP w)).Sph ∧ w ∉ ovP k p ∧ A w}
theorem sph_and_sph_conj_of_mem_GsP (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Pi : Cusp k (Fin N)} {p : ℕ}
    {A : Pl k → Prop} {Q : Ideal Zb} (hQ : Q ∈ GsP Pi p A) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (hv : v.P = Q) :
    (Pi.loc w).Sph ∧ (Pi.loc (cP w)).Sph ∧ (p : Zb) ∉ Q ∧ A w := by
  obtain ⟨w₀, v₀, h0, h1, h1', h2, h3⟩ := hQ
  have e : w = w₀ := (hL.2.2.1 k).2.1 _ _ v v₀ (hv.trans h0.symm)
  subst e
  refine ⟨h1, h1', fun h => h2 ?_, h3⟩
  exact ((hL.2.2.1 k).2.2.2.1 w v₀ p).2 (h0 ▸ h)
theorem cP_injective {k : Fld} [NumberField k] [IsCMField k] : Function.Injective (cP (E := k)) := by
  intro a b h
  apply IsDedekindDomain.HeightOneSpectrum.ext
  have h2 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
  exact Ideal.comap_injective_of_surjective _ (IsCMField.ringOfIntegersComplexConj k).surjective h2
theorem finN (hG : BaseChangeAndInduction.Glob) (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] {N : ℕ} (hN : 0 < N) (Pi : Cusp k (Fin N)) :
    {w : Pl k | ¬ (Pi.loc w).Sph}.Finite := by
  obtain ⟨Q₀, hQ₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨w₀, -, -⟩ := (hL.2.2.1 k).1 Q₀ hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := hG k N Pi w₀ hN
  exact Filter.eventually_cofinite.1 hcof
theorem nonsphericalPlaces_finite (hG : BaseChangeAndInduction.Glob) (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (hN : 0 < N) (Pi : Cusp k (Fin N)) :
    (NonsphericalPlaces Pi).Finite := by
  have h1 := finN hG hL hN Pi
  refine (h1.union (h1.preimage cP_injective.injOn)).subset fun w hw => ?_
  by_cases h : (Pi.loc w).Sph
  · exact Or.inr fun h' => hw ⟨h, h'⟩
  · exact Or.inl h
def GaloisRepExistsWithBound (c : ℕ → ℕ) : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N →
  IsLargeBaseField k E₀ (c N) p → P.IsRegularAlgebraic → SphIn P → ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ NonsphericalPlaces P) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
theorem coreC (h : GalCore) : ∃ c, GaloisRepExistsWithBound c := h
def ClJ (c : ℕ → ℕ) (j : ℕ) : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N → Gd k E₀ (c N) p →
  (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) → 2 * c N + 8 ≤ 2 ^ j * Module.finrank ℚ k → P.IsRegularAlgebraic → SphIn P →
  ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ NonsphericalPlaces P) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
theorem clZero (hL : PlaceSplittingProperties) {c : ℕ → ℕ} (hC : GaloisRepExistsWithBound c) : ClJ c 0 := by
  intro k _ _ p _ ι E₀ N P hN hG hq hd hRA hS
  exact hC k p ι E₀ N P hN (hL.1 k E₀ (c N) p Fact.out hG hq (by simpa using hd)) hRA hS
theorem qs_mono_of_subset {k : Fld} [NumberField k] {R R' T : Finset ℕ} {X : Fld} {e : ℤ} {k' : Fld} [NumberField k'] {m : ℕ} {δ : Qb}
    {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R' T X e k' m δ η) (h : R ⊆ R') : IsQuadraticStep k R T X e k' m δ η :=
  { q with spl := fun l hl => q.spl l (h hl) }
theorem exists_rep_atS_of_regularAlgebraic (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RegularAlgebraicRamifiedBaseChange) (hL : PlaceSplittingProperties) (hG0 : BaseChangeAndInduction.Glob) (hCP : ConjPlaceUnderCM) {c : ℕ → ℕ} {j : ℕ} (IH : ClJ c j)
    {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : ℕ) (Pi : Cusp k (Fin N))
    (hN : 0 < N) (hG : Gd k E₀ (c N) p) (hd : 2 * c N + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k) (hRA : Pi.IsRegularAlgebraic)
    (hS : SphIn Pi) : ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ NonsphericalPlaces Pi) (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r := by
  have hfin := nonsphericalPlaces_finite hG0 hL hN Pi
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨r, h1, h2, h3⟩ := step hP hL hCP ι N Pi (GsP Pi p fun w => UnitarySimilitudeShimura.SplitE E₀ w) hfin
    (fun Q h w v hv => ⟨(sph_and_sph_conj_of_mem_GsP hL h w v hv).1, (sph_and_sph_conj_of_mem_GsP hL h w v hv).2.1, (sph_and_sph_conj_of_mem_GsP hL h w v hv).2.2.1⟩) (by
    intro R X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQ k).1 R T₀ X hX hGX hG.unr
    obtain ⟨hle, Pi', hRA', hbc⟩ := baseChange_quadratic_spherical hB q hN hRA hT1 fun w hw => hT2 w fun h => hw h.1
    have gd : Gd k' E₀ (c N) p := ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩
    have sph : SphIn Pi' := fun w hw =>
      (hbc w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))).1
    obtain ⟨r', hr'⟩ := IH k' p ι E₀ N Pi' hN gd ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩ (by
      rw [q.deg]
      rw [pow_succ] at hd
      linarith) hRA' sph
    refine ⟨k', i1, i2, 1, m, δ, η, E₀, Pi', r', ⟨⟨T₀, q⟩, hle, hG.iq, hG.le.trans hle, hbc, hr', ?_⟩⟩
    intro l hl hlp Q hQ' hmax hlQ w' v hv
    obtain ⟨⟨u, hu⟩, -, h5⟩ := hL.2.2.2 k k' hle w' v
    exact h5.2 E₀ (sph_and_sph_conj_of_mem_GsP hL hQ' _ u (hu.trans hv)).2.2.2)
  refine ⟨r, h1, h2, fun w v hw hE => ?_⟩
  have hsp : (Pi.loc w).Sph ∧ (Pi.loc (cP w)).Sph := not_not.1 fun hn => hw (Or.inr hn)
  have hm : v.P ∈ GsP Pi p fun w => UnitarySimilitudeShimura.SplitE E₀ w := ⟨w, v, rfl, hsp.1, hsp.2, fun h => hw (Or.inl h), hE⟩
  have := h3 _ hm v.max
  rwa [hhP_eq_HP_sat hL N Pi v] at this
theorem galGr_of_galoisRepExistsWithBound (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RegularAlgebraicRamifiedBaseChange) (hL : PlaceSplittingProperties) (hG0 : BaseChangeAndInduction.Glob) (hCP : ConjPlaceUnderCM) {c : ℕ → ℕ} (hC : GaloisRepExistsWithBound c) :
    GalGr c := by
  have hc : ∀ j, ClJ c j := by
    intro j
    induction j with
    | zero => exact clZero hL hC
    | succ j ih =>
      intro k _ _ p _ ι E₀ N P hN hG _ hd hRA hS
      exact exists_rep_atS_of_regularAlgebraic hP hQ hB hL hG0 hCP ih ι E₀ N P hN hG hd hRA hS
  intro k _ _ p _ ι E₀ N P hN hG hRA hS
  have hf : 0 < Module.finrank ℚ k := Module.finrank_pos
  refine exists_rep_atS_of_regularAlgebraic hP hQ hB hL hG0 hCP (hc (2 * c N + 8)) ι E₀ N P hN hG ?_ hRA hS
  have h1 : 2 * c N + 8 < 2 ^ (2 * c N + 8) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * c N + 8) ≤ 2 ^ (2 * c N + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * c N + 8 ≤ 2 ^ (2 * c N + 8 + 1) * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hf
theorem galoisMatchingCMSpherical_of_galGr (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RegularAlgebraicRamifiedBaseChange) (hL : PlaceSplittingProperties) (hG0 : BaseChangeAndInduction.Glob) (hCP : ConjPlaceUnderCM) {c : ℕ → ℕ} (hGG : GalGr c) :
    GaloisMatchingCMSpherical := by
  intro k _ _ p _ ι N Pi hN hRA
  have hfin := nonsphericalPlaces_finite hG0 hL hN Pi
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨R₀, hR₀⟩ := (hQ k).2
  obtain ⟨r, h1, h2, h3⟩ := step hP hL hCP ι N Pi (GsP Pi p fun _ => True) hfin
    (fun Q h w v hv => ⟨(sph_and_sph_conj_of_mem_GsP hL h w v hv).1, (sph_and_sph_conj_of_mem_GsP hL h w v hv).2.1, (sph_and_sph_conj_of_mem_GsP hL h w v hv).2.2.1⟩) (by
    intro R X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (c N + 2)) ∪ T₀ ∪ R) T₀ X
      (by intro x hx; simp [hx]) hX hGX
    obtain ⟨hle, Pi', hRA', hbc⟩ := baseChange_quadratic_spherical hB q hN hRA hT1 fun w hw => hT2 w fun h => hw h.1
    have hm0 : 0 < m := q.pr.1.pos
    have hsq : δ ^ 2 = -(m : Qb) := by
      have := q.sq
      simpa using this
    have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact q.mem)
    have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
    have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (c N) p := by
      refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
      intro l hl hor Q hQ' hlQ
      refine q.spl l ?_ hl Q hQ' hlQ
      rcases hor with h | h
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
        left; left; right; right; omega
      · simp [h]
    have sph : SphIn Pi' := by
      intro w hw
      refine (hbc w ?_).1
      by_contra hn
      obtain ⟨l, hl, hlw⟩ := hT2 _ fun h => hn h.1
      let v : UnitarySimilitudeShimura.Over k' w := Classical.choice ((hL.2.2.1 k').2.2.1 w)
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w v
      have hlv : (l : Zb) ∈ v.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
      have h8 := q.spl l (by simp [hl]) (hT1 l hl) v.P v.max hlv
      have h9 := hL.2.1 k' _ w v iq hE0
      exact h9.2 (h9.1 h8) hw
    obtain ⟨r', hr'⟩ := hGG k' p ι _ N Pi' hN gd hRA' sph
    refine ⟨k', i1, i2, -1, m, δ, η, _, Pi', r', ⟨⟨T₀, ?_⟩, hle, iq, hE0, hbc, hr', ?_⟩⟩
    · exact qs_mono_of_subset q Finset.subset_union_right
    · intro l hl hlp Q hQ' hmax hlQ w' v hv
      exact (hL.2.1 k' _ w' v iq hE0).1 (q.spl l (by simp [hl]) hlp v.P v.max (hv ▸ hlQ)))
  refine ⟨r, h1, h2, fun w v hw hsp hsc => ?_⟩
  have hm : v.P ∈ GsP Pi p fun _ => True := ⟨w, v, rfl, hsp, hsc, hw, trivial⟩
  have := h3 _ hm v.max
  rwa [hhP_eq_HP_sat hL N Pi v] at this
end RegularAlgebraicPatching
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryTraceFormula
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicPatching
def HeckePolynomialUnder {k : Fld} [NumberField k] (N : ℕ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then NormalizedHeckePolynomial N h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem heckePolynomialUnder_eq (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] (N : ℕ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : HeckePolynomialUnder N Pi v.P = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [HeckePolynomialUnder, dif_pos h, e]
def PrimesOverSphericalPlaces {k : Fld} [NumberField k] {N : ℕ} (Pi : Cusp k (Fin N)) (p : ℕ) : Set (Ideal Zb) :=
  {Q | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q ∧ (Pi.loc w).Sph ∧ w ∉ ovP k p}
theorem sph_of_mem_primesOverSphericalPlaces (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] {N : ℕ} {Pi : Cusp k (Fin N)} {p : ℕ}
    {Q : Ideal Zb} (hQ : Q ∈ PrimesOverSphericalPlaces Pi p) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (hv : v.P = Q) :
    (Pi.loc w).Sph ∧ (p : Zb) ∉ Q := by
  obtain ⟨w₀, v₀, h0, h1, h2⟩ := hQ
  have e : w = w₀ := (hL.2.2.1 k).2.1 _ _ v v₀ (hv.trans h0.symm)
  subst e
  refine ⟨h1, fun h => h2 ?_⟩
  exact ((hL.2.2.1 k).2.2.2.1 w v₀ p).2 (h0 ▸ h)
theorem sph_of_over_prime_outside_cover {k : Fld} [NumberField k] {N : ℕ} {Pi : Cusp k (Fin N)} {T : Finset ℕ} {m : ℕ} (hm : m.Prime ∧ m ∉ T)
    (hT : ∀ l ∈ T, l.Prime) (hcov : ∀ w : Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal)
    {v : Pl k} (hmv : (m : 𝓞 k) ∈ v.asIdeal) : (Pi.loc v).Sph := by
  by_contra hv
  obtain ⟨l, hl, hlv⟩ := hcov v hv
  have hlm : l ≠ m := fun h => hm.2 (h ▸ hl)
  have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) hm.1).2 hlm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
  have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
    have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
    rw [← h2]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
theorem frobH_heckePolynomialUnder_of_splitAt (hL : PlaceSplittingProperties) (hCt : ConjPlaceUnderTotallyReal) {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    {Pi : Cusp k (Fin N)} {Pi' : Cusp k' (Fin N)} {r' : Rep N (Ol p)} (le : k ≤ k')
    (bc : ∀ w', (Pi.loc (AutomorphicTensorProduct.und le w')).Sph → (Pi'.loc w').Sph ∧
      (AutomorphicTensorProduct.fd le w' = 1 → SymplecticTransfer.qv w' = SymplecticTransfer.qv (AutomorphicTensorProduct.und le w') →
      AutomorphicTensorProduct.sat (Pi'.loc w') = AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))))
    (rep : ∀ (w : Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → (Pi'.loc w).Sph → (Pi'.loc (cP w)).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P r' (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi'.loc w))))
    {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w') (hsp : (Pi.loc (AutomorphicTensorProduct.und le w')).Sph) (hp : (p : Zb) ∉ v'.P)
    (hsa : SplitAt v'.P k k') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r' (HeckePolynomialUnder N Pi v'.P) := by
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k' le w' v'
  obtain ⟨hf, hq⟩ := h2 hsa
  obtain ⟨s1, s2⟩ := bc w' hsp
  have hnp : w' ∉ ovP k' p := fun h => hp (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
  have s3 : (Pi'.loc (cP w')).Sph := (bc (cP w') (by rw [hCt k k' le w']; exact hsp)).1
  have h3 := rep w' v' hnp s1 s3
  have e1 : NormalizedHeckePolynomial N (AutomorphicTensorProduct.und le w') (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))) = NormalizedHeckePolynomial N w' (AutomorphicTensorProduct.sat (Pi'.loc w')) := by
    simp only [NormalizedHeckePolynomial]
    rw [s2 hf hq, hq]
  rw [← hu, heckePolynomialUnder_eq hL N Pi u, hu, e1]
  exact h3
theorem galWTr_of_galoisMatchingCMSpherical (hP : QuadraticPatching) (hQ : ImaginaryQuadraticSteps) (hB : RegularAlgebraicBaseChangeToCM) (hL : PlaceSplittingProperties) (hG : BaseChangeAndInduction.Glob) (hCt : ConjPlaceUnderTotallyReal) (hW : GaloisMatchingCMSpherical) : GalWTr := by
  intro k _ _ p _ ι N Pi hN hRA
  have hC := hL.2.2.1 k
  obtain ⟨Q₀, hQ₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨w₀, -, -⟩ := hC.1 Q₀ hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := hG k N Pi w₀ hN
  have hfin : {w : Pl k | ¬ (Pi.loc w).Sph}.Finite := Filter.eventually_cofinite.1 hcof
  obtain ⟨T₀, hT1, hT2, hT3⟩ := hC.2.2.2.2 _ hfin
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  obtain ⟨r, h1, h2, h3⟩ := hP k p ι N (HeckePolynomialUnder N Pi) (PrimesOverSphericalPlaces Pi p) (by
    intro B X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q⟩ := hQ k (B.image f) T₀ X hX hGX
    obtain ⟨s, σ, C⟩ := q.cyc
    obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
    obtain ⟨Pi', hRA', hbc⟩ := hB k k' s σ η C N Pi hN hRA
      ⟨v, sph_of_over_prime_outside_cover q.pr hT1 hT2 hmv, x, hx, hne⟩
    obtain ⟨r', g1, g2, g3⟩ := hW k' p ι N Pi' hN hRA'
    refine ⟨k', i1, r', insert p T₀, C.le, q.idx, q.dis, g1, g2, ?_, ?_⟩
    · intro Q hQ' hOff hDec
      obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ'
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
      have hsp : (Pi.loc (AutomorphicTensorProduct.und C.le w')).Sph := by
        by_contra hn
        refine hT3 _ u ?_ hn
        rw [hu]
        exact fun l hl hlp => hOff l (Finset.mem_insert_of_mem hl) hlp
      exact frobH_heckePolynomialUnder_of_splitAt hL hCt C.le hbc g3 v' hsp (hOff p (Finset.mem_insert_self _ _) Fact.out) (inf_le_left.trans hDec)
    · intro Q hB' hG' hQ'
      obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ'
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
      have h4 := sph_of_mem_primesOverSphericalPlaces hL hG' _ u hu
      have hsa : SplitAt v'.P k k' :=
        q.at' _ (q.spl _ (Finset.mem_image_of_mem f hB') (hf _ hQ').1 _ hQ' (hf _ hQ').2)
      exact ⟨hsa, frobH_heckePolynomialUnder_of_splitAt hL hCt C.le hbc g3 v' h4.1 h4.2 hsa⟩)
  refine ⟨r, h1, h2, fun w v hw hsp => ?_⟩
  have := h3 _ ⟨w, v, rfl, hsp, hw⟩ v.max
  rwa [heckePolynomialUnder_eq hL N Pi v] at this
end RegularAlgebraicPatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RegularAlgebraicPatching
open DworkFamily.St
open AdelicSymplecticBasics (Pl)
def TwAbsF : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin N)) (v : Pl k) (y : ℂ), 0 < N →
  (Pi.loc v).Sph → ((Pi.twAbs y).loc v).Sph ∧
    AutomorphicTensorProduct.sat ((Pi.twAbs y).loc v) = (AutomorphicTensorProduct.sat (Pi.loc v)).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-y) * a
def TwistRegularAlgebraic : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : ℤ), 0 < N →
  (∀ τ : k →+* ℂ, (Pi.inf τ).Nodup ∧ ∀ z ∈ Pi.inf τ, ∃ m : ℤ, z + (e : ℂ) / 2 = m + ((N : ℂ) - 1) / 2) →
  (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic
def UnderCc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (c : AbsGaloisRat), AutomorphicRepresentationsGL.IsCx c → ∀ (P : Ideal Zb)
  (w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)), P.under (𝓞 k) = w.asIdeal → (c⁻¹ • P).under (𝓞 k) = (AutomorphyLiftingStatement.conjPlace k w).asIdeal
theorem ext_emb' {k : Fld} (τ : k →+* ℂ) : ∃ j : Qb →+* ℂ, j.comp (algebraMap k Qb) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  refine ⟨(IsAlgClosed.lift : Qb →ₐ[k] ℂ).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift : Qb →ₐ[k] ℂ).commutes x
theorem rep_gen' {k : Fld} {p N : ℕ} [Fact p.Prime] {r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p)} (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r) :
    IsRep k (AutomorphyLiftingStatement.gen r) := by
  refine ⟨fun a ha b hb => ?_, hr.2⟩
  rw [AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, AutomorphyLiftingStatement.gen, hr.1 a ha b hb, map_mul]
theorem cpow_half_int_eq_sqrt_zpow {q : ℝ} (hq : 0 < q) (m : ℤ) : (q : ℂ) ^ ((m : ℂ) / 2) = ((√q : ℝ) : ℂ) ^ m := by
  have e : ((m : ℂ) / 2) = ((((m : ℝ) / 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow hq.le, Real.sqrt_eq_rpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le]
  congr 2
  ring_nf
theorem hp_eq {k : Fld} [NumberField k] (N : ℕ) (e : ℤ) (w : Pl k) (a : Multiset ℂ) (hq : RamanujanSelberg.q w = SymplecticTransfer.qv w) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w (a.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-((e : ℂ) / 2)) * z) = St.heckePoly ((N : ℤ) - 1 - e) w a := by
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, RegularReciprocity.St.heckePoly, Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have hpos : 0 < SymplecticTransfer.qv w := by
    rw [SymplecticTransfer.qv]
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  have h0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hq, ← mul_assoc, ← Complex.cpow_add _ _ h0, ← cpow_half_int_eq_sqrt_zpow hpos]
  congr 3
  push_cast
  ring_nf
theorem q_eq {F : Fld} [NumberField F] (w : Pl F) : RamanujanSelberg.q w = SymplecticTransfer.qv w := rfl
abbrev placeUnderMaximalIdeal (F : Fld) [NumberField F] (P : Ideal Zb) (hP : P.IsMaximal) : Pl F := (WeilDeligneTheory.ptP F inferInstance P hP).v
theorem eq_placeUnderMaximalIdeal {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl F} (hv : v.asIdeal = P.under (𝓞 F)) :
    v = placeUnderMaximalIdeal F P hP := IsDedekindDomain.HeightOneSpectrum.ext hv
theorem down_at (hD : W0.LDown) {F : Fld} [NumberField F] (fd : FiniteDimensional ℚ F) {N : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N))
    (hN : 0 < N) (hU : Pi.Unitary) {φ : RamanujanSelberg.G F N → ℂ}
    (hs : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      W0.sph (⟨fd, ⟨⟨N, Pi⟩, hN, hU⟩⟩ : W0.C F) P ∧ W0.sat (⟨fd, ⟨⟨N, Pi⟩, hN, hU⟩⟩ : W0.C F) P = a)
    {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl F} (hv : v.asIdeal = P.under (𝓞 F)) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) :
    (Pi.loc (placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (placeUnderMaximalIdeal F P hP)) = a := by
  obtain ⟨⟨hP', h1⟩, h2⟩ := hs P v a hP hv ha
  refine ⟨h1, ?_⟩
  have e2 : (if hQ : P.IsMaximal then AutomorphicTensorProduct.sat (Pi.loc (WeilDeligneTheory.ptP F fd P hQ).v) else 0) = a := h2
  rw [dif_pos hP] at e2
  exact e2
theorem galoisRepExistsConjUnramified_of_cm_totallyReal (B : Basic) (hD : W0.LDown) (hT : TwAbsF) (hR : TwistRegularAlgebraic) (hU : UnderCc) (hW : GaloisMatchingCMSpherical) (hWT : GalWTr) : St.GaloisRepExistsConjUnramified := by
  intro p _ F _ ι f e hF hreg hsat
  obtain ⟨π, hn, hs, hi⟩ := hD F f.n f.φ hF f.pos f.cusp
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ := π
  change N = f.n at hn
  obtain ⟨n, pos, φ, cusp⟩ := f
  change N = n at hn
  subst hn
  have hRA : (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic := hR F N Pi e hN fun τ => by
    obtain ⟨j, rfl⟩ := ext_emb' τ
    obtain ⟨l, h1, h2, h3⟩ := hreg (j.comp (algebraMap F Qb))
    have e1 : Pi.inf (j.comp (algebraMap F Qb)) = l := hi j l h1
    rw [e1]
    exact ⟨h2, h3⟩
  have nov : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∉ P → placeUnderMaximalIdeal F P hP ∉ UnitaryTraceFormula.ovP F p := fun P hP hpP h => hpP (by
    have h3 : algebraMap (𝓞 F) Zb (p : 𝓞 F) ∈ P := h
    rwa [map_natCast] at h3)
  have main : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (hP : P.IsMaximal), v.asIdeal = P.under (𝓞 F) →
      RamanujanSelberg.Sat v φ a → ∀ r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p), UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F P r
        (UnitaryTraceFormula.NormalizedHeckePolynomial N (placeUnderMaximalIdeal F P hP) (AutomorphicTensorProduct.sat ((Pi.twAbs ((e : ℂ) / 2)).loc (placeUnderMaximalIdeal F P hP)))) →
      St.UnrAt F P (AutomorphyLiftingStatement.gen r) ∧ St.MatchAt ι e (AutomorphyLiftingStatement.gen r) P v a := by
    intro P v a hP hv ha r hk
    obtain ⟨s1, s2⟩ := down_at hD fd Pi hN hUn hs hP hv ha
    obtain ⟨-, s4⟩ := hT F N Pi _ ((e : ℂ) / 2) hN s1
    have hvw := eq_placeUnderMaximalIdeal hP hv
    subst hvw
    refine ⟨fun g hg => ?_, fun f' hf' => ?_⟩
    · show AutomorphyLiftingStatement.gen r g = 1
      rw [AutomorphyLiftingStatement.gen, hk.1 g hg, map_one]
    · have h2 := congrArg (Polynomial.map ι.symm.toRingHom) (hk.2 f' hf')
      rw [Polynomial.map_map] at h2
      have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
      rw [hid, Polynomial.map_id] at h2
      refine h2.trans ?_
      rw [s4, s2, hp_eq N e _ a (q_eq _)]
  rcases hF with htr | hcm
  · obtain ⟨r, hr, hss, hfr⟩ := hWT F p ι N _ hN hRA
    refine ⟨AutomorphyLiftingStatement.gen r, rep_gen' hr, hss, fun P v a hP hpP hv ha hcc => main P v a hP hv ha r ?_⟩
    exact hfr _ ⟨P, hP, rfl⟩ (nov P hP hpP) (hT F N Pi _ _ hN (down_at hD fd Pi hN hUn hs hP hv ha).1).1
  · obtain ⟨r, hr, hss, hfr⟩ := hW F p ι N _ hN hRA
    obtain ⟨c, hc⟩ := B.cm.1
    have hc2 : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
    refine ⟨AutomorphyLiftingStatement.gen r, rep_gen' hr, hss, fun P v a hP hpP hv ha hcc => main P v a hP hv ha r ?_⟩
    have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb c)
    have hu := hU F c hc P (placeUnderMaximalIdeal F P hP) rfl
    rw [hc2] at hu
    obtain ⟨a', ha'⟩ := hcc c hc (UnitaryLift.cP (placeUnderMaximalIdeal F P hP)) hu.symm
    have t1 := (down_at hD fd Pi hN hUn hs hm hu.symm ha').1
    rw [← eq_placeUnderMaximalIdeal hm hu.symm] at t1
    exact hfr _ ⟨P, hP, rfl⟩ (nov P hP hpP) (hT F N Pi _ _ hN (down_at hD fd Pi hN hUn hs hP hv ha).1).1 (hT F N Pi _ _ hN t1).1
end RegularAlgebraicPatching
end RegularReciprocity
end
end
