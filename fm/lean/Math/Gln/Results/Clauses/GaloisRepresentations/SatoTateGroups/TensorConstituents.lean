import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.JordanDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean

set_option autoImplicit false

open Matrix FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.Name

namespace Parts

theorem unitary {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] {d : ℕ} (T : C →* Matrix (Fin d) (Fin d) ℂ)
    (cont : Continuous T) : ∃ t : C →ₜ* Lift.U d, ∀ c, (t c).val.charpoly = (T c).charpoly := by
  have c' : Continuous T.toHomUnits := Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩
  have : CompactSpace T.toHomUnits.range := isCompact_iff_compactSpace.1 (isCompact_range c')
  obtain ⟨p, hp, e⟩ := SatoTateMaximalCompact.Unitary.exists_unitary (SatoTateMaximalCompact.st_compact SatoTateMaximalCompact.zariskiClosureProperties_holds) T.toHomUnits.range
  exact ⟨⟨p.comp T.toHomUnits.rangeRestrict, hp.comp (c'.subtype_mk _)⟩, fun c => e _⟩

theorem irreducible {G E : Type} [Group G] [Field E] (s : E ≃+* ℂ) {d : ℕ} (τ : G →* GL (Fin (d + 1)) E)
    (h : Submodule.span ℂ (Set.range fun g => (τ g).val.map s.toRingHom) = ⊤) : MainClauses.ArithmeticGeometry.IsIrreducible τ := by
  refine ⟨d.succ_pos, fun W st => or_iff_not_imp_left.2 fun ne => top_unique fun w _ => ?_⟩
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  have back (M : Matrix (Fin (d + 1)) (Fin (d + 1)) E) : (M.map s.toRingHom).map s.symm = M := Matrix.ext fun _ _ => s.symm_apply_apply _
  have all (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : M.map s.symm *ᵥ v ∈ W := by
    refine Submodule.span_induction (p := fun M _ => M.map s.symm *ᵥ v ∈ W) ?_ ?_ (fun M N _ _ a b => ?_) (fun c M _ a => ?_) (h.ge (Submodule.mem_top (x := M)))
    · rintro _ ⟨g, rfl⟩
      rw [back]
      exact st g v hv
    · rw [Matrix.map_zero _ (map_zero _), zero_mulVec]
      exact W.zero_mem
    · rw [Matrix.map_add _ (map_add _), add_mulVec]
      exact W.add_mem a b
    · rw [show (c • M).map s.symm = s.symm c • M.map s.symm from Matrix.ext fun _ _ => map_mul s.symm _ _, smul_mulVec]
      exact W.smul_mem _ a
  have := all ((vecMulVec w (Pi.single i (v i)⁻¹)).map s.toRingHom)
  rw [back] at this
  have e : vecMulVec w (Pi.single i (v i)⁻¹) *ᵥ v = w := by
    rw [vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hi]
    simp
  exact e ▸ this

theorem mult : SatoTateMaximalCompact.IsMult fun α : ℂ => α / ‖α‖ :=
  ⟨by simp, fun α _ β _ => by
    show α * β / (‖α * β‖ : ℝ) = α / ‖α‖ * (β / ‖β‖)
    rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm]⟩

theorem units {A : Type} [Monoid A] [TopologicalSpace A] (_ : ContinuousMul A) (K : Subgroup Aˣ) : IsTopologicalGroup K := inferInstance

theorem matrices {n : ℕ} (K : Subgroup (GL (Fin n) ℂ)) : IsTopologicalGroup K :=
  have : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing
  units Matrix.topologicalRing.toIsTopologicalSemiring.toContinuousMul K

theorem charpoly_conj {H E : Type} [Group H] [CommRing E] {d : ℕ} (T : H →* Matrix (Fin d) (Fin d) E) (g x : H) : (T (g * x * g⁻¹)).charpoly = (T x).charpoly := by
  rw [map_mul, charpoly_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem roots {n d : ℕ} {H : Subgroup (GL (Fin n) ℂ)} {T : H →* Matrix (Fin d) (Fin d) ℂ} (reg : SatoTateMaximalCompact.IsReg T) (m g x : H) {M : Matrix (Fin n) (Fin n) ℂ}
    {g' x' : GL (Fin n) ℂ} (h : IsUnitaryPart M (g' * x' * g'⁻¹).val) (hm : m.val.val = M) (hg : g.val = g') (hx : x.val = x') :
    (T x).charpoly.roots = (T m).charpoly.roots.map fun α : ℂ => α / ‖α‖ := by
  subst hm hg hx
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, SatoTateMaximalCompact.isUnitaryPart_iff] at h
  rw [← charpoly_conj T g x]
  exact SatoTateMaximalCompact.Unitary.roots_part SatoTateMaximalCompact.st_part ((SatoTateMaximalCompact.st_jordan SatoTateMaximalCompact.zariskiClosureProperties_holds SatoTateMaximalCompact.st_part).map T m (g * x * g⁻¹) reg mult h)

theorem coordinates_some {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) : coordinates M t ∘ some = fun p => M p.1 p.2 := funext fun ⟨_, _⟩ => rfl

end Parts

theorem s_parts : St_flag → St_parts := by
  intro flag k _ n ℓ _ σ R geo K sub cpt a b
  obtain ⟨P, hP⟩ : ∃ P : AbsGaloisGroupOf k →* GL (Fin n) ℂ, ∀ g, P g = GeneralLinearGroup.map σ.toRingHom (R g) :=
    ⟨(GeneralLinearGroup.map σ.toRingHom).comp R, fun _ => rfl⟩
  have hP' (g) : (P g).val = (R g).val.map σ.toRingHom := by
    rw [hP]
    rfl
  obtain ⟨H, hH⟩ := SatoTateMaximalCompact.ZariskiClosure.group P.range
  have alg : SatoTateMaximalCompact.IsAlg H := (SatoTateMaximalCompact.zariskiClosure_subset_of_subset hH.le).trans hH.ge
  have inH (g) (hg : g ∈ algebraicGroup σ.toRingHom R) : g ∈ H := hH.ge fun f hf => by
    have := hg (f.rename some) fun x => by
      rw [MvPolynomial.eval_rename, Parts.coordinates_some, ← hP']
      exact hf (P x) ⟨x, rfl⟩
    rwa [MvPolynomial.eval_rename, Parts.coordinates_some] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : AbsGaloisGroupOf k →* H, ∀ g, (Q g).val = P g := ⟨P.codRestrict H fun g => hH.ge (SatoTateMaximalCompact.subset_zariskiClosureGL _ ⟨g, rfl⟩), fun _ => rfl⟩
  let j : K →* H := Subgroup.inclusion fun x hx => inH x (sub hx)
  obtain ⟨s, d, T, hT, sumT⟩ := flag n H alg a b
  choose f hf e using fun i => (hT i).1
  obtain ⟨S, hS'⟩ : ∃ S : ∀ i, AdicGaloisHom k ℓ (d i + 1), ∀ i g p q, (S i g).val p q = σ.symm (T i (Q g) p q) :=
    ⟨fun i => (GeneralLinearGroup.map σ.symm.toRingHom).comp ((T i).toHomUnits.comp Q), fun _ _ _ _ => rfl⟩
  have hS (i g) : (S i g).val.map σ.toRingHom = T i (Q g) := Matrix.ext fun p q => (congrArg σ (hS' i g p q)).trans (σ.apply_symm_apply _)
  have : IsTopologicalGroup K := Parts.matrices K
  have : CompactSpace K := isCompact_iff_compactSpace.1 cpt
  have cont (i) : Continuous ((T i).comp j) := continuous_matrix fun p q =>
    ((SatoTateMaximalCompact.ZariskiClosure.continuous _ (hf i p q)).comp continuous_subtype_val).congr fun x => (e i p q (j x)).symm
  choose t ht using fun i => Parts.unitary _ (cont i)
  refine ⟨s, fun i => d i + 1, S, t, fun i => ⟨FunctorialOperations.Galois.geometric_of_coefficient fun p q => ?_, Parts.irreducible σ _ (top_unique ?_), ?_⟩, fun x => ?_⟩
  · have : (fun g => (S i g).val p q) = fun g => σ.symm (f i p q (GeneralLinearGroup.map σ.toRingHom (R g))) :=
      funext fun g => by rw [hS', e, hQ, hP]
    rw [this]
    exact FunctorialOperations.Galois.coefficient_reg σ geo (hf i p q)
  · have e' (h : H) : T i h = Matrix.of fun p q => f i p q h := Matrix.ext fun p q => e i p q h
    rw [← (hT i).2, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    rw [e']
    refine Submodule.span_mono ?_ (SatoTateMaximalCompact.ZariskiClosure.span (P.range : Set _) (fun g => Matrix.of fun p q => f i p q g) (hf i) h (hH.le h.2))
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (hS i g).trans ((e' (Q g)).trans (by rw [hQ]))⟩
  · rintro φ x ⟨g, hg, h⟩
    have := Parts.roots (hT i).1 (Q φ) ⟨g, inH g hg⟩ (j x) h (by rw [hQ, hP']) rfl rfl
    rw [← hS, charpoly_map] at this
    exact (congrArg Polynomial.roots (ht i x)).trans this
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sumT (j x))
    rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, ht]
    rfl

end MainClauses.ArithmeticGeometry.Name
