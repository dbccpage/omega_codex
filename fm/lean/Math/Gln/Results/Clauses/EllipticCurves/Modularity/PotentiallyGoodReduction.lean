import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.PotentiallyGood
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.IntegralJInvariant
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

theorem monodromy_eq_zero {k N : CharactersWithLocalConditions.Fld} [NumberField k] [FiniteDimensional ℚ N] {ℓ r : ℕ} [Fact ℓ.Prime] {T : PureGeometricRepresentations.Rep k ℓ r} {v : HeightOneSpectrum (𝓞 k)}
    {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) r} (hV : WeilDeligneTheory.IsAttachedWeilDeligne k (WeilDeligneTheory.ptV k v).P (matrixOf T) V)
    (one : ∀ g : Gal(CharactersWithLocalConditions.Qb/k), g.restrictScalars ℚ ∈ CharactersWithLocalConditions.Ine (WeilDeligneTheory.ptV k v).P ⊓ CharactersWithLocalConditions.Gal N → T g = 1) : V.N = 0 := by
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal N) := Subgroup.quotient_finite_of_isOpen _ N.fixingSubgroup_isOpen
  refine AutomorphicRepresentationsGL.Wf.N0_of (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) hV) (CharactersWithLocalConditions.Gal N).index.factorial_ne_zero fun s mem => ?_
  obtain ⟨g, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) mem.2
  have pow (t : ℕ) : (g ^ t).restrictScalars ℚ = g.restrictScalars ℚ ^ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [_root_.pow_succ, _root_.pow_succ, ← ih]
      rfl
  rw [ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, ← Units.val_pow_eq_pow_val, ← map_pow, one, Units.val_one]
  rw [pow]
  exact ⟨pow_mem mem.1 _, Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite _ fun _ => Nat.dvd_factorial⟩

theorem st_away : St_away := by
  intro k _ W _
  refine ⟨fun e α h v => ?_, fun ℓ prime σ H v cont away => ⟨exists_isWeilDeligne_of_ne_residueChar cont fun eq =>
    away ((FontaineMazurTheory.Automorphy.Completion.natCast_mem_iff v ℓ).2 (dvd_of_eq eq)), ?_⟩⟩
  · have int : IsIntegral ℤ W.j := (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 (W.map_j e ▸ h.isIntegral_j :)
    have eq : W.c₄ ^ 3 / W.Δ = W.j := by rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, W.coe_Δ', div_eq_inv_mul]
    exact (congrArg _ eq).trans_le (v.valuation_le_one (K := k) ⟨W.j, int⟩)
  rintro R ⟨e, ρ, tate, eq⟩ hj ⟨L, hL⟩ same V V' hV hV'
  have max := (WeilDeligneTheory.ptV k v).max
  have ov : (WeilDeligneTheory.ptV k v).P.under (𝓞 k) = v.asIdeal := (WeilDeligneTheory.ptV k v).ov
  have ne := (W.map (algebraMap k CharactersWithLocalConditions.Qb)).isUnit_Δ.ne_zero
  obtain ⟨N, fin, gal, good⟩ := TotallyRealModularity.potentiallyGoodReduction_holds k (W.map (algebraMap k CharactersWithLocalConditions.Qb)) _
    ⟨inferInstance, W.a₁.2, W.a₂.2, W.a₃.2, W.a₄.2, W.a₆.2, ne⟩ max (TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj ov)
  obtain ⟨a, ha⟩ := good N gal.1 fin inf_le_right
  have unr := (EllipticTateModule.L.tateModuleGoodReduction₂ ℓ N _ e ρ _ a ⟨fin, gal.1 W.a₁.2, gal.1 W.a₂.2, gal.1 W.a₃.2, gal.1 W.a₄.2, gal.1 W.a₆.2, ne⟩
    ⟨tate.1, fun g hg => tate.2 g (IntermediateField.fixingSubgroup_le gal.1 hg)⟩ max ha fun mem =>
      away (ov ▸ Ideal.mem_comap.2 (by rwa [map_natCast]))).1
  have one (g : Gal(CharactersWithLocalConditions.Qb/k)) (mem : g.restrictScalars ℚ ∈ CharactersWithLocalConditions.Ine (WeilDeligneTheory.ptV k v).P ⊓ CharactersWithLocalConditions.Gal N) : H g = 1 :=
    Units.ext (by rw [eq, unr _ mem]; simp)
  have zero := monodromy_eq_zero hV one
  have zero' := monodromy_eq_zero hV' fun g mem => Units.ext (by rw [hL, one g mem, ← map_one H, ← hL, map_one, map_one])
  refine TotallyRealModularity.TateModuleCompatibility.par_eq2 (TotallyRealModularity.TateModuleCompatibility.character_eq_of_trace_eq fun w => ?_) (iff_of_true ?_ ?_)
  · exact (AddMonoidHom.map_trace σ.toRingHom (V.ρ w)).symm.trans (.trans (congrArg σ.toRingHom
      ((ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) hV) w).symm.trans
        ((PureGeometricRepresentations.trace_matrixOf (fun g => PureGeometricRepresentations.trace_eq (same g).symm) _).trans
          (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) hV') w)))) (AddMonoidHom.map_trace σ.toRingHom (V'.ρ w)))
  · exact (congrArg σ.toRingHom.mapMatrix zero).trans (map_zero _)
  · exact (congrArg σ.toRingHom.mapMatrix zero').trans (map_zero _)

end MainClauses.ArithmeticGeometry.Elliptic
