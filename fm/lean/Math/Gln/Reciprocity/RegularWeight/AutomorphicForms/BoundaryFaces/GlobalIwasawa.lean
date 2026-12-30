import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.BlockIwasawa
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace GlobalIwasawaStatement
def GlobalIwasawaDecomposition : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (g : GLa F (a + b)), ∃ h : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a, (h.1)⁻¹ * g ∈ (hyperspecialAwayLevel p (a + b) S).K
end GlobalIwasawaStatement
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GlobalIwasawaProof
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin n) (Fv E w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin n) (Fv E w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem fin_ent (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : {u : Pl E | ¬ ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1}.Finite := by
  refine (Filter.eventually_cofinite.1 a.2).subset fun u hu => ?_
  intro h; apply hu
  rw [ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h
theorem bad_fin (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : {w : Pl E | localComponentGL w g ∉ SymplecticTransfer.IntegralGLSubgroup w (Fin n)}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (fin_ent (g.val i j)).union (fin_ent ((g⁻¹).val i j))).subset ?_
  intro w hw
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  by_contra hc
  push Not at hc
  apply hw
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (hc i j).1, fun i j => ?_⟩
  rw [← map_inv]; exact (hc i j).2
theorem loc_par (w : Pl E) (a : ℕ) {x : GL (Fin n) (Fv E w)} (hx : x ∈ AutomorphicCohomology.parJ (Fv E w) n a) :
    localToAdelicGL w x ∈ AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) n a := by
  have key : ∀ M : Matrix (Fin n) (Fin n) (Fv E w), M.BlockTriangular (fun x : Fin n => decide (a ≤ x.val)) →
      (AutomorphicRepresentationsGL.jM w M).BlockTriangular (fun x : Fin n => decide (a ≤ x.val)) := by
    intro M hM i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
    change AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w ((1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) (M i j)) = AutomorphicRepresentationsGL.ev u 0
    by_cases h : u = w
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, hM hij, map_zero]
    · rw [AutomorphicRepresentationsGL.ev_update_ne h, Matrix.one_apply_ne hne]
  exact ⟨key _ hx.1, by rw [← map_inv]; exact key _ hx.2⟩
theorem globalIwasawaDecomposition_holds : GlobalIwasawaStatement.GlobalIwasawaDecomposition := by
  intro F _ _ p _ a b S g
  suffices H : ∀ (B : Finset (Pl F)) (g : GLa F (a + b)), {w | localComponentGL w g ∉ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))} ⊆ B →
      ∃ h : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a, (h.1)⁻¹ * g ∈ (hyperspecialAwayLevel p (a + b) S).K from
    H (bad_fin g).toFinset g (by simp)
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro g hg
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, inv_one, one_mul]
    show g ∈ prodGL (fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
    have hw : localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)) := by
      by_contra h; exact absurd (hg h) (Finset.notMem_empty w)
    show localComponentGL w g ∈ (if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))
    split_ifs
    · exact Subgroup.mem_top _
    · exact hw
  | insert w B hw ih =>
    intro g hg
    obtain ⟨x, hk⟩ := ParabolicIwasawa.exists_blockParabolic_iwasawa (a + b) a (localComponentGL w g)
    have hsub : {u | localComponentGL u ((localToAdelicGL w x.1)⁻¹ * g) ∉ SymplecticTransfer.IntegralGLSubgroup u (Fin (a + b))} ⊆ (B : Set (Pl F)) := by
      intro u hu
      by_cases huw : u = w
      · subst huw; exfalso; apply hu; rw [map_mul, map_inv, cmp_loc]; exact hk
      · have hu' : localComponentGL u g ∉ SymplecticTransfer.IntegralGLSubgroup u (Fin (a + b)) := by
          simpa [map_mul, map_inv, cmp_loc_ne huw] using hu
        have := hg hu'
        simpa [huw] using this
    obtain ⟨h', hh'⟩ := ih _ hsub
    refine ⟨⟨localToAdelicGL w x.1, loc_par w a x.2⟩ * h', ?_⟩
    simpa [mul_inv_rev, mul_assoc] using hh'
end GlobalIwasawaProof
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace AnnihilationModPrimePower
theorem kills_mono {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {I J : Ideal T} (h : I ≤ J)
    (hJ : Kills J M) : Kills I M :=
  fun t ht x => hJ t (h ht) x
theorem kills_eq {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N]
    [Module S N] {L : Level S 𝒢} (a : L.Act T) (ρ : Representation S Γ N) {ι ι' : Γ →* 𝒢} (h : ι = ι') (I : Ideal T)
    (n : ℕ) (hk : Kills I (AutomorphicCohomology.coefficientCohomology a ρ ι n)) : Kills I (AutomorphicCohomology.coefficientCohomology a ρ ι' n) := by
  subst h; exact hk
def compAct {S T T' 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group 𝒢]
    {L : Level S 𝒢} (b : L.Act T') (f : T →ₐ[S] T') : L.Act T :=
  ⟨fun t => b.op (f t), fun t => b.mem _, fun s t => by rw [map_add]; exact b.add _ _,
    fun s t => by rw [map_mul]; exact b.mul _ _, fun s => by rw [AlgHom.commutes]; exact b.alg s⟩
theorem kills_comp {S T T' 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group 𝒢]
    [Group Γ] [AddCommGroup N] [Module S N] {L : Level S 𝒢} (b : L.Act T') (f : T →ₐ[S] T') (ρ : Representation S Γ N)
    (ι : Γ →* 𝒢) (n : ℕ) (J : Ideal T') (hk : Kills J (AutomorphicCohomology.coefficientCohomology b ρ ι n)) :
    Kills (J.comap f) (AutomorphicCohomology.coefficientCohomology (compAct b f) ρ ι n) := by
  obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds S T T' 𝒢 Γ N L (compAct b f) b ρ ι n
  intro t ht x
  apply e.injective
  rw [he t (f t) (by show b.op (f t) - b.op (f t) ∈ _; rw [sub_self]; exact zero_mem _) x, hk _ ht, map_zero]
theorem coh_zero {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (h : ∀ v : M.V, v = 0) (n : ℕ)
    (x : groupCohomology M n) : x = 0 := by
  induction x using groupCohomology_induction_on with
  | h y =>
    have hy : y = 0 := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M n)).1 inferInstance
      rw [map_zero]; funext g; exact h _
    rw [hy, map_zero]
theorem kills_triv {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N]
    [Module S N] [Subsingleton N] {L : Level S 𝒢} (a : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (I : Ideal T)
    (n : ℕ) : Kills I (AutomorphicCohomology.coefficientCohomology a ρ ι n) := fun t _ x =>
  coh_zero _ (fun v => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => Subsingleton.elim _ _) n _
theorem subsingleton_integersMod_zero (p : ℕ) [Fact p.Prime] : Subsingleton (Ok p 0) := by
  rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
theorem pow_zmod (p k : ℕ) : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
variable (p : ℕ) [Fact p.Prime] (k : ℕ)
theorem prime_pow_smul_eq_zero (x : Ok p k) : ((p ^ k : ℕ) : Ol p) • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
theorem natCast_mod_pow_smul (m : ℕ) (x : Ok p k) : ((m % p ^ k : ℕ) : Ol p) • x = (m : Ol p) • x := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ k)]
  rw [Nat.cast_add, add_smul, Nat.cast_mul, mul_comm, mul_smul, prime_pow_smul_eq_zero, smul_zero, add_zero]
theorem via_zmod_val_Ok : Via (fun z : ZMod (p ^ k) => (z.val : Ol p)) (Ok p k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩
  · show ((ZMod.val (1 : ZMod (p ^ k)) : ℕ) : Ol p) • x = x
    rw [ZMod.val_one_eq_one_mod, natCast_mod_pow_smul, Nat.cast_one, one_smul]
  · show ((ZMod.val (a + b) : ℕ) : Ol p) • x = _
    rw [ZMod.val_add, natCast_mod_pow_smul, Nat.cast_add, add_smul]
  · show ((ZMod.val (a * b) : ℕ) : Ol p) • x = _
    rw [ZMod.val_mul, natCast_mod_pow_smul, Nat.cast_mul, mul_smul]
end AnnihilationModPrimePower
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa)
noncomputable section
namespace WeightedShifting
namespace ParabolicAnnihilation
theorem parKillG_of (hGl : GlobalIwasawaStatement.GlobalIwasawaDecomposition) (hFace : FaceKill) (hPD : DeepLevelUnipotentCoordinateHom) (hSat : GlobalSatakeParabolic) : ParKillG := by
  intro F _ _ p _ a b S m σ A A₁ A₂ k q I₁ I₂ ha hb hS hp hm hA hA₁ hA₂ h₁ h₂
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · haveI := AnnihilationModPrimePower.subsingleton_integersMod_zero p
    exact AnnihilationModPrimePower.kills_triv _ _ _ _ _
  let B := ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p a S).K) (K₂ := (hyperspecialAwayLevel p b S).K) A₁ A₂
  have g₁ : ∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1)
      (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal := fun x => by
    have h1 := ProductHeckeAction.prodAct_inl (K₁ := (hyperspecialAwayLevel p a S).K) (K₂ := (hyperspecialAwayLevel p b S).K) A₁ A₂ (X x)
    have h2 := ProductHeckeAlgebra.il_mem_prod_ideal (hyperspecialAwayLevel p a S).K (hyperspecialAwayLevel p b S).K (hA₁ x)
    rw [rename_X] at h1
    convert add_mem h1 h2 using 1
    rw [map_sub]; simp only [ProductHeckeAlgebra.monoidAlgebraInl_apply]; abel
  have g₂ : ∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1)
      (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal := fun x => by
    have h1 := ProductHeckeAction.prodAct_inr (K₁ := (hyperspecialAwayLevel p a S).K) (K₂ := (hyperspecialAwayLevel p b S).K) A₁ A₂ (X x)
    have h2 := ProductHeckeAlgebra.ir_mem_prod_ideal (hyperspecialAwayLevel p a S).K (hyperspecialAwayLevel p b S).K (hA₂ x)
    rw [rename_X] at h1
    convert add_mem h1 h2 using 1
    rw [map_sub]; simp only [ProductHeckeAlgebra.ir_eq_mapDomain_inr]; abel
  obtain ⟨hK, o, ho₁, ho₂⟩ := hSat F p a b S A B (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) hp (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ a b) hA g₁ g₂
  obtain ⟨R, ιP, π, y, -, hιP, -, hy, hPD'⟩ :=
    hPD F p a b k S m σ (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) ha hb hk hS hp hm (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ a b)
  let J : Ideal (LeviHeckeRing p a b S) := I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)
  have key : ∀ K' : Subgroup (GLa F a × GLa F b), K' = (hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K →
      ∃ aM : (Level.triv (Ol p) K').Act (HeckeRingGLAwayS p (a + b) S),
        (∀ t, aM.op t - MonoidAlgebra.mapDomain (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) (o t) ∈ (Level.triv (Ol p) K').ideal) ∧
        ∀ i ≤ q, Kills ((J ^ (2 * q + 2)).comap (parabolicSatake p a b S))
          (AutomorphicCohomology.coefficientCohomology aM (1 : Representation (Ol p) (↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)) (Ok p k))
            (((ArithmeticGroupCohomology.rationalToAdelicGL₅ F a).comp (cong a S m).subtype).prodMap ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype)) i) := by
    rintro K' rfl
    refine ⟨AnnihilationModPrimePower.compAct B (parabolicSatake p a b S), fun t => ho₂ t, fun i hi => ?_⟩
    apply AnnihilationModPrimePower.kills_comp
    have hP := prodI_holds (Ol p) (HeckeRingGLAwayS p a S) (HeckeRingGLAwayS p b S) (LeviHeckeRing p a b S) (GLa F a) (GLa F b) ↥(cong a S m)
      ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) (Ok p k) (hyperspecialAwayLevel p a S).K (hyperspecialAwayLevel p b S).K ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F a).comp (cong a S m).subtype)
      ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype) A₁ A₂ B (rename Sum.inl).toRingHom
      (rename Sum.inr).toRingHom I₁ I₂ i
      (fun t => ProductHeckeAction.prodAct_inl (K₁ := (hyperspecialAwayLevel p a S).K) (K₂ := (hyperspecialAwayLevel p b S).K) A₁ A₂ t)
      (fun t => ProductHeckeAction.prodAct_inr (K₁ := (hyperspecialAwayLevel p a S).K) (K₂ := (hyperspecialAwayLevel p b S).K) A₁ A₂ t)
      (fun j hj X => piKill_holds _ _ _ _ _ _ A₁ _ I₁ j (h₁ j (hj.trans hi)) X (X → Ok p k) LinearMap.id LinearMap.id
        (fun _ => rfl))
      (fun j hj X => piKill_holds _ _ _ _ _ _ A₂ _ I₂ j (h₂ j (hj.trans hi)) X (X → Ok p k) LinearMap.id LinearMap.id
        (fun _ => rfl))
    exact AnnihilationModPrimePower.kills_mono (Ideal.pow_le_pow_right (by omega)) hP
  obtain ⟨aM, haM, hkill⟩ := key _ hK
  have hF := hFace (Ol p) (HeckeRingGLAwayS p (a + b) S) (ZMod (p ^ k)) _ _ (GLa F (a + b)) _ (GLa F a × GLa F b) (Ok p k) π ιP _
    (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) (hyperspecialAwayLevel p (a + b) S).K A o aM p k R y
    (fun z => (z.val : Ol p)) ((J ^ (2 * q + 2)).comap (parabolicSatake p a b S)) q (Fact.out) (AnnihilationModPrimePower.pow_zmod p k)
    (AnnihilationModPrimePower.via_zmod_val_Ok p k) Subtype.val_injective (fun g => hGl F p a b S g) ho₁ haM hy hPD' hkill
  have hι : (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype.comp ιP = (ArithmeticGroupCohomology.rationalToAdelicGL₅ F (a + b)).comp (faceCongruenceSubgroup a b S m σ).subtype :=
    MonoidHom.ext fun γ => hιP γ
  refine AnnihilationModPrimePower.kills_mono ?_ (AnnihilationModPrimePower.kills_eq A _ hι _ q hF)
  rw [pow_mul]
  exact (Ideal.pow_right_mono (Ideal.le_comap_pow _ _) _)
end ParabolicAnnihilation
theorem parKillG_holds (hFace : FaceKill) (hPD : DeepLevelUnipotentCoordinateHom) (hSat : GlobalSatakeParabolic) : ParKillG :=
  ParabolicAnnihilation.parKillG_of GlobalIwasawaProof.globalIwasawaDecomposition_holds hFace hPD hSat
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateStatements₂
def UnipotentCoordinateHom : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∃ ψ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) → ZMod (p ^ k),
    (∀ g h, ψ (g * h) = ψ g + ψ h) ∧ HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (SiegelDataStatements.siegelUnipotentKernel S J prq) ψ
def UnipotentFunctionalHitsOne : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F a.1) ∈ J w₀, lam ⟨_, h⟩ = Multiplicative.ofAdd 1
end UnipotentCoordinateStatements₂
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateLevel
theorem memJ [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} {w₀ : Pl F}
    {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} (hw : w₀ ∈ S) (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀ := by
  have h1 := (Subgroup.mem_inf.mp γ.2).1
  simp only [unitaryCongruenceSubgroup, Subgroup.mem_iInf] at h1
  simpa using h1 w₀ hw
end UnipotentCoordinateLevel
theorem sgY_holds (hH : UnipotentCoordinateStatements₂.UnipotentCoordinateHom) (hO : UnipotentCoordinateStatements₂.UnipotentFunctionalHitsOne) : SiegelDataStatements.SgY := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq H
  obtain ⟨ψ, hψ, hP⟩ := hH F p k S w₀ m J lam X pr prq H
  obtain ⟨a, ha, ha0, hl⟩ := hO F p k S w₀ m J lam X pr prq H
  have hw : w₀ ∈ S := H.ovp H.wzero
  let ℓ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → ZMod (p ^ k) := fun γ => Multiplicative.toAdd (lam ⟨_, UnipotentCoordinateLevel.memJ hw γ⟩)
  have hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h := by
    intro g h
    simp only [ℓ, ← toAdd_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp
  have hℓa : ℓ a = 1 := by simp only [ℓ]; rw [show (⟨_, UnipotentCoordinateLevel.memJ hw a⟩ : J w₀) = ⟨_, ha0⟩ from rfl, hl]; rfl
  obtain ⟨hR, y, hy, h0, hPy⟩ := LatticeCoordinateAssembly.assemble p k _ H.kpos (SiegelDataStatements.siegelUnipotentKernel S J prq) ψ ℓ hψ hℓ hP a ha hℓa
  exact ⟨_, hR, y, rfl, hy, fun γ => ⟨UnipotentCoordinateLevel.memJ hw γ, h0 γ⟩, hPy⟩
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentLatticeStatement
def UnipotentLatticeAdditiveMap : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∃ ψ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) → ZMod (p ^ k),
    (∀ g h, ψ (g * h) = ψ g + ψ h) ∧ ∃ N₀ ≤ SiegelDataStatements.siegelUnipotentKernel S J prq, ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod (p ^ k)) N₀ ψ ∧
      ∀ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, ∃ e : ℕ, e.Coprime p ∧ a ^ e ∈ N₀
end UnipotentLatticeStatement
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentKernelTorsionFree
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
theorem blockForm (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    UnitaryLift.mat a.1 = fromBlocks 1 (UnitaryLift.mat a.1).toBlocks₁₂ 0 1 := by
  have hk : prq (Subgroup.inclusion inf_le_right a) = 1 := MonoidHom.mem_ker.1 ha
  have h11 : (UnitaryLift.mat a.1).toBlocks₁₁ = 1 := by
    refine Matrix.ext fun i j => ?_
    have e := hp (Subgroup.inclusion inf_le_right a) i j
    rw [hk] at e
    simpa [Matrix.toBlocks₁₁] using e.symm
  have h21 : (UnitaryLift.mat a.1).toBlocks₂₁ = 0 := (Subgroup.mem_inf.1 a.2).2
  have hu : UnitaryLift.mat a.1 * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat a.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := a.1.2
  have hb : UnitaryLift.mat a.1 = fromBlocks 1 (UnitaryLift.mat a.1).toBlocks₁₂ 0 (UnitaryLift.mat a.1).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat a.1), h11, h21]
  rw [hb] at hu
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose] at hu
  exact hb.trans (by rw [hu.2])
theorem matMul (a b : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : UnitaryLift.mat (a * b).1 = UnitaryLift.mat a.1 * UnitaryLift.mat b.1 := rfl
theorem extMat {a b : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)} (h : UnitaryLift.mat a.1 = UnitaryLift.mat b.1) : a = b :=
  Subtype.ext (Subtype.ext (Units.ext h))
theorem kerComm (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq)
    (b : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (hb : b ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) : a * b = b * a := by
  have ea := blockForm hp a ha
  have eb := blockForm hp b hb
  generalize (UnitaryLift.mat a.1).toBlocks₁₂ = A at ea
  generalize (UnitaryLift.mat b.1).toBlocks₁₂ = B at eb
  apply extMat
  rw [matMul, matMul, ea, eb]
  simp [fromBlocks_multiply, add_comm]
theorem matPow (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (A : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (ea : UnitaryLift.mat a.1 = fromBlocks 1 A 0 1) (n : ℕ) : UnitaryLift.mat (a ^ n).1 = fromBlocks 1 (n • A) 0 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, matMul, ih, ea]; simp [fromBlocks_multiply]; rw [add_mul, one_mul, add_comm]
theorem unipotentKernel_torsionFree (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) (e : ℕ)
    (he : 0 < e) (h1 : a ^ e = 1) : a = 1 := by
  have ea := blockForm hp a ha
  generalize (UnitaryLift.mat a.1).toBlocks₁₂ = A at ea
  have hm := matPow a A ea e
  rw [h1] at hm
  have h0 : fromBlocks (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) (0 : Matrix (Fin Rank.r) (Fin Rank.r) F)
      (0 : Matrix (Fin Rank.r) (Fin Rank.r) F) (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) = fromBlocks 1 (e • A) 0 1 := by
    rw [fromBlocks_one]; exact hm
  have hA : e • A = 0 := ((fromBlocks_inj.1 h0).2.1).symm
  have hA0 : A = 0 := by
    refine Matrix.ext fun i j => ?_
    have h2 : e • A i j = 0 := congrFun (congrFun hA i) j
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast he.ne')
  apply extMat
  rw [ea, hA0, fromBlocks_one]
  rfl
end UnipotentKernelTorsionFree
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem unipotentCoordinateHom_holds (hL : UnipotentLatticeStatement.UnipotentLatticeAdditiveMap) : UnipotentCoordinateStatements₂.UnipotentCoordinateHom := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy
  obtain ⟨ψ, hadd, N₀, hle, hlat, hpow⟩ := hL F p k S w₀ m J lam X pr prq hy
  exact ⟨ψ, hadd, fun a ha b hb => ⟨UnipotentKernelTorsionFree.kerComm hy.isSiegelProjection_rational a ha b hb, hadd a b⟩,
    fun a ha e he h1 => UnipotentKernelTorsionFree.unipotentKernel_torsionFree hy.isSiegelProjection_rational a ha e he h1, N₀, hle, hlat, hpow⟩
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentLatticeDatum
def uB [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
    {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    Matrix (Fin Rank.r) (Fin Rank.r) F :=
  (UnitaryLift.mat γ.1).toBlocks₁₁⁻¹ * (UnitaryLift.mat γ.1).toBlocks₁₂
def UnipotentLatticeExists : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∃ (L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)) (b : Module.Basis (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) ℤ L),
    (∀ B ∈ L, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, (UnitaryLift.mat a.1).toBlocks₁₂ = B) ∧
    (∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ n : ℕ, n.Coprime p ∧ n • uB γ ∈ L) ∧
    ∀ g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ n : ℕ, n.Coprime p ∧ ∃ z ∈ L, n • (uB (g * h) - uB g - uB h) = p ^ k • z
end UnipotentLatticeDatum
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LatticeCoordinates
variable {Mx : Type} [AddCommGroup Mx] {R : ℕ} (L : AddSubgroup Mx) (b : Module.Basis (Fin R) ℤ L) (p k : ℕ)
def integralCoordinatesModPow (M : Mx) : Fin R → ZMod (p ^ k) :=
  if h : ∃ n : ℕ, n.Coprime p ∧ n • M ∈ L then
    fun i => (b.repr ⟨_, h.choose_spec.2⟩ i : ZMod (p ^ k)) * ((h.choose : ℕ) : ZMod (p ^ k))⁻¹
  else 0
theorem natCast_mul_inv_eq_one_of_coprime {n : ℕ} (hn : n.Coprime p) : (n : ZMod (p ^ k)) * (n : ZMod (p ^ k))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one n (Nat.Coprime.pow_right k hn)
theorem repr_nsmul_apply (x : L) (n : ℕ) (i : Fin R) : b.repr (n • x) i = (n : ℤ) * b.repr x i := by
  rw [map_nsmul]; simp
theorem latticeCoord_eq_repr_mul_inv {M : Mx} {n : ℕ} (hn : n.Coprime p) (hM : n • M ∈ L) :
    integralCoordinatesModPow L b p k M = fun i => (b.repr ⟨_, hM⟩ i : ZMod (p ^ k)) * (n : ZMod (p ^ k))⁻¹ := by
  have h : ∃ n : ℕ, n.Coprime p ∧ n • M ∈ L := ⟨n, hn, hM⟩
  unfold integralCoordinatesModPow
  rw [dif_pos h]
  funext i
  set n' := h.choose with hn'
  have hc' : n'.Coprime p := h.choose_spec.1
  have hM' : n' • M ∈ L := h.choose_spec.2
  have e : (n • (⟨n' • M, hM'⟩ : L)) = n' • (⟨n • M, hM⟩ : L) := by
    apply Subtype.ext; simp [smul_smul, mul_comm]
  have e2 := congrArg (fun x => b.repr x i) e
  simp only [repr_nsmul_apply] at e2
  have e3 : (n : ZMod (p ^ k)) * (b.repr ⟨n' • M, hM'⟩ i : ZMod (p ^ k)) =
      (n' : ZMod (p ^ k)) * (b.repr ⟨n • M, hM⟩ i : ZMod (p ^ k)) := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p ^ k)) e2
  calc (b.repr ⟨n' • M, hM'⟩ i : ZMod (p ^ k)) * (n' : ZMod (p ^ k))⁻¹
      = (b.repr ⟨n' • M, hM'⟩ i : ZMod (p ^ k)) * (n' : ZMod (p ^ k))⁻¹ * ((n : ZMod (p ^ k)) * (n : ZMod (p ^ k))⁻¹) := by
        rw [natCast_mul_inv_eq_one_of_coprime p k hn, mul_one]
    _ = ((n : ZMod (p ^ k)) * (b.repr ⟨n' • M, hM'⟩ i : ZMod (p ^ k))) * (n' : ZMod (p ^ k))⁻¹ * (n : ZMod (p ^ k))⁻¹ := by ring
    _ = (b.repr ⟨n • M, hM⟩ i : ZMod (p ^ k)) * ((n' : ZMod (p ^ k)) * (n' : ZMod (p ^ k))⁻¹) * (n : ZMod (p ^ k))⁻¹ := by
        rw [e3]; ring
    _ = _ := by rw [natCast_mul_inv_eq_one_of_coprime p k hc', mul_one]
theorem latticeCoord_add_of_congr {M₁ M₂ M₃ z : Mx} {n₁ n₂ n₃ n : ℕ} (h₁ : n₁.Coprime p) (hM₁ : n₁ • M₁ ∈ L) (h₂ : n₂.Coprime p)
    (hM₂ : n₂ • M₂ ∈ L) (h₃ : n₃.Coprime p) (hM₃ : n₃ • M₃ ∈ L) (hn : n.Coprime p) (hz : z ∈ L)
    (he : n • (M₃ - M₁ - M₂) = p ^ k • z) : integralCoordinatesModPow L b p k M₃ = integralCoordinatesModPow L b p k M₁ + integralCoordinatesModPow L b p k M₂ := by
  set N := n * n₁ * n₂ with hN
  have hc : N.Coprime p := Nat.Coprime.mul_left (Nat.Coprime.mul_left hn h₁) h₂
  have m₁ : N • M₁ ∈ L := by
    have : N • M₁ = (n * n₂) • (n₁ • M₁) := by rw [smul_smul]; congr 1; rw [hN]; ring
    rw [this]; exact L.nsmul_mem hM₁ _
  have m₂ : N • M₂ ∈ L := by
    have : N • M₂ = (n * n₁) • (n₂ • M₂) := by rw [smul_smul]
    rw [this]; exact L.nsmul_mem hM₂ _
  have e3 : N • M₃ = N • M₁ + N • M₂ + (n₁ * n₂ * p ^ k) • z := by
    have : N • M₃ = (n₁ * n₂) • (n • (M₃ - M₁ - M₂)) + N • M₁ + N • M₂ := by
      rw [smul_smul, hN, smul_sub, smul_sub]; rw [show n₁ * n₂ * n = n * n₁ * n₂ by ring]; abel
    rw [this, he, smul_smul]; abel
  have m₃ : N • M₃ ∈ L := by rw [e3]; exact L.add_mem (L.add_mem m₁ m₂) (L.nsmul_mem hz _)
  rw [latticeCoord_eq_repr_mul_inv L b p k hc m₁, latticeCoord_eq_repr_mul_inv L b p k hc m₂, latticeCoord_eq_repr_mul_inv L b p k hc m₃]
  funext i
  have ex : (⟨N • M₃, m₃⟩ : L) = ⟨N • M₁, m₁⟩ + ⟨N • M₂, m₂⟩ + (n₁ * n₂ * p ^ k) • (⟨z, hz⟩ : L) := by
    apply Subtype.ext; simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul]; exact e3
  have hpk : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self _
  simp only [Pi.add_apply]
  rw [ex, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_nsmul_apply]
  push_cast
  push_cast at hpk
  rw [hpk]; ring
end LatticeCoordinates
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentBlockInjective
open Matrix
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
def blk (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : Matrix (Fin Rank.r) (Fin Rank.r) F := (UnitaryLift.mat a.1).toBlocks₁₂
theorem uB_eq_blk_of_mem_ker (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    UnipotentLatticeDatum.uB a = blk a := by
  have e := UnipotentKernelTorsionFree.blockForm hp a ha
  have h1 : (UnitaryLift.mat a.1).toBlocks₁₁ = 1 := by rw [e]; simp
  unfold UnipotentLatticeDatum.uB blk
  rw [h1, inv_one, Matrix.one_mul]
theorem blk_mul (hp : IsSiegelProjection prq) (a b : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq)
    (hb : b ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) : blk (a * b) = blk a + blk b := by
  have ea := UnipotentKernelTorsionFree.blockForm hp a ha
  have eb := UnipotentKernelTorsionFree.blockForm hp b hb
  unfold blk
  rw [UnipotentKernelTorsionFree.matMul, ea, eb]
  simp [fromBlocks_multiply, add_comm]
theorem blk_one : blk (1 : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) = 0 := by
  unfold blk
  show (UnitaryLift.mat (1 : UUq F)).toBlocks₁₂ = 0
  ext i j; simp [UnitaryLift.mat, toBlocks₁₂]
theorem blk_inv (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    blk a⁻¹ = -blk a := by
  have h := blk_mul hp a⁻¹ a ((SiegelDataStatements.siegelUnipotentKernel S J prq).inv_mem ha) ha
  rw [inv_mul_cancel, blk_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm
theorem blk_pow (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) (n : ℕ) :
    blk (a ^ n) = n • blk a := by
  induction n with
  | zero => simp [blk_one]
  | succ n ih =>
    rw [pow_succ, blk_mul hp _ _ ((SiegelDataStatements.siegelUnipotentKernel S J prq).pow_mem ha n) ha, ih, succ_nsmul]
theorem blk_inj (hp : IsSiegelProjection prq) (a b : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq)
    (hb : b ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) (h : blk a = blk b) : a = b := by
  apply UnipotentKernelTorsionFree.extMat
  rw [UnipotentKernelTorsionFree.blockForm hp a ha, UnipotentKernelTorsionFree.blockForm hp b hb]
  unfold blk at h; rw [h]
end UnipotentBlockInjective
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LatticeCoordinateBijection
open UnipotentBlockInjective
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
def nZero (hp : IsSiegelProjection prq) (L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)) : Subgroup ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) where
  carrier := {a | a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq ∧ blk a ∈ L}
  mul_mem' {a b} ha hb := ⟨(SiegelDataStatements.siegelUnipotentKernel S J prq).mul_mem ha.1 hb.1, by rw [blk_mul hp a b ha.1 hb.1]; exact L.add_mem ha.2 hb.2⟩
  one_mem' := ⟨(SiegelDataStatements.siegelUnipotentKernel S J prq).one_mem, by rw [blk_one]; exact L.zero_mem⟩
  inv_mem' {a} ha := ⟨(SiegelDataStatements.siegelUnipotentKernel S J prq).inv_mem ha.1, by rw [blk_inv hp a ha.1]; exact L.neg_mem ha.2⟩
def blockCoordinateHom (hp : IsSiegelProjection prq) (L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)) {R : ℕ} (b : Module.Basis (Fin R) ℤ L) :
    ↥(nZero (S := S) (J := J) hp L) →* Multiplicative (Fin R → ℤ) where
  toFun a := Multiplicative.ofAdd fun i => b.repr ⟨blk a.1, a.2.2⟩ i
  map_one' := by
    have : (⟨blk (1 : ↥(nZero (S := S) (J := J) hp L)).1, (1 : ↥(nZero (S := S) (J := J) hp L)).2.2⟩ : L) = 0 :=
      Subtype.ext (blk_one (S := S) (J := J))
    simp only [this, map_zero]; rfl
  map_mul' a c := by
    have : (⟨blk (a * c).1, (a * c).2.2⟩ : L) = ⟨blk a.1, a.2.2⟩ + ⟨blk c.1, c.2.2⟩ :=
      Subtype.ext (blk_mul hp a.1 c.1 a.2.1 c.2.1)
    simp only [this, map_add]; rfl
theorem fCo_bij (hp : IsSiegelProjection prq) (L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)) {R : ℕ}
    (b : Module.Basis (Fin R) ℤ L) (hreal : ∀ B ∈ L, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, (UnitaryLift.mat a.1).toBlocks₁₂ = B) :
    Function.Bijective (blockCoordinateHom (S := S) (J := J) hp L b) := by
  constructor
  · intro a c h
    have h2 : b.repr ⟨blk a.1, a.2.2⟩ = b.repr ⟨blk c.1, c.2.2⟩ := by
      ext i; exact congrFun (Multiplicative.ofAdd.injective h) i
    have h3 := congrArg Subtype.val (b.repr.injective h2)
    exact Subtype.ext (blk_inj hp _ _ a.2.1 c.2.1 h3)
  · intro v
    set x : L := b.repr.symm (Finsupp.equivFunOnFinite.symm (Multiplicative.toAdd v)) with hx
    obtain ⟨a, ha, hb⟩ := hreal x.1 x.2
    have hbl : blk a = x.1 := hb
    refine ⟨⟨a, ha, by rw [hbl]; exact x.2⟩, ?_⟩
    have : (⟨blk a, by rw [hbl]; exact x.2⟩ : L) = x := Subtype.ext hbl
    show Multiplicative.ofAdd (fun i => b.repr ⟨blk a, _⟩ i) = v
    rw [this, hx, LinearEquiv.apply_symm_apply]
    rfl
end LatticeCoordinateBijection
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentLatticeAssembly
open UnipotentBlockInjective LatticeCoordinateBijection
theorem assemble (hL : UnipotentLatticeDatum.UnipotentLatticeExists) : UnipotentLatticeStatement.UnipotentLatticeAdditiveMap := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy
  obtain ⟨L, b, hreal, hint, hadd⟩ := hL F p k S w₀ m J lam X pr prq hy
  have hp := hy.isSiegelProjection_rational
  refine ⟨fun γ => LatticeCoordinates.integralCoordinatesModPow L b p k (UnipotentLatticeDatum.uB γ), ?_, nZero (S := S) (J := J) hp L, fun a ha => ha.1, ?_, ?_⟩
  · intro g h
    obtain ⟨n, hn, z, hz, he⟩ := hadd g h
    obtain ⟨n₁, h₁, hM₁⟩ := hint g
    obtain ⟨n₂, h₂, hM₂⟩ := hint h
    obtain ⟨n₃, h₃, hM₃⟩ := hint (g * h)
    exact LatticeCoordinates.latticeCoord_add_of_congr L b p k h₁ hM₁ h₂ hM₂ h₃ hM₃ hn hz he
  · refine ⟨_, (MulEquiv.ofBijective _ (fCo_bij (S := S) (J := J) hp L b hreal)).symm,
      Pi.basisFun (ZMod (p ^ k)) _, fun i => ?_⟩
    set a := (MulEquiv.ofBijective _ (fCo_bij (S := S) (J := J) hp L b hreal)).symm
      (Multiplicative.ofAdd (Pi.single i 1)) with ha
    have hfa : blockCoordinateHom hp L b a = Multiplicative.ofAdd (Pi.single i 1) := by
      rw [ha]; exact (MulEquiv.ofBijective _ (fCo_bij (S := S) (J := J) hp L b hreal)).apply_symm_apply _
    have h1 : (1 : ℕ) • UnipotentLatticeDatum.uB a.1 ∈ L := by rw [one_smul, uB_eq_blk_of_mem_ker hp a.1 a.2.1]; exact a.2.2
    show Pi.basisFun (ZMod (p ^ k)) _ i = LatticeCoordinates.integralCoordinatesModPow L b p k (UnipotentLatticeDatum.uB a.1)
    rw [LatticeCoordinates.latticeCoord_eq_repr_mul_inv L b p k (Nat.coprime_one_left p) h1]
    funext j
    have e1 : (⟨(1 : ℕ) • UnipotentLatticeDatum.uB a.1, h1⟩ : L) = ⟨blk a.1, a.2.2⟩ :=
      Subtype.ext (by simp only [one_smul]; exact uB_eq_blk_of_mem_ker hp a.1 a.2.1)
    have e2 : b.repr ⟨blk a.1, a.2.2⟩ j = (Pi.single i (1 : ℤ) : Fin _ → ℤ) j :=
      congrFun (Multiplicative.ofAdd.injective hfa) j
    rw [e1, e2, Pi.basisFun_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_apply, hij]
  · intro a ha
    obtain ⟨n, hn, hM⟩ := hint a
    refine ⟨n, hn, (SiegelDataStatements.siegelUnipotentKernel S J prq).pow_mem ha n, ?_⟩
    rw [blk_pow hp a ha n, ← uB_eq_blk_of_mem_ker hp a ha]
    exact hM
end UnipotentLatticeAssembly
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SkewLatticeStatements
open UnipotentBlockInjective
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
def Lc (hp : IsSiegelProjection prq) : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F) where
  carrier := {B | ∃ a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq ∧ blk a = B ∧
    ∀ v ∉ S, ∀ i j, v.valuation F (B i j) ≤ 1}
  add_mem' {B B'} hB hB' := by
    obtain ⟨a, ha, rfl, hi⟩ := hB
    obtain ⟨a', ha', rfl, hi'⟩ := hB'
    refine ⟨a * a', (SiegelDataStatements.siegelUnipotentKernel S J prq).mul_mem ha ha', blk_mul hp a a' ha ha', fun v hv i j => ?_⟩
    simp only [Matrix.add_apply]
    exact ((v.valuation F).map_add _ _).trans (max_le (hi v hv i j) (hi' v hv i j))
  zero_mem' := ⟨1, (SiegelDataStatements.siegelUnipotentKernel S J prq).one_mem, blk_one, fun v hv i j => by simp⟩
  neg_mem' {B} hB := by
    obtain ⟨a, ha, rfl, hi⟩ := hB
    refine ⟨a⁻¹, (SiegelDataStatements.siegelUnipotentKernel S J prq).inv_mem ha, blk_inv hp a ha, fun v hv i j => ?_⟩
    simp only [Matrix.neg_apply]
    rw [Valuation.map_neg]; exact hi v hv i j
def UnipotentLatticeBasis : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq),
  Nonempty (Module.Basis (Fin (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))) ℤ (Lc (S := S) (J := J) hy.isSiegelProjection_rational))
def UnipotentLatticeIntegrality : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq),
  ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ n : ℕ, n.Coprime p ∧ n • UnipotentLatticeDatum.uB γ ∈ Lc (S := S) (J := J) hy.isSiegelProjection_rational
def UnipotentLatticeAdditivity : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq),
  ∀ g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ n : ℕ, n.Coprime p ∧ ∃ z ∈ Lc (S := S) (J := J) hy.isSiegelProjection_rational,
    n • (UnipotentLatticeDatum.uB (g * h) - UnipotentLatticeDatum.uB g - UnipotentLatticeDatum.uB h) = p ^ k • z
end SkewLatticeStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentLatticeDatumProof
open SkewLatticeStatements
theorem unipotentLatticeExists_of_basis (hB : UnipotentLatticeBasis) (hI : UnipotentLatticeIntegrality) (hA : UnipotentLatticeAdditivity) : UnipotentLatticeDatum.UnipotentLatticeExists := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy
  obtain ⟨b⟩ := hB F p k S w₀ m J lam X pr prq hy
  refine ⟨_, b, fun B hB' => ?_, hI F p k S w₀ m J lam X pr prq hy, hA F p k S w₀ m J lam X pr prq hy⟩
  obtain ⟨a, ha, hb, -⟩ := hB'
  exact ⟨a, ha, hb⟩
end UnipotentLatticeDatumProof
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalUnipotentStatements
def UnipotentFactorMemKernel : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = UnipotentLatticeDatum.uB γ
def LocalUnipotentFactor : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
  (w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (lam : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq →
  ∀ w ∈ S, ∀ g u : GL (Fin (2 * Rank.r)) (Fv F w), g ∈ J w → AutomorphicCohomology.SgP (n := Rank.r) g → AutomorphicCohomology.SgU (n := Rank.r) u →
    AutomorphicCohomology.SgM (n := Rank.r) (g * u⁻¹) → u ∈ J w
end LocalUnipotentStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ClearingDenominators₂
open IsDedekindDomain
variable {F : Fld} [NumberField F]
theorem exists_nat_mul_valuation_le_one (x : F) : ∃ d : ℕ, 0 < d ∧ ∀ v : Pl F, v.valuation F ((d : F) * x) ≤ 1 := by
  obtain ⟨⟨y, hy0⟩, hi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) (Rₘ := ℚ) x
    (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have hy : y ≠ 0 := nonZeroDivisors.ne_zero hy0
  replace hi : IsIntegral ℤ (y • x) := hi
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun v => ?_⟩
  have e : (y • x : F) = algebraMap (𝓞 F) F ⟨y • x, hi⟩ := rfl
  have h1 : v.valuation F (y • x) ≤ 1 := by rw [e]; exact v.valuation_le_one _
  rcases Int.natAbs_eq y with h | h
  · have : ((y.natAbs : ℕ) : F) * x = y • x := by
      rw [zsmul_eq_mul]; congr 1; rw [show (y : F) = ((y.natAbs : ℤ) : F) by rw [← h], Int.cast_natCast]
    rw [this]; exact h1
  · have : ((y.natAbs : ℕ) : F) * x = -(y • x) := by
      rw [zsmul_eq_mul, ← neg_mul]; congr 1
      rw [show (y : F) = ((-(y.natAbs : ℤ) : ℤ) : F) by rw [← h], Int.cast_neg, Int.cast_natCast, neg_neg]
    rw [this, Valuation.map_neg]; exact h1
theorem valuation_natCast_le_one₅ (v : Pl F) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  rw [show (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) by simp]; exact v.valuation_le_one _
theorem exists_nat_mul_matrix_valuation_le_one {r : ℕ} (x : Matrix (Fin r) (Fin r) F) :
    ∃ d : ℕ, 0 < d ∧ ∀ v : Pl F, ∀ i j, v.valuation F ((d : F) * x i j) ≤ 1 := by
  choose d hd hv using fun q : Fin r × Fin r => exists_nat_mul_valuation_le_one (x q.1 q.2)
  refine ⟨∏ q, d q, Finset.prod_pos fun q _ => hd q, fun v i j => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (i, j))]
  push_cast
  rw [mul_comm ((d (i, j) : ℕ) : F), mul_assoc, map_mul]
  calc _ ≤ (1 : WithZero (Multiplicative ℤ)) * 1 := by
        gcongr
        · exact_mod_cast valuation_natCast_le_one₅ v _
        · exact hv (i, j) v
    _ = 1 := one_mul 1
theorem exists_coprime_mul_matrix_valuation_le_one (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (hS : UnitaryTraceFormula.ovP F p ⊆ S) {r : ℕ} (x : Matrix (Fin r) (Fin r) F) :
    ∃ n : ℕ, n.Coprime p ∧ 0 < n ∧ ∀ v ∉ S, ∀ i j, v.valuation F ((n : F) * x i j) ≤ 1 := by
  obtain ⟨d, hd, hv⟩ := exists_nat_mul_matrix_valuation_le_one x
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  refine ⟨n, ((Nat.Prime.coprime_iff_not_dvd hp).2 hn).symm, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), fun v hvS i j => ?_⟩
  have hvp : v.valuation F (p : F) = 1 := by
    have h1 : (p : 𝓞 F) ∉ v.asIdeal := fun h => hvS (hS h)
    rw [show (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) by simp]
    exact (v.valuation_eq_one_iff_notMem).2 h1
  have := hv v i j
  push_cast at this
  rwa [mul_assoc, map_mul, map_pow, hvp, one_pow, one_mul] at this
end ClearingDenominators₂
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SkewLatticeIntegrality
open UnipotentBlockInjective
theorem lInt (hU : LocalUnipotentStatements.UnipotentFactorMemKernel) : SkewLatticeStatements.UnipotentLatticeIntegrality := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy γ
  obtain ⟨a, ha, hb⟩ := hU F p k S w₀ m J lam X pr prq hy γ
  obtain ⟨n, hn, -, hv⟩ := ClearingDenominators₂.exists_coprime_mul_matrix_valuation_le_one p S hy.ovp (UnipotentLatticeDatum.uB γ)
  refine ⟨n, hn, a ^ n, (SiegelDataStatements.siegelUnipotentKernel S J prq).pow_mem ha n, by rw [blk_pow hy.isSiegelProjection_rational a ha n, hb], fun v hvS i j => ?_⟩
  rw [Matrix.smul_apply, nsmul_eq_mul]
  exact hv v hvS i j
end SkewLatticeIntegrality
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLeviMatrix
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem cmp_apply (w : Pl F) (x : UUq F) (a b : Fin (2 * Rank.r)) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val a b = ((UnitaryLift.mat x (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b) : F) : Fv F w) := by
  rfl
theorem blockIndex_inl_val₃ (i : Fin Rank.r) : (IwahoriModel.VH.ix4 (.inl i)).val = i.val := by
  simp [IwahoriModel.VH.ix4]
theorem rank_le_blockIndex_inr (i : Fin Rank.r) : Rank.r ≤ (IwahoriModel.VH.ix4 (.inr i)).val := by
  simp [IwahoriModel.VH.ix4]
open Matrix
theorem uni_id (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (h21 : M.toBlocks₂₁ = 0)
    (hu : M * UnitaryLift.EvenFormMatrix Rank.r F * Mᴴ = UnitaryLift.EvenFormMatrix Rank.r F) :
    M.toBlocks₁₂ * M.toBlocks₁₁ᴴ + M.toBlocks₁₁ * M.toBlocks₁₂ᴴ = 0 ∧ M.toBlocks₁₁ * M.toBlocks₂₂ᴴ = 1 := by
  have hb : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks M, h21]
  rw [hb] at hu
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose] at hu
  exact ⟨hu.1, hu.2.1⟩
theorem skew (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (h21 : M.toBlocks₂₁ = 0)
    (hu : M * UnitaryLift.EvenFormMatrix Rank.r F * Mᴴ = UnitaryLift.EvenFormMatrix Rank.r F) :
    M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ + (M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)ᴴ = 0 := by
  obtain ⟨h1, h2⟩ := uni_id M h21 hu
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set D := M.toBlocks₂₂
  have hi : A⁻¹ = Dᴴ := Matrix.inv_eq_right_inv h2
  have h3 : Dᴴ * A = 1 := by rw [← hi]; exact Matrix.nonsing_inv_mul A (Matrix.isUnit_det_of_right_inverse h2)
  have h4 : Aᴴ * D = 1 := by
    have := congrArg conjTranspose h3
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  rw [hi, conjTranspose_mul, conjTranspose_conjTranspose]
  have e1 : Dᴴ * (B * Aᴴ) * D = Dᴴ * B := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h4, Matrix.mul_one]
  have e2 : Dᴴ * (A * Bᴴ) * D = Bᴴ * D := by
    rw [← Matrix.mul_assoc Dᴴ A, h3, Matrix.one_mul]
  have e3 : Dᴴ * (B * Aᴴ + A * Bᴴ) * D = 0 := by rw [h1]; simp
  rw [Matrix.mul_add, Matrix.add_mul, e1, e2] at e3
  exact e3
def unip (x : Matrix (Fin Rank.r) (Fin Rank.r) F) (hx : x + xᴴ = 0) : UUq F :=
  UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (fromBlocks 1 x 0 1) (by
    have : xᴴ = -x := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hx
    simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose, this])
theorem unip_mat (x : Matrix (Fin Rank.r) (Fin Rank.r) F) (hx : x + xᴴ = 0) :
    UnitaryLift.mat (unip x hx) = fromBlocks 1 x 0 1 := rfl
theorem ixc (a : Fin (2 * Rank.r)) : (a.val < Rank.r ∧ ∃ i, IwahoriModel.VH.ix4.symm a = .inl i) ∨
    (Rank.r ≤ a.val ∧ ∃ j, IwahoriModel.VH.ix4.symm a = .inr j) := by
  rcases h : IwahoriModel.VH.ix4.symm a with i | j
  · have e : a = IwahoriModel.VH.ix4 (.inl i) := by rw [← h, Equiv.apply_symm_apply]
    exact Or.inl ⟨by rw [e, blockIndex_inl_val₃]; exact i.2, i, rfl⟩
  · have e : a = IwahoriModel.VH.ix4 (.inr j) := by rw [← h, Equiv.apply_symm_apply]
    exact Or.inr ⟨by rw [e]; exact rank_le_blockIndex_inr j, j, rfl⟩
theorem cz (w : Pl F) : (((0 : F) : F) : Fv F w) = 0 := by
  exact map_zero (algebraMap F (Fv F w))
theorem co (w : Pl F) : (((1 : F) : F) : Fv F w) = 1 := by
  exact map_one (algebraMap F (Fv F w))
theorem coe_one_apply_blockIndex_symm (w : Pl F) (a b : Fin (2 * Rank.r)) :
    (((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b) : F) : Fv F w) =
      (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) a b := by
  simp only [one_apply, IwahoriModel.VH.ix4.symm.injective.eq_iff]
  split_ifs
  · exact co w
  · exact cz w
theorem sgP (w : Pl F) (γ : UUq F) (hγ : γ ∈ siegel F) : AutomorphicCohomology.SgP (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ)) := by
  intro a b hb ha
  rw [cmp_apply]
  rcases ixc a with ⟨ha', -⟩ | ⟨-, i, hi⟩
  · omega
  rcases ixc b with ⟨-, j, hj⟩ | ⟨hb', -⟩
  · rw [hi, hj]
    have : UnitaryLift.mat γ (.inr i) (.inl j) = 0 := congrFun (congrFun hγ i) j
    rw [this]; exact cz w
  · omega
theorem sgU (w : Pl F) (x : Matrix (Fin Rank.r) (Fin Rank.r) F) (hx : x + xᴴ = 0) :
    AutomorphicCohomology.SgU (unitaryLocalComponent w (rationalToAdelicUnitary₂ F (unip x hx))) := by
  intro a b hab
  rw [cmp_apply, unip_mat, ← coe_one_apply_blockIndex_symm w]
  congr 1
  rcases ixc a with ⟨ha, i, hi⟩ | ⟨ha, i, hi⟩ <;> rcases ixc b with ⟨hb, j, hj⟩ | ⟨hb, j, hj⟩ <;> rw [hi, hj]
  · simp [one_apply]
  · exact absurd ⟨ha, hb⟩ hab
  · simp
  · simp [one_apply]
theorem unip_inv (x : Matrix (Fin Rank.r) (Fin Rank.r) F) (hx : x + xᴴ = 0) :
    UnitaryLift.mat (unip x hx)⁻¹ = fromBlocks 1 (-x) 0 1 := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  show UnitaryLift.mat (unip x hx) * _ = 1
  rw [unip_mat]; simp [fromBlocks_multiply]
theorem levi_mat (γ : UUq F) (hγ : γ ∈ siegel F) (hx : (UnitaryLift.mat γ).toBlocks₁₁⁻¹ * (UnitaryLift.mat γ).toBlocks₁₂ +
    ((UnitaryLift.mat γ).toBlocks₁₁⁻¹ * (UnitaryLift.mat γ).toBlocks₁₂)ᴴ = 0) :
    UnitaryLift.mat (γ * (unip _ hx)⁻¹) = fromBlocks (UnitaryLift.mat γ).toBlocks₁₁ 0 0 (UnitaryLift.mat γ).toBlocks₂₂ := by
  have hu : UnitaryLift.mat γ * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat γ)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := γ.2
  have h21 : (UnitaryLift.mat γ).toBlocks₂₁ = 0 := hγ
  obtain ⟨-, h2⟩ := uni_id _ h21 hu
  have hA : IsUnit (UnitaryLift.mat γ).toBlocks₁₁.det := Matrix.isUnit_det_of_right_inverse h2
  have hb : UnitaryLift.mat γ = fromBlocks (UnitaryLift.mat γ).toBlocks₁₁ (UnitaryLift.mat γ).toBlocks₁₂ 0 (UnitaryLift.mat γ).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat γ), h21]
  show UnitaryLift.mat γ * UnitaryLift.mat (unip _ hx)⁻¹ = _
  rw [unip_inv]
  set A := (UnitaryLift.mat γ).toBlocks₁₁
  set B := (UnitaryLift.mat γ).toBlocks₁₂
  set D := (UnitaryLift.mat γ).toBlocks₂₂
  rw [hb, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_neg, neg_zero, zero_add]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hA, neg_add_cancel]
theorem sgM (w : Pl F) (γ : UUq F) (hγ : γ ∈ siegel F) (hx : (UnitaryLift.mat γ).toBlocks₁₁⁻¹ * (UnitaryLift.mat γ).toBlocks₁₂ +
    ((UnitaryLift.mat γ).toBlocks₁₁⁻¹ * (UnitaryLift.mat γ).toBlocks₁₂)ᴴ = 0) :
    AutomorphicCohomology.SgM (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ) * (unitaryLocalComponent w (rationalToAdelicUnitary₂ F (unip _ hx)))⁻¹) := by
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
  intro a b hab
  rw [cmp_apply, levi_mat γ hγ hx]
  rcases ixc a with ⟨ha, i, hi⟩ | ⟨ha, i, hi⟩ <;> rcases ixc b with ⟨hb, j, hj⟩ | ⟨hb, j, hj⟩ <;> rw [hi, hj]
  · exact absurd (iff_of_true ha hb) hab
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply]; exact cz w
  · simp only [fromBlocks_apply₂₁, Matrix.zero_apply]; exact cz w
  · exact absurd (iff_of_false (by omega) (by omega)) hab
end SiegelLeviMatrix
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SkewLatticeUnipotent
open SiegelLeviMatrix Matrix
theorem lUni (hL : LocalUnipotentStatements.LocalUnipotentFactor) : LocalUnipotentStatements.UnipotentFactorMemKernel := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy γ
  have hγs : γ.1 ∈ siegel F := (Subgroup.mem_inf.1 γ.2).2
  have hγc : γ.1 ∈ unitaryCongruenceSubgroup S J := (Subgroup.mem_inf.1 γ.2).1
  have hx := skew (UnitaryLift.mat γ.1) hγs γ.1.2
  have hs : unip _ hx ∈ siegel F := by
    show (UnitaryLift.mat (unip _ hx)).toBlocks₂₁ = 0
    rw [unip_mat]; simp
  have hc : unip _ hx ∈ unitaryCongruenceSubgroup S J := by
    simp only [unitaryCongruenceSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at hγc ⊢
    intro w hw
    exact hL F p k S w₀ m J lam X pr prq hy w hw _ _ (hγc w hw) (sgP w γ.1 hγs) (sgU w _ hx) (sgM w γ.1 hγs hx)
  refine ⟨⟨unip _ hx, Subgroup.mem_inf.2 ⟨hc, hs⟩⟩, ?_, ?_⟩
  · show prq ⟨unip _ hx, hs⟩ = 1
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [hy.isSiegelProjection_rational ⟨unip _ hx, hs⟩ i j]
    show UnitaryLift.mat (unip _ hx) (.inl i) (.inl j) = _
    rw [unip_mat]; simp
  · show (UnitaryLift.mat (unip _ hx)).toBlocks₁₂ = UnipotentLatticeDatum.uB γ
    rw [unip_mat]; simp [UnipotentLatticeDatum.uB]
end SkewLatticeUnipotent
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace BlockMatrixUniqueness
open Matrix
variable [Rank] {F : Fld} [NumberField F] {w : Pl F}
def bm (g : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w) :=
  g.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4
theorem blockMatrix_mul₄ (g h : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) : bm (g * h) = bm g * bm h :=
  (Matrix.submatrix_mul_equiv g h _ IwahoriModel.VH.ix4 _).symm
theorem blockMatrix_one₃ : bm (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) = 1 :=
  Matrix.submatrix_one_equiv IwahoriModel.VH.ix4
theorem blockIndex_inl_lt_rank (i : Fin Rank.r) : (IwahoriModel.VH.ix4 (.inl i)).val < Rank.r := by
  have := SiegelLeviMatrix.blockIndex_inl_val₃ i; omega
theorem bm_of_sgU (u : GL (Fin (2 * Rank.r)) (Fv F w)) (hu : AutomorphicCohomology.SgU (n := Rank.r) u) :
    bm u.val = fromBlocks 1 (bm u.val).toBlocks₁₂ 0 1 := by
  refine Matrix.ext fun a b => ?_
  rcases a with i | i <;> rcases b with j | j
  · have := hu (IwahoriModel.VH.ix4 (.inl i)) (IwahoriModel.VH.ix4 (.inl j)) (fun h => by have := blockIndex_inl_lt_rank j; omega)
    simp only [bm, submatrix_apply, fromBlocks_apply₁₁]; rw [this]
    simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
  · rfl
  · have := hu (IwahoriModel.VH.ix4 (.inr i)) (IwahoriModel.VH.ix4 (.inl j)) (fun h => by have := SiegelLeviMatrix.rank_le_blockIndex_inr i; omega)
    simp only [bm, submatrix_apply, fromBlocks_apply₂₁]; rw [this]
    simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
  · have := hu (IwahoriModel.VH.ix4 (.inr i)) (IwahoriModel.VH.ix4 (.inr j)) (fun h => by have := SiegelLeviMatrix.rank_le_blockIndex_inr i; omega)
    simp only [bm, submatrix_apply, fromBlocks_apply₂₂]; rw [this]
    simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
theorem bm_of_sgM (m : GL (Fin (2 * Rank.r)) (Fv F w)) (hm : AutomorphicCohomology.SgM (n := Rank.r) m) :
    bm m.val = fromBlocks (bm m.val).toBlocks₁₁ 0 0 (bm m.val).toBlocks₂₂ := by
  refine Matrix.ext fun a b => ?_
  rcases a with i | i <;> rcases b with j | j
  · rfl
  · have := hm (IwahoriModel.VH.ix4 (.inl i)) (IwahoriModel.VH.ix4 (.inr j))
      (fun h => by have := SiegelLeviMatrix.rank_le_blockIndex_inr j; have := blockIndex_inl_lt_rank i; have := h.1 (blockIndex_inl_lt_rank i); omega)
    simp only [bm, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]; exact this
  · have := hm (IwahoriModel.VH.ix4 (.inr i)) (IwahoriModel.VH.ix4 (.inl j))
      (fun h => by have := SiegelLeviMatrix.rank_le_blockIndex_inr i; have := h.2 (blockIndex_inl_lt_rank j); omega)
    simp only [bm, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]; exact this
  · rfl
theorem eq_of_blockMatrix_eq {g h : GL (Fin (2 * Rank.r)) (Fv F w)} (e : bm g.val = bm h.val) : g = h := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have := congrFun (congrFun e (IwahoriModel.VH.ix4.symm a)) (IwahoriModel.VH.ix4.symm b)
  simpa [bm] using this
theorem fac (g m u : GL (Fin (2 * Rank.r)) (Fv F w)) (hM : AutomorphicCohomology.SgM (n := Rank.r) m) (hU : AutomorphicCohomology.SgU (n := Rank.r) u)
    (e : g = m * u) : bm g.val = fromBlocks (bm m.val).toBlocks₁₁ ((bm m.val).toBlocks₁₁ * (bm u.val).toBlocks₁₂) 0
      (bm m.val).toBlocks₂₂ := by
  rw [e, Units.val_mul, blockMatrix_mul₄, bm_of_sgM m hM, bm_of_sgU u hU, fromBlocks_multiply]
  simp
theorem det11 (m : GL (Fin (2 * Rank.r)) (Fv F w)) (hM : AutomorphicCohomology.SgM (n := Rank.r) m) : IsUnit (bm m.val).toBlocks₁₁.det := by
  have h1 : bm m.val * bm (m⁻¹).val = 1 := by rw [← blockMatrix_mul₄, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockMatrix_one₃]
  have h2 := Matrix.isUnit_det_of_right_inverse h1
  rw [bm_of_sgM m hM, det_fromBlocks_zero₁₂] at h2
  exact isUnit_of_mul_isUnit_left h2
theorem uniq (g m u m' u' : GL (Fin (2 * Rank.r)) (Fv F w)) (hM : AutomorphicCohomology.SgM (n := Rank.r) m) (hU : AutomorphicCohomology.SgU (n := Rank.r) u)
    (hM' : AutomorphicCohomology.SgM (n := Rank.r) m') (hU' : AutomorphicCohomology.SgU (n := Rank.r) u') (e : g = m * u) (e' : g = m' * u') : u = u' := by
  have f1 := fac g m u hM hU e
  have f2 := fac g m' u' hM' hU' e'
  rw [f1] at f2
  obtain ⟨h11, h12, -, -⟩ := Matrix.fromBlocks_inj.1 f2
  have hX : (bm u.val).toBlocks₁₂ = (bm u'.val).toBlocks₁₂ := by
    have hd := det11 m hM
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (bm u.val).toBlocks₁₂ hd, h12, ← h11,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd]
  apply eq_of_blockMatrix_eq
  rw [bm_of_sgU u hU, bm_of_sgU u' hU', hX]
theorem caseZero {p k r₀ : ℕ} {J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {lam : J →* Multiplicative (ZMod (p ^ k))}
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w))}
    (hF : AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J lam X) (g u : GL (Fin (2 * Rank.r)) (Fv F w)) (hg : g ∈ J)
    (hP : AutomorphicCohomology.SgP (n := Rank.r) g) (hU : AutomorphicCohomology.SgU (n := Rank.r) u) (hM : AutomorphicCohomology.SgM (n := Rank.r) (g * u⁻¹)) : u ∈ J := by
  obtain ⟨m', -, u', hu', hM', hU', e'⟩ := hF.dec g hg hP
  rw [uniq g (g * u⁻¹) u m' u' hM hU hM' hU' (by group) e']
  exact hu'
end BlockMatrixUniqueness
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SmallMatrixCongruence
open Matrix BlockMatrixUniqueness
variable {F : Fld} [NumberField F] {w : Pl F}
def EntriesNormLeEpsilon {ι κ : Type} (ε : ℝ) (M : Matrix ι κ (Fv F w)) : Prop := ∀ i j, ‖M i j‖ ≤ ε
theorem smL {ι κ μ : Type} [Fintype κ] {ε : ℝ} (hε : 0 ≤ ε) {A : Matrix ι κ (Fv F w)} {B : Matrix κ μ (Fv F w)}
    (hA : SymplecticTransfer.IsIntegralMatrix₃ w A) (hB : EntriesNormLeEpsilon ε B) : EntriesNormLeEpsilon ε (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun k _ => ?_
  rw [norm_mul]
  calc ‖A i k‖ * ‖B k j‖ ≤ 1 * ε := mul_le_mul (hA i k) (hB k j) (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε
theorem smallEntries_add {ι κ : Type} {ε : ℝ} {A B : Matrix ι κ (Fv F w)} (hA : EntriesNormLeEpsilon ε A) (hB : EntriesNormLeEpsilon ε B) : EntriesNormLeEpsilon ε (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))
theorem qpos (N m : ℕ) : 0 ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := by
  unfold SymplecticTransfer.qv; positivity
theorem mem_principalCongruence_iff_integral (N m : ℕ) (g : GL (Fin N) (Fv F w)) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ EntriesNormLeEpsilon ((SymplecticTransfer.qv w)⁻¹ ^ m) (g.val - 1) := by
  have hε := qpos (w := w) N m
  let T : Subgroup (GL (Fin N) (Fv F w)) :=
    { carrier := {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ EntriesNormLeEpsilon ((SymplecticTransfer.qv w)⁻¹ ^ m) (g.val - 1)}
      one_mem' := ⟨one_mem _, fun i j => by rw [Units.val_one, sub_self, Matrix.zero_apply, norm_zero]; exact hε⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        have e : (a * b).val - 1 = a.val * (b.val - 1) + (a.val - 1) := by
          rw [Units.val_mul, Matrix.mul_sub, Matrix.mul_one]; abel
        rw [e]; exact smallEntries_add (smL hε (SymplecticTransfer.mem_integralGLSubgroup.1 ha.1).1 hb.2) ha.2⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e : (a⁻¹).val - 1 = -((a⁻¹).val * (a.val - 1)) := by
          rw [Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]; abel
        rw [e]; intro i j; rw [Matrix.neg_apply, norm_neg]
        exact smL hε (SymplecticTransfer.mem_integralGLSubgroup.1 (inv_mem ha.1)).1 ha.2 i j⟩ }
  exact SetLike.ext_iff.1 T.closure_eq g
end SmallMatrixCongruence
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalUnipotentPart
open Matrix BlockMatrixUniqueness SmallMatrixCongruence
variable [Rank] {F : Fld} [NumberField F] {w : Pl F}
theorem smallEntries_of_blockMatrix {ε : ℝ} (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) (h : EntriesNormLeEpsilon ε (bm M)) : EntriesNormLeEpsilon ε M :=
  fun a b => by have := h (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b); simpa [bm] using this
theorem integral_of_blockMatrix (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) (h : SymplecticTransfer.IsIntegralMatrix₃ w (bm M)) : SymplecticTransfer.IsIntegralMatrix₃ w M :=
  fun a b => by have := h (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b); simpa [bm] using this
theorem uPart (g u : GL (Fin (2 * Rank.r)) (Fv F w)) (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    (hU : AutomorphicCohomology.SgU (n := Rank.r) u) (hM : AutomorphicCohomology.SgM (n := Rank.r) (g * u⁻¹)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ a b : Fin (2 * Rank.r), a.val < Rank.r → Rank.r ≤ b.val → ‖g.val a b‖ ≤ ε) :
    u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ∧ EntriesNormLeEpsilon ε (u.val - 1) := by
  have e : g = (g * u⁻¹) * u := by group
  have f1 := fac g _ u hM hU e
  set M1 := (bm (g * u⁻¹).val).toBlocks₁₁
  set X := (bm u.val).toBlocks₁₂
  have hH : bm (g⁻¹).val * bm g.val = 1 := by rw [← blockMatrix_mul₄, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockMatrix_one₃]
  have h11 : (bm (g⁻¹).val).toBlocks₁₁ * M1 = 1 := by
    have := congrArg toBlocks₁₁ hH
    rw [f1, ← fromBlocks_toBlocks (bm (g⁻¹).val), fromBlocks_multiply] at this
    have t1 : (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)).toBlocks₁₁ = 1 := by
      ext i j; simp [toBlocks₁₁, one_apply]
    rw [t1] at this
    simpa using this
  have hX : X = (bm (g⁻¹).val).toBlocks₁₁ * (M1 * X) := by rw [← Matrix.mul_assoc, h11, Matrix.one_mul]
  have g12 : ∀ ε' : ℝ, (∀ a b : Fin (2 * Rank.r), a.val < Rank.r → Rank.r ≤ b.val → ‖g.val a b‖ ≤ ε') →
      EntriesNormLeEpsilon ε' (M1 * X) := fun ε' h i j => by
    have h0 := congrFun (congrFun f1 (.inl i)) (.inr j)
    rw [fromBlocks_apply₁₂] at h0
    rw [← h0]; exact h _ _ (blockIndex_inl_lt_rank i) (SiegelLeviMatrix.rank_le_blockIndex_inr j)
  have hI : SymplecticTransfer.IsIntegralMatrix₃ w (bm (g⁻¹).val).toBlocks₁₁ := fun i j => (SymplecticTransfer.mem_integralGLSubgroup.1 (inv_mem hg)).1 _ _
  have hXε : EntriesNormLeEpsilon ε X := by rw [hX]; exact smL hε hI (g12 ε hs)
  have hX1 : EntriesNormLeEpsilon 1 X := by
    rw [hX]; exact smL zero_le_one hI (g12 1 fun a b _ _ => (SymplecticTransfer.mem_integralGLSubgroup.1 hg).1 a b)
  have hb := bm_of_sgU u hU
  refine ⟨SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨integral_of_blockMatrix _ ?_, ?_⟩, smallEntries_of_blockMatrix _ ?_⟩
  · rw [hb]
    rintro (i | i) (j | j)
    · simp only [fromBlocks_apply₁₁, one_apply]; split_ifs <;> simp
    · exact hX1 i j
    · simp
    · simp only [fromBlocks_apply₂₂, one_apply]; split_ifs <;> simp
  · rw [← Matrix.det_submatrix_equiv_self IwahoriModel.VH.ix4 u.val]
    change ‖(bm u.val).det‖ = 1
    rw [hb, det_fromBlocks_zero₂₁]; simp
  · have e2 : bm (u.val - 1) = fromBlocks 0 X 0 0 := by
      rw [show bm (u.val - 1) = bm u.val - bm 1 from rfl, blockMatrix_one₃, hb]
      refine Matrix.ext fun a b => ?_
      rcases a with i | i <;> rcases b with j | j
      · simp [one_apply]
      · rw [Matrix.sub_apply, fromBlocks_apply₁₂, fromBlocks_apply₁₂, one_apply_ne Sum.inl_ne_inr, sub_zero]
      · simp [one_apply]
      · simp [one_apply]
    rw [e2]
    rintro (i | i) (j | j)
    · simp [hε]
    · exact hXε i j
    · simp [hε]
    · simp [hε]
end LocalUnipotentPart
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
theorem localUnipotentFactor_holds : LocalUnipotentStatements.LocalUnipotentFactor := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy w hw g u hg hP hU hM
  by_cases h0 : w = w₀
  · subst h0; exact BlockMatrixUniqueness.caseZero hy.isCuspidalType₂ g u hg hP hU hM
  by_cases h1 : w = cP w₀
  · subst h1
    rw [hy.top] at hg ⊢
    exact (LocalUnipotentPart.uPart g u hg hU hM zero_le_one (fun a b _ _ => (SymplecticTransfer.mem_integralGLSubgroup.1 hg).1 a b)).1
  · rw [hy.level_eq_congruence w hw h0 h1] at hg ⊢
    obtain ⟨hK, hS⟩ := (SmallMatrixCongruence.mem_principalCongruence_iff_integral _ _ g).1 hg
    refine (SmallMatrixCongruence.mem_principalCongruence_iff_integral _ _ u).2 (LocalUnipotentPart.uPart g u hK hU hM (SmallMatrixCongruence.qpos (w := w) 0 _) fun a b ha hb => ?_)
    have hab : a ≠ b := by rintro rfl; omega
    have := hS a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UpperRightBlock
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}
def IsUpperRightBlockSupported {K : Type} [Zero K] (n : ℕ) (N : Matrix (Fin (2 * n)) (Fin (2 * n)) K) : Prop :=
  ∀ a b : Fin (2 * n), ¬ (a.val < n ∧ n ≤ b.val) → N a b = 0
theorem mul_eq_zero_of_isUpperRightBlockSupported {K : Type} [CommRing K] {N M : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hN : IsUpperRightBlockSupported n N) (hM : IsUpperRightBlockSupported n M) :
    N * M = 0 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : b.val < n
  · rw [hN a b (fun e => absurd e.2 (by omega)), zero_mul]
  · rw [hM b c (fun e => h e.1), mul_zero]
theorem isUpperRightBlockSupported_sub {K : Type} [CommRing K] {N M : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hN : IsUpperRightBlockSupported n N) (hM : IsUpperRightBlockSupported n M) :
    IsUpperRightBlockSupported n (N - M) := fun a b h => by rw [Matrix.sub_apply, hN a b h, hM a b h, sub_zero]
theorem inv_val {K : Type} [CommRing K] {g : GL (Fin (2 * n)) K} {N : Matrix (Fin (2 * n)) (Fin (2 * n)) K}
    (hN : IsUpperRightBlockSupported n N) (hg : g.val = 1 + N) : (g⁻¹).val = 1 - N := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hg, add_mul, one_mul, mul_sub, mul_one, mul_eq_zero_of_isUpperRightBlockSupported hN hN]
  abel
theorem integralMatrix_one_add {N : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ a b, ‖N a b‖ ≤ δ) : SymplecticTransfer.IsIntegralMatrix₃ w (1 + N) := fun a b => by
  rw [Matrix.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((h a b).trans hδ))
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem unipotent_mem_integralGL_of_norm_le {g : GL (Fin (2 * n)) (Fv F w)} {N : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hN : IsUpperRightBlockSupported n N)
    (hg : g.val = 1 + N) {δ : ℝ} (hδ : δ ≤ 1) (h : ∀ a b, ‖N a b‖ ≤ δ) : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n)) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨hg ▸ integralMatrix_one_add hδ h, ?_⟩
  rw [inv_val hN hg, sub_eq_add_neg]
  exact integralMatrix_one_add hδ fun a b => by rw [Matrix.neg_apply, norm_neg]; exact h a b
theorem mem_principalCongruence_of_upperRight {g : GL (Fin (2 * n)) (Fv F w)} {N : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hN : IsUpperRightBlockSupported n N)
    (hg : g.val = 1 + N) {δ : ℝ} (hδ : δ ≤ 1) (h : ∀ a b, ‖N a b‖ ≤ δ) (M : ℕ) (hM : δ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) M := by
  refine Subgroup.subset_closure ⟨unipotent_mem_integralGL_of_norm_le hN hg hδ h, fun a b => ?_⟩
  rw [hg, add_sub_cancel_left]
  exact (h a b).trans hM
end UpperRightBlock
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentFunctionalApproximation
open UpperRightBlock
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}
theorem lam_near {J : Subgroup (GL (Fin (2 * n)) (Fv F w))} {p k : ℕ} (lam : J →* Multiplicative (ZMod (p ^ k))) {r₁ : ℕ}
    (hd : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₁, ∃ h : g ∈ J, lam ⟨g, h⟩ = 1) (u : J) (hu : AutomorphicCohomology.SgU u.1)
    {g : GL (Fin (2 * n)) (Fv F w)} {N : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)} (hN : IsUpperRightBlockSupported n N)
    (hg : g.val = 1 + N) {δ : ℝ} (hδ : δ ≤ 1) (hr : δ ≤ (SymplecticTransfer.qv w)⁻¹ ^ r₁)
    (h : ∀ a b, ‖N a b - (u.1.val - 1) a b‖ ≤ δ) : ∃ hg' : g ∈ J, lam ⟨g, hg'⟩ = lam u := by
  have hNu : IsUpperRightBlockSupported n (u.1.val - 1) := fun a b h => by rw [Matrix.sub_apply, hu a b h, sub_self]
  have hu' : u.1.val = 1 + (u.1.val - 1) := by abel
  have hv : (u.1⁻¹ * g).val = 1 + (N - (u.1.val - 1)) := by
    rw [Units.val_mul, inv_val hNu hu', hg, sub_mul, one_mul, mul_add, mul_one, mul_eq_zero_of_isUpperRightBlockSupported hNu hN]
    abel
  obtain ⟨hvJ, hlv⟩ := hd _ (mem_principalCongruence_of_upperRight (isUpperRightBlockSupported_sub hN hNu) hv hδ (fun a b => by rw [Matrix.sub_apply]; exact h a b) r₁ hr)
  have e : g = u.1 * (u.1⁻¹ * g) := by rw [mul_inv_cancel_left]
  have hgJ : g ∈ J := by rw [e]; exact J.mul_mem u.2 hvJ
  refine ⟨hgJ, ?_⟩
  have e' : (⟨g, hgJ⟩ : J) = u * ⟨_, hvJ⟩ := Subtype.ext e
  rw [e', map_mul, hlv, mul_one]
end UnipotentFunctionalApproximation
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent ix4 siegel)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace NilpotentBlockIndices
open UpperRightBlock
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem val_blockIndex_inl (i : Fin Rank.r) : (ix4 (Sum.inl i)).val = i.val := by
  simp [IwahoriModel.VH.ix4]
theorem rank_le_val_blockIndex_inr (i : Fin Rank.r) : Rank.r ≤ (ix4 (Sum.inr i)).val := by
  simp [IwahoriModel.VH.ix4]
def skewHermitianDifference (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) : UnitaryLift.Skew Rank.r E :=
  ⟨Y - Yᴴ, by rw [skewAdjoint.mem_iff, star_sub, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    conjTranspose_conjTranspose, neg_sub]⟩
def elt (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) : UUq E := UnitaryLift.nH (skewHermitianDifference Y)
def nl (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w) :=
  Matrix.of fun a b => toV w ((fromBlocks 0 (Y - Yᴴ) 0 0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) E) (ix4.symm a) (ix4.symm b))
theorem ent (w : Pl E) (y : IwahoriModel.VH.UUa E) (p q) : AutomorphicRepresentationsGL.ev w (y.1.val p q) = (unitaryLocalComponent w y).val (ix4 p) (ix4 q) := by
  show AutomorphicRepresentationsGL.ev w (y.1.val p q) = (y.1.val.map (AutomorphicRepresentationsGL.ev w)) (ix4.symm (ix4 p)) (ix4.symm (ix4 q))
  simp
theorem cmp_val (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) : (unitaryLocalComponent w (rationalToAdelicUnitary₂ E (elt Y))).val = 1 + nl w Y := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [← ent]
  show toV w (UnitaryLift.mat (elt Y) p q) = _
  rw [elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.add_apply, nl, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j <;> simp [skewHermitianDifference, Matrix.one_apply, apply_ite (toV w)]
theorem nl_isUR (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) : IsUpperRightBlockSupported Rank.r (nl w Y) := fun a b h => by
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [nl, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j
  · simp
  · exact absurd ⟨(val_blockIndex_inl i).trans_lt i.2, rank_le_val_blockIndex_inr j⟩ h
  · simp
  · simp
theorem nl_apply_inl_inr (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) (i j : Fin Rank.r) :
    nl w Y (ix4 (Sum.inl i)) (ix4 (Sum.inr j)) = toV w (Y i j) - toV w (star (Y j i)) := by
  rw [nl, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp
end NilpotentBlockIndices
end WeightedShifting
end
end
