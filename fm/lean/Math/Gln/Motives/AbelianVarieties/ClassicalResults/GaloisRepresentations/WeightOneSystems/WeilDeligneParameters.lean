import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.LocalStatements
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.SemisimpleMatrices
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open ReciprocityAllWeights.LocalGlobalCompatibility SymmetricPowerDeduction.Loc

variable {x : WeilDeligneTheory.Pt} {n : ℕ}

theorem iso_map {E L : Type} [Field E] [Field L] {V U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E n} (h : V.Iso U) (γ : E →+* L) : (V.map γ).Iso (U.map γ) := by
  obtain ⟨X, N, eq⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map γ X, ?_, fun g => ?_⟩
  · have := congrArg γ.mapMatrix N
    rw [map_mul, map_mul] at this
    exact this
  · have := congrArg γ.mapMatrix (eq g)
    rw [map_mul, map_mul] at this
    exact this

theorem isFrobeniusSemisimplification_map {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} (h : V.IsFrobeniusSemisimplification V') (γ : ℂ →+* ℂ) : (V.map γ).IsFrobeniusSemisimplification (V'.map γ) := by
  obtain ⟨N, Φ, u, frob, nil, comm, ss, eq⟩ := h
  have comm' : Commute (Matrix.GeneralLinearGroup.map γ u).val ((V.map γ).ρ Φ) := by
    have := comm.map γ.mapMatrix
    exact this
  refine ⟨congrArg (·.map γ) N, Φ, Matrix.GeneralLinearGroup.map γ u, frob, ?_, comm', ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsSemisimple.map ss γ, fun g => ?_⟩
  · have := nil.map γ.mapMatrix
    rw [map_sub, map_one] at this
    exact this
  · have := congrArg γ.mapMatrix (eq g)
    rw [map_mul] at this
    rw [← map_zpow]
    exact this

theorem par_map {V U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} (h : V.par = U.par) (γ : ℂ →+* ℂ) : (V.map γ).par = (U.map γ).par := by
  have F := WeilDeligneTheory.P.parFacts
  obtain ⟨⟨V', hV⟩, kV⟩ := F.fss x n V
  obtain ⟨⟨U', hU⟩, kU⟩ := F.fss x n U
  rw [← ((F.fss x n _).2 _ (isFrobeniusSemisimplification_map hV γ)).2, ← ((F.fss x n _).2 _ (isFrobeniusSemisimplification_map hU γ)).2]
  exact (F.inj x n _ _).1 (iso_map ((F.inj x n _ _).2 (kV _ hV).1 (kU _ hU).1 ((kV _ hV).2.trans (h.trans (kU _ hU).2.symm))) γ)

theorem unr_sup (φ : WeilDeligneTheory.Par x) : Unr (sup φ) ↔ ∀ a ∈ φ, WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := by
  refine ⟨fun h a mem => ?_, fun h b mem => ?_⟩
  · exact (h _ (Multiset.mem_bind.2 ⟨a, mem, Multiset.mem_map_of_mem _ (Multiset.mem_range.2 (Nat.succ_pos _))⟩)).2
  · obtain ⟨a, ha, k⟩ := Multiset.mem_bind.1 mem
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 k
    exact ⟨rfl, h a ha⟩

theorem trivial_iff (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : TrivialOnInertia V ↔ ∀ a ∈ V.par, WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := by
  have F := WeilDeligneTheory.P.parFacts
  refine .trans ⟨fun h => ?_, fun h => ?_⟩ (unr_sup (x := x) V.par)
  · let V₀ : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n := ⟨V.ρ, 0, V.smooth, IsNilpotent.zero, fun _ => by simp⟩
    have unr := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of V₀ rfl h).1
    have same := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq V.par V₀.par).1 ((F.chP x n V).trans (F.chP x n V₀).symm)
    rw [AutomorphicRepresentationsGL.Lc.sup_unr unr] at same
    rw [same]
    exact unr
  · obtain ⟨U, -, par⟩ := F.surj x (sup (l := WeilDeligneTheory.locOf x) V.par)
    have triv := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr U (by rw [par]; exact h)).2
    have same := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq V.par U.par).2 (by rw [par, AutomorphicRepresentationsGL.Lc.sup_unr h])
    rw [F.chP, F.chP] at same
    have trace (g : x.W) : (V.ρ g).trace = (U.ρ g).trace :=
      (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ (fun g : x.W => (V.ρ g).trace) g.2).symm.trans ((congrFun same g).trans (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ (fun g : x.W => (U.ρ g).trace) g.2))
    obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.conj_I (x := x) (ρ := V.ρ) (ρ' := 1) V.smooth ⟨⊥, inferInstance, fun _ _ _ => rfl⟩ fun g mem => by
      have one := trace 1
      rw [map_one, map_one] at one
      rw [trace, triv g mem]
      exact one.symm
    refine fun g mem => (Units.mul_right_inj X).1 ((hX g mem).trans ?_)
    rw [MonoidHom.one_apply, one_mul, mul_one]

theorem form_iff (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v) (pos : 0 < n) :
    ((P.loc v).Sph ↔ Unr (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV k v)) (P.par (WeilDeligneTheory.ptV k v))) ∧ (IwahoriSpherical P v ↔ ∀ a ∈ P.par (WeilDeligneTheory.ptV k v), WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) ∧
    ∃ U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ n, U.IsFrobeniusSemisimple ∧ U.par = P.par (WeilDeligneTheory.ptV k v) := by
  have ops := LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal n (WeilDeligneTheory.ptV k v) P
  have ex := WeilDeligneTheory.P.parFacts.surj (WeilDeligneTheory.ptV k v) (P.par (WeilDeligneTheory.ptV k v))
  rw [ops.2.2.2.2.1] at ex
  obtain ⟨U, fss, par⟩ := ex
  refine ⟨ops.2.2.2.2.2.1, ?_, U, fss, par⟩
  rw [← par]
  exact (Iwahori.fixes_iff (x := WeilDeligneTheory.ptV k v) (V := U) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal pos (LocalCoefficients.locF_holds _ _ P v).1.1 par).trans (trivial_iff U)

theorem l_local : LLocal where
  back x L _ n ι V U h := by
    obtain ⟨X, N, eq⟩ := iso_map h ι.toRingHom
    have cancel (A : Matrix (Fin n) (Fin n) L) : (A.map ι.symm.toRingHom).map ι.toRingHom = A := Matrix.ext fun i j => ι.apply_symm_apply _
    exact ⟨X, (congrArg (X.val * ·) (cancel _)).symm.trans N, fun g => (congrArg (X.val * ·) (cancel _)).symm.trans (eq g)⟩
  map _ _ _ _ _ h := par_map h _
  unramified _ _ V := ⟨fun u => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of V u.1 u.2).1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr V⟩
  trivial _ _ := trivial_iff
  spherical k _ n P v y pos := by
    rw [(form_iff k n P v pos).1, (form_iff k n P v pos).2.1, (form_iff k n _ v pos).1, (form_iff k n _ v pos).2.1, par_twAbs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal pos]
    exact ⟨Multiset.forall_mem_map_iff, Multiset.forall_mem_map_iff⟩
  form := form_iff

end AbelianMotives.ClassicalResults₂.WeightOneSystems
