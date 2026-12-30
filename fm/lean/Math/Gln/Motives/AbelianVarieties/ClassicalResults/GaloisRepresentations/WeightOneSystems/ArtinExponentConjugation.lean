import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.LocalStatements

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry Matrix

theorem finrank_eq_of_comp {n : ℕ} (s : ℂ ≃+* ℂ) {U U' : Submodule ℂ (Fin n → ℂ)} (h : ∀ v, v ∈ U ↔ s ∘ v ∈ U') :
    Module.finrank ℂ U' = Module.finrank ℂ U :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv s
    { (Equiv.piCongrRight fun _ => s.toEquiv).subtypeEquiv h with map_add' := fun a b => Subtype.ext (funext fun i => map_add s (a.1 i) (b.1 i)) }
    s.bijective fun c a => Subtype.ext (funext fun i => map_mul s c (a.1 i))).symm

theorem mem_ker_map {n : ℕ} (s : ℂ ≃+* ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (v) :
    v ∈ LinearMap.ker M.mulVecLin ↔ s ∘ v ∈ LinearMap.ker (s.toRingHom.mapMatrix M).mulVecLin :=
  funext_iff.trans ((forall_congr' fun i => s.map_eq_zero_iff.symm.trans
    (Eq.congr_left (s.toRingHom.map_mulVec M v i))).trans funext_iff.symm)

theorem l_conjugate : LConjugate := fun x n a s V h => by
  have level (N) : IsLevel (V.map s.toRingHom) N ↔ IsLevel V N :=
    and_congr_right fun _ => forall₃_congr fun g _ _ => (s.mapMatrix (m := Fin n)).map_eq_one_iff (x := V.ρ g)
  have inv (v) : v ∈ V.inv ↔ s ∘ v ∈ (V.map s.toRingHom).inv := by
    simp only [WeilDeligneTheory.WeilDeligneRep₂.inv, Submodule.mem_iInf]
    refine forall₂_congr fun g _ => (mem_ker_map s _ v).trans ?_
    rw [map_sub, map_one]
    rfl
  have invN (v) : v ∈ V.invN ↔ s ∘ v ∈ (V.map s.toRingHom).invN := and_congr (inv v) (mem_ker_map s _ v)
  have ch (g) : WeilDeligneTheory.ch (V.map s.toRingHom).ρ g = s (WeilDeligneTheory.ch V.ρ g) := by
    simp only [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃]
    split
    · exact (map_sum s _ _).symm
    · exact (map_zero s).symm
  refine ⟨h.1.imp fun N => (level N).2, fun N l => ?_⟩
  have := congrArg s (h.2 N ((level N).1 l))
  rw [map_sub, map_add, map_natCast, map_natCast, map_natCast, TotallyRealModularity.EllipticConductor.artin, map_div₀, map_natCast] at this
  rw [this, finrank_eq_of_comp s inv, finrank_eq_of_comp s invN, TotallyRealModularity.EllipticConductor.artin]
  congr 3
  refine (s.toAddEquiv.map_finsum _).trans (finsum_congr fun g => ?_)
  rw [ch, ch, ← map_sub, ← map_natCast s, ← map_mul, map_natCast]
  rfl

end AbelianMotives.ClassicalResults₂.WeightOneSystems
