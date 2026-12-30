import Gln.GaussianModel.RankTwo.Lattices.CounterexampleDatum

noncomputable section
namespace RankTwoForms
open NumberField MeasureTheory
open GaussianFoundations.Motives (Qbar)

abbrev Fld : Type := datum.F
abbrev FldInt : Type := 𝓞 Fld
abbrev fldDeg : ℕ := Module.finrank ℚ Fld
theorem fldDeg_pos : 0 < fldDeg := Module.finrank_pos

def intEmb : FldInt →+* Qbar := datum.emb.comp (algebraMap _ _)

abbrev Arch : Type := ArchOf Fld

def ModN : Type := FldInt ⧸ datum.N

open Classical in
instance : NormedCommRing ModN :=
  letI i : CommRing ModN := inferInstanceAs (CommRing (FldInt ⧸ _))
  { (1 : RingNorm ModN).toNormedRing, i with }
instance : Finite ModN := Ideal.finiteQuotientOfFreeOfNeBot _ datum.N_ne_bot

def toModN : FldInt →+* ModN := Ideal.Quotient.mk _
def toArch : Fld →+* Arch := ArchOf.ofField
theorem toArch_apply (x v) : toArch x v = v.embedding x := rfl

irreducible_def intBasis : Module.Basis (Fin fldDeg) ℤ FldInt := Module.finBasisOfFinrankEq _ _ (RingOfIntegers.rank Fld)
irreducible_def ModN.mass : NNReal := ((volume (parallelepiped fun i => toArch (intBasis i))).toNNReal * Nat.card ModN)⁻¹
instance : MeasureSpace ModN := letI : MeasurableSpace ModN := ⊤; ⟨ModN.mass • .count⟩
instance : BorelSpace ModN := ⟨borel_eq_top_of_discrete.symm⟩

abbrev Adele : Type := Arch × ModN

instance : ProperSpace ModN := proper_of_compact
instance : ProperSpace Adele := inferInstance
instance : SecondCountableTopology Adele := inferInstance
instance : BorelSpace Adele := inferInstance
instance : BorelSpace (Fin 2 → Adele) := Pi.borelSpace
instance : NormOneClass Adele := ⟨by
  classical
  rw [Prod.norm_def, Prod.fst_one, norm_one, max_eq_left_iff]
  exact (by split_ifs <;> simp : (if (1 : ModN) = 0 then 0 else 1 : ℝ) ≤ 1)⟩

def toAdele : FldInt →+* Adele := (toArch.comp (algebraMap _ _)).prod toModN
instance : Coe FldInt Adele := ⟨toAdele⟩
instance : Algebra FldInt Adele := toAdele.toAlgebra

def auxMu : FldInt := datum.mu
@[simp] theorem toModN_auxMu : toModN auxMu = 1 := Ideal.Quotient.eq.2 datum.mu_mem
@[simp] theorem auxMu_ne_zero : auxMu ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun i _ => (datum.aux i).ne_bot) (datum.span_mu.symm.trans (Ideal.span_singleton_eq_bot.2 e))

abbrev Cls : Type := Fin datum.k → ℤ
def auxPow (c : Cls) : FractionalIdeal (nonZeroDivisors FldInt) Fld := ∏ i, ((datum.aux (some i)).asIdeal : FractionalIdeal _ Fld) ^ c i
def auxNorm (c : Cls) : ℝ := Real.exp (∑ i, c i * Real.log (datum.aux (some i)).asIdeal.absNorm)

def AuxInt : Subalgebra FldInt Fld := Localization.subalgebra.ofField Fld (.powers auxMu) (powers_le_nonZeroDivisors_of_noZeroDivisors auxMu_ne_zero)
instance : IsLocalization.Away auxMu AuxInt := Localization.subalgebra.isLocalization_ofField ..
def auxAdele : AuxInt →+* Adele := (toArch.comp AuxInt.val.toRingHom).prod (IsLocalization.Away.lift auxMu (g := toModN) (by simp))
@[simp] theorem auxAdele_fst (x) : (auxAdele x).1 = toArch x := rfl
@[simp] theorem auxAdele_int (a : FldInt) : auxAdele (algebraMap _ _ a) = a := Prod.ext rfl (IsLocalization.Away.lift_eq ..)

abbrev Angle : Type := Adele ⧸ (1 : Submodule FldInt Adele)
instance : Coe Adele Angle := ⟨Submodule.Quotient.mk⟩

end RankTwoForms
