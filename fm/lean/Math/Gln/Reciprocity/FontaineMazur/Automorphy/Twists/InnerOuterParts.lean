import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeSlopes
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IdempotentCut
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] {M r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {v : Place E}

section

variable {A B : Type} [CommRing A] [CommRing B] {e : A} (he : IsIdempotentElem e)

def part : GL ι A →* GL ι A := Units.map
  { toFun := fun x : Matrix ι ι A => (e • x + (1 - e) • 1 : Matrix ι ι A)
    map_one' := by simp [← add_smul]
    map_mul' := fun x y => by
      simp [add_mul, mul_add, smul_smul, he.eq, he.one_sub.eq, he.mul_one_sub_self, he.one_sub_mul_self] }

theorem part_val (g : GL ι A) : (part he g).val = e • g.val + (1 - e) • 1 := rfl

theorem part_apply (g : GL ι A) (i j : ι) : (part he g).val i j = e * g.val i j + (1 - e) * (1 : Matrix ι ι A) i j := rfl

theorem map_part_of_one (f : A →+* B) (h : f e = 1) (g : GL ι A) :
    GeneralLinearGroup.map f (part he g) = GeneralLinearGroup.map f g := by
  ext i j; simp [part_apply, h]

theorem map_part_of_zero (f : A →+* B) (h : f e = 0) (g : GL ι A) : GeneralLinearGroup.map f (part he g) = 1 := by
  ext i j; simp [part_apply, h, Matrix.one_apply, apply_ite f]

theorem unitriangular_part {u : GL (Fin r) A} (hu : SymplecticTransfer.UniT u) : SymplecticTransfer.UniT (part he u) := fun i j h => by
  rw [part_apply, hu i j h]; convert (by intro x; ring : ∀ x, e * x + (1 - e) * x = x) _

theorem continuous_part [TopologicalSpace A] [IsTopologicalRing A] : Continuous (part (ι := ι) he) :=
  Continuous.units_map _ (show Continuous fun x : Matrix ι ι A => e • x + (1 - e) • 1 by fun_prop)

variable [StarRing A] (hs : star e = e)

def unitaryPart₂ : GG r A →* GG r A :=
  ((part he).comp (Subgroup.subtype _)).codRestrict _ fun g => UnitaryConverseTheorem.KernelLocalCharacters.cut_unit e he hs _ _ g.2

theorem unitaryPart_eq_cut (g : GG r A) : unitaryPart₂ he hs g = UnitaryConverseTheorem.KernelLocalCharacters.cut e he hs g := Subtype.ext (Units.ext rfl)

theorem unitaryPart_leviElement (y : GL (Fin r) A) : unitaryPart₂ he hs (mG y) = mG (part he y) := by
  refine Subtype.ext (Units.ext ?_)
  change e • mat (mG y) + (1 - e) • 1 = mat (mG _)
  rw [UnitaryLift.mat_oddLevi, UnitaryLift.mat_oddLevi, ← map_inv, part_val, part_val]
  generalize (y⁻¹).val = z
  ext ((i | i) | i) ((j | j) | j) <;> simp [hs, Matrix.one_apply]

end

theorem adele_ext' {x y : Adele E} (h : x.1 = y.1) (h' : ∀ v, at_ v x = at_ v y) : x = y := Prod.ext h (AutomorphicRepresentationsGL.ext_ev h')

theorem ext_places {g g' : GL ι (Adele E)}
    (h : GeneralLinearGroup.map (RingHom.fst _ _) g = GeneralLinearGroup.map (RingHom.fst _ _) g')
    (h' : ∀ v, GeneralLinearGroup.map (at_ v) g = GeneralLinearGroup.map (at_ v) g') : g = g' :=
  Units.ext (Matrix.ext fun i j => adele_ext' (congrArg (·.val i j) h) fun v => congrArg (·.val i j) (h' v))

theorem norm_nat_le (v : Place E) (N : ℕ) : ‖(N : v.adicCompletion E)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ N

variable (E M) in
def outerOne : Adele E := (0, ⟨fun v => if Divides v M then 0 else 1, .of_forall fun v => by
  dsimp only; split_ifs; exacts [zero_mem _, one_mem _]⟩)

@[simp] theorem outerOne_fst : (outerOne E M).1 = 0 := rfl

@[simp] theorem at_outerOne (v : Place E) : at_ v (outerOne E M) = if Divides v M then 0 else 1 := rfl

theorem outerOne_idem : IsIdempotentElem (outerOne E M) :=
  adele_ext' (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

variable (M) in
def outerPart : GL ι (Adele E) →* GL ι (Adele E) := part (outerOne_idem (M := M))

variable (M) in
def innerPart : GL ι (Adele E) →* GL ι (Adele E) := part (outerOne_idem (M := M)).one_sub

section

variable (g g' : GL ι (Adele E))

@[simp] theorem fst_outerPart : GeneralLinearGroup.map (RingHom.fst _ _) (outerPart M g) = 1 := map_part_of_zero _ _ rfl _

@[simp] theorem fst_innerPart :
    GeneralLinearGroup.map (RingHom.fst _ _) (innerPart M g) = GeneralLinearGroup.map (RingHom.fst _ _) g :=
  map_part_of_one _ _ (by simp) _

@[simp] theorem at_outerPart (v : Place E) :
    GeneralLinearGroup.map (at_ v) (outerPart M g) = if Divides v M then 1 else GeneralLinearGroup.map (at_ v) g := by
  split_ifs with h
  exacts [map_part_of_zero _ _ (by simp [h]) _, map_part_of_one _ _ (by simp [h]) _]

@[simp] theorem at_innerPart (v : Place E) :
    GeneralLinearGroup.map (at_ v) (innerPart M g) = if Divides v M then GeneralLinearGroup.map (at_ v) g else 1 := by
  split_ifs with h
  exacts [map_part_of_one _ _ (by simp [h]) _, map_part_of_zero _ _ (by simp [h]) _]

theorem isInner_innerPart : IsInner M (innerPart M g) := fun v h => by simp [h]

theorem isOuter_outerPart : IsOuter M (outerPart M g) := ⟨by simp, fun v h => by simp [h]⟩

@[simp] theorem inner_mul_outer : innerPart M g * outerPart M g = g :=
  ext_places (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

@[simp] theorem inner_inner : innerPart M (innerPart M g) = innerPart M g :=
  ext_places (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

@[simp] theorem inner_outer : innerPart M (outerPart M g) = 1 :=
  ext_places (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

@[simp] theorem outer_inner : outerPart M (innerPart M g) = 1 :=
  ext_places (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

@[simp] theorem outer_outer : outerPart M (outerPart M g) = outerPart M g :=
  ext_places (by simp) fun v => by by_cases h : Divides v M <;> simp [h]

variable {g g'} (M) in
theorem ext_parts (h : innerPart M g = innerPart M g') (h' : outerPart M g = outerPart M g') : g = g' := by
  rw [← inner_mul_outer (M := M) g, h, h', inner_mul_outer]

@[simp] theorem outer_mul_inner : outerPart M g * innerPart M g = g :=
  ext_parts M (by simp only [map_mul]; simp) (by simp only [map_mul]; simp)

variable {g} in
theorem IsOuter.inner_eq (h : IsOuter M g) : innerPart M g = 1 :=
  ext_places (by simp [h.1]) fun v => by simpa using h.2 v

variable {g} in
theorem IsInner.outer_eq (h : IsInner M g) : outerPart M g = 1 := ext_places (by simp) fun v => by simpa using h v

theorem outerPart_entry (v : Place E) (i j : ι) :
    at_ v ((outerPart M g).val i j) = if Divides v M then (1 : Matrix ι ι _) i j else at_ v (g.val i j) := by
  refine (congrArg (·.val i j) (at_outerPart g v)).trans ?_
  split_ifs <;> rfl

theorem innerPart_entry (v : Place E) (i j : ι) :
    at_ v ((innerPart M g).val i j) = if Divides v M then at_ v (g.val i j) else (1 : Matrix ι ι _) i j := by
  refine (congrArg (·.val i j) (at_innerPart g v)).trans ?_
  split_ifs <;> rfl

theorem outerPart_entry_fst (i j : ι) : ((outerPart M g).val i j).1 = (1 : Matrix ι ι _) i j :=
  congrArg (·.val i j) (fst_outerPart g)

theorem innerPart_entry_fst (i j : ι) : ((innerPart M g).val i j).1 = (g.val i j).1 :=
  congrArg (·.val i j) (fst_innerPart g)

theorem outerPart_det (v : Place E) : at_ v (outerPart M g).val.det = if Divides v M then 1 else at_ v g.val.det := by
  rw [RingHom.map_det, RingHom.map_det]
  refine (congrArg (·.val.det) (at_outerPart g v)).trans ?_
  split_ifs
  exacts [det_one, rfl]

theorem outerPart_det_fst : (outerPart M g).val.det.1 = 1 :=
  ((RingHom.fst (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map_det (outerPart M g).val).trans ((congrArg (·.val.det) (fst_outerPart (M := M) g)).trans det_one)

end

variable [IsCMField E]

theorem norm_at_star (v : Place E) (x : Adele E) : ‖at_ v (star x)‖ = ‖at_ (UnitaryLift.cP v) x‖ := by
  refine (congrArg (fun y => ‖UnitaryLift.evO (UnitaryLift.atO v) y‖) (UnitaryLift.adeleProjection_star (UnitaryLift.orb v) x)).trans ?_
  exact UnitaryLift.norm_cL (AutomorphyLiftingStatement.cPl_cPl v) _

theorem divides_conjugatePlace_iff : Divides (UnitaryLift.cP v) M ↔ Divides v M := by
  have := norm_at_star v (M : Adele E)
  rw [star_natCast, map_natCast, map_natCast] at this
  rw [← norm_natCast_lt_one_iff, ← norm_natCast_lt_one_iff, this]

theorem star_outerOne : star (outerOne E M) = outerOne E M := by
  refine adele_ext' (by simp) fun v => ?_
  by_cases h : Divides v M
  · simpa [h, divides_conjugatePlace_iff] using norm_at_star v (outerOne E M)
  · simpa [h, divides_conjugatePlace_iff, sub_eq_zero] using norm_at_star v (outerOne E M - 1)

variable (M) in
def outerU : UnitaryLift.AdelicOddUnitary E r →* UnitaryLift.AdelicOddUnitary E r := unitaryPart₂ (outerOne_idem (M := M)) star_outerOne

variable (M) in
def innerU : UnitaryLift.AdelicOddUnitary E r →* UnitaryLift.AdelicOddUnitary E r := unitaryPart₂ (outerOne_idem (M := M)).one_sub (by simp [star_outerOne])

variable (g g' : UnitaryLift.AdelicOddUnitary E r)

theorem val_innerU : (innerU M g).1 = innerPart M g.1 := rfl

theorem val_outerU : (outerU M g).1 = outerPart M g.1 := rfl

@[simp] theorem innerU_mul_outerU : innerU M g * outerU M g = g := Subtype.ext (inner_mul_outer _)

@[simp] theorem innerU_innerU : innerU M (innerU M g) = innerU M g := Subtype.ext (inner_inner _)

@[simp] theorem innerU_outerU : innerU M (outerU M g) = 1 := Subtype.ext (inner_outer _)

@[simp] theorem outerU_innerU : outerU M (innerU M g) = 1 := Subtype.ext (outer_inner _)

@[simp] theorem outerU_outerU : outerU M (outerU M g) = outerU M g := Subtype.ext (outer_outer _)

@[simp] theorem unitaryInner_leviElement (y : G E r) : innerU M (mG y) = mG (innerPart M y) := unitaryPart_leviElement ..

@[simp] theorem unitaryOuter_leviElement (y : G E r) : outerU M (mG y) = mG (outerPart M y) := unitaryPart_leviElement ..

@[fun_prop] theorem continuous_innerU : Continuous (innerU (E := E) (r := r) M) :=
  ((continuous_part (outerOne_idem (M := M)).one_sub).comp continuous_subtype_val).subtype_mk _

theorem characterArg_unitaryInner : whittakerArgument (innerU M g) = (1 - outerOne E M) * whittakerArgument g := by
  rw [innerU, unitaryPart_eq_cut]; exact UnitaryConverseTheorem.KernelLocalCharacters.unipotentArg_cut g

variable {g g'}

variable (M) in
theorem eq_of_unitaryInner_eq_of_unitaryOuter_eq (h : innerU M g = innerU M g') (h' : outerU M g = outerU M g') : g = g' := by
  rw [← innerU_mul_outerU (M := M) g, h, h', innerU_mul_outerU]

theorem innerU_mem (h : g ∈ OddUnitaryBorelRadical r (Adele E)) : innerU M g ∈ OddUnitaryBorelRadical r (Adele E) := by
  rw [innerU, unitaryPart_eq_cut]; exact UnitaryConverseTheorem.KernelLocalCharacters.cut_mem_unipotent h

theorem outerU_mem (h : g ∈ OddUnitaryBorelRadical r (Adele E)) : outerU M g ∈ OddUnitaryBorelRadical r (Adele E) := by
  rw [outerU, unitaryPart_eq_cut]; exact UnitaryConverseTheorem.KernelLocalCharacters.cut_mem_unipotent h

end FontaineMazurTheory.Automorphy.Twists
