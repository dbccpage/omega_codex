import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology
open Automorphic.Tate (psi)

variable [Datum] {p q : Spot}

def val : ∀ p : Spot, Adele E →ₐ[E] (loc p).K
  | .inl v => ⟨ev v, ev_algebraMap v⟩
  | .inr w => @AlgHom.mk _ _ _ _ _ _ _ (Local.real w).algebra
    (((Pi.evalRingHom _ ⟨w, IsTotallyReal.isReal w⟩).comp (RingHom.fst _ _)).comp arch) fun a => by
      show (arch (algebraMap E _ a)).1 _ = _
      rw [arch_algebraMap]; rfl

theorem val_inl (v z) : val (.inl v) z = ev v z := rfl
theorem val_inr (w z) : val (.inr w) z = (arch z).1 ⟨w, IsTotallyReal.isReal w⟩ := rfl

@[fun_prop] theorem continuous_val (p) : Continuous fun z : Adele E => (val p z : (loc p).K) := by
  obtain v | w := p
  · exact continuous_ev v
  · show Continuous fun z : Adele E => (arch z).1 ⟨w, IsTotallyReal.isReal w⟩; fun_prop

instance : IsEmpty {w : InfinitePlace E // w.IsComplex} := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩

theorem ext_val {y z} (h : ∀ p, val p y = val p z) : y = z :=
  Adele.ext (Prod.ext (funext fun w => h (.inr w)) (Subsingleton.elim ..)) fun v => h (.inl v)

open Classical in
theorem arch_single (w a) : arch ((Local.real w).single a) = (Pi.single ⟨w, IsTotallyReal.isReal w⟩ a, 0) := arch_withArch _ 0

@[simp] theorem val_single : ∀ p a, val p ((loc p).single a) = a
  | .inl _, a => ev_adeleAt a
  | .inr w, a => by rw [val_inr, arch_single]; simp

theorem val_single_ne (h : p ≠ q) (a) : val p ((loc q).single a) = 0 := by
  obtain v | v := p <;> obtain w | w := q
  · exact ev_adeleAt_ne (by simpa using h) a
  · exact (ev_withArch ..).trans (map_zero _)
  · rw [val_inr, show arch ((loc (.inl w)).single a) = 0 from arch_adeleAt a]; rfl
  · rw [val_inr, arch_single]; simp [show v ≠ w by simpa using h]

@[simp] theorem val_unit (a) : val p ((loc p).unit a) = a := by simp [Local.unit, byOne_apply]
theorem val_unit_ne (h : p ≠ q) (a) : val p ((loc q).unit a) = 1 := by simp [Local.unit, byOne_apply, val_single_ne h]

theorem inorm_eq_val (x : Idele E) : inorm x = (∏ w, ‖val (.inr w) x‖) * ∏ᶠ v, ‖val (.inl v) x‖ := by
  rw [inorm_eq, mixedEmbedding.norm_apply]; congr 2; ext w
  rw [mixedEmbedding.normAtPlace_apply_of_isReal (IsTotallyReal.isReal w), IsTotallyReal.mult_eq, pow_one]; rfl

@[simp] theorem inorm_unit (a) : inorm ((loc p).unit a) = ‖a.1‖ := by
  have k {q} (h : q ≠ p) : ‖val q ((loc p).unit a)‖ = 1 := by rw [val_unit_ne h, norm_one]
  rw [inorm_eq_val]
  obtain v | w := p
  · rw [Finset.prod_eq_one fun _ _ => k (by simp), one_mul, finprod_eq_single _ v fun _ _ => k (by simpa), val_unit]
  · rw [finprod_eq_one_of_forall_eq_one fun _ => k (by simp), mul_one, Fintype.prod_eq_single w fun _ _ => k (by simpa), val_unit]

def part (p : Spot) : AdelicAlgebra →+* Alg (loc p).K := Alg.map (val p)

@[simp] theorem coords_part (x i) : Alg.coords (part p x) i = val p (Alg.coords x i) := Alg.repr_map ..
@[simp] theorem reducedNorm_adele_component (x) : reducedNorm₂ (part p x) = val p (reducedNorm₂ x) := reducedNorm_map₂ ..
@[simp] theorem reducedTrace_adele_component (x) : trd (part p x) = val p (trd x) := reducedTrace_map ..
@[simp] theorem part_smul (r : Adele E) (x) : part p (r • x) = val p r • part p x := Alg.map_smul ..
@[fun_prop] theorem continuous_part : Continuous (part p) := Alg.continuous_map (continuous_val p)

theorem ext_part {x y} (h : ∀ p, part p x = part p y) : x = y :=
  Alg.coords.injective (funext fun i => ext_val fun p => by rw [← coords_part, h, coords_part])

variable (P : Finset Spot)

def parts : AdelicAlgebra →+* ∀ p : P, Alg (loc p).K := RingHom.pi fun p => part p

@[simp] theorem parts_apply (x p) : parts P x p = part p x := rfl
@[fun_prop] theorem continuous_parts : Continuous (parts P) := continuous_pi fun _ => continuous_part

theorem ext_parts {x y} (i : ∀ p : P, part p x = part p y) (o : ∀ p ∉ P, part p x = part p y) : x = y :=
  ext_part fun p => (em (p ∈ P)).elim (fun h => i ⟨p, h⟩) (o p)

theorem exists_join : ∃ j : (∀ p : P, Alg (loc p).K) →ₙ+* AdelicAlgebra, Continuous j ∧ (∀ y (p : P), part p (j y) = y p) ∧ ∀ y, ∀ p ∉ P, part p (j y) = 0 := by
  let j (y : ∀ p : P, Alg (loc p).K) : AdelicAlgebra := Alg.coords.symm fun i => ∑ p : P, (loc p).single (Alg.coords (y p) i)
  have a (y) (p : P) : part p (j y) = y p := Alg.coords.injective <| funext fun i => by
    rw [coords_part, ContinuousLinearEquiv.apply_symm_apply, map_sum,
      Fintype.sum_eq_single p fun _ h => val_single_ne (Subtype.coe_injective.ne h.symm) _, val_single]
  have b (y p) (h : p ∉ P) : part p (j y) = 0 := Alg.coords.injective <| funext fun i => by
    rw [coords_part, ContinuousLinearEquiv.apply_symm_apply, map_sum, map_zero]
    exact Finset.sum_eq_zero fun q _ => val_single_ne (ne_of_mem_of_not_mem q.2 h).symm _
  have c : Continuous j := Alg.coords.symm.continuous.comp <| continuous_pi fun i => continuous_finsetSum _ fun p _ =>
    (loc p).continuous_single.comp ((continuous_apply i).comp (Alg.coords.continuous.comp (continuous_apply p)))
  refine ⟨⟨⟨j, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, c, a, b⟩ <;> apply ext_parts P <;> simp +contextual only [a, b, map_mul, map_add] <;> simp +contextual [b]

def join : (∀ p : P, Alg (loc p).K) →ₙ+* AdelicAlgebra := (exists_join P).choose

def glue : (∀ p : P, (loc p).G) →* AdelicAlgebraˣ := (Units.map (byOne (join P))).comp MulEquiv.piUnits.symm.toMonoidHom

def pieces : AdelicAlgebraˣ →* ∀ p : P, (loc p).G := MonoidHom.pi fun p => Units.map (part p).toMonoidHom

variable {P}

@[fun_prop] theorem continuous_join : Continuous (join P) := (exists_join P).choose_spec.1
@[simp] theorem part_join (y) (p : P) : part p (join P y) = y p := (exists_join P).choose_spec.2.1 y p
@[simp] theorem part_join_out (h : p ∉ P) (y) : part p (join P y) = 0 := (exists_join P).choose_spec.2.2 y p h
theorem val_glue (g) : (glue P g).1 = 1 + join P fun p => (g p).1 - 1 := rfl
@[simp] theorem part_glue (g) (p : P) : part p (glue P g) = g p := by simp [val_glue]
@[simp] theorem part_glue_out (h : p ∉ P) (g) : part p (glue P g) = 1 := by simp [val_glue, h]
@[simp] theorem val_pieces (g p) : (pieces P g p).1 = part p g := rfl
@[simp] theorem pieces_glue (g) : pieces P (glue P g) = g := funext fun p => Units.ext (part_glue g p)
@[simp] theorem parts_join (y) : parts P (join P y) = y := funext (part_join y)
@[fun_prop] theorem continuous_pieces : Continuous (pieces P) := continuous_pi fun _ => Units.continuous_map continuous_part

@[fun_prop] theorem continuous_glue : Continuous (glue P) := by
  have : Continuous fun g => (glue P g).1 := by simp only [val_glue]; fun_prop
  exact Units.continuous_iff.2 ⟨this, by simpa only [Function.comp_def, map_inv] using this.comp continuous_inv⟩

theorem det_glue (g) : det (glue P g) = ∏ p : P, (loc p).unit (det (g p)) := Units.ext <| ext_val fun p => by
  rw [val_det, ← reducedNorm_adele_component, Units.coe_prod, map_prod]
  by_cases h : p ∈ P
  · lift p to P using h
    rw [Fintype.prod_eq_single p fun _ h => val_unit_ne (Subtype.coe_injective.ne h.symm) _, part_glue, val_unit, val_det]
  · rw [part_glue_out h, map_one, Finset.prod_eq_one fun q _ => val_unit_ne (ne_of_mem_of_not_mem q.2 h).symm _]

theorem reducedTrace_join (y) : trd (join P y) = ∑ p : P, (loc p).single (trd (y p)) := ext_val fun p => by
  rw [← reducedTrace_adele_component, map_sum]
  by_cases h : p ∈ P
  · lift p to P using h
    rw [Fintype.sum_eq_single p fun _ h => val_single_ne (Subtype.coe_injective.ne h.symm) _, part_join, val_single]
  · rw [part_join_out h, map_zero, Finset.sum_eq_zero fun q _ => val_single_ne (ne_of_mem_of_not_mem q.2 h).symm _]

theorem psi_join (y) : (psi (trd (join P y)) : ℂ) = ∏ p : P, ((loc p).e (trd (y p)) : ℂ) := by
  rw [reducedTrace_join, Automorphic.Tate.psi_sum]; exact map_prod Circle.coeHom ..

theorem join_mul (y x) : join P y * x = join P (y * parts P x) := by apply ext_parts P <;> simp +contextual [-Subtype.forall]

theorem prod_weight (χ : Global) (s g) :
    ∏ p : P, weight ((loc p).comp χ) s (g p) = χ (det (glue P g) : Idele E) * (size (glue P g) : ℂ) ^ s := by
  rw [size, MonoidHom.comp_apply, det_glue]
  induction (Finset.univ : Finset P) using Finset.cons_induction with
  | empty => simp
  | cons p T _ h =>
    rw [Finset.prod_cons, Finset.prod_cons, h, QuotientGroup.mk_mul, map_mul, map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (inorm_pos _).le (inorm_pos _).le, inorm_unit, Circle.coe_mul, weight, mul_mul_mul_comm]; rfl

end SteinbergRankThree.Analysis.Standard.Whole
