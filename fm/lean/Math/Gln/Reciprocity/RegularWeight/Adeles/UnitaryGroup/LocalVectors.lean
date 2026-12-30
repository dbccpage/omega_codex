import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.FixedPointsInvolution
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def ez (w : Pl E) : Fv E w →+ AutomorphicRepresentationsGL.FiniteAdeles₄ E where
  toFun t := AutomorphicRepresentationsGL.upd w 0 t
  map_zero' := AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h]
  map_add' a b := AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h]
theorem eval_singleAdele_self₂ (w : Pl E) (t : Fv E w) : AutomorphicRepresentationsGL.ev w (ez w t) = t := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem eval_singleAdele_of_ne {w p : Pl E} (h : p ≠ w) (t : Fv E w) : AutomorphicRepresentationsGL.ev p (ez w t) = 0 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_zero _)
theorem mul_singleAdele (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (w : Pl E) (t : Fv E w) : x * ez w t = ez w (AutomorphicRepresentationsGL.ev w x * t) :=
  AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; rw [map_mul, eval_singleAdele_self₂, eval_singleAdele_self₂]
    · rw [map_mul, eval_singleAdele_of_ne h, eval_singleAdele_of_ne h, mul_zero]
theorem val_star (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (p : Pl E) :
    Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP p) (star x)) = Valued.v (AutomorphicRepresentationsGL.ev p x) := (UnitaryLift.cA E).val x p
theorem val_star' (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (w : Pl E) :
    Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) := by
  have h : ∀ q, q = w → Valued.v (AutomorphicRepresentationsGL.ev q (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) →
      Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) := by
    rintro _ rfl h; exact h
  exact h _ (AutomorphyLiftingStatement.cPl_cPl w) (val_star x (UnitaryLift.cP w))
theorem ev_eq_zero {w : Pl E} {x : Fv E w} : Valued.v x = 0 ↔ x = 0 := map_eq_zero _
variable (E) in
abbrev FiniteAdelicVector : Type := UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ E
def T : FiniteAdelicVector E →+ FiniteAdelicVector E where
  toFun x := UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x
  map_zero' := by simp
  map_add' x y := by rw [star_add, mulVec_add]
theorem T_apply (x : FiniteAdelicVector E) (i : UnitaryLift.EvenUnitaryIndex Rank.r) : T x i = star (x i.swap) := by
  show (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x) i = _
  rcases i with i | i <;> simp [UnitaryLift.EvenFormMatrix, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
theorem T_T (x : FiniteAdelicVector E) : T (T x) = x := by
  funext i; rw [T_apply, T_apply, Sum.swap_swap, star_star]
theorem T_smul (b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : FiniteAdelicVector E) : T (b • x) = star b • T x := by
  funext i; simp [T_apply]
def VectorAtPlace₂ (w : Pl E) : (Fin (2 * Rank.r) → Fv E w) →+ FiniteAdelicVector E where
  toFun a i := ez w (a (IwahoriModel.VH.ix4 i))
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp
theorem vectorAtPlace_apply (w : Pl E) (a : Fin (2 * Rank.r) → Fv E w) (i : UnitaryLift.EvenUnitaryIndex Rank.r) : VectorAtPlace₂ w a i = ez w (a (IwahoriModel.VH.ix4 i)) := rfl
theorem eval_vectorAtPlace_self (w : Pl E) (a) (i) : AutomorphicRepresentationsGL.ev w (VectorAtPlace₂ w a i) = a (IwahoriModel.VH.ix4 i) := eval_singleAdele_self₂ _ _
theorem eval_vectorAtPlace_of_ne {w p : Pl E} (h : p ≠ w) (a) (i) : AutomorphicRepresentationsGL.ev p (VectorAtPlace₂ w a i) = 0 := eval_singleAdele_of_ne h _
theorem eval_conjSwap_vectorAtPlace_of_ne {w p : Pl E} (h : UnitaryLift.cP p ≠ w) (a) (i) : AutomorphicRepresentationsGL.ev p (T (VectorAtPlace₂ w a) i) = 0 := by
  rw [T_apply, ← ev_eq_zero, val_star', eval_vectorAtPlace_of_ne h, map_zero]
def cm (w : Pl E) (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w) :=
  fun p q => AutomorphicRepresentationsGL.ev w (M (IwahoriModel.VH.ix4.symm p) (IwahoriModel.VH.ix4.symm q))
theorem mulVec_vectorAtPlace (w : Pl E) (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (a) :
    M *ᵥ VectorAtPlace₂ w a = VectorAtPlace₂ w (cm w M *ᵥ a) := by
  funext i
  show ∑ k, M i k * ez w (a (IwahoriModel.VH.ix4 k)) = ez w (∑ q, cm w M (IwahoriModel.VH.ix4 i) q * a q)
  rw [map_sum]
  simp_rw [mul_singleAdele]
  exact Fintype.sum_equiv IwahoriModel.VH.ix4 _ _ fun k => by simp [cm]
theorem smul_vectorAtPlace (w : Pl E) (b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a) : b • VectorAtPlace₂ w a = VectorAtPlace₂ w (AutomorphicRepresentationsGL.ev w b • a) := by
  funext i
  show b * ez w _ = ez w (AutomorphicRepresentationsGL.ev w b * _)
  rw [mul_singleAdele]
theorem cm_gl (w : Pl E) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : cm w g.val = (IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w g)).val := rfl
theorem cm_inv (w : Pl E) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    cm w ((g⁻¹).val)ᵀ = (((IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w g))⁻¹).val)ᵀ := by
  rw [← map_inv, ← map_inv]; rfl
theorem mul_form_eq_smul_of_similitude (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    g.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) = ν • (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).valᴴ) := by
  have hj : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul]; simp
  have h1 : UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • ((g⁻¹).valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    calc _ = ((g⁻¹).valᴴ * g.valᴴ) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val := by rw [hj, Matrix.one_mul]
      _ = (g⁻¹).valᴴ * (g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_smul]
  calc _ = (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
    _ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
        simp only [Matrix.mul_assoc]
    _ = ν • (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
        rw [h1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
theorem star_mulVec_t (A : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (x : FiniteAdelicVector E) :
    Aᴴ *ᵥ star x = star (Aᵀ *ᵥ x) := by
  funext i
  simp [mulVec, dotProduct]
theorem mulVec_T (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (x : FiniteAdelicVector E) :
    g.val *ᵥ T x = ν • T (((g⁻¹).val)ᵀ *ᵥ x) := by
  show g.val *ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x) = ν • (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star (((g⁻¹).val)ᵀ *ᵥ x))
  rw [mulVec_mulVec, mul_form_eq_smul_of_similitude g ν h, ← star_mulVec_t, mulVec_mulVec, smul_mulVec]
theorem conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (h : g.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  have hi : (g⁻¹).val * g.val = 1 := by simp
  have h1 : UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = (g⁻¹).val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    calc _ = ((g⁻¹).val * g.val) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ := by rw [hi, Matrix.one_mul]
      _ = (g⁻¹).val * (g.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  have h2 : g.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    calc _ = (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.valᴴ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
  calc _ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).val * (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.val := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ((g⁻¹).val * g.val) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hi, Matrix.mul_one]
theorem dec_AX {w : Pl E} (hw : UnitaryLift.cP w ≠ w) (x : FiniteAdelicVector E) : ∃ a b, ∀ i,
    AutomorphicRepresentationsGL.ev w ((x - VectorAtPlace₂ w a - T (VectorAtPlace₂ w b)) i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) ((x - VectorAtPlace₂ w a - T (VectorAtPlace₂ w b)) i) = 0 := by
  refine ⟨fun q => AutomorphicRepresentationsGL.ev w (x (IwahoriModel.VH.ix4.symm q)), fun q => AutomorphicRepresentationsGL.ev w (T x (IwahoriModel.VH.ix4.symm q)), fun i => ⟨?_, ?_⟩⟩
  · have h : UnitaryLift.cP w ≠ w := hw
    simp only [Pi.sub_apply, map_sub, eval_vectorAtPlace_self, eval_conjSwap_vectorAtPlace_of_ne h, Equiv.symm_apply_apply, sub_self]
  · set b : Fin (2 * Rank.r) → Fv E w := fun q => AutomorphicRepresentationsGL.ev w (T x (IwahoriModel.VH.ix4.symm q))
    have e : x - T (VectorAtPlace₂ w b) = T (T x - VectorAtPlace₂ w b) := by rw [map_sub, T_T]
    have h0 : AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) ((x - T (VectorAtPlace₂ w b)) i) = 0 := by
      rw [e, T_apply, ← ev_eq_zero, val_star, Pi.sub_apply, map_sub, eval_vectorAtPlace_self, ev_eq_zero]
      simp [b]
    have h1 : (x - VectorAtPlace₂ w (fun q => AutomorphicRepresentationsGL.ev w (x (IwahoriModel.VH.ix4.symm q))) - T (VectorAtPlace₂ w b)) i =
        (x - T (VectorAtPlace₂ w b)) i - VectorAtPlace₂ w (fun q => AutomorphicRepresentationsGL.ev w (x (IwahoriModel.VH.ix4.symm q))) i := by
      simp only [Pi.sub_apply]; ring
    rw [h1, map_sub, h0, eval_vectorAtPlace_of_ne hw, sub_zero]
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def cf (v : Pl E) : 𝓞 E →+* Fv E v := (AutomorphicRepresentationsGL.ev v).comp ((algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (algebraMap (𝓞 E) E))
def ga : 𝓞 E →+* AutomorphicRepresentationsGL.FiniteAdeles₄ E := (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (algebraMap (𝓞 E) E)
theorem eval_integerAdele (v : Pl E) (b : 𝓞 E) : AutomorphicRepresentationsGL.ev v (ga b) = cf v b := rfl
theorem valued_integerToCompletion (v : Pl E) (b : 𝓞 E) : Valued.v (cf v b) = v.valuation E (algebraMap (𝓞 E) E b) :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
theorem valued_integerToCompletion_le_one (v : Pl E) (b : 𝓞 E) : Valued.v (cf v b) ≤ 1 := by
  rw [valued_integerToCompletion]; exact v.valuation_le_one b
theorem valued_integerToCompletion_lt_one_of_mem {v : Pl E} {b : 𝓞 E} (h : b ∈ v.asIdeal) : Valued.v (cf v b) < 1 := by
  rw [valued_integerToCompletion]; exact (v.valuation_lt_one_iff_mem b).2 h
theorem valued_integerToCompletion_eq_one_of_not_mem {v : Pl E} {b : 𝓞 E} (h : b ∉ v.asIdeal) : Valued.v (cf v b) = 1 :=
  le_antisymm (valued_integerToCompletion_le_one v b) (not_lt.1 fun h' => h ((v.valuation_lt_one_iff_mem b).1 (by rwa [valued_integerToCompletion] at h')))
theorem cop_false {R : Type} [CommRing R] (J : Ideal R) (hJ : J ≠ ⊤) {a b : ℕ} (hc : a.Coprime b)
    (ha : (a : R) ∈ J) (hb : (b : R) ∈ J) : False := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h' : (x : R) * a + (y : R) * b = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) h
  exact hJ ((Ideal.eq_top_iff_one J).2 (h' ▸ J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb)))
theorem nat_not_mem {w : Pl E} {l m : ℕ} (hc : l.Coprime m) (hl : (l : 𝓞 E) ∈ w.asIdeal) : (m : 𝓞 E) ∉ w.asIdeal :=
  fun h => cop_false w.asIdeal w.isPrime.ne_top hc hl h
theorem mem_integralAdeles_iff_valued_le_one {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} : x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ↔ ∀ v, Valued.v (AutomorphicRepresentationsGL.ev v x) ≤ 1 :=
  forall_congr' fun _ => Valued.toNormedField.norm_le_one_iff
theorem int_scale (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∃ n : ℕ, 0 < n ∧ (n : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  have hfin : {v : Pl E | ¬ ‖AutomorphicRepresentationsGL.ev v a‖ ≤ 1}.Finite := by
    have := a.2
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun v hv h => hv ?_
    exact (SymplecticTransfer.mem_int_iff _).1 h
  choose d hd0 hd using fun v : Pl E => SymplecticTransfer.exists_small v ‖AutomorphicRepresentationsGL.ev v a‖
  set D : 𝓞 E := ∏ v ∈ hfin.toFinset, d v with hD
  have D0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hd0 v
  have nrm : ∀ (v : Pl E) (b : 𝓞 E), ‖cf v b‖ ≤ 1 := fun v b => Valued.toNormedField.norm_le_one_iff.2 (valued_integerToCompletion_le_one v b)
  have hDw : ∀ w : Pl E, ‖cf w D * AutomorphicRepresentationsGL.ev w a‖ ≤ 1 := fun w => by
    by_cases hw : w ∈ hfin.toFinset
    · rw [hD, ← Finset.mul_prod_erase _ _ hw, map_mul, norm_mul, norm_mul]
      calc _ = ‖cf w (∏ v ∈ hfin.toFinset.erase w, d v)‖ * (‖cf w (d w)‖ * ‖AutomorphicRepresentationsGL.ev w a‖) := by ring
        _ ≤ 1 * 1 := mul_le_mul (nrm _ _) (hd w) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · have h : ‖AutomorphicRepresentationsGL.ev w a‖ ≤ 1 := by simpa using hw
      rw [norm_mul]; exact mul_le_one₀ (nrm _ _) (norm_nonneg _) h
  obtain ⟨e, he⟩ : D ∣ (Ideal.absNorm (Ideal.span {D}) : 𝓞 E) := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  have hA : 0 < Ideal.absNorm (Ideal.span {D}) := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h; exact D0 h
  refine ⟨_, hA, fun v => ?_⟩
  have : AutomorphicRepresentationsGL.ev v ((Ideal.absNorm (Ideal.span {D}) : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a) = cf v e * (cf v D * AutomorphicRepresentationsGL.ev v a) := by
    rw [map_mul, map_natCast, ← map_natCast (cf v), he, map_mul]; ring
  rw [this, norm_mul]
  exact mul_le_one₀ (nrm _ _) (norm_nonneg _) (hDw v)
theorem cover {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (K : Set A)
    (hK : IsCompact K) (H : AddSubgroup A) (hH : IsOpen (H : Set A)) (h : ∀ y ∈ K, ∃ n : ℕ, 0 < n ∧ n • y ∈ H) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ K, N • x ∈ H := by
  classical
  choose! n hn0 hn using h
  have hop : ∀ y, IsOpen ((fun x => x - y) ⁻¹' (H : Set A)) := fun y =>
    hH.preimage (continuous_id.sub continuous_const)
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun y => (fun x => x - y) ⁻¹' (H : Set A))
    (fun y _ => (hop y).mem_nhds (by simp [H.zero_mem]))
  refine ⟨∏ y ∈ t, n y, Finset.prod_pos fun y hy => hn0 y (ht y hy), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  obtain ⟨q, hq⟩ : n y ∣ ∏ y ∈ t, n y := Finset.dvd_prod_of_mem _ hy
  have e : x = (x - y) + y := by abel
  rw [e, smul_add]
  refine H.add_mem (H.nsmul_mem hxy _) ?_
  rw [hq, mul_comm, mul_smul]
  exact H.nsmul_mem (hn y (ht y hy)) _
variable (E) in
def IntegralAdelicVectors₂ : AddSubgroup (FiniteAdelicVector E) := AddSubgroup.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).toAddSubgroup
theorem mem_integralAdelicVectors {x : FiniteAdelicVector E} : x ∈ IntegralAdelicVectors₂ E ↔ ∀ i, x i ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E :=
  ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩
theorem isOpen_integralAdelicVectors₂ : IsOpen (IntegralAdelicVectors₂ E : Set (FiniteAdelicVector E)) := by
  have : (IntegralAdelicVectors₂ E : Set (FiniteAdelicVector E)) = Set.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    ext x; simp [mem_integralAdelicVectors, Set.mem_pi]
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun _ _ => AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄
theorem isCompact_integralAdelicVectors : IsCompact (IntegralAdelicVectors₂ E : Set (FiniteAdelicVector E)) := by
  have : (IntegralAdelicVectors₂ E : Set (FiniteAdelicVector E)) = Set.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    ext x; simp [mem_integralAdelicVectors, Set.mem_pi]
  rw [this]
  exact isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
theorem vec_scale (y : FiniteAdelicVector E) : ∃ n : ℕ, 0 < n ∧ n • y ∈ IntegralAdelicVectors₂ E := by
  choose n h0 h using fun i => int_scale (y i)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => h0 i, mem_integralAdelicVectors.2 fun i => ?_⟩
  obtain ⟨q, hq⟩ : n i ∣ ∏ i, n i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [Pi.smul_apply, hq, nsmul_eq_mul]
  push_cast
  rw [mul_comm (n i : AutomorphicRepresentationsGL.FiniteAdeles₄ E), mul_assoc]
  exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem (natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) q) (h i)
theorem lat_bounds (L : AddSubgroup (FiniteAdelicVector E)) (ho : IsOpen (L : Set (FiniteAdelicVector E))) (hc : IsCompact (L : Set (FiniteAdelicVector E)))
    (tors : ∀ y : FiniteAdelicVector E, ∃ n : ℕ, 0 < n ∧ n • y ∈ L) : ∃ N C : ℕ, 0 < N ∧ 0 < C ∧
    (∀ x ∈ IntegralAdelicVectors₂ E, N • x ∈ L) ∧ ∀ x ∈ L, C • x ∈ IntegralAdelicVectors₂ E := by
  obtain ⟨N, hN, h1⟩ := cover _ isCompact_integralAdelicVectors L ho fun y _ => tors y
  obtain ⟨C, hC, h2⟩ := cover _ hc (IntegralAdelicVectors₂ E) isOpen_integralAdelicVectors₂ fun y _ => vec_scale y
  exact ⟨N, C, hN, hC, h1, h2⟩
structure IsStandardLatticeAt (L : AddSubgroup (FiniteAdelicVector E)) (w : Pl E) : Prop where
  int : ∀ x ∈ L, ∀ i, Valued.v (AutomorphicRepresentationsGL.ev w (x i)) ≤ 1
  sup : ∀ x : FiniteAdelicVector E, (∀ i, Valued.v (AutomorphicRepresentationsGL.ev w (x i)) ≤ 1) → (∀ p, p ≠ w → ∀ i, AutomorphicRepresentationsGL.ev p (x i) = 0) → x ∈ L
theorem isStandardLatticeAt_of_coprime {L : AddSubgroup (FiniteAdelicVector E)} {N C l : ℕ} (hN : ∀ x ∈ IntegralAdelicVectors₂ E, N • x ∈ L) (hC : ∀ x ∈ L, C • x ∈ IntegralAdelicVectors₂ E)
    (hcop : l.Coprime (N * C)) {w : Pl E} (hl : (l : 𝓞 E) ∈ w.asIdeal) : IsStandardLatticeAt L w := by
  have c1 : Valued.v ((C : ℕ) : Fv E w) = 1 := by
    rw [← map_natCast (cf w)]; exact valued_integerToCompletion_eq_one_of_not_mem (nat_not_mem (hcop.coprime_mul_left_right) hl)
  have c2 : Valued.v ((N : ℕ) : Fv E w) = 1 := by
    rw [← map_natCast (cf w)]; exact valued_integerToCompletion_eq_one_of_not_mem (nat_not_mem (hcop.coprime_mul_right_right) hl)
  have n0 : ((N : ℕ) : Fv E w) ≠ 0 := fun h => by rw [h, map_zero] at c2; exact zero_ne_one c2
  refine ⟨fun x hx i => ?_, fun x h1 h2 => ?_⟩
  · have h := mem_integralAdeles_iff_valued_le_one.1 (mem_integralAdelicVectors.1 (hC x hx) i) w
    rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, map_mul, c1, one_mul] at h
    exact h
  · set x' : FiniteAdelicVector E := fun i => ez w (((N : ℕ) : Fv E w)⁻¹ * AutomorphicRepresentationsGL.ev w (x i))
    have e : N • x' = x := by
      funext i
      refine AutomorphicRepresentationsGL.ext_ev fun p => ?_
      rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast]
      by_cases hp : p = w
      · subst hp
        simp only [x']
        rw [eval_singleAdele_self₂, mul_inv_cancel_left₀ n0]
      · simp only [x']
        rw [eval_singleAdele_of_ne hp, h2 p hp, mul_zero]
    rw [← e]
    refine hN _ (mem_integralAdelicVectors.2 fun i => mem_integralAdeles_iff_valued_le_one.2 fun p => ?_)
    by_cases hp : p = w
    · subst hp
      simp only [x']
      rw [eval_singleAdele_self₂, map_mul, map_inv₀, c2, inv_one, one_mul]
      exact h1 i
    · simp only [x']
      rw [eval_singleAdele_of_ne hp, map_zero]
      exact zero_le_one
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem off_AX {L : AddSubgroup (FiniteAdelicVector E)} (hmod : ∀ (b : 𝓞 E) (x : FiniteAdelicVector E), x ∈ L → ga b • x ∈ L) {N C l : ℕ}
    (hN : ∀ x ∈ IntegralAdelicVectors₂ E, N • x ∈ L) (hC : ∀ x ∈ L, C • x ∈ IntegralAdelicVectors₂ E) (hl : l.Prime) (hcop : l.Coprime (N * C))
    {w₀ w₁ : Pl E} (h₀ : (l : 𝓞 E) ∈ w₀.asIdeal) (h₁ : (l : 𝓞 E) ∈ w₁.asIdeal) (ε : 𝓞 E)
    (e₀ : ε ∉ w₀.asIdeal) (e₁ : ε ∉ w₁.asIdeal)
    (hε : ∀ v : Pl E, (l : 𝓞 E) ∈ v.asIdeal → v ≠ w₀ → v ≠ w₁ → Valued.v (cf v ε) ≤ Valued.v (cf v (l : 𝓞 E)))
    (y : FiniteAdelicVector E) (hy : ∀ i, AutomorphicRepresentationsGL.ev w₀ (y i) = 0 ∧ AutomorphicRepresentationsGL.ev w₁ (y i) = 0) (hn : ∃ n : ℕ, 0 < n ∧ n • y ∈ L) :
    ∃ b : 𝓞 E, b ∉ w₀.asIdeal ∧ b ∉ w₁.asIdeal ∧ ga b • y ∈ L := by
  obtain ⟨n, n0, hny⟩ := hn
  obtain ⟨r, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' l hl.ne_one
  have cop1 : l.Coprime n' := (Nat.Prime.coprime_iff_not_dvd hl).2 hn'
  have notin : ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal → ε ∉ w.asIdeal → (n' : 𝓞 E) * ε ^ r ∉ w.asIdeal :=
    fun w hw he h => (w.isPrime.mem_or_mem h).elim (nat_not_mem cop1 hw) fun h' => he (w.isPrime.mem_of_pow_mem _ h')
  refine ⟨n' * ε ^ r, notin _ h₀ e₀, notin _ h₁ e₁, ?_⟩
  obtain ⟨A, B, hAB⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left r hcop)
  have hAB' : (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (l : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ^ r + (B : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ((N : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * C) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → AutomorphicRepresentationsGL.FiniteAdeles₄ E) hAB
  have hi : ∀ i, ((l ^ r * n') • y) i = ((l : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ^ r * n') * y i := fun i => by
    rw [Pi.smul_apply, nsmul_eq_mul]; push_cast; rfl
  set W : FiniteAdelicVector E := fun i => ((C : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n') * (ga ε ^ r * y i) with hWd
  have hW : W ∈ IntegralAdelicVectors₂ E := mem_integralAdelicVectors.2 fun i => mem_integralAdeles_iff_valued_le_one.2 fun v => by
    have h1 := mem_integralAdeles_iff_valued_le_one.1 (mem_integralAdelicVectors.1 (hC _ hny) i) v
    rw [Pi.smul_apply, hi i, nsmul_eq_mul] at h1
    simp only [map_mul, map_natCast, map_pow] at h1
    simp only [hWd, map_mul, map_natCast, map_pow, eval_integerAdele]
    by_cases hv : (l : 𝓞 E) ∈ v.asIdeal
    · by_cases hv0 : v = w₀
      · subst hv0; rw [(hy i).1]; simp
      by_cases hv1 : v = w₁
      · subst hv1; rw [(hy i).2]; simp
      have h2 := hε v hv hv0 hv1
      rw [map_natCast] at h2
      calc _ ≤ Valued.v ((C : ℕ) : Fv E v) * Valued.v ((n' : ℕ) : Fv E v) *
            (Valued.v ((l : ℕ) : Fv E v) ^ r * Valued.v (AutomorphicRepresentationsGL.ev v (y i))) := by gcongr
        _ ≤ 1 := le_of_eq_of_le (by ac_rfl) h1
    · have h3 : Valued.v ((l : ℕ) : Fv E v) = 1 := by
        rw [← map_natCast (cf v)]; exact valued_integerToCompletion_eq_one_of_not_mem hv
      rw [h3, one_pow, one_mul] at h1
      have h4 : Valued.v (cf v ε) ^ r ≤ 1 := pow_le_one' (valued_integerToCompletion_le_one v ε) r
      calc _ ≤ Valued.v ((C : ℕ) : Fv E v) * Valued.v ((n' : ℕ) : Fv E v) *
            (1 * Valued.v (AutomorphicRepresentationsGL.ev v (y i))) := by gcongr
        _ ≤ 1 := le_of_eq_of_le (by rw [one_mul]; ac_rfl) h1
  have e : ga ((n' : 𝓞 E) * ε ^ r) • y = A • (ga (ε ^ r) • ((l ^ r * n') • y)) + B • (N • W) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hi]
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_natCast, hWd]
    linear_combination (-((n' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ga ε ^ r * y i)) * hAB'
  rw [e]
  exact L.add_mem (L.zsmul_mem (hmod _ _ hny) _) (L.zsmul_mem (hN _ hW) _)
section primes
variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ} {u : I → Pl E}
theorem absNorm_eq_of_card_quotient {w : Pl E} (h : Nat.card (𝓞 E ⧸ w.asIdeal) = l) : Ideal.absNorm w.asIdeal = l := h
theorem isCoprime_asIdeal_of_ne {v w : Pl E} (h : v ≠ w) : IsCoprime v.asIdeal w.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.2 (v.isMaximal.coprime_of_ne w.isMaximal fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e))
theorem prod_dvd (hu : Function.Injective u) {J : Ideal (𝓞 E)} (h : ∀ j, J ≤ (u j).asIdeal) :
    (∏ j, (u j).asIdeal) ∣ J :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => isCoprime_asIdeal_of_ne (hu.ne hij)) fun j _ => Ideal.dvd_iff_le.2 (h j)
theorem span_eq (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) :
    Ideal.span {(l : 𝓞 E)} = ∏ j, (u j).asIdeal := by
  obtain ⟨K, hK⟩ := prod_dvd hu (J := Ideal.span {(l : 𝓞 E)}) fun j => (Ideal.span_singleton_le_iff_mem _).2 (h1 j)
  have hn := congrArg Ideal.absNorm hK
  rw [Ideal.absNorm_span_natCast, map_mul, map_prod] at hn
  simp only [absNorm_eq_of_card_quotient (h2 _), Finset.prod_const, Finset.card_univ, hcard] at hn
  have hp : 0 < l ^ Module.finrank ℤ (𝓞 E) := pow_pos hl.pos _
  have : Ideal.absNorm K = 1 := by
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [mul_one]; exact hn.symm)
  rw [hK, Ideal.absNorm_eq_one_iff.1 this, Ideal.mul_top]
theorem mem_l (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) {x : 𝓞 E}
    (hx : ∀ j, x ∈ (u j).asIdeal) : ∃ b, x = l * b := by
  have := Ideal.le_of_dvd (prod_dvd hu (J := Ideal.span {x}) fun j => (Ideal.span_singleton_le_iff_mem _).2 (hx j))
  rw [← span_eq hcard hl hu h1 h2] at this
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (this (Ideal.mem_span_singleton_self x))
  exact ⟨b, hb⟩
theorem exists_eq_place_of_mem_of_card_quotient (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) (w : Pl E)
    (hw : (l : 𝓞 E) ∈ w.asIdeal) : ∃ j, w = u j := by
  have hle : ∏ j, (u j).asIdeal ≤ w.asIdeal := by
    rw [← span_eq hcard hl hu h1 h2]; exact (Ideal.span_singleton_le_iff_mem _).2 hw
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_le w.isPrime).1 hle
  exact ⟨j, IsDedekindDomain.HeightOneSpectrum.ext ((u j).isMaximal.eq_of_le w.isPrime.ne_top hj).symm⟩
theorem exists_chinese_remainder_delta (hu : Function.Injective u) : ∃ e : I → 𝓞 E, ∀ j j', e j' - (if j = j' then 1 else 0) ∈ (u j).asIdeal := by
  have key : ∀ j' : I, ∃ y : 𝓞 E, ∀ j, y - (if j = j' then 1 else 0) ∈ (u j).asIdeal := fun j' => by
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ) (fun j => (u j).asIdeal) (fun _ => 1)
      (fun j _ => (u j).prime) (fun i _ j _ hij e => hu.ne hij (IsDedekindDomain.HeightOneSpectrum.ext e))
      (fun j => if j.1 = j' then 1 else 0)
    exact ⟨y, fun j => by simpa using hy j (Finset.mem_univ j)⟩
  choose e he using key
  exact ⟨e, fun j j' => he j' j⟩
theorem int_rep {w : Pl E} (hl : l.Prime) (h : Nat.card (𝓞 E ⧸ w.asIdeal) = l) (x : 𝓞 E) :
    ∃ n : ℤ, x - n ∈ w.asIdeal := by
  have : Fact l.Prime := ⟨hl⟩
  have h1 : (1 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := by
    have := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
    exact one_ne_zero
  have := mem_zmultiples_of_prime_card h h1 (g' := Ideal.Quotient.mk w.asIdeal x)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  refine ⟨n, Ideal.Quotient.eq.1 ?_⟩
  rw [← hn]; simp
end primes
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F)
def LL : AddSubgroup (FiniteAdelicVector F) := (c.D.Λ.toAddSubgroup).map c.eV.toAddMonoidHom
theorem mem_adelicLattice_iff_symm_mem {x : FiniteAdelicVector F} : x ∈ LL c ↔ c.eV.symm x ∈ c.D.Λ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : c.eV.symm (c.eV y) = y := c.eV.symm_apply_apply y
    rw [show c.eV.toAddMonoidHom y = c.eV y from rfl, this]; exact hy
  · intro h; exact ⟨_, h, c.eV.apply_symm_apply x⟩
theorem equiv_mem_adelicLattice_iff {y : c.D.V} : c.eV y ∈ LL c ↔ y ∈ c.D.Λ := by rw [mem_adelicLattice_iff_symm_mem, c.eV.symm_apply_apply]
theorem eV_smul (b : c.D.O) (y : c.D.V) : c.eV (b • y) = ga (c.eO b) • c.eV y := c.eV_lin b y
theorem integerAdele_smul_mem_adelicLattice (b : 𝓞 F) (x : FiniteAdelicVector F) (h : x ∈ LL c) : ga b • x ∈ LL c := by
  obtain ⟨y, hy, rfl⟩ := h
  have := eV_smul c (c.eO.symm b) y
  rw [c.eO.apply_symm_apply] at this
  show ga b • c.eV y ∈ _
  rw [← this, equiv_mem_adelicLattice_iff]
  exact c.D.Λ.smul_mem _ hy
theorem rat_zero {V K : Type} [AddCommGroup V] [Module ℚ V] [Field K] [CharZero K] (f : V →+ K) (q : ℚ) (y : V)
    (h : f y = 0) : f (q • y) = 0 := by
  have e : q.den • (q • y) = q.num • y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Rat.den_mul_eq_num]
  have h2 := congrArg f e
  rw [map_nsmul, map_zsmul, h, smul_zero, nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 q.den_nz)
theorem char0 (w : Pl F) : CharZero (Fv F w) := charZero_of_injective_algebraMap (algebraMap F (Fv F w)).injective
def localCoordinate₂ (w : Pl F) (i : UnitaryLift.EvenUnitaryIndex Rank.r) : c.D.V →+ Fv F w :=
  (AutomorphicRepresentationsGL.ev w).toAddMonoidHom.comp ((Pi.evalAddMonoidHom (fun _ => AutomorphicRepresentationsGL.FiniteAdeles₄ F) i).comp c.eV.toAddMonoidHom)
theorem localCoordinate_apply (w : Pl F) (i) (y) : localCoordinate₂ c w i y = AutomorphicRepresentationsGL.ev w (c.eV y i) := rfl
def VoS (w : Pl F) : Submodule ℚ c.D.V where
  carrier := {y | ∀ i, AutomorphicRepresentationsGL.ev w (c.eV y i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV y i) = 0}
  add_mem' {a b} ha hb i :=
    ⟨show localCoordinate₂ c w i (a + b) = 0 by
      rw [map_add, show localCoordinate₂ c w i a = 0 from (ha i).1, show localCoordinate₂ c w i b = 0 from (hb i).1, add_zero],
    show localCoordinate₂ c (UnitaryLift.cP w) i (a + b) = 0 by
      rw [map_add, show localCoordinate₂ c (UnitaryLift.cP w) i a = 0 from (ha i).2, show localCoordinate₂ c (UnitaryLift.cP w) i b = 0 from (hb i).2, add_zero]⟩
  zero_mem' i := ⟨show localCoordinate₂ c w i 0 = 0 from map_zero _, show localCoordinate₂ c (UnitaryLift.cP w) i 0 = 0 from map_zero _⟩
  smul_mem' q y h i := by
    have := char0 w
    have := char0 (UnitaryLift.cP w)
    exact ⟨rat_zero (localCoordinate₂ c w i) q y (h i).1, rat_zero (localCoordinate₂ c (UnitaryLift.cP w) i) q y (h i).2⟩
theorem mem_vanishingAtPlacePair_iff {w : Pl F} {y : c.D.V} :
    y ∈ VoS c w ↔ ∀ i, AutomorphicRepresentationsGL.ev w (c.eV y i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV y i) = 0 := Iff.rfl
def i1 (w : Pl F) : (Fin (2 * Rank.r) → Fv F w) →+ c.D.V := c.eV.symm.toAddMonoidHom.comp (VectorAtPlace₂ w)
def i2 (w : Pl F) : (Fin (2 * Rank.r) → Fv F w) →+ c.D.V := c.eV.symm.toAddMonoidHom.comp (T.comp (VectorAtPlace₂ w))
theorem eV_i1 (w : Pl F) (a) : c.eV (i1 c w a) = VectorAtPlace₂ w a := c.eV.apply_symm_apply _
theorem eV_i2 (w : Pl F) (a) : c.eV (i2 c w a) = T (VectorAtPlace₂ w a) := c.eV.apply_symm_apply _
def cwG (w : Pl F) : c.D.G →* IwahoriModel.LocalGL₃ w :=
  (IwahoriModel.VH.reindexGL₃.toMonoidHom.comp (ArithmeticGroupCohomology.localComponentGL w)).comp ((Subgroup.subtype _).comp c.eG.toMonoidHom)
theorem G1 (w : Pl F) (γ : c.D.G) (a) : γ • i1 c w a = i1 c w ((cwG c w γ).val *ᵥ a) := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, eV_i1, eV_i1, mulVec_vectorAtPlace, cm_gl]
  rfl
theorem G2 (w : Pl F) (γ : c.D.G) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F)
    (h : (c.eG γ).1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (c.eG γ).1.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (a) :
    γ • i2 c w a = i2 c w (AutomorphicRepresentationsGL.ev w (star ν) • ((cwG c w γ)⁻¹.val)ᵀ *ᵥ a) := by
  have e : cm w ((((c.eG γ).1)⁻¹).val)ᵀ = ((cwG c w γ)⁻¹.val)ᵀ := cm_inv w _
  apply c.eV.injective
  rw [c.groupEquiv_smul, eV_i2, eV_i2, mulVec_T _ ν h, mulVec_vectorAtPlace, e, ← smul_vectorAtPlace, T_smul, star_star]
def unitaryToSimilitude₂ : IwahoriModel.VH.UUa F →* IwahoriModel.GUa F where
  toFun x := ⟨x.1, 1, by simpa using conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def localGLEmbedding (w : Pl F) (hw : UnitaryLift.cP w ≠ w) : IwahoriModel.LocalGL₃ w →* c.D.G :=
  c.eG.symm.toMonoidHom.comp (unitaryToSimilitude₂.comp (VC.UnitaryInvolutionComparison.jU w hw))
theorem groupEquiv_localGLEmbedding (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ) : (c.eG (localGLEmbedding c w hw δ)).1 = (VC.UnitaryInvolutionComparison.jU w hw δ).1 := by
  have : c.eG (localGLEmbedding c w hw δ) = unitaryToSimilitude₂ (VC.UnitaryInvolutionComparison.jU w hw δ) := c.eG.apply_symm_apply _
  rw [this]; rfl
theorem localComponent_localGLEmbedding (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ) : cwG c w (localGLEmbedding c w hw δ) = δ := by
  show IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w (c.eG (localGLEmbedding c w hw δ)).1) = δ
  rw [groupEquiv_localGLEmbedding]
  exact (VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw).self δ
theorem localGLEmbedding_smul_first_inclusion (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : IwahoriModel.LocalGL₃ w) (a) :
    localGLEmbedding c w hw δ • i1 c w a = i1 c w (δ.val *ᵥ a) := by rw [G1, localComponent_localGLEmbedding]
theorem localGLEmbedding_smul_second_inclusion (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : IwahoriModel.LocalGL₃ w) (a) :
    localGLEmbedding c w hw δ • i2 c w a = i2 c w ((δ⁻¹.val)ᵀ *ᵥ a) := by
  rw [G2 c w _ 1 (by rw [groupEquiv_localGLEmbedding, one_smul]; exact conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose _ (VC.UnitaryInvolutionComparison.jU w hw δ).2), localComponent_localGLEmbedding]
  simp
theorem ev_mulVec (p : Pl F) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (x : FiniteAdelicVector F) (i) :
    AutomorphicRepresentationsGL.ev p ((g.val *ᵥ x) i) = ((ArithmeticGroupCohomology.localComponentGL p g).val *ᵥ fun k => AutomorphicRepresentationsGL.ev p (x k)) i :=
  RingHom.map_mulVec (AutomorphicRepresentationsGL.ev p) g.val x i
theorem localGLEmbedding_smul_eq_self_of_vanishing (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : IwahoriModel.LocalGL₃ w) (z) (hz : z ∈ VoS c w) : localGLEmbedding c w hw δ • z = z := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, groupEquiv_localGLEmbedding]
  funext i
  refine AutomorphicRepresentationsGL.ext_ev fun p => ?_
  rw [ev_mulVec]
  by_cases h1 : p = w
  · subst h1
    have : (fun k => AutomorphicRepresentationsGL.ev p (c.eV z k)) = 0 := funext fun k => (hz k).1
    rw [this, mulVec_zero]; exact ((hz i).1).symm
  by_cases h2 : p = UnitaryLift.cP w
  · subst h2
    have : (fun k => AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV z k)) = 0 := funext fun k => (hz k).2
    rw [this, mulVec_zero]; exact ((hz i).2).symm
  have h3 : ArithmeticGroupCohomology.localComponentGL p (VC.UnitaryInvolutionComparison.jU w hw δ).1 = 1 := IwahoriModel.VH.reindexGL₃.injective (by
    rw [map_one]; exact (VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw).other δ p h1 h2)
  rw [h3]
  simp
theorem cw0 (w : Pl F) (γ : c.D.G) (z) (hz : z ∈ VoS c w) : γ • z ∈ VoS c w := fun i => by
  rw [c.groupEquiv_smul, ev_mulVec, ev_mulVec]
  have h1 : (fun k => AutomorphicRepresentationsGL.ev w (c.eV z k)) = 0 := funext fun k => (hz k).1
  have h2 : (fun k => AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) (c.eV z k)) = 0 := funext fun k => (hz k).2
  rw [h1, h2, mulVec_zero, mulVec_zero]
  exact ⟨rfl, rfl⟩
theorem form_inv (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (x y : FiniteAdelicVector F) :
    star (g.val *ᵥ x) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (g.val *ᵥ y)) = star x ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]
theorem sim_inc (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (δ : IwahoriModel.LocalGL₃ w) (y y') :
    c.D.ψ (localGLEmbedding c w hw δ • y) (localGLEmbedding c w hw δ • y') = c.D.ψ y y' := by
  rw [c.ψ_eq, c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul, groupEquiv_localGLEmbedding,
    form_inv _ (conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose _ (VC.UnitaryInvolutionComparison.jU w hw δ).2)]
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
theorem le_exp {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_le
  have e := WithZero.exp_log h0
  generalize WithZero.log x = m at e
  subst e
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  exact WithZero.exp_le_exp.2 (by omega)
section loc
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
theorem scale (a : IwahoriModel.VLf u) : ∃ n : ℕ, ∀ s : DefiniteUnitaryGroup.Ew E u, Valued.v s ≤ WithZero.exp (-(n : ℤ)) → IwahoriModel.IsIntegralLocalVector (s • a) := by
  refine ⟨∑ i, (WithZero.log (Valued.v (a i))).toNat, fun s hs i => ?_⟩
  set n := ∑ i, (WithZero.log (Valued.v (a i))).toNat with hn
  have hb : Valued.v (a i) ≤ WithZero.exp (n : ℤ) := by
    by_cases h0 : Valued.v (a i) = 0
    · rw [h0]; exact zero_le
    have h1 : (WithZero.log (Valued.v (a i))).toNat ≤ n :=
      Finset.single_le_sum (f := fun i => (WithZero.log (Valued.v (a i))).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← WithZero.exp_log h0]
    exact WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (WithZero.log (Valued.v (a i))); omega)
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  calc _ ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) := by gcongr
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
theorem int_mul {M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u)} (hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M) {a : IwahoriModel.VLf u} (ha : IwahoriModel.IsIntegralLocalVector a) :
    IwahoriModel.IsIntegralLocalVector (M *ᵥ a) := fun i => by
  show Valued.v (∑ k, M i k * a k) ≤ 1
  refine Valuation.map_sum_le Valued.v fun k _ => ?_
  rw [map_mul]
  exact mul_le_one' (hM i k) (ha k)
theorem int_sub {a b : IwahoriModel.VLf u} (ha : IwahoriModel.IsIntegralLocalVector a) (hb : IwahoriModel.IsIntegralLocalVector b) : IwahoriModel.IsIntegralLocalVector (a - b) := fun i => by
  show Valued.v (a i - b i) ≤ 1
  exact Valuation.map_sub_le Valued.v (ha i) (hb i)
theorem int_back {δ : IwahoriModel.LocalGL₃ u} (h : δ ∈ UnitarySimilitudeShimura.KOs u (2 * Rank.r)) (a : IwahoriModel.VLf u) : IwahoriModel.IsIntegralLocalVector (δ.val *ᵥ a) ↔ IwahoriModel.IsIntegralLocalVector a := by
  obtain ⟨h1, h2⟩ := (UnitarySimilitudeShimura.B1.mem_integralGL₂ u (2 * Rank.r)).1 h
  refine ⟨fun ha => ?_, int_mul h1⟩
  have := int_mul h2 ha
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
theorem int_back' {δ : IwahoriModel.LocalGL₃ u} (h : δ ∈ UnitarySimilitudeShimura.KOs u (2 * Rank.r)) (a : IwahoriModel.VLf u) : IwahoriModel.IsIntegralLocalVector ((δ⁻¹.val)ᵀ *ᵥ a) ↔ IwahoriModel.IsIntegralLocalVector a := by
  obtain ⟨h1, h2⟩ := (UnitarySimilitudeShimura.B1.mem_integralGL₂ u (2 * Rank.r)).1 h
  have t1 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (δ.val)ᵀ := fun i j => h1 j i
  have t2 : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (δ⁻¹.val)ᵀ := fun i j => h2 j i
  refine ⟨fun ha => ?_, int_mul t2⟩
  have := int_mul t1 ha
  rwa [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one, one_mulVec] at this
theorem int_nat {n : ℕ} (hu : Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1) {a : IwahoriModel.VLf u} (h : IwahoriModel.IsIntegralLocalVector (n • a)) : IwahoriModel.IsIntegralLocalVector a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, hu, one_mul] at this
theorem lev_mem {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {L : IwahoriModel.SplitPlaceIdempotents D.O D.I} {j : D.I}
    (W : IwahoriModel.SG.PELLocalDataAtPlace D L j u) (i : IwahoriModel.SG.Lev D) (hr : Fin i.r → False) (hu : Valued.v ((i.n : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1)
    {δ : IwahoriModel.LocalGL₃ u} (hδ : δ ∈ UnitarySimilitudeShimura.KOs u (2 * Rank.r)) : W.inc δ ∈ i.K := by
  have hn : 0 < i.n := by have := i.hn; omega
  refine ⟨fun y => ?_, fun q => ?_, fun s => (hr s).elim⟩
  · obtain ⟨a, b, z, hz, rfl⟩ := W.dec y
    rw [smul_add, smul_add, W.inc₁, W.inc₂, W.inc₀ δ z hz, W.mem _ _ _ hz, W.mem _ _ _ hz, int_back hδ, int_back' hδ]
  · set y : D.V := ((i.n : ℚ))⁻¹ • D.e q with hy
    have hy1 : i.n • y = D.e q := by
      rw [hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    obtain ⟨a, b, z, hz, e⟩ := W.dec y
    have hm : W.ι₁ (i.n • a) + W.ι₂ (i.n • b) + i.n • z ∈ D.Λ := by
      rw [map_nsmul, map_nsmul, ← smul_add, ← smul_add, ← e, hy1]; exact D.e_mem q
    obtain ⟨ha, hb, -⟩ := (W.mem _ _ _ (nsmul_mem hz _)).1 hm
    have ha' := int_nat hu ha
    have hb' := int_nat hu hb
    have e2 : W.inc δ • y - y = W.ι₁ (δ.val *ᵥ a - a) + W.ι₂ ((δ⁻¹.val)ᵀ *ᵥ b - b) + 0 := by
      rw [e, smul_add, smul_add, W.inc₁, W.inc₂, W.inc₀ δ z hz, map_sub, map_sub]; abel
    rw [e2, W.mem _ _ _ (zero_mem _)]
    exact ⟨int_sub ((int_back hδ a).2 ha') ha', int_sub ((int_back' hδ b).2 hb') hb', D.Λ.zero_mem⟩
end loc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F)
theorem vectorAtPlace_mem_adelicLattice {w : Pl F} (g : IsStandardLatticeAt (LL c) w) {a : IwahoriModel.VLf w} (h : IwahoriModel.IsIntegralLocalVector a) : VectorAtPlace₂ w a ∈ LL c :=
  g.sup _ (fun i => by rw [eval_vectorAtPlace_self]; exact h _) fun p hp i => eval_vectorAtPlace_of_ne hp _ _
theorem conjSwap_vectorAtPlace_mem_adelicLattice {w : Pl F} (g : IsStandardLatticeAt (LL c) (UnitaryLift.cP w)) {a : IwahoriModel.VLf w} (h : IwahoriModel.IsIntegralLocalVector a) : T (VectorAtPlace₂ w a) ∈ LL c :=
  g.sup _ (fun i => by rw [T_apply, val_star, eval_vectorAtPlace_self]; exact h _) fun p hp i =>
    eval_conjSwap_vectorAtPlace_of_ne (fun e => hp (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl p).symm)) _ _
theorem mem_dec {w : Pl F} (hw : UnitaryLift.cP w ≠ w) (g0 : IsStandardLatticeAt (LL c) w) (g1 : IsStandardLatticeAt (LL c) (UnitaryLift.cP w)) (a b : IwahoriModel.VLf w)
    (z : c.D.V) (hz : z ∈ VoS c w) :
    i1 c w a + i2 c w b + z ∈ c.D.Λ ↔ IwahoriModel.IsIntegralLocalVector a ∧ IwahoriModel.IsIntegralLocalVector b ∧ z ∈ c.D.Λ := by
  constructor
  · intro h
    have hx := (equiv_mem_adelicLattice_iff c).2 h
    rw [map_add, map_add, eV_i1, eV_i2] at hx
    have ha : IwahoriModel.IsIntegralLocalVector a := fun q => by
      have := g0.int _ hx (IwahoriModel.VH.ix4.symm q)
      rw [Pi.add_apply, Pi.add_apply, (AutomorphicRepresentationsGL.ev w).map_add, (AutomorphicRepresentationsGL.ev w).map_add, eval_vectorAtPlace_self, eval_conjSwap_vectorAtPlace_of_ne hw, (hz _).1, Equiv.apply_symm_apply,
        add_zero, add_zero] at this
      exact this
    have hb : IwahoriModel.IsIntegralLocalVector b := fun q => by
      have := g1.int _ hx (IwahoriModel.VH.ix4.symm q).swap
      rw [Pi.add_apply, Pi.add_apply, (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w)).map_add, (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w)).map_add, eval_vectorAtPlace_of_ne hw, zero_add, (hz _).2, add_zero, T_apply, val_star,
        eval_vectorAtPlace_self, Sum.swap_swap, Equiv.apply_symm_apply] at this
      exact this
    refine ⟨ha, hb, ?_⟩
    have e : z = (i1 c w a + i2 c w b + z) - i1 c w a - i2 c w b := by abel
    rw [e]
    exact sub_mem (sub_mem h ((equiv_mem_adelicLattice_iff c).1 (by rw [eV_i1]; exact vectorAtPlace_mem_adelicLattice c g0 ha)))
      ((equiv_mem_adelicLattice_iff c).1 (by rw [eV_i2]; exact conjSwap_vectorAtPlace_mem_adelicLattice c g1 hb))
  · rintro ⟨ha, hb, hz'⟩
    exact add_mem (add_mem ((equiv_mem_adelicLattice_iff c).1 (by rw [eV_i1]; exact vectorAtPlace_mem_adelicLattice c g0 ha))
      ((equiv_mem_adelicLattice_iff c).1 (by rw [eV_i2]; exact conjSwap_vectorAtPlace_mem_adelicLattice c g1 hb))) hz'
theorem pow_nsmul_eq_integerAdele_smul (x : FiniteAdelicVector F) (l n : ℕ) : (l ^ n) • x = ga ((l : 𝓞 F) ^ n) • x := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  simp
theorem valued_ev_pow_le_exp_neg (n : ℕ) {v : Pl F} {t : 𝓞 F} (h : Valued.v (cf v t) ≤ WithZero.exp (-1 : ℤ)) :
    Valued.v (AutomorphicRepresentationsGL.ev v (ga (t ^ n))) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [eval_integerAdele, map_pow, map_pow]
  calc _ ≤ WithZero.exp (-1 : ℤ) ^ n := pow_le_pow_left' h n
    _ = _ := by rw [← WithZero.exp_nsmul]; simp
theorem integerAdele_smul_conjSwap_vectorAtPlace (t : 𝓞 F) (w : Pl F) (a) : ga t • T (VectorAtPlace₂ w a) = T (VectorAtPlace₂ w (AutomorphicRepresentationsGL.ev w (star (ga t)) • a)) := by
  rw [← smul_vectorAtPlace, T_smul, star_star]
def mkW (L : IwahoriModel.SplitPlaceIdempotents c.D.O c.D.I) (j : c.D.I) (w : Pl F) (hw : UnitaryLift.cP w ≠ w) (deg : IwahoriModel.DegOne w L.l)
    (g0 : IsStandardLatticeAt (LL c) w) (g1 : IsStandardLatticeAt (LL c) (UnitaryLift.cP w))
    (hl : Valued.v (cf w (L.l : 𝓞 F)) ≤ WithZero.exp (-1 : ℤ))
    (hl' : Valued.v (cf (UnitaryLift.cP w) (L.l : 𝓞 F)) ≤ WithZero.exp (-1 : ℤ))
    (h₁ : Valued.v (cf w (c.eO (1 - L.e j))) ≤ WithZero.exp (-1 : ℤ))
    (h₂ : Valued.v (cf (UnitaryLift.cP w) (c.eO (1 - L.e (L.c j)))) ≤ WithZero.exp (-1 : ℤ))
    (hoff : ∀ z ∈ VoS c w, ∃ b : c.D.O, L.IsUnitAtPlace j b ∧ L.IsUnitAtPlace (L.c j) b ∧ b • z ∈ c.D.Λ) : IwahoriModel.SG.PELLocalDataAtPlace c.D L j w where
  deg := deg
  ι₁ := i1 c w
  ι₂ := i2 c w
  Vo := VoS c w
  dec y := by
    obtain ⟨a, b, h⟩ := dec_AX hw (c.eV y)
    refine ⟨a, b, y - i1 c w a - i2 c w b, fun i => ?_, by abel⟩
    rw [map_sub, map_sub, eV_i1, eV_i2]
    exact h i
  mem := fun a b z hz => mem_dec c hw g0 g1 a b z hz
  pr₁ a := by
    obtain ⟨n, hn⟩ := scale a
    refine ⟨n, (equiv_mem_adelicLattice_iff c).1 ?_, (equiv_mem_adelicLattice_iff c).1 ?_⟩
    · rw [map_nsmul, eV_i1, pow_nsmul_eq_integerAdele_smul, smul_vectorAtPlace]
      exact vectorAtPlace_mem_adelicLattice c g0 (hn _ (valued_ev_pow_le_exp_neg n hl))
    · rw [eV_smul, eV_i1, map_pow, smul_vectorAtPlace]
      exact vectorAtPlace_mem_adelicLattice c g0 (hn _ (valued_ev_pow_le_exp_neg n h₁))
  pr₂ a := by
    obtain ⟨n, hn⟩ := scale a
    refine ⟨n, (equiv_mem_adelicLattice_iff c).1 ?_, (equiv_mem_adelicLattice_iff c).1 ?_⟩
    · rw [map_nsmul, eV_i2, pow_nsmul_eq_integerAdele_smul, integerAdele_smul_conjSwap_vectorAtPlace]
      exact conjSwap_vectorAtPlace_mem_adelicLattice c g1 (hn _ (by
        have := valued_ev_pow_le_exp_neg n hl'
        rwa [← val_star' ] at this))
    · rw [eV_smul, eV_i2, map_pow, integerAdele_smul_conjSwap_vectorAtPlace]
      exact conjSwap_vectorAtPlace_mem_adelicLattice c g1 (hn _ (by
        have := valued_ev_pow_le_exp_neg n h₂
        rwa [← val_star'] at this))
  off := hoff
  inc := localGLEmbedding c w hw
  inc₁ := localGLEmbedding_smul_first_inclusion c w hw
  inc₂ := localGLEmbedding_smul_second_inclusion c w hw
  inc₀ := localGLEmbedding_smul_eq_self_of_vanishing c w hw
  sim := sim_inc c w hw
  cw := cwG c w
  cw₁ := G1 c w
  cw₂ γ := by
    obtain ⟨ν, h⟩ := (c.eG γ).2
    exact ⟨_, G2 c w γ _ h⟩
  cw₀ γ z hz := cw0 c w γ z hz
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F)
structure PS (l : ℕ) (u : c.D.I → Pl F) (e : c.D.I → 𝓞 F) : Prop where
  hl : l.Prime
  card : Fintype.card c.D.I = Module.finrank ℤ (𝓞 F)
  inj : Function.Injective u
  mem : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal
  cardResidueField : ∀ j, Nat.card (𝓞 F ⧸ (u j).asIdeal) = l
  conjugation₂ : ∀ j, UnitaryLift.cP (u j) = u (c.D.cI j)
  cc : ∀ j, c.D.cI (c.D.cI j) = j
  idem : ∀ j j', e j' - (if j = j' then 1 else 0) ∈ (u j).asIdeal
variable {c} {l : ℕ} {u : c.D.I → Pl F} {e : c.D.I → 𝓞 F}
theorem PS.e_in (P : PS c l u e) {j j' : c.D.I} (h : j ≠ j') : e j' ∈ (u j).asIdeal := by
  simpa [h] using P.idem j j'
theorem PS.e_one (P : PS c l u e) (j : c.D.I) : e j - 1 ∈ (u j).asIdeal := by
  simpa using P.idem j j
theorem PS.e_not (P : PS c l u e) (j : c.D.I) : e j ∉ (u j).asIdeal := fun h => (u j).isPrime.ne_top
  ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h (P.e_one j)))
theorem PS.dvd (P : PS c l u e) {x : 𝓞 F} (hx : ∀ j, x ∈ (u j).asIdeal) : ∃ b, x = l * b :=
  mem_l P.card P.hl P.inj P.mem P.cardResidueField hx
theorem orderEquiv_star_eq_complexConj (b : c.D.O) : c.eO (star b) = IsCMField.ringOfIntegersComplexConj F (c.eO b) :=
  RingOfIntegers.ext (c.orderEquiv_star b)
def mkL (P : PS c l u e) : IwahoriModel.SplitPlaceIdempotents c.D.O c.D.I where
  l := l
  prime := P.hl
  c := c.D.cI
  cc := P.cc
  c_ne := c.D.cI_ne
  e j := c.eO.symm (e j)
  e_sum := by
    obtain ⟨b, hb⟩ := P.dvd (x := ∑ j, e j - 1) fun j' => by
      have h : ∑ j, e j - 1 = ∑ j, (e j - if j' = j then 1 else 0) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [h]
      exact Ideal.sum_mem _ fun j _ => P.idem j' j
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    simp only [map_sum, map_add, map_one, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  e_orth w w' h := by
    obtain ⟨b, hb⟩ := P.dvd (x := e w * e w') fun j => by
      by_cases h1 : j = w
      · subst h1; exact Ideal.mul_mem_left _ _ (P.e_in h)
      · exact Ideal.mul_mem_right _ _ (P.e_in h1)
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    simp only [map_mul, map_natCast, RingEquiv.apply_symm_apply]
    exact hb
  e_star w := by
    obtain ⟨b, hb⟩ := P.dvd (x := IsCMField.ringOfIntegersComplexConj F (e w) - e (c.D.cI w)) fun j => by
      have hA : e w - (if c.D.cI j = w then 1 else 0) ∈ (UnitaryLift.cP (u j)).asIdeal := by
        rw [P.conjugation₂]; exact P.idem _ _
      have hA' : IsCMField.ringOfIntegersComplexConj F (e w - (if c.D.cI j = w then 1 else 0)) ∈ (u j).asIdeal := hA
      have hB := P.idem j (c.D.cI w)
      have ht : (j = c.D.cI w) ↔ c.D.cI j = w :=
        ⟨fun h => by rw [h, P.cc], fun h => by rw [← h, P.cc]⟩
      have e1 : (if j = c.D.cI w then (1 : 𝓞 F) else 0) = if c.D.cI j = w then 1 else 0 := by simp only [ht]
      rw [e1] at hB
      have e2 : IsCMField.ringOfIntegersComplexConj F (e w) - e (c.D.cI w) =
          IsCMField.ringOfIntegersComplexConj F (e w - (if c.D.cI j = w then 1 else 0)) -
            (e (c.D.cI w) - if c.D.cI j = w then 1 else 0) := by
        rw [map_sub]
        split_ifs <;> simp
      rw [e2]
      exact sub_mem hA' hB
    refine ⟨c.eO.symm b, c.eO.injective ?_⟩
    rw [orderEquiv_star_eq_complexConj]
    simp only [map_add, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  split w b := by
    obtain ⟨n, hn⟩ := int_rep P.hl (P.cardResidueField w) (c.eO b)
    obtain ⟨b₀, hb⟩ := P.dvd (x := (c.eO b - n) * e w) fun j => by
      by_cases h1 : j = w
      · subst h1; exact Ideal.mul_mem_right _ _ hn
      · exact Ideal.mul_mem_left _ _ (P.e_in h1)
    refine ⟨n, c.eO.symm b₀, c.eO.injective ?_⟩
    simp only [map_add, map_mul, map_natCast, map_intCast, RingEquiv.apply_symm_apply]
    linear_combination hb
  e_ne w b h := by
    have h2 := congrArg c.eO h
    simp only [map_mul, map_natCast, RingEquiv.apply_symm_apply] at h2
    exact P.e_not w (by rw [h2]; exact Ideal.mul_mem_right _ _ (P.mem w))
theorem mkL_e (P : PS c l u e) (j) : c.eO ((mkL P).e j) = e j := c.eO.apply_symm_apply _
theorem isUnitAt_of_not_mem_asIdeal (P : PS c l u e) {j : c.D.I} {b : c.D.O} (h : c.eO b ∉ (u j).asIdeal) : (mkL P).IsUnitAtPlace j b := fun b' h' => by
  have h2 := congrArg c.eO h'
  rw [map_mul, map_mul, mkL_e, map_natCast] at h2
  have h3 : c.eO b * e j ∈ (u j).asIdeal := by
    rw [h2]; exact Ideal.mul_mem_right _ _ (P.mem j)
  exact ((u j).isPrime.mem_or_mem h3).elim h (P.e_not j)
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocallySupportedAdeles
open _root_.MiddleDegreeVanishing (SplitsCompletelyIn)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : IwahoriModel.UnitaryPELSetting F} {l : ℕ} {u : c.D.I → Pl F} {e : c.D.I → 𝓞 F}
theorem W_at (P : PS c l u e) {N C : ℕ} (hN : ∀ x ∈ IntegralAdelicVectors₂ F, N • x ∈ LL c) (hC : ∀ x ∈ LL c, C • x ∈ IntegralAdelicVectors₂ F)
    (hcop : l.Coprime (N * C)) (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l) (j : c.D.I) :
    ∃ W : IwahoriModel.SG.PELLocalDataAtPlace c.D (mkL P) j (u j),
      (∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F (u j)) →* IwahoriModel.VH.UUa F), IwahoriModel.VH.IsLocalUnitaryEmbedding (u j) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1) ∧
      ∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), ¬ l ∣ n → ∀ δ ∈ UnitarySimilitudeShimura.KOs (u j) (2 * Rank.r),
        W.inc δ ∈ (IwahoriModel.principalLevelOfType c.D n t (by omega) ht).K := by
  have hc : UnitaryLift.cP (u j) = u (c.D.cI j) := P.conjugation₂ j
  have hw : UnitaryLift.cP (u j) ≠ u j := by rw [hc]; exact P.inj.ne (c.D.cI_ne j)
  have m1 := P.mem j
  have m2 : (l : 𝓞 F) ∈ (UnitaryLift.cP (u j)).asIdeal := by rw [hc]; exact P.mem _
  have g0 := isStandardLatticeAt_of_coprime hN hC hcop m1
  have g1 := isStandardLatticeAt_of_coprime hN hC hcop m2
  have vl : ∀ v : Pl F, (l : 𝓞 F) ∈ v.asIdeal → Valued.v (cf v (l : 𝓞 F)) = WithZero.exp (-1 : ℤ) := fun v hv => by
    rw [map_natCast]; exact (hs v hv).2
  have hoff : ∀ z ∈ VoS c (u j), ∃ b : c.D.O, (mkL P).IsUnitAtPlace j b ∧ (mkL P).IsUnitAtPlace ((mkL P).c j) b ∧ b • z ∈ c.D.Λ := by
    intro z hz
    have i1 : e (c.D.cI j) ∈ (u j).asIdeal := P.e_in (c.D.cI_ne j).symm
    have i2 : e j ∈ (u (c.D.cI j)).asIdeal := P.e_in (c.D.cI_ne j)
    have not0 : e j + e (c.D.cI j) ∉ (u j).asIdeal := fun h =>
      P.e_not j (by simpa using sub_mem h i1)
    have not1 : e j + e (c.D.cI j) ∉ (UnitaryLift.cP (u j)).asIdeal := fun h => by
      rw [hc] at h
      exact P.e_not (c.D.cI j) (by simpa using sub_mem h i2)
    have hε : ∀ v : Pl F, (l : 𝓞 F) ∈ v.asIdeal → v ≠ u j → v ≠ UnitaryLift.cP (u j) →
        Valued.v (cf v (e j + e (c.D.cI j))) ≤ Valued.v (cf v (l : 𝓞 F)) := fun v hv v0 v1 => by
      obtain ⟨p, rfl⟩ := exists_eq_place_of_mem_of_card_quotient P.card P.hl P.inj P.mem P.cardResidueField v hv
      rw [vl _ hv]
      refine le_exp (valued_integerToCompletion_lt_one_of_mem (Ideal.add_mem _ (P.e_in fun h => v0 (by rw [h])) (P.e_in fun h => v1 (by rw [hc, h]))))
    obtain ⟨n, h0, hn⟩ := c.D.tors z
    obtain ⟨b, b0, b1, hb⟩ := off_AX (integerAdele_smul_mem_adelicLattice c) hN hC P.hl hcop m1 m2 _ not0 not1 hε (c.eV z) hz
      ⟨n, h0, by rw [← map_nsmul]; exact (equiv_mem_adelicLattice_iff c).2 hn⟩
    refine ⟨c.eO.symm b, isUnitAt_of_not_mem_asIdeal P (by rwa [c.eO.apply_symm_apply]),
      isUnitAt_of_not_mem_asIdeal P (j := c.D.cI j) (by rw [c.eO.apply_symm_apply, ← hc]; exact b1), (equiv_mem_adelicLattice_iff c).1 ?_⟩
    rw [eV_smul, c.eO.apply_symm_apply]
    exact hb
  refine ⟨mkW c (mkL P) j (u j) hw ⟨P.cardResidueField j, (hs _ m1).2⟩ g0 g1 (vl _ m1).le (vl _ m2).le ?_ ?_ hoff, ?_, ?_⟩
  · refine le_exp (valued_integerToCompletion_lt_one_of_mem ?_)
    rw [map_sub, map_one, mkL_e, ← neg_sub]
    exact neg_mem (P.e_one j)
  · refine le_exp (valued_integerToCompletion_lt_one_of_mem ?_)
    rw [map_sub, map_one, mkL_e, hc, ← neg_sub]
    exact neg_mem (P.e_one _)
  · intro jl hjl δ
    have e' := (VC.localUnitaryEmbedding_exists F (u j) hw).unique (VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ hw) hjl
    show (c.eG (localGLEmbedding c (u j) hw δ)).1 = _
    rw [groupEquiv_localGLEmbedding, e']
  · intro n t hn ht hd δ hδ
    refine lev_mem _ _ Fin.elim0 ?_ hδ
    show Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew F (u j)) = 1
    rw [← map_natCast (cf (u j))]
    exact valued_integerToCompletion_eq_one_of_not_mem (nat_not_mem ((Nat.Prime.coprime_iff_not_dvd P.hl).2 hd) m1)
theorem datum_discriminant_ne_zero₂ (c : IwahoriModel.UnitaryPELSetting F) : c.D.dis ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast c.D.dZ_ne_zero) (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun j' h => ?_)
  exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 h).1 (c.D.sep e).symm
theorem datum_discriminant_mem_of_sub_mem (c : IwahoriModel.UnitaryPELSetting F) (J : Ideal (𝓞 c.k)) {j j' : c.D.I} (h : j ≠ j') (hd : c.D.τ j c.D.α - c.D.τ j' c.D.α ∈ J) :
    c.D.dis ∈ J := by
  obtain ⟨q, hq⟩ : c.D.τ j c.D.α - c.D.τ j' c.D.α ∣ ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩)
  obtain ⟨q', hq'⟩ : ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) ∣
      ∏ j, ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α) :=
    Finset.dvd_prod_of_mem (fun j => ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α)) (Finset.mem_univ j)
  show (c.D.dZ : 𝓞 c.k) * _ ∈ J
  rw [hq', hq]
  exact J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_right _ hd))
end IwahoriModel.AdelicLattices.LocallySupportedAdeles
open _root_.IwahoriModel.AdelicLattices.LocallySupportedAdeles in
theorem IwahoriModel.locEnd : IwahoriModel.LocEnd := by
  intro F _ _ _ c _
  have tors : ∀ y : FiniteAdelicVector F, ∃ n : ℕ, 0 < n ∧ n • y ∈ LL c := fun y => by
    obtain ⟨n, h0, h⟩ := c.D.tors (c.eV.symm y)
    refine ⟨n, h0, ?_⟩
    have := (equiv_mem_adelicLattice_iff c).2 h
    rwa [map_nsmul, c.eV.apply_symm_apply] at this
  obtain ⟨N, C, hN0, hC0, hN, hC⟩ := lat_bounds (LL c) c.Λ_open c.Λ_cpt tors
  have hA : Ideal.absNorm (Ideal.span {c.D.dis}) ≠ 0 := fun h => by
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h; exact datum_discriminant_ne_zero₂ c h
  refine ⟨(N * C).primeFactors ∪ (Ideal.absNorm (Ideal.span {c.D.dis})).primeFactors, fun l hl hb hs R _ _ s hlR => ?_⟩
  have hcop : l.Coprime (N * C) := (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => hb (Finset.mem_union_left _
    (Nat.mem_primeFactors.2 ⟨hl, h, (mul_pos hN0 hC0).ne'⟩))
  have hcop2 : l.Coprime (Ideal.absNorm (Ideal.span {c.D.dis})) := (Nat.Prime.coprime_iff_not_dvd hl).2 fun h =>
    hb (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, h, hA⟩))
  let f : c.D.I → (𝓞 F →+* R) := fun j => (s.comp (c.D.τ j)).comp (c.eO.symm : 𝓞 F →+* c.D.O)
  have fl : ∀ j, f j (l : 𝓞 F) ∈ maximalIdeal R := fun j => by rw [map_natCast]; exact hlR
  have hbot : ∀ j, Ideal.comap (f j) (maximalIdeal R) ≠ ⊥ := fun j h => by
    have h1 : (l : 𝓞 F) ∈ Ideal.comap (f j) (maximalIdeal R) := fl j
    rw [h, Ideal.mem_bot] at h1
    exact hl.ne_zero (by exact_mod_cast h1)
  let u : c.D.I → Pl F := fun j => ⟨Ideal.comap (f j) (maximalIdeal R), Ideal.comap_isPrime _ _, hbot j⟩
  have hmem : ∀ j, (l : 𝓞 F) ∈ (u j).asIdeal := fl
  have hcrd : ∀ j, Nat.card (𝓞 F ⧸ (u j).asIdeal) = l := fun j => (hs (u j) (hmem j)).1
  have hinj : Function.Injective u := by
    intro j j' hjj
    by_contra hne
    have heq : (u j).asIdeal = (u j').asIdeal := congrArg _ hjj
    obtain ⟨n, hn⟩ := int_rep hl (hcrd j) (c.eO c.D.α)
    have a1 : f j (c.eO c.D.α - n) ∈ maximalIdeal R := hn
    have a2 : f j' (c.eO c.D.α - n) ∈ maximalIdeal R :=
      (show c.eO c.D.α - n ∈ (u j').asIdeal from heq ▸ hn)
    have a3 := sub_mem a1 a2
    have a4 : s (c.D.τ j c.D.α - c.D.τ j' c.D.α) ∈ maximalIdeal R := by
      have e1 : ∀ q, f q (c.eO c.D.α) = s (c.D.τ q c.D.α) := fun q => by
        show s (c.D.τ q (c.eO.symm (c.eO c.D.α))) = _
        rw [c.eO.symm_apply_apply]
      rw [map_sub, map_sub, e1, e1, map_intCast, map_intCast, sub_sub_sub_cancel_right] at a3
      rwa [map_sub]
    have a5 := datum_discriminant_mem_of_sub_mem c (Ideal.comap s (maximalIdeal R)) hne a4
    refine cop_false (Ideal.comap s (maximalIdeal R)) (Ideal.comap_ne_top _ (maximalIdeal.isMaximal R).ne_top) hcop2 ?_ ?_
    · show s (l : 𝓞 c.k) ∈ maximalIdeal R
      rw [map_natCast]; exact hlR
    · exact (Ideal.span_singleton_le_iff_mem _).2 a5 (Ideal.absNorm_mem _)
  have hcnj : ∀ j, UnitaryLift.cP (u j) = u (c.D.cI j) := fun j => IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => by
    have e1 : f (c.D.cI j) x = f j (IsCMField.ringOfIntegersComplexConj F x) := by
      show s (c.D.τ (c.D.cI j) (c.eO.symm x)) = s (c.D.τ j (c.eO.symm (IsCMField.ringOfIntegersComplexConj F x)))
      rw [c.D.τ_c]
      congr 2
      exact c.eO.injective (by rw [orderEquiv_star_eq_complexConj]; simp)
    show f j (IsCMField.ringOfIntegersComplexConj F x) ∈ maximalIdeal R ↔ f (c.D.cI j) x ∈ maximalIdeal R
    rw [e1])
  have hcc : ∀ j, c.D.cI (c.D.cI j) = j := fun j => c.D.sep (by
    show c.D.τ (c.D.cI (c.D.cI j)) c.D.α = c.D.τ j c.D.α
    rw [c.D.τ_c, c.D.τ_c, star_star])
  have hcard : Fintype.card c.D.I = Module.finrank ℤ (𝓞 F) :=
    c.D.cardI.trans (LinearEquiv.finrank_eq c.eO.toAddEquiv.toIntLinearEquiv)
  obtain ⟨e, he⟩ := exists_chinese_remainder_delta hinj
  have P : PS c l u e := ⟨hl, hcard, hinj, hmem, hcrd, hcnj, hcc, he⟩
  refine ⟨mkL P, u, rfl, ⟨hlR, fun _ => rfl, fun j j' => ?_⟩, fun j => ⟨hmem j, ?_, fun j' h => ?_⟩, hcnj, hinj,
    fun j => W_at P hN hC hcop hs j⟩
  · have h1 : f j (e j' - if j = j' then 1 else 0) ∈ maximalIdeal R := he j j'
    have h2 : s (c.D.τ j ((mkL P).e j')) = f j (e j') := rfl
    rw [h2]
    rw [map_sub] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  · rw [mkL_e]; exact P.e_one j
  · rw [mkL_e]; exact P.e_in h.symm
end
end
