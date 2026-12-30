import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.ConjugateDual
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.FrobeniusApproximation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
section
open scoped NumberField
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeightedShifting.InverseCyclotomicCharacterValues
open WeightedShifting.ComplexConjugationCM WeightedShifting.ConjugateDual
variable {l m : ℕ} [Fact l.Prime]

variable (l) in
theorem cyc_e (F : Fld) [NumberField F] : WeightedShifting.IsCyc F (WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹ := by
  refine ⟨fun g hg => ?_, fun w P φ hp hov hφ => ?_, fun P hP hp h hh => ?_, fun c hc g => ?_,
    fun K => ⟨cyc (l ^ K), fd_cyc (pow_pos (Fact.out : l.Prime).pos _), fun g hg => ?_⟩⟩
  · have hk : ∀ n, PolarisedDeformation.df3.kap l n g = 1 := fun n =>
      PolarisedDeformation.df3.mem_cyc_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2 n)
    have e : WeilDeligneTheory.padicCyclotomicCharacter₃ l g = 1 := by
      apply Units.ext
      refine PadicInt.ext_of_toZModPow.1 fun n => ?_
      have := congrArg (fun u : (ZMod (l ^ n))ˣ => (u : ZMod (l ^ n))) (hk n)
      simpa [PolarisedDeformation.df3.kap, WeilDeligneTheory.padicCyclotomicCharacter₃] using this
    simp [e]
  · have := hov.1
    have hpP : (l : Zb) ∉ P := fun h => hp (by rw [← hov.2]; exact (CharactersWithLocalConditions.nat_mem_under F P l).2 h)
    rw [MonoidHom.inv_apply, map_inv, inv_inv, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ (k := F) hpP hφ, GaloisComparison.qq, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, hov.2]
  · have := hP
    simp [WeilDeligneTheory.epsH_eq_one_of_mem_inertia hp hh]
  · rw [map_mul, map_mul, mul_right_comm, ← map_mul, AutomorphicRepresentationsGL.La.complexConjugation_sq hc, map_one, one_mul]
  · have e : ((((WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹ g : ℤ_[l]ˣ) : ℤ_[l])) = ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) := by
      rw [MonoidHom.inv_apply, map_inv]
    show ‖algebraMap ℚ_[l] (Ql l) ((((WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹ g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) - 1‖ ≤ ‖(l : Ql l)‖ ^ K
    rw [e]
    exact NormFunctor.InverseCyclotomicFrobenius.norm_sub_one (NormFunctor.InverseCyclotomicFrobenius.eps_mod (inv_mem hg))

theorem cyc_inv (g : G) : WeightedShifting.sQ (WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹ g * eps l g = 1 := by
  have e : MulSemiringAction.toRingAut G Qb g = g.toRingEquiv := RingEquiv.ext fun _ => rfl
  simp only [WeightedShifting.sQ, AutomorphyLiftingStatement.eps, WeilDeligneTheory.padicCyclotomicCharacter₃, MonoidHom.inv_apply, MonoidHom.comp_apply, e, ← map_mul, ← PadicInt.coe_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, PadicInt.coe_one, map_one]

theorem cyc_sq (g : G) : WeightedShifting.sQ (WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹ g = eps l g⁻¹ := by
  have h1 := cyc_inv (l := l) g
  have h2 : eps l g⁻¹ * eps l g = 1 := by rw [← GaloisComparison.eps_mul, inv_mul_cancel, GaloisComparison.eps_one]
  exact mul_right_cancel₀ (AutomorphyLiftingStatement.eps_ne _) (h1.trans h2.symm)

end WeightedShifting.InverseCyclotomicCharacterValues
end
end
section
open scoped NumberField
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeightedShifting.RepresentationCharacterTwist
open WeightedShifting.ComplexConjugationCM WeightedShifting.ConjugateDual
variable {l m : ℕ} [Fact l.Prime] {L : Fld}

def twR (t : G → (Ol l)ˣ) (R : Rep m (Ol l)) : Rep m (Ol l) := fun g => t g • R g

theorem twistRep_val (t : G → (Ol l)ˣ) (R : Rep m (Ol l)) (g : G) :
    (twR t R g).val = ((t g : Ol l)) • (R g).val := rfl

theorem gen_tw (t : G → (Ol l)ˣ) (R : Rep m (Ol l)) (g : G) :
    (AutomorphyLiftingStatement.gen (twR t R) g).val = ((t g : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen R g).val := by
  ext i j
  simp [AutomorphyLiftingStatement.gen, twistRep_val, Matrix.GeneralLinearGroup.map]

theorem tw_hom {t : G → (Ol l)ˣ} {R : Rep m (Ol l)} (ht : IsHom (Gal L) t) (hR : IsHom (Gal L) R) :
    IsHom (Gal L) (twR t R) := fun a ha b hb => by
  simp only [twR]
  rw [hR a ha b hb, ht a ha b hb, mul_comm (t a) (t b), units_mul_smul_mul_GL]

theorem lc_cont {t : G → (Ol l)ˣ} (ht : IsHom (Gal L) t) {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (hu : ∀ h ∈ U, h ∈ Gal L → t h = 1) : ContinuousOn (fun g => ((t g : Ol l) : Ql l)) (Gal L) := by
  intro g hg
  have o : IsOpen ((fun x => g⁻¹ * x) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  have gm : g ∈ (fun x => g⁻¹ * x) ⁻¹' U := by simpa using h1
  refine (continuousWithinAt_const (b := ((t g : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [inter_mem_nhdsWithin (Gal L : Set G) (o.mem_nhds gm)] with x hx
  have hx2 : g⁻¹ * x ∈ Gal L := mul_mem (inv_mem hg) hx.1
  have e : t x = t g * t (g⁻¹ * x) := by rw [← ht g hg _ hx2, mul_inv_cancel_left]
  rw [e, hu _ hx.2 hx2, mul_one]

theorem tw_cont {t : G → (Ol l)ˣ} {R : Rep m (Ol l)} (ht : ContinuousOn (fun g => ((t g : Ol l) : Ql l)) (Gal L))
    (hR : ContinuousOn (fun g => (AutomorphyLiftingStatement.gen R g).val) (Gal L)) : ContinuousOn (fun g => (AutomorphyLiftingStatement.gen (twR t R) g).val) (Gal L) :=
  (ht.smul hR).congr fun g _ => gen_tw t R g

theorem tw_int {E : LocalLiftingRing.Cf l} {t : G → (Ol l)ˣ} {R : Rep m (Ol l)} (ht : ∀ g ∈ Gal L, ((t g : Ol l) : Ql l) ∈ LocalLiftingRing.OE E)
    (hE : ∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R g).val i j ∈ LocalLiftingRing.OE E) : ∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen (twR t R) g).val i j ∈ LocalLiftingRing.OE E := by
  intro g hg i j
  rw [gen_tw]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Subring.mul_mem _ (ht g hg) (hE g hg i j)

theorem tw_gram {t : G → (Ol l)ˣ} {R : Rep m (Ol l)} {a₀ : ℕ} {g₁ : Fin m × Fin m → G} (ht : IsHom (Gal L) t)
    (hn : ∀ g ∈ Gal L, ‖((t g : Ol l) : Ql l)‖ = 1) (hg : WeightedShifting.RepGramDetValuationLe L R a₀ g₁) : WeightedShifting.RepGramDetValuationLe L (twR t R) a₀ g₁ := by
  obtain ⟨h1, h2⟩ := hg
  have hL : ∀ k, g₁ k ∈ Gal L := fun k =>
    (Subgroup.mem_inf.1 (show g₁ k ∈ Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)) from h1 k)).1
  refine ⟨h1, ?_⟩
  set u : Fin m × Fin m → Ql l := fun k => ((t (g₁ k) : Ol l) : Ql l) with hu
  have e : (Matrix.of fun k j => (AutomorphyLiftingStatement.gen (twR t R) (g₁ k * g₁ j)).val.trace) =
      Matrix.diagonal u * (Matrix.of fun k j => (AutomorphyLiftingStatement.gen R (g₁ k * g₁ j)).val.trace) * Matrix.diagonal u := by
    ext k j
    rw [Matrix.of_apply, gen_tw, Matrix.trace_smul, ht _ (hL k) _ (hL j)]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hu]
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_mul, norm_prod]
  simp only [hu, hn _ (hL _), Finset.prod_const_one, one_mul, mul_one]
  exact h2

theorem coe_pow_eq_one_of_pow_eq_one {n : ℕ} {u : (Ol l)ˣ} (h : u ^ n = 1) : ((u : Ol l) : Ql l) ^ n = 1 := by
  have := congrArg (fun v : (Ol l)ˣ => ((v : Ol l) : Ql l)) h
  simpa using this

theorem norm_eq_one_of_pow_eq_one₆ {n : ℕ} (hn : 0 < n) {u : (Ol l)ˣ} (h : u ^ n = 1) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have e : ‖((u : Ol l) : Ql l)‖ ^ n = 1 := by rw [← norm_pow, coe_pow_eq_one_of_pow_eq_one h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 e

def mkU (E : LocalLiftingRing.Cf l) (u : (Ol l)ˣ) (h1 : ((u : Ol l) : Ql l) ∈ LocalLiftingRing.OE E) (h2 : ((u⁻¹ : (Ol l)ˣ) : Ol l).1 ∈ LocalLiftingRing.OE E) :
    (LocalLiftingRing.OE E)ˣ :=
  ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (show ((u : Ol l) : Ql l) * ((u⁻¹ : (Ol l)ˣ) : Ol l).1 = 1 from congrArg Subtype.val u.mul_inv),
    Subtype.ext (show ((u⁻¹ : (Ol l)ˣ) : Ol l).1 * ((u : Ol l) : Ql l) = 1 from congrArg Subtype.val u.inv_mul)⟩

theorem integersInclusion_mkUnit (E : LocalLiftingRing.Cf l) (u : (Ol l)ˣ) h1 h2 : integersInclusion E (mkU E u h1 h2 : LocalLiftingRing.OE E) = (u : Ol l) := rfl

end WeightedShifting.RepresentationCharacterTwist
end
end
section
open scoped NumberField
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace WeightedShifting
open WeightedShifting.ComplexConjugationCM WeightedShifting.ConjugateDual WeightedShifting.ConjugateDualUnramified WeightedShifting.ConjugateDualTrace WeightedShifting.InverseCyclotomicCharacterValues WeightedShifting.RepresentationCharacterTwist

theorem pAExOf_holds : AuxiliaryDataExistsReduction := by
  intro hG L _ _ l m _ a δ₀ D
  have hc := D.hcx
  obtain ⟨⟨hB, hBs, hS, -⟩, -⟩ := hG L m l D.ι D.E₀ D.S D.one D.fld
  obtain ⟨g₁, hg1, hg2⟩ := D.gram
  have G1 : RepGramDetValuationLe L D.R' a g₁ := ⟨hg1, hg2⟩
  have ht1 : IsHom (Gal L) D.θ := fun a ha b hb => D.θm a ha b hb
  let t2 : G → (Ol l)ˣ := fun g => (D.θ (D.cx * g * D.cx))⁻¹
  have ht2 : IsHom (Gal L) t2 := fun a ha b hb => by
    have e : D.cx * (a * b) * D.cx = (D.cx * a * D.cx) * (D.cx * b * D.cx) := by
      rw [show (D.cx * a * D.cx) * (D.cx * b * D.cx) = D.cx * a * (D.cx * D.cx) * b * D.cx by group, isComplexConj_mul_self hc]
      group
    show (D.θ (D.cx * (a * b) * D.cx))⁻¹ = (D.θ (D.cx * a * D.cx))⁻¹ * (D.θ (D.cx * b * D.cx))⁻¹
    rw [e, D.θm _ (conj_mem hc ha) _ (conj_mem hc hb), mul_inv]
  obtain ⟨K', hK', hK⟩ := D.θs
  have o1 : IsOpen (Gal K' : Set G) := by have := hK'; exact isOpen_Gal K'
  have cont1 := lc_cont ht1 o1 (one_mem _) (fun h hU hL => hK h (Subgroup.mem_inf.2 ⟨hL, hU⟩))
  have cont2 := lc_cont ht2 (U := (fun x => D.cx * x * D.cx) ⁻¹' (Gal K' : Set G))
    (o1.preimage ((continuous_const.mul continuous_id).mul continuous_const))
    (by show D.cx * 1 * D.cx ∈ Gal K'; rw [mul_one, isComplexConj_mul_self hc]; exact one_mem _)
    (fun h hU hL => by
      show (D.θ (D.cx * h * D.cx))⁻¹ = 1
      rw [hK _ (Subgroup.mem_inf.2 ⟨conj_mem hc hL, hU⟩), inv_one])
  have p1 : ∀ g ∈ Gal L, D.θ g ^ D.l₂ = 1 := fun g hg => D.θp g hg
  have p2 : ∀ g ∈ Gal L, t2 g ^ D.l₂ = 1 := fun g hg => by
    show (D.θ (D.cx * g * D.cx))⁻¹ ^ D.l₂ = 1
    rw [inv_pow, D.θp _ (conj_mem hc hg), inv_one]
  have hr := R2_hom hc D.rep.1
  have hi := R2_int hc D.rep.1 D.int
  have G2 := R2_gram hc D.rep.1 G1
  exact ⟨{
    χ := (WeilDeligneTheory.padicCyclotomicCharacter₃ l)⁻¹
    g₁ := g₁
    g₂ := gTwo D.cx g₁
    R₂ := R2dual l D.cx D.R'
    Rt := twR D.θ D.R'
    R₂t := twR t2 (R2dual l D.cx D.R')
    cE := fun v => mkU D.E (D.cv v) (D.root _ (coe_pow_eq_one_of_pow_eq_one (D.cvp v)))
      (D.root _ (coe_pow_eq_one_of_pow_eq_one (by rw [inv_pow, D.cvp v, inv_one])))
    cyc := cyc_e l L
    inv := cyc_inv
    base := by
      have ok1 : OkS l D.S := ⟨hS, fun w hw => D.good.ell w hw⟩
      refine ⟨hB, hBs, ok1, ?_⟩
      obtain ⟨hq1, hq2, -, hq4⟩ := D.hq₂
      rw [hq4]
      refine ⟨fun w hw => ?_, fun w hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (D.good.ell w hw))⟩
      have e : UnitaryLift.cP (UnitaryLift.cP D.q₂) = D.q₂ := AutomorphyLiftingStatement.cPl_cPl _
      rcases Finset.mem_insert.1 hw with e1 | hw
      · rw [e1]; exact ⟨hq2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      rcases Finset.mem_insert.1 hw with e2 | hw
      · rw [e2, e]
        exact ⟨fun h => hq2 h.symm, Finset.mem_insert_self _ _⟩
      · exact ⟨(hS w hw).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS w hw).2)⟩
    conj := ⟨isComplexConj_mul_self hc, fun g hg => conj_mem hc hg⟩
    rep := ⟨⟨hr, R2_cont hc D.rep⟩, ⟨tw_hom ht1 D.rep.1, tw_cont cont1 D.rep.2⟩,
      ⟨tw_hom ht2 hr, tw_cont cont2 (R2_cont hc D.rep)⟩⟩
    int := fun g hg i j => ⟨hi g hg i j,
      tw_int (fun g hg => D.root _ (coe_pow_eq_one_of_pow_eq_one (p1 g hg))) D.int g hg i j,
      tw_int (fun g hg => D.root _ (coe_pow_eq_one_of_pow_eq_one (p2 g hg))) hi g hg i j⟩
    gram := ⟨G1, G2, tw_gram ht1 (fun g hg => norm_eq_one_of_pow_eq_one₆ D.pos.2 (p1 g hg)) G1,
      tw_gram ht2 (fun g hg => norm_eq_one_of_pow_eq_one₆ D.pos.2 (p2 g hg)) G2⟩
    dual := fun g hg => by rw [gen_R2 hc D.rep.1 hg, cyc_sq]
    tw1 := fun g _ => gen_tw _ _ g
    tw2 := fun g _ => gen_tw _ _ g
    hcE := fun v => integersInclusion_mkUnit _ _ _ _ }⟩

end WeightedShifting

end
end
