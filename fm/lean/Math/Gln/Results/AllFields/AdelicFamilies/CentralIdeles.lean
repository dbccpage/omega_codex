import Gln.Results.AllFields.AdelicFamilies.StrongApproximation
import Gln.Results.AllFields.RankTwo.FiniteLevel

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

open GeneralLinearForms.MainStatements₂ (HasLevel FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart)
open MainClauses.ArithmeticGeometry.Eigen.Level (pr infiniteComponent)

def sn : Ad F →+* FiniteAdeleRingOf F := RingHom.snd _ _
def fs : Ad F →+* InfiniteAdeleSpace F := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp (RingHom.fst _ _)
section
variable {n : ℕ}
def fin : G F n →* GL (Fin n) (FiniteAdeleRingOf F) := GeneralLinearGroup.map sn
theorem fin_jAf (y : GL (Fin n) (FiniteAdeleRingOf F)) : fin (finiteAdelicInclusion y) = y := Units.ext (Matrix.ext fun a b => by
  show sn ((1 : Matrix _ _ (Ad F)) a b) + (y.val - 1) a b = _
  rw [RamanujanSelberg.UnipotentRadicalParametrization.one_ent]
  exact add_sub_cancel _ _)
theorem fin_jArch (h : GL (Fin n) (InfiniteAdeleSpace F)) : fin (jArch h) = 1 := Units.ext (Matrix.ext fun a b => by
  show sn ((1 : Matrix _ _ (Ad F)) a b) + 0 = _
  rw [RamanujanSelberg.UnipotentRadicalParametrization.one_ent]
  exact add_zero _)
theorem prI_jAf (y : GL (Fin n) (FiniteAdeleRingOf F)) : GeneralLinearGroup.map infiniteComponent (finiteAdelicInclusion y) = 1 := Units.ext (Matrix.ext fun a b => by
  show infiniteComponent ((1 : Matrix _ _ (Ad F)) a b) + 0 = _
  rw [RamanujanSelberg.UnipotentRadicalParametrization.one_ent]
  exact add_zero _)
theorem map_projection_eq_map_finitePart (v : Pl F) (g : G F n) : GeneralLinearGroup.map (pr v) g = GeneralLinearGroup.map (at' v) (fin g) := Units.ext rfl
theorem split (b : Basic F n) (g : G F n) : jArch (infPart g) * finiteAdelicInclusion (fin g) = g := by
  obtain ⟨y, e⟩ := b.parts.1 g
  have : fin g = y := by rw [e, map_mul, fin_jArch, fin_jAf, one_mul]
  rw [this, ← e]
theorem inf_jArch (b : Basic F n) (h : GL (Fin n) (InfiniteAdeleSpace F)) : infPart (jArch h) = h := by
  have := (b.parts.2.1 h 1).1
  rwa [map_one, mul_one] at this
theorem inf_jAf (b : Basic F n) (y : GL (Fin n) (FiniteAdeleRingOf F)) : infPart (finiteAdelicInclusion y : G F n) = 1 := by
  have := (b.parts.2.1 1 y).1
  rwa [map_one, one_mul] at this
theorem mul_parts (b : Basic F n) (g h : GL (Fin n) (InfiniteAdeleSpace F)) (y z) : jArch g * finiteAdelicInclusion y * (jArch h * finiteAdelicInclusion z) = jArch (g * h) * finiteAdelicInclusion (y * z) := by
  rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (finiteAdelicInclusion y), ← (b.parts.2.1 h y).2.eq, mul_assoc]

theorem fixed_local {φ : G F n → ℂ} (hφ : FiniteLevel φ) {k : G F n} (h : GeneralLinearGroup.map infiniteComponent k = 1)
    (hv : ∀ v, GeneralLinearGroup.map (pr v) k ∈ KO v n ∧ ∀ g, φ (g * finitePlaceEmbedding v (GeneralLinearGroup.map (pr v) k)) = φ g) : ∀ g, φ (g * k) = φ g := by
  obtain ⟨⟨T, m⟩, hp⟩ := Eigen.Level.cong_sub hφ
  suffices ∀ S : Finset (Pl F), (∀ v ∈ T, v ∉ S → GeneralLinearGroup.map (pr v) k = 1) → ∀ g, φ (g * k) = φ g from this T fun v a b => absurd a b
  intro S
  induction S using Finset.induction_on generalizing k with
  | empty =>
    intro hT
    refine hp (a := k) ⟨h, fun v a c => ?_⟩ ((Eigen.Level.map_eq_one infiniteComponent k).1 h)
    by_cases e : v ∈ T
    · rw [hT v e (Finset.notMem_empty v)]; simp
    · have one : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) a c ∈ v.adicCompletionIntegers F := ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 (one_mem _) a c).1
      have := (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 (hv v).1 a c
      rw [Eigen.Level.boxRadius, if_neg e]
      exact ⟨sub_mem this.1 one, sub_mem this.2 one⟩
  | insert v S _ ih =>
    intro hT g
    have e (w : Pl F) : GeneralLinearGroup.map (pr w) (k * (finitePlaceEmbedding v (GeneralLinearGroup.map (pr v) k))⁻¹) = if w = v then 1 else GeneralLinearGroup.map (pr w) k := by
      split_ifs with hw
      · subst hw; rw [map_mul, map_inv, Eigen.Level.map_same, mul_inv_cancel]
      · rw [map_mul, map_inv, Eigen.Level.map_ne hw, inv_one, mul_one]
    have := ih (k := k * (finitePlaceEmbedding v (GeneralLinearGroup.map (pr v) k))⁻¹) (by rw [map_mul, map_inv, Eigen.Level.map_inf, h, inv_one, mul_one]) (fun w => by
      rw [e]; split_ifs
      · exact ⟨one_mem _, fun g => by rw [map_one, mul_one]⟩
      · exact hv w) (fun w a c => by
      rw [e]; split_ifs with hw
      · rfl
      · exact hT w a (by simp [hw, c])) g
    rw [← this, ← (hv v).2 (g * (k * _)), mul_assoc, inv_mul_cancel_right]
end

variable {𝔫 𝔠 𝔞 : Ideals F} {I : Ideal (𝓞 F)}

theorem norm_iff (hn : 𝔫.val = I) (v : Pl F) (x : v.adicCompletion F) :
    ‖x‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ multiplicity v.asIdeal I ↔ Valued.v x ≤ WithZero.exp (-ct v 𝔫) := by
  rw [idealCount_eq_multiplicity hn, ← GaussianFoundations.Ideles.norm_le_zpow_iff, _root_.zpow_neg, zpow_natCast, inv_pow]; rfl
theorem row_iff {A : Type} [CommRing A] (P : A → Prop) (x : Matrix (Fin 2) (Fin 2) A) :
    (∀ a b : Fin 2, a.val + 1 = 2 → P ((x - 1) a b)) ↔ P (x 1 0) ∧ P (x 1 1 - 1) := by
  simp [Fin.forall_fin_two]

theorem integralSubgroup_at (v : Pl F) (κ : GL (Fin 2) (FiniteAdeleRingOf F)) : GeneralLinearGroup.map (at' v) κ ∈ KO v 2 ↔ ∀ i j, vl v (κ.val i j) ≤ 1 ∧ vl v (κ⁻¹.val i j) ≤ 1 := by
  rw [RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff, ← map_inv]; rfl
theorem level_iff (hn : 𝔫.val = I) (κ : GL (Fin 2) (FiniteAdeleRingOf F)) : AdelicLinks 𝔫 1 1 1 κ ↔ ∀ v, GeneralLinearGroup.map (at' v) κ ∈ KO v 2 ∧
    ∀ a c : Fin 2, a.val + 1 = 2 → ‖((GeneralLinearGroup.map (at' v) κ).val - 1) a c‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ multiplicity v.asIdeal I := by
  have r (v : Pl F) : (∀ a c : Fin 2, a.val + 1 = 2 → ‖((GeneralLinearGroup.map (at' v) κ).val - 1) a c‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ multiplicity v.asIdeal I) ↔
      vl v (κ.val 1 0) ≤ WithZero.exp (-ct v 𝔫) ∧ vl v (κ.val 1 1 - 1) ≤ WithZero.exp (-ct v 𝔫) := by
    rw [row_iff fun x => ‖x‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ multiplicity v.asIdeal I, norm_iff hn, norm_iff hn]; rfl
  simp only [r, integralSubgroup_at]
  refine ⟨fun p v => ⟨fun i j => ⟨in_one.1 (p.entries i j) v, in_one.1 (p.inv_one.entries i j) v⟩, ?_, p.one v⟩, fun k =>
    AdelicLinks.of_entries (integral_of hn) (fun i j => in_one.2 fun w => ((k w).1 i j).1) (fun i j => in_one.2 fun w => ((k w).1 i j).2) (fun w => (k w).2.1) fun w => (k w).2.2⟩
  exact (show MemIdealClosure 𝔫 (κ.val 1 0) from p.c.cast) v

def Fixed (𝔫 : Ideals F) (φ : G F 2 → ℂ) : Prop := ∀ κ, AdelicLinks 𝔫 1 1 1 κ → ∀ g, φ (g * finiteAdelicInclusion κ) = φ g
theorem fixed_iff (b : Basic F 2) (hn : 𝔫.val = I) (φ : G F 2 → ℂ) : Fixed 𝔫 φ ↔ OpenLevel φ ∧ ∀ v, HasLevel v (multiplicity v.asIdeal I) φ := by
  refine ⟨fun h => ⟨?_, fun v x hx hr g => ?_⟩, fun ⟨o, l⟩ κ p => fixed_local ((b.smooth φ).2.1.1 o) (prI_jAf κ) fun v => ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [((continuous_const_mul y⁻¹).tendsto' y 1 (inv_mul_cancel y)).eventually (level_nhds (integral_of hn))] with z hz
    funext g
    have := h _ hz (g * finiteAdelicInclusion y)
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left] at this
    exact this.trans (congrFun hy g)
  · have e := split b (finitePlaceEmbedding v x)
    rw [b.parts.2.2.2.1, map_one, one_mul] at e
    rw [← e]
    refine h _ ((level_iff hn _).2 fun w => ?_) g
    rw [← map_projection_eq_map_finitePart]
    by_cases hw : w = v
    · subst hw
      rw [Eigen.Level.map_same]
      exact ⟨hx, hr⟩
    · rw [Eigen.Level.map_ne hw]
      exact ⟨one_mem _, fun a c _ => (norm_iff hn w _).2 (by simp)⟩
  · rw [map_projection_eq_map_finitePart, fin_jAf]
    have := (level_iff hn κ).1 p v
    exact ⟨this.1, l v _ this.1 this.2⟩

def zf : (FiniteAdeleRingOf F)ˣ →* (Ad F)ˣ := Units.map (MonoidHom.prod (1 : FiniteAdeleRingOf F →* InfiniteAdeleRing F) (MonoidHom.id _))
def loc (v : Pl F) : (v.adicCompletion F)ˣ →* (FiniteAdeleRingOf F)ˣ := Units.map (FiniteAdeleRing.ofAdicCompletion F v)
theorem scalar_eq_arch_mul_finite (b : Basic F 2) (z : (Ad F)ˣ) : (blockScalarDiagonal 2 z : G F 2) = jArch (blockScalarDiagonal 2 (Units.map fs.toMonoidHom z)) * finiteAdelicInclusion (blockScalarDiagonal 2 (Units.map sn.toMonoidHom z)) := by
  rw [← generalLinearGroup_map_diagonalUnit, ← generalLinearGroup_map_diagonalUnit]
  exact (split b _).symm
theorem scalar_finiteIdele (b : Basic F 2) (c : (FiniteAdeleRingOf F)ˣ) : (blockScalarDiagonal 2 (zf c) : G F 2) = finiteAdelicInclusion (blockScalarDiagonal 2 c) := by
  have e : Units.map fs.toMonoidHom (zf c) = 1 := Units.ext (map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F))
  rw [scalar_eq_arch_mul_finite b, e, diagonalUnit_one₆, map_one, one_mul]; rfl
theorem det_jFin (v : Pl F) (u : (v.adicCompletion F)ˣ) : GeneralLinearGroup.det (finitePlaceEmbedding (n := 1) v (blockScalarDiagonal 1 u)) = zf (loc v u) := Units.ext (by
  rw [GeneralLinearGroup.val_det_apply, det_fin_one, Eigen.Level.localEmbedding_val_apply]
  exact (Eigen.Level.of_val v u).symm)
theorem jFin_scalarDiagonal (v : Pl F) (u : (v.adicCompletion F)ˣ) : finitePlaceEmbedding v (blockScalarDiagonal 2 u) = (blockScalarDiagonal 2 (zf (loc v u)) : G F 2) := by
  rw [GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_two_eq_diagonalGL, GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_two_eq_diagonalGL, Eigen.Level.j_diag]; rfl
theorem loc_same (v : Pl F) (u : (v.adicCompletion F)ˣ) : at' v (loc v u).val = u.val :=
  RestrictedProduct.mulSingle_eq_same (fun u : Pl F => u.adicCompletionIntegers F) v u.val
theorem loc_ne {v w : Pl F} (h : w ≠ v) (u : (v.adicCompletion F)ˣ) : at' w (loc v u).val = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (fun u : Pl F => u.adicCompletionIntegers F) u.val h
theorem idealCount_prime_self (v : Pl F) : ct v (prime v) = 1 := FractionalIdeal.count_self F v
theorem fractionalIdeal_loc {v : Pl F} {ϖ} (h : Unif v ϖ) : idealOfIdele (loc v ϖ) = prime v := fractionalIdeal_iff.2 fun w => by
  show Valued.v (at' w _) = _
  by_cases e : w = v
  · subst e; rw [loc_same, idealCount_prime_self]; exact h
  · rw [loc_ne e, show ct w (prime v) = 0 from FractionalIdeal.count_maximal_coprime F w (Ne.symm e), map_one, neg_zero, WithZero.exp_zero]
theorem multiplicity_zero_of (hI : I ≠ ⊥) {v : Pl F} (hv : ¬v.asIdeal ∣ I) : multiplicity v.asIdeal I = 0 :=
  (multiplicity_eq_zero (FiniteMultiplicity.of_prime_left v.prime hI)).2 hv
theorem loc_one (hn : 𝔫.val = I) {v : Pl F} (hv : ¬v.asIdeal ∣ I) {ϖ} (h : Unif v ϖ) : MemIdealClosure 𝔫 ((loc v ϖ).val - 1) := fun w => by
  by_cases e : w = v
  · subst e
    have : MemIdealClosure 1 ((loc w ϖ).val - 1) := (MemIdealClosure.int (integral_of (𝔠 := prime w) rfl) ((MemIdealClosure.self _).cast (fractionalIdeal_loc h))).sub MemIdealClosure.one
    rw [idealCount_eq_multiplicity hn, multiplicity_zero_of (FractionalIdeal.coeIdeal_ne_zero.1 (hn ▸ 𝔫.ne_zero)) hv]
    exact in_one.1 this w
  · show Valued.v (at' w _) ≤ _
    rw [map_sub, loc_ne e, map_one, sub_self, map_zero]; exact zero_le
theorem exists_unif (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨x, h⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1))
  exact ⟨Units.mk0 x fun e => WithZero.exp_ne_zero (h.symm.trans (by rw [e, map_zero])), h⟩

def Centre (I : Ideal (𝓞 F)) (𝔫 𝔠 : Ideals F) (c : (FiniteAdeleRingOf F)ˣ) : Prop := idealOfIdele c = 𝔠 ∧ MemIdealClosure 𝔫 (c.val - 1) ∧ ∀ χ η, Character I χ η → η (zf c) = χ (num 𝔠)
theorem exists_centre (hn : 𝔫.val = I) {d : FiniteAdeleRingOf F} (hd : MemIdealClosure 𝔫 (d - 1)) (i : Integral 𝔠) (h : MemIdealClosure 𝔠 d) : ∃ c, Centre I 𝔫 𝔠 c := by
  have e := i.val
  generalize num 𝔠 = J at e
  clear i
  induction J using UniqueFactorizationMonoid.induction_on_prime generalizing 𝔠 with
  | h₁ => exact absurd (e.trans FractionalIdeal.coeIdeal_bot) 𝔠.ne_zero
  | h₂ J u =>
    obtain rfl : 𝔠 = 1 := Units.ext (by rw [e, Ideal.isUnit_iff.1 u]; rfl)
    exact ⟨1, map_one _, MemIdealClosure.zero.of_eq (sub_self _).symm, fun χ η _ => by rw [num_one, map_one, map_one, map_one]⟩
  | h₃ J P hJ hP ih =>
    let v : Pl F := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    obtain ⟨𝔡, e'⟩ := exists_ideal hJ
    obtain rfl : 𝔠 = prime v * 𝔡 := Units.ext (by rw [e, Units.val_mul, e', FractionalIdeal.coeIdeal_mul]; rfl)
    have iv : Integral (prime v) := integral_of rfl
    obtain ⟨c, c1, c2, c3⟩ := ih (MemIdealClosure.drop iv h) e'
    obtain ⟨ϖ, hϖ⟩ := exists_unif v
    have hv : ¬v.asIdeal ∣ I := fun k => by
      have a : MemIdealClosure (prime v) d := MemIdealClosure.drop (integral_of e') h.cast
      have b : MemIdealClosure (prime v) (d - 1) := fun w => (hd w).trans (WithZero.exp_le_exp.2 (neg_le_neg (le_iff.1 (by
        rw [hn]; exact FractionalIdeal.coeIdeal_le_coeIdeal F |>.2 (Ideal.le_of_dvd k)) w)))
      have := a.sub b v
      rw [sub_sub_cancel, map_one, idealCount_prime_self, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
      omega
    refine ⟨loc v ϖ * c, by rw [map_mul, fractionalIdeal_loc hϖ, c1], ?_, fun χ η k => ?_⟩
    · exact ((MemIdealClosure.drop iv (((MemIdealClosure.self _).cast (fractionalIdeal_loc hϖ)).mul c2)).add (loc_one hn hv hϖ)).of_eq (by rw [Units.val_mul]; ring)
    · rw [num_mul iv (integral_of e'), map_mul, map_mul, map_mul, c3 χ η k, ← det_jFin, (k.2.2 v).2 hv ϖ hϖ, num_eq (𝔠 := prime v) rfl]

end MainClauses.ArithmeticGeometry.Congruence.Fam
