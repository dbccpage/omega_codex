import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.BlockCalculus
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.IwahoriBernsteinCommutation
section

open Filter Topology
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnipotentPowersOpenSubgroup
section abs
variable {Γ V : Type} [Group Γ] [AddCommGroup V] (f : Γ → V) (hf : ∀ a b, f (a * b) = f a + f b)
include hf
theorem fOne : f 1 = 0 := by
  have := hf 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem fInv (a : Γ) : f a⁻¹ = -f a := by
  have := hf a⁻¹ a
  rw [inv_mul_cancel, fOne f hf] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem fPow (a : Γ) (e : ℕ) : f (a ^ e) = e • f a := by
  induction e with
  | zero => rw [pow_zero, zero_smul, fOne f hf]
  | succ k ih => rw [pow_succ, hf, ih, succ_nsmul]
def subgroupImageSubmodule (Λ₀ : Subgroup Γ) : Submodule ℤ V := AddSubgroup.toIntSubmodule
  { carrier := f '' Λ₀
    zero_mem' := ⟨1, one_mem _, fOne f hf⟩
    add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, hf a b⟩
    neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, inv_mem ha, fInv f hf a⟩ }
def toImg (Λ₀ : Subgroup Γ) : Λ₀ →* Multiplicative (subgroupImageSubmodule f hf Λ₀) where
  toFun a := Multiplicative.ofAdd ⟨f a, a, a.2, rfl⟩
  map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (fOne f hf))
  map_mul' a b := congrArg Multiplicative.ofAdd (Subtype.ext (hf a b))
theorem toImg_bij (hi : Function.Injective f) (Λ₀ : Subgroup Γ) : Function.Bijective (toImg f hf Λ₀) := by
  constructor
  · intro a b h
    exact Subtype.ext (hi (congrArg (fun x : Multiplicative (subgroupImageSubmodule f hf Λ₀) => x.toAdd.1) h))
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
omit hf in
theorem exists_extension_of_coprime_smul {l R : ℕ} [Fact l.Prime] (N : Submodule ℤ V) (red : N →+ (Fin R → ZMod l)) :
    ∃ y : V → Fin R → ZMod l, ∀ v (e : ℕ) (h : e • v ∈ N), e.Coprime l → (e : ZMod l) • y v = red ⟨e • v, h⟩ := by
  refine ⟨fun v => if h : ∃ e : ℕ, e.Coprime l ∧ e • v ∈ N then
    ((h.choose : ZMod l)⁻¹) • red ⟨h.choose • v, h.choose_spec.2⟩ else 0, fun v e h he => ?_⟩
  have hx : ∃ e : ℕ, e.Coprime l ∧ e • v ∈ N := ⟨e, he, h⟩
  simp only [dif_pos hx]
  have h0 : (hx.choose : ZMod l) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).2 hx.choose_spec.1).ne_zero
  have hs := hx.choose_spec.2
  have : (e : ZMod l) • red ⟨hx.choose • v, hs⟩ = (hx.choose : ZMod l) • red ⟨e • v, h⟩ := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul]
    congr 1
    exact Subtype.ext (smul_comm e hx.choose v)
  rw [smul_comm, this, smul_smul, inv_mul_cancel₀ h0, one_smul]
theorem latAbs [Module ℚ V] {l : ℕ} [Fact l.Prime] (hi : Function.Injective f) (Λ₀ Λ₁ : Subgroup Γ) (M : Submodule ℤ V) (hM : M.FG)
    (h0 : ∀ c ∈ Λ₀, f c ∈ M) (h1 : ∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) :
    ∃ (R : ℕ) (y : Γ → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
      (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y := by
  have hle : subgroupImageSubmodule f hf Λ₀ ≤ M := by rintro _ ⟨a, ha, rfl⟩; exact h0 a ha
  have : Module.Finite ℤ (subgroupImageSubmodule f hf Λ₀) := Module.Finite.iff_fg.2 (hM.of_le hle)
  have : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  have : Module.Free ℤ (subgroupImageSubmodule f hf Λ₀) := inferInstance
  let B := Module.finBasis ℤ (subgroupImageSubmodule f hf Λ₀)
  let red : subgroupImageSubmodule f hf Λ₀ →+ (Fin (Module.finrank ℤ (subgroupImageSubmodule f hf Λ₀)) → ZMod l) :=
    { toFun := fun v i => ((B.equivFun v i : ℤ) : ZMod l)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp }
  obtain ⟨y, hy⟩ := exists_extension_of_coprime_smul (subgroupImageSubmodule f hf Λ₀) red
  have hp : ∀ a (e : ℕ), a ^ e ∈ Λ₀ → e • f a ∈ subgroupImageSubmodule f hf Λ₀ := fun a e h => ⟨a ^ e, h, fPow f hf a e⟩
  refine ⟨_, fun a => y (f a), fun a ha c hc => ⟨hi (by rw [hf, hf, add_comm]), ?_⟩, fun a _ e he h => ?_, ?_⟩
  · obtain ⟨e, he, hae⟩ := h1 a ha
    obtain ⟨e', he', hce⟩ := h1 c hc
    have hee := Nat.Coprime.mul_left he he'
    have m1 : (e * e') • f a ∈ subgroupImageSubmodule f hf Λ₀ := hp a _ (by rw [pow_mul]; exact pow_mem hae _)
    have m2 : (e * e') • f c ∈ subgroupImageSubmodule f hf Λ₀ := hp c _ (by rw [mul_comm, pow_mul]; exact pow_mem hce _)
    have m3 : (e * e') • f (a * c) ∈ subgroupImageSubmodule f hf Λ₀ := by rw [hf, smul_add]; exact add_mem m1 m2
    have hn : ((e * e' : ℕ) : ZMod l) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).2 hee).ne_zero
    refine smul_right_injective _ hn ?_
    show _ • y (f (a * c)) = _ • (y (f a) + y (f c))
    rw [smul_add, hy _ _ m1 hee, hy _ _ m2 hee, hy _ _ m3 hee, ← map_add]
    congr 1
    exact Subtype.ext (by show (e * e') • f (a * c) = (e * e') • f a + (e * e') • f c; rw [hf, smul_add])
  · refine hi ?_
    have := fPow f hf a e
    rw [h, fOne f hf] at this
    rw [fOne f hf]
    exact (nsmul_eq_zero_iff.1 this.symm).resolve_right he.ne'
  · let φ := MulEquiv.ofBijective _ (toImg_bij f hf hi Λ₀)
    refine ⟨_, (AddEquiv.toMultiplicative B.equivFun.toAddEquiv.symm).trans φ.symm, Pi.basisFun _ _, fun i => ?_⟩
    have e1 : ∀ v : subgroupImageSubmodule f hf Λ₀, f (φ.symm (Multiplicative.ofAdd v)) = v.1 := fun v =>
      congrArg (fun x : Multiplicative (subgroupImageSubmodule f hf Λ₀) => x.toAdd.1) (φ.apply_symm_apply (Multiplicative.ofAdd v))
    have e2 : ∀ v : subgroupImageSubmodule f hf Λ₀, y v.1 = red v := fun v => by
      have := hy v.1 1 (by rw [one_smul]; exact v.2) (Nat.coprime_one_left l)
      simpa using this
    show _ = y (f (φ.symm (Multiplicative.ofAdd (B.equivFun.symm (Pi.single i 1)))))
    rw [e1, e2]
    funext j
    show _ = ((B.equivFun (B.equivFun.symm (Pi.single i 1)) j : ℤ) : ZMod l)
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
end abs
section loc
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K]
def uniq (A : Matrix ι ι K) (hA : A * A = 0) (s : K) : GL ι K :=
  ⟨1 + s • A, 1 - s • A, by simp [mul_sub, add_mul, hA], by simp [sub_mul, mul_add, hA]⟩
theorem uniq_cont (A : Matrix ι ι K) (hA : A * A = 0) : Continuous (uniq A hA) :=
  Units.continuous_iff.2 ⟨by show Continuous fun s : K => 1 + s • A; fun_prop, by show Continuous fun s : K => 1 - s • A; fun_prop⟩
theorem uniq_pow (y : GL ι K) (hA : (y.val - 1) * (y.val - 1) = 0) (e : ℕ) : y ^ e = uniq _ hA e := by
  refine Units.ext ?_
  show (y ^ e).val = 1 + (e : K) • (y.val - 1)
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    have : y.val = 1 + (y.val - 1) := by simp
    generalize y.val - 1 = A at hA this
    rw [this]
    simp [add_mul, mul_add, hA, add_smul, add_assoc]
theorem powOpen (J : Subgroup (GL ι K)) (hJ : IsOpen (J : Set (GL ι K))) (y : GL ι K) (hA : (y.val - 1) * (y.val - 1) = 0)
    (b : ℕ) (hb : ‖(b : K)‖ < 1) : ∃ n : ℕ, y ^ (b ^ n) ∈ J := by
  have h1 : Tendsto (fun n : ℕ => (b : K) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb
  have h2 := ((uniq_cont _ hA).tendsto 0).comp h1
  have h3 : uniq _ hA 0 ∈ (J : Set (GL ι K)) := by
    have := uniq_pow y hA 0
    rw [pow_zero, Nat.cast_zero] at this
    rw [← this]; exact J.one_mem
  obtain ⟨n, hn⟩ := (h2.eventually (hJ.mem_nhds h3)).exists
  exact ⟨n, by rw [uniq_pow y hA, Nat.cast_pow]; exact hn⟩
theorem memCop {G : Type} [Group G] (J : Subgroup G) (y : G) (a b : ℕ) (h : a.Coprime b) (ha : y ^ a ∈ J) (hb : y ^ b ∈ J) : y ∈ J := by
  have e : y = (y ^ a) ^ (Nat.gcdA a b) * (y ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]; simp
  rw [e]; exact mul_mem (zpow_mem ha _) (zpow_mem hb _)
end loc
end UnipotentPowersOpenSubgroup
end Classicality
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SquareZeroConjugation
open WeightedShifting.SiegelUnipotentShape WeightedShifting.SiegelUnipotentPower UnipotentPowersOpenSubgroup
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
def SqZ (y : UUa F) : Prop := (UnitaryLift.mat y - 1) * (UnitaryLift.mat y - 1) = 0
theorem sqConj {x : UUa F} (h : SqZ x) (g : UUa F) : SqZ (g⁻¹ * x * g) := by
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  have e : UnitaryLift.mat (g⁻¹ * x * g) - 1 = UnitaryLift.mat g⁻¹ * (UnitaryLift.mat x - 1) * UnitaryLift.mat g := by
    rw [mat_mul, mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgg']
  unfold SqZ at h ⊢
  rw [e]
  calc _ = UnitaryLift.mat g⁻¹ * ((UnitaryLift.mat x - 1) * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * (UnitaryLift.mat x - 1)) * UnitaryLift.mat g := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hgg, Matrix.mul_one, h]; simp
theorem sqRat (γ : UUq F) (h : (UnitaryLift.mat γ - 1) * (UnitaryLift.mat γ - 1) = 0) : SqZ (rationalToAdelicUnitary₂ F γ) := by
  have := congrArg (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).mapMatrix h
  rw [map_mul, map_sub, map_one, map_zero] at this
  exact this
theorem sqCmp {y : UUa F} (h : SqZ y) (w : Pl F) : ((unitaryLocalComponent w y).val - 1) * ((unitaryLocalComponent w y).val - 1) = 0 := by
  have := congrArg ((reindexAlgEquiv ℤ (Fv F w) IwahoriModel.VH.ix4).toRingEquiv.toRingHom.comp (AutomorphicRepresentationsGL.ev w).mapMatrix) h
  rw [map_mul, map_sub, map_one, map_zero] at this
  exact this
theorem powLev {y : UUa F} (h : SqZ y) {l : ℕ} (hl : l.Prime) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)))
    (hJ : ArithmeticGroupCohomology.IsLev J) (hy : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → unitaryLocalComponent w y ∈ J w) : ∃ e : ℕ, e.Coprime l ∧ y ^ e ∈ unitaryProductLevel₂ J := by
  obtain ⟨e, he, hsm⟩ := small_mul l hl (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => (UnitaryLift.mat y - 1) ij.1 ij.2)
  have hb : ∀ w : Pl F, ∃ b : ℕ, b.Coprime l ∧ ((l : 𝓞 F) ∉ w.asIdeal → unitaryLocalComponent w y ^ b ∈ J w) := fun w => by
    by_cases hw : (l : 𝓞 F) ∈ w.asIdeal
    · exact ⟨1, Nat.coprime_one_left l, fun h' => (h' hw).elim⟩
    obtain ⟨b, hb, hbw⟩ := int_in hl w hw
    obtain ⟨n, hn⟩ := powOpen (J w) (hJ.1 w).1 _ (sqCmp h w) b ((nat_norm_half w b hbw).trans_lt (by norm_num))
    exact ⟨b ^ n, hb.pow_left n, fun _ => hn⟩
  choose b hbc hbJ using hb
  refine ⟨e * ∏ w ∈ hJ.2.toFinset, b w, he.mul_left (Nat.Coprime.prod_left fun w _ => hbc w), ?_⟩
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  by_cases hw : (l : 𝓞 F) ∈ w.asIdeal
  · rw [map_pow]; exact pow_mem (hy w hw) _
  by_cases hK : J w = SymplecticTransfer.IntegralGLSubgroup w _
  · rw [hK, pow_mul, map_pow]
    refine pow_mem ?_ _
    obtain ⟨m1, m2⟩ := pow_mats y (UnitaryLift.mat y - 1) (by abel) h e
    apply component_mem_integralGL_of_norm_le_one
    · intro i j; rw [m1]; exact ent_le w e _ (fun a b => hsm w hw (a, b)) i j
    · intro i j; rw [m2]
      refine ent_le w e _ (fun a b => ?_) i j
      rw [Matrix.neg_apply, mul_neg, map_neg, norm_neg]; exact hsm w hw (a, b)
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b (hJ.2.mem_toFinset.2 hK)
    rw [hk, map_pow, mul_left_comm, pow_mul]
    exact pow_mem (hbJ w hw) _
theorem rootLev {y : UUa F} (h : SqZ y) {l p : ℕ} (hp : p.Coprime l) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)))
    (hJ : ArithmeticGroupCohomology.IsLev J) (w : Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) (hy : unitaryLocalComponent w (y ^ p) ∈ J w) : unitaryLocalComponent w y ∈ J w := by
  obtain ⟨n, hn⟩ := powOpen (J w) (hJ.1 w).1 _ (sqCmp h w) l ((nat_norm_half w l hw).trans_lt (by norm_num))
  exact memCop _ _ p (l ^ n) (hp.pow_right n) (by rw [← map_pow]; exact hy) hn
theorem denAll {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    ∃ D : ℕ, 0 < D ∧ ∀ w : Pl F, ∀ i, ‖AutomorphicRepresentationsGL.ev w ((D : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u i)‖ ≤ 1 := by
  obtain ⟨e, he, h2⟩ := small_mul 2 Nat.prime_two u
  obtain ⟨e', he', h3⟩ := small_mul 3 Nat.prime_three u
  have p1 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have p2 : 0 < e' := Nat.pos_of_ne_zero (by rintro rfl; simp at he')
  refine ⟨e * e', Nat.mul_pos p1 p2, fun w i => ?_⟩
  by_cases hw : ((2 : ℕ) : 𝓞 F) ∈ w.asIdeal
  · have hw' : ((3 : ℕ) : 𝓞 F) ∉ w.asIdeal := fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := sub_mem h hw
      norm_num at this ⊢
      exact this))
    rw [Nat.cast_mul, mul_assoc, map_mul, norm_mul, map_natCast]
    exact mul_le_one₀ (nat_norm_le w _) (norm_nonneg _) (h3 w hw' i)
  · rw [Nat.cast_mul, mul_comm (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F), mul_assoc, map_mul, norm_mul, map_natCast]
    exact mul_le_one₀ (nat_norm_le w _) (norm_nonneg _) (h2 w hw i)
theorem intOf (x : F) (h : ∀ w : Pl F, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ ≤ 1) : x ∈ (algebraMap (𝓞 F) F).range := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun w => ?_
  rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← Valued.toNormedField.norm_le_one_iff]
  exact h w
theorem bound (g : UUa F) (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (hJ : ArithmeticGroupCohomology.IsLev J) :
    ∃ D : ℕ, 0 < D ∧ ∀ c : UUq F, g⁻¹ * rationalToAdelicUnitary₂ F c * g ∈ unitaryProductLevel₂ J → ∀ i j, (D : F) * UnitaryLift.mat c i j ∈ (algebraMap (𝓞 F) F).range := by
  obtain ⟨D, hD, h1⟩ := denAll (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => UnitaryLift.mat g ij.1 ij.2)
  obtain ⟨D', hD', h2⟩ := denAll (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => UnitaryLift.mat g⁻¹ ij.1 ij.2)
  refine ⟨D * D', Nat.mul_pos hD hD', fun c hc i j => intOf _ fun w => ?_⟩
  generalize hk : g⁻¹ * rationalToAdelicUnitary₂ F c * g = k at hc
  have e : rationalToAdelicUnitary₂ F c = g * k * g⁻¹ := by rw [← hk]; group
  have hkw : unitaryLocalComponent w k ∈ SymplecticTransfer.IntegralGLSubgroup w _ := (hJ.1 w).2 (Subgroup.mem_iInf.1 hc w)
  have hi : ∀ a b, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat k a b)‖ ≤ 1 := fun a b => by
    have := (SymplecticTransfer.mem_integralGLSubgroup.1 hkw).1 (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
    simpa [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, ArithmeticGroupCohomology.localComponentGL, UnitaryLift.mat] using this
  have e2 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (((D * D' : ℕ) : F) * UnitaryLift.mat c i j) =
      ∑ b, ∑ a, ((D : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * UnitaryLift.mat g i a) * UnitaryLift.mat k a b * ((D' : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * UnitaryLift.mat g⁻¹ b j) := by
    rw [map_mul, map_natCast]
    show _ * UnitaryLift.mat (rationalToAdelicUnitary₂ F c) i j = _
    rw [e, mat_mul, mat_mul]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Nat.cast_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e2, map_sum]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun b _ => ?_
  rw [map_sum]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun a _ => ?_
  rw [map_mul, map_mul, norm_mul, norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (h1 w (i, a)) (norm_nonneg _) (hi a b)) (norm_nonneg _) (h2 w (b, j))
theorem fgDen {ι : Type} [Fintype ι] (D : ℕ) (hD : 0 < D) : ∃ M : Submodule ℤ (Matrix ι ι F), M.FG ∧
    ∀ X : Matrix ι ι F, (∀ i j, (D : F) * X i j ∈ (algebraMap (𝓞 F) F).range) → X ∈ M := by
  let φ : (ι → ι → 𝓞 F) →+ Matrix ι ι F :=
    { toFun := fun a => Matrix.of fun i j => (D : F)⁻¹ * algebraMap (𝓞 F) F (a i j)
      map_zero' := by ext i j; simp
      map_add' := fun a b => by ext i j; simp [mul_add] }
  refine ⟨LinearMap.range φ.toIntLinearMap, Submodule.fg_range _, fun X hX => ?_⟩
  choose a ha using hX
  refine ⟨a, Matrix.ext fun i j => ?_⟩
  show (D : F)⁻¹ * algebraMap (𝓞 F) F (a i j) = X i j
  rw [ha, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hD.ne')]
def awayIdempotent (F : Type) [Field F] [NumberField F] (l : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F :=
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if (l : 𝓞 F) ∈ w.asIdeal then 0 else 1) (Filter.Eventually.of_forall fun w => by split_ifs <;> simp)
theorem ev_awayIdempotent (l : ℕ) (w : Pl F) : AutomorphicRepresentationsGL.ev w (awayIdempotent F l) = if (l : 𝓞 F) ∈ w.asIdeal then 0 else 1 := rfl
theorem star_awayIdempotent (l : ℕ) : star (awayIdempotent F l) = awayIdempotent F l := AutomorphicRepresentationsGL.ext_ev fun w => by
  have e : AutomorphicRepresentationsGL.ev w (star (awayIdempotent F l)) = DefiniteUnitaryGroup.cw (UnitaryLift.cA F) (UnitaryLift.conjPlace_conjPlace₆ w) (AutomorphicRepresentationsGL.ev (cP w) (awayIdempotent F l)) := DefiniteUnitaryGroup.c_apply (UnitaryLift.cA F) (UnitaryLift.conjPlace_conjPlace₆ w) _
  have hc : (l : 𝓞 F) ∈ (cP w).asIdeal ↔ (l : 𝓞 F) ∈ w.asIdeal := by
    show IsCMField.ringOfIntegersComplexConj F _ ∈ w.asIdeal ↔ _
    rw [map_natCast]
  rw [e, ev_awayIdempotent, ev_awayIdempotent]
  by_cases h : (l : 𝓞 F) ∈ w.asIdeal
  · rw [if_pos h, if_pos (hc.2 h), map_zero]
  · rw [if_neg h, if_neg (mt hc.1 h), map_one]
theorem cmpExt (w : Pl F) (x y : UUa F) (h : ∀ a b, AutomorphicRepresentationsGL.ev w (UnitaryLift.mat x a b) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat y a b)) : unitaryLocalComponent w x = unitaryLocalComponent w y :=
  Units.ext (Matrix.ext fun a b => h _ _)
open UnitaryCusps.SiegelParabolicBlockCalculus in
theorem exists_unipotent_part_away (l : ℕ) (X : Matrix (Fin Rank.r) (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hX : X + Xᴴ = 0) :
    ∃ X' hX', ∀ w : Pl F, ((l : 𝓞 F) ∈ w.asIdeal → unitaryLocalComponent w (unS X' hX').1 = 1) ∧
      ((l : 𝓞 F) ∉ w.asIdeal → unitaryLocalComponent w (unS X' hX').1 = unitaryLocalComponent w (unS X hX).1) := by
  refine ⟨awayIdempotent F l • X, by rw [conjTranspose_smul, star_awayIdempotent, ← smul_add, hX, smul_zero], fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← map_one (unitaryLocalComponent w)]
    refine cmpExt w _ _ fun a b => ?_
    rw [mat_siegelUnipotent, mat_one, ← fromBlocks_one]
    rcases a with a | a <;> rcases b with b | b <;> simp [unM, ev_awayIdempotent, h]
  · refine cmpExt w _ _ fun a b => ?_
    rw [mat_siegelUnipotent, mat_siegelUnipotent]
    rcases a with a | a <;> rcases b with b | b <;> simp [unM, ev_awayIdempotent, h]
end SquareZeroConjugation
end Classicality
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SiegelKernelLattice
open UnipotentPowersOpenSubgroup SquareZeroConjugation UnitaryCusps.SiegelParabolicBlockCalculus OrbitFunctionStatements
variable [Rank] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Glob Lc pv κ)
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
theorem kerForm {A : Type} [CommRing A] [StarRing A] {π : siegel A →* GL (Fin Rank.r) A} (hπ : WeightedShifting.IsSiegelProjection π) (c : siegel A) (hc : π c = 1) :
    ∃ hX, c = unS (UnitaryLift.mat c.1).toBlocks₁₂ hX := ker_form c fun i j => by rw [← hπ, hc]; rfl
theorem unipotent_mem_siegel_proj_ker {A : Type} [CommRing A] [StarRing A] {π : siegel A →* GL (Fin Rank.r) A} (hπ : WeightedShifting.IsSiegelProjection π) (X hX) : unS X hX ∈ π.ker :=
  Units.ext (Matrix.ext fun i j => by rw [hπ, mat_siegelUnipotent]; simp [unM])
def upperRightBlock₃ (c : 𝒢.π.ker) : Matrix (Fin Rank.r) (Fin Rank.r) L := (UnitaryLift.mat c.1.1).toBlocks₁₂
theorem upperRightBlock_unipotent (X hX h) : upperRightBlock₃ 𝒢 ⟨unS X hX, h⟩ = X := by
  show (unM X).toBlocks₁₂ = X
  simp [unM]
theorem upperRightBlock_add_conjTranspose (c : 𝒢.π.ker) : upperRightBlock₃ 𝒢 c + (upperRightBlock₃ 𝒢 c)ᴴ = 0 := (kerForm 𝒢.hπ c.1 c.2).1
theorem eq_unipotent_upperRightBlock (c : 𝒢.π.ker) : c.1 = unS (upperRightBlock₃ 𝒢 c) (upperRightBlock_add_conjTranspose 𝒢 c) := (kerForm 𝒢.hπ c.1 c.2).2
theorem upperRightBlock_injective : Function.Injective (upperRightBlock₃ 𝒢) := fun a b h => Subtype.ext (by
  rw [eq_unipotent_upperRightBlock 𝒢 a, eq_unipotent_upperRightBlock 𝒢 b]; congr 1)
theorem upperRightBlock_mul (a b : 𝒢.π.ker) : upperRightBlock₃ 𝒢 (a * b) = upperRightBlock₃ 𝒢 a + upperRightBlock₃ 𝒢 b := by
  have hs : (upperRightBlock₃ 𝒢 a + upperRightBlock₃ 𝒢 b) + (upperRightBlock₃ 𝒢 a + upperRightBlock₃ 𝒢 b)ᴴ = 0 := by
    rw [conjTranspose_add, add_add_add_comm, upperRightBlock_add_conjTranspose, upperRightBlock_add_conjTranspose, add_zero]
  have e : a * b = ⟨unS _ hs, unipotent_mem_siegel_proj_ker 𝒢.hπ _ _⟩ := Subtype.ext (by
    show a.1 * b.1 = unS _ hs
    rw [← siegelUnipotent_mul _ _ (upperRightBlock_add_conjTranspose 𝒢 a) (upperRightBlock_add_conjTranspose 𝒢 b), ← eq_unipotent_upperRightBlock, ← eq_unipotent_upperRightBlock])
  rw [e, upperRightBlock_unipotent]
theorem sqKer (c : 𝒢.π.ker) (g : UUa L) : SqZ (g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g) := by
  refine sqConj (sqRat _ (WeightedShifting.SiegelUnipotentShape.nil_sq _ c.1.2 ?_)) g
  ext i j
  rw [toBlocks₁₁, of_apply, ← 𝒢.hπ c.1 i j, show 𝒢.π c.1 = 1 from c.2]; rfl
theorem conjPow (c : 𝒢.π.ker) (g : UUa L) (e : ℕ) : g⁻¹ * rationalToAdelicUnitary₂ L (c ^ e).1.1 * g = (g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g) ^ e := by
  have := conj_pow (a := g⁻¹) (b := rationalToAdelicUnitary₂ L c.1.1) (i := e)
  rw [inv_inv] at this
  rw [this, ← map_pow]; rfl
theorem levLe : unitaryProductLevel₂ Jt ≤ hU l S Jt := fun x hx => Subgroup.mem_iInf.2 fun w => by
  rw [Subgroup.mem_comap]
  beta_reduce
  split_ifs
  · exact Subgroup.mem_iInf.1 hx w
  · trivial
theorem stabIff (z : OpenSiegelOrbit (hU l S Jt)) (x u : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) :
    (∃ k : UnitaryLevelSubgroup l S Jt, x • z = u • (k : hU l S Jt) • z) ↔ z.1⁻¹ * (u.1⁻¹ * x.1) * z.1 ∈ unitaryProductLevel₂ Jt := by
  constructor
  · rintro ⟨k, hk⟩
    have e : x.1 * z.1 = u.1 * (z.1 * k.1.1⁻¹) := congrArg Subtype.val hk
    have : z.1⁻¹ * (u.1⁻¹ * x.1) * z.1 = k.1.1⁻¹ := by
      rw [mul_assoc, mul_assoc, e]; group
    rw [this]; exact inv_mem k.2
  · intro h
    refine ⟨⟨⟨_, levLe (inv_mem h)⟩, inv_mem h⟩, Subtype.ext ?_⟩
    show x.1 * z.1 = u.1 * (z.1 * ((z.1⁻¹ * (u.1⁻¹ * x.1) * z.1)⁻¹)⁻¹)
    group
theorem zeroIff (z : OpenSiegelOrbit (hU l S Jt)) (c : siegel L) :
    (∃ k : UnitaryLevelSubgroup l S Jt, c • z = (k : hU l S Jt) • z) ↔ z.1⁻¹ * rationalToAdelicUnitary₂ L c.1 * z.1 ∈ unitaryProductLevel₂ Jt := by
  have := stabIff z (siegelRationalToAdelic L c) 1
  simp only [one_smul, OneMemClass.coe_one, inv_one, one_mul] at this
  exact this
theorem oneIff (hL : IsLoc Lc pv κ) (z : OpenSiegelOrbit (hU l S Jt)) (c : 𝒢.π.ker) :
    (∃ u ∈ UlC 𝒢, ∃ k : UnitaryLevelSubgroup l S Jt, (c : siegel L) • z = u • (k : hU l S Jt) • z) ↔
      ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → unitaryLocalComponent w (z.1⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * z.1) ∈ Jt w := by
  constructor
  · rintro ⟨u, hu, hk⟩ w hw
    have h1 : unitaryLocalComponent w u.1.1 = 1 := (jU_eq_one_iff_ovP 𝒢 hL u.1.1).1 hu w hw
    have h2 : unitaryLocalComponent w _ ∈ Jt w := Subgroup.mem_iInf.1 ((stabIff z (siegelRationalToAdelic L c.1) u.1).1 hk) w
    simp only [map_mul, map_inv, h1, inv_one, one_mul] at h2 ⊢
    exact h2
  · intro h
    obtain ⟨hX, hc⟩ := kerForm 𝒢.isSiegelProjectionA (siegelRationalToAdelic L c.1) (by rw [adelicProjection_rational, show 𝒢.π c.1 = 1 from c.2, map_one])
    obtain ⟨X', hX', hu⟩ := exists_unipotent_part_away l _ hX
    rw [← hc] at hu
    refine ⟨⟨unS X' hX', unipotent_mem_siegel_proj_ker 𝒢.isSiegelProjectionA _ _⟩, (jU_eq_one_iff_ovP 𝒢 hL _).2 fun w hw => (hu w).1 hw,
      (stabIff z (siegelRationalToAdelic L c.1) (unS X' hX')).2 (Subgroup.mem_iInf.2 fun w => ?_)⟩
    rw [Subgroup.mem_comap]
    by_cases hw : (l : 𝓞 L) ∈ w.asIdeal
    · have := h w hw
      simp only [map_mul, map_inv, (hu w).1 hw, inv_one, one_mul] at this ⊢
      exact this
    · simp only [map_mul, map_inv, (hu w).2 hw, inv_mul_cancel, mul_one]
      exact one_mem _
theorem powIn (hJ : ArithmeticGroupCohomology.IsLev Jt) (g : UUa L) (a : 𝒢.π.ker)
    (ha : ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → unitaryLocalComponent w (g⁻¹ * rationalToAdelicUnitary₂ L a.1.1 * g) ∈ Jt w) :
    ∃ e : ℕ, e.Coprime l ∧ g⁻¹ * rationalToAdelicUnitary₂ L (a ^ e).1.1 * g ∈ unitaryProductLevel₂ Jt := by
  obtain ⟨e, he, h⟩ := powLev (sqKer 𝒢 a g) (Fact.out : l.Prime) Jt hJ ha
  exact ⟨e, he, by rw [conjPow]; exact h⟩
theorem rootEx (c : 𝒢.π.ker) (p : ℕ) (hp : p ≠ 0) : ∃ d : 𝒢.π.ker, d ^ p = c := by
  have hs : (p : L)⁻¹ • upperRightBlock₃ 𝒢 c + ((p : L)⁻¹ • upperRightBlock₃ 𝒢 c)ᴴ = 0 := by
    rw [conjTranspose_smul, star_inv₀, star_natCast, ← smul_add, upperRightBlock_add_conjTranspose, smul_zero]
  refine ⟨⟨unS _ hs, unipotent_mem_siegel_proj_ker 𝒢.hπ _ _⟩, upperRightBlock_injective 𝒢 ?_⟩
  rw [fPow _ (upperRightBlock_mul 𝒢), upperRightBlock_unipotent, ← Nat.cast_smul_eq_nsmul L, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp), one_smul]
theorem fgIn (hJ : ArithmeticGroupCohomology.IsLev Jt) (g : UUa L) : ∃ M : Submodule ℤ (Matrix (Fin Rank.r) (Fin Rank.r) L), M.FG ∧
    ∀ c : 𝒢.π.ker, g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g ∈ unitaryProductLevel₂ Jt → upperRightBlock₃ 𝒢 c ∈ M := by
  obtain ⟨D, hD, hb⟩ := bound g Jt hJ
  obtain ⟨M, hM, hMD⟩ := fgDen (F := L) (ι := Fin Rank.r) D hD
  exact ⟨M, hM, fun c hc => hMD _ fun i j => hb c.1.1 hc (.inl i) (.inr j)⟩
theorem rootIn (hJ : ArithmeticGroupCohomology.IsLev Jt) (g : UUa L) (c d : 𝒢.π.ker) (p : ℕ) (hp : p.Coprime l) (hd : d ^ p = c) (w : Pl L)
    (hw : (l : 𝓞 L) ∈ w.asIdeal) (hc : unitaryLocalComponent w (g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g) ∈ Jt w) : unitaryLocalComponent w (g⁻¹ * rationalToAdelicUnitary₂ L d.1.1 * g) ∈ Jt w := by
  refine rootLev (sqKer 𝒢 d g) hp Jt hJ w hw ?_
  rw [← conjPow, hd]
  exact hc
theorem asm {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℚ V] {l : ℕ} [Fact l.Prime] (f : Γ → V) (hf : ∀ a b, f (a * b) = f a + f b)
    (hi : Function.Injective f) (Λ₀ Λ₁ : Subgroup Γ) (M : Submodule ℤ V) (hM : M.FG)
    (h0 : ∀ c ∈ Λ₀, f c ∈ M) (h1 : ∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀)
    (h2 : ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c) :
    ∃ (R : ℕ) (y : Γ → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
      (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y ∧
      (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧ ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c := by
  obtain ⟨R, y, a1, a2, a3⟩ := latAbs f hf hi Λ₀ Λ₁ M hM h0 h1
  exact ⟨R, y, a1, a2, a3, h1, h2⟩
theorem core (hJ : ArithmeticGroupCohomology.IsLev Jt) (g : UUa L) (Λ₀ Λ₁ : Subgroup 𝒢.π.ker)
    (g0 : ∀ c : 𝒢.π.ker, c ∈ Λ₀ ↔ g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g ∈ unitaryProductLevel₂ Jt)
    (g1 : ∀ c : 𝒢.π.ker, c ∈ Λ₁ ↔ ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → unitaryLocalComponent w (g⁻¹ * rationalToAdelicUnitary₂ L c.1.1 * g) ∈ Jt w) :
    ∃ (R : ℕ) (y : 𝒢.π.ker → Fin R → ZMod l), (∀ a ∈ Λ₁, ∀ c ∈ Λ₁, a * c = c * a ∧ y (a * c) = y a + y c) ∧
      (∀ a ∈ Λ₁, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧ ArithmeticGroupCohomology.IsLatticeSubgroup (ZMod l) Λ₀ y ∧
      (∀ a ∈ Λ₁, ∃ e : ℕ, e.Coprime l ∧ a ^ e ∈ Λ₀) ∧ ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c := by
  refine (fgIn 𝒢 hJ g).elim fun M hM => ?_
  refine asm (upperRightBlock₃ 𝒢) (upperRightBlock_mul 𝒢) (upperRightBlock_injective 𝒢) Λ₀ Λ₁ M hM.1 (fun c hc => hM.2 c ((g0 c).1 hc)) ?_ ?_
  · intro a ha
    exact (powIn 𝒢 hJ g a ((g1 a).1 ha)).elim fun e he => ⟨e, he.1, (g0 (a ^ e)).2 he.2⟩
  · intro p hpp hpl c hc
    exact (rootEx 𝒢 c p hpp.ne_zero).elim fun d hd => ⟨d, (g1 d).2 fun w hw =>
      rootIn 𝒢 hJ g c d p ((Nat.coprime_primes hpp Fact.out).2 hpl) hd w hw ((g1 c).1 hc w hw), hd⟩
end SiegelKernelLattice
theorem latticeComparison_holds : Classicality.LatticeComparisonStatement.LatC := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ hL _ _ _ hC _ z Λ₀ Λ₁ hle h0 h1
  obtain ⟨S₀, -, hS⟩ := hC.shp
  exact SiegelKernelLattice.core 𝒢 hS.lev z.1 Λ₀ Λ₁ (fun c => (h0 c).trans (SiegelKernelLattice.zeroIff z c.1))
    fun c => (h1 c).trans (SiegelKernelLattice.oneIff 𝒢 hL z c)
end Classicality

end
end
