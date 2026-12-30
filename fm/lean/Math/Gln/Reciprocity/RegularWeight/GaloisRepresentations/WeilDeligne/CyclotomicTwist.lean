import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.GluingWeights
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PhiModuleTheory.G.CyclotomicPowerTwist
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def cyclotomicZPowUnit (c : ℤ) (g : G) : (Ol p)ˣ := (Units.map (EllipticTateModule.zO p).toMonoidHom (EllipticTateModule.ez p g)) ^ c

theorem coe_cyclotomicZPowUnit (c : ℤ) (g : G) : (((cyclotomicZPowUnit p c g : Ol p) : Ql p)) = eps p g ^ c := by
  have h : (((cyclotomicZPowUnit p c g : Ol p) : Ql p)) = ((Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (cyclotomicZPowUnit p c g) : (Ql p)ˣ) : Ql p) := rfl
  rw [h, cyclotomicZPowUnit, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem eps_ne' (g : G) : eps p g ≠ 0 := DeRhamReciprocity.TwistPolarisedPure.eps_ne g

theorem epsU_isCh (c : ℤ) (H : Subgroup G) : TensorProductLifting.IsCh H (cyclotomicZPowUnit p c) := by
  refine ⟨fun a _ b _ => ?_, ?_⟩
  · apply Units.ext; apply Subtype.ext
    change (((cyclotomicZPowUnit p c (a * b) : Ol p) : Ql p)) = ((cyclotomicZPowUnit p c a : Ol p) : Ql p) * ((cyclotomicZPowUnit p c b : Ol p) : Ql p)
    rw [coe_cyclotomicZPowUnit, coe_cyclotomicZPowUnit, coe_cyclotomicZPowUnit, LocalLiftingRing.B.eps_mul, mul_zpow]
  · have : (fun g => ((cyclotomicZPowUnit p c g : Ol p) : Ql p)) = fun g => eps p g ^ c := _root_.funext (coe_cyclotomicZPowUnit c)
    rw [this]
    exact (LocalLiftingRing.B.eps_cont.zpow₀ c fun g => Or.inl (eps_ne' g)).continuousOn


theorem charpoly_smul_split {F : Type} [Field F] {k : ℕ} (N : Matrix (Fin k) (Fin k) F) {t : F} (ht : t ≠ 0)
    (s : Multiset F) (h : N.charpoly = (s.map fun a => X - C a).prod) :
    (t • N).charpoly = (s.map fun a => X - C (t * a)).prod := by
  have hc := DeRhamReciprocity.TwistPolarisedPure.charpoly_unit_smul (Units.mk0 t ht) N
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val] at hc
  have hcard : s.card = k := by
    have e1 := Matrix.charpoly_natDegree_eq_dim N
    rw [h, natDegree_multiset_prod_X_sub_C_eq_card, Fintype.card_fin] at e1
    exact e1
  have hf : ∀ a : F, (X - C a).comp (C t⁻¹ * X) = C t⁻¹ * (X - C (t * a)) := fun a => by
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  rw [hc, h, multiset_prod_comp, Multiset.map_map]
  simp only [Function.comp_def, hf]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, ← mul_assoc, ← C_pow,
    ← C_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, C_1, one_mul]

theorem cpow_shift {q : ℂ} (hq : q ≠ 0) (e c : ℤ) :
    (q⁻¹) ^ c * q ^ ((e : ℂ) / 2) = q ^ (((e - 2 * c : ℤ) : ℂ) / 2) := by
  have : (((e - 2 * c : ℤ) : ℂ) / 2) = (e : ℂ) / 2 + ((-c : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_add _ _ hq, Complex.cpow_intCast, zpow_neg, inv_zpow, mul_comm]

theorem aut_eps {n : ℕ} {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {e : ℤ} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (A : DeRhamReciprocity.Aut K ι e μ r π) (c : ℤ) :
    DeRhamReciprocity.Aut K ι (e - 2 * c) (fun j => (μ j).map (· - c)) (TensorProductLifting.tw r (cyclotomicZPowUnit p c)) π where
  conjSelfDual₂ := A.conjSelfDual₂
  reg j := ⟨(A.reg j).1.map fun a b h => by simpa using h, by rw [Multiset.card_map, (A.reg j).2]⟩
  inf j := by
    rw [A.inf j, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp]
    push_cast
    ring
  att := by
    obtain ⟨rep, B, hB⟩ := A.att
    refine ⟨AutomorphicRepresentationsGL.rep_tw rep (epsU_isCh c _), insert p B, fun P hP hoff => ?_⟩
    have hoffB : Off B P := fun q hq hqp => hoff q (Finset.mem_insert_of_mem hq) hqp
    have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) Fact.out
    obtain ⟨hs, hun, hfr⟩ := hB P hP hoffB
    refine ⟨hs, fun g hg => ?_, fun φ hφ => ?_⟩
    · have h1 : cyclotomicZPowUnit p c g = 1 := by
        apply Units.ext; apply Subtype.ext
        rw [coe_cyclotomicZPowUnit, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hpP hg.1]; simp
      have h2 : r g = 1 := hun g hg
      apply Units.ext
      simp [TensorProductLifting.tw, TensorProductLifting.dg, h1, h2]
    · have e1 : (gen (TensorProductLifting.tw r (cyclotomicZPowUnit p c)) φ⁻¹).val = (eps p φ⁻¹ ^ c) • (gen r φ⁻¹).val := by
        rw [← coe_cyclotomicZPowUnit]; exact DeRhamReciprocity.TwistPolarisedPure.map_tw_val _ r _ φ⁻¹
      have hq : ((GaloisComparison.qq K P : ℕ) : ℂ) ≠ 0 := by
        have := eps_ne' (p := p) φ
        rw [LocalLiftingRing.B.eps_frob hP hpP hφ] at this
        exact_mod_cast this
      have hm : ((gen r φ⁻¹).val.map ι.toRingHom).charpoly =
          (((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map (fun α => ((GaloisComparison.qq K P : ℕ) : ℂ) ^ ((e : ℂ) / 2) * α)).map
            (fun a => X - C a)).prod := by
        rw [Matrix.charpoly_map, hfr φ hφ, AutomorphyLifting.E.hp, Multiset.map_map]; rfl
      have ht : ι (eps p φ⁻¹ ^ c) ≠ 0 := by
        rw [map_zpow₀]; exact zpow_ne_zero _ (by rw [_root_.map_ne_zero]; exact eps_ne' _)
      rw [e1, ← Matrix.charpoly_map, show ((eps p φ⁻¹ ^ c) • (gen r φ⁻¹).val).map ι.toRingHom =
        ι (eps p φ⁻¹ ^ c) • (gen r φ⁻¹).val.map ι.toRingHom by ext; simp,
        charpoly_smul_split _ ht _ hm, AutomorphyLifting.E.hp, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
      simp only [Function.comp]
      rw [DworkFamily.CyclotomicEmbeddingExponent.eps_inv hP hpP hφ, map_zpow₀, map_inv₀, map_natCast, ← mul_assoc, cpow_shift hq]

end PhiModuleTheory.G.CyclotomicPowerTwist

end
end
section


open Polynomial

namespace PhiModuleTheory.G.ShiftCommutationVanishing
variable {F : Type} [Field F] {n : ℕ}

theorem mul_pow_eq {A N : Matrix (Fin n) (Fin n) F} {q : F} (h : q • (A * N) = N * A) (k : ℕ) :
    N * A ^ k = (q • A) ^ k * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← h, pow_succ, mul_assoc, Matrix.smul_mul, Matrix.mul_smul]

theorem mul_aeval_eq {A N : Matrix (Fin n) (Fin n) F} {q : F} (h : q • (A * N) = N * A) (P : F[X]) :
    N * aeval A P = aeval (q • A) P * N := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, mul_pow_eq h, Matrix.smul_mul]

theorem nonempty_of_root {A : Matrix (Fin n) (Fin n) F} {x : F} (hx : A.charpoly.IsRoot x) : Nonempty (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have : A.charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_isEmpty]
    rw [this] at hx
    simp at hx
  · exact ⟨⟨0, h⟩⟩

theorem root_of_aeval {A : Matrix (Fin n) (Fin n) F} {Q : F[X]} (hQ : aeval A Q = 0) {x : F}
    (hx : A.charpoly.IsRoot x) : Q.IsRoot x := by
  have := nonempty_of_root hx
  have hm : x ∈ spectrum F A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hx
  have := spectrum.subset_polynomial_aeval A Q ⟨x, hm, rfl⟩
  rw [hQ, spectrum.zero_eq, Set.mem_singleton_iff] at this
  exact this

variable [IsAlgClosed F]

theorem spec_ne (hn : 0 < n) (A : Matrix (Fin n) (Fin n) F) : (spectrum F A).Nonempty := by
  have hd : A.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨x, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hx⟩

theorem root_pow {A : Matrix (Fin n) (Fin n) F} (k : ℕ) {x : F} (hx : A.charpoly.IsRoot x) :
    (A ^ k).charpoly.IsRoot (x ^ k) := by
  have := nonempty_of_root hx
  have hm : x ∈ spectrum F A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hx
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_nonempty ⟨x, hm⟩]
  exact ⟨x, hm, rfl⟩

theorem root_of_pow {A : Matrix (Fin n) (Fin n) F} (k : ℕ) {y : F} (hy : (A ^ k).charpoly.IsRoot y) :
    ∃ x, A.charpoly.IsRoot x ∧ y = x ^ k := by
  have := nonempty_of_root hy
  have hn : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_nonempty (spec_ne hn A)] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, Matrix.mem_spectrum_iff_isRoot_charpoly.1 hx, rfl⟩

theorem eq_zero_of_shift {A N : Matrix (Fin n) (Fin n) F} {q : F} (hq : q ≠ 0) (h : q • (A * N) = N * A)
    (hr : ∀ x, A.charpoly.IsRoot x → ¬ A.charpoly.IsRoot (q * x)) : N = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  have h0 := mul_aeval_eq h A.charpoly
  rw [Matrix.aeval_self_charpoly, mul_zero] at h0
  have hdeg : 0 < A.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu : IsUnit (aeval (q • A) A.charpoly) := by
    rw [← spectrum.zero_notMem_iff F, spectrum.map_polynomial_aeval_of_degree_pos _ _ hdeg]
    rintro ⟨y, hy, hy0⟩
    have e : q • A = (Units.mk0 q hq) • A := rfl
    rw [e, spectrum.unit_smul_eq_smul] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hr x (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hx) hy0
  exact (hu.mul_right_eq_zero).1 h0.symm

end PhiModuleTheory.G.ShiftCommutationVanishing
end
section

open PadicHodge Polynomial

namespace PhiModuleTheory.G.PurityOfFrobenius
open PhiModuleTheory.G.ShiftCommutationVanishing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem wd_res {H H' : Subgroup (Γ p)} {ρ : LRep p n} {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ R N) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    IsWeilDeligneRepOf H' ρ R N := by
  obtain ⟨⟨-, hm, hc⟩, H₂, W, h2o, h2le, a1, a2, a3⟩ := h
  refine ⟨⟨ho, fun a ha b hb => hm a (hle ha) b (hle hb), hc.mono hle⟩, H₂ ⊓ H', W, ?_, inf_le_right,
    fun g hg => a1 g hg.1, a2, fun g hg => a3 g (hle hg)⟩
  rw [Subgroup.coe_inf]; exact h2o.inter ho

theorem deg_pow {g : Γ p} {a b : ℕ} (h : Deg g a b) (k : ℕ) : Deg (g ^ k) (k * a) (k * b) := by
  induction k with
  | zero => simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul ih h

theorem p_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem norm_ι_p (ι : Qp p ≃+* ℂ) (f : ℕ) : ‖ι ((p : Qp p) ^ f)‖ = (p : ℝ) ^ f := by
  rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast]


theorem R_pow (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p n} {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ R N) (h1 : R 1 = 1) {g : Γ p} (hg : g ∈ H) {a b : ℕ}
    (hd : Deg g a b) (k : ℕ) : R (g ^ k) = R g ^ k := by
  obtain ⟨-, -, hmul, -⟩ := hW.str n H ρ R N h
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, hmul _ (pow_mem hg k) _ hg ⟨_, _, deg_pow hd k⟩ ⟨a, b, hd⟩, ih, pow_succ]

theorem pure_of_frob (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} {ρ : LRep p n}
    {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ R N)
    {φ : Γ p} (hφ : φ ∈ H) {f : ℕ} (hf : 0 < f) (hd : Deg φ 0 f) (m : ℕ)
    (hr : ∀ x, (R φ).charpoly.IsRoot x → ‖ι x‖ ^ 2 = ((p : ℝ) ^ f) ^ m) :
    ∃ H' ≤ H, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (m : ℤ) H' ρ := by
  obtain ⟨-, -, hmul, hcomm, U, hUo, hU⟩ := hW.str n H ρ R N h
  have hpf : (1 : ℝ) < (p : ℝ) ^ f := one_lt_pow₀ p_gt hf.ne'
  have hN : N = 0 := by
    refine eq_zero_of_shift (q := (p : Qp p) ^ f) (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
      (by simpa using hcomm φ hφ 0 f hd) fun x hx hqx => ?_
    have e1 := hr x hx
    have e2 := hr _ hqx
    rw [map_mul, norm_mul, norm_ι_p, mul_pow, e1] at e2
    have hc : (0 : ℝ) < ((p : ℝ) ^ f) ^ m := pow_pos (by linarith) _
    have : ((p : ℝ) ^ f) ^ 2 = 1 := by
      have := congrArg (· / ((p : ℝ) ^ f) ^ m) e2
      simp only [mul_div_assoc, div_self hc.ne'] at this
      simpa using this
    nlinarith
  subst hN
  have hHo : IsOpen (H : Set (Γ p)) := h.1.1
  have hHU : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := by rw [Subgroup.coe_inf]; exact hHo.inter hUo
  have h1 : R 1 = 1 := hU 1 (one_mem _) (one_mem _) SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  have : Finite (Γ p ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨M, hM0, -, hMU⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) φ
  refine ⟨H ⊓ U, inf_le_left, R, wd_res h inf_le_left hHU, fun g hg f' hf' hd' x hx => ?_⟩
  have hψH : φ ^ M ∈ H := pow_mem hφ M
  have da := deg_pow hd' (M * f)
  have db := deg_pow (deg_pow hd M) f'
  have dh := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul da (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv db)
  have dh0 : Deg (g ^ (M * f) * ((φ ^ M) ^ f')⁻¹) 0 0 := by
    have e : M * f * f' + f' * (M * 0) = M * f * f' + 0 := by ring
    have e' : M * f * 0 + f' * (M * f) = M * f * f' + 0 := by ring
    rw [e, e'] at dh
    exact WeilGroupDegree.deg_cancel dh
  have hmem : g ^ (M * f) * ((φ ^ M) ^ f')⁻¹ ∈ H ⊓ U :=
    mul_mem (pow_mem hg _) (inv_mem (pow_mem (Subgroup.mem_inf.2 ⟨hψH, hMU⟩) _))
  have hR1 := hU _ hmem.2 hmem.1 dh0
  have key : R g ^ (M * f) = R φ ^ (M * f') := by
    have e : g ^ (M * f) = (g ^ (M * f) * ((φ ^ M) ^ f')⁻¹) * (φ ^ M) ^ f' := by group
    rw [← R_pow hW h h1 hg.1 hd' (M * f), e, hmul _ hmem.1 _ (pow_mem hψH _) ⟨0, 0, dh0⟩ ⟨_, _, db⟩, hR1, one_mul,
      ← pow_mul, R_pow hW h h1 hφ hd]
  have hx' := root_pow (M * f) hx
  rw [key] at hx'
  obtain ⟨y, hy, hxy⟩ := root_of_pow (M * f') hx'
  have ey := hr y hy
  have hMf : M * f ≠ 0 := Nat.mul_ne_zero hM0.ne' hf.ne'
  rw [zpow_natCast]
  refine (pow_left_inj₀ (by positivity) (by positivity) hMf).1 ?_
  calc (‖ι x‖ ^ 2) ^ (M * f) = ‖ι (x ^ (M * f))‖ ^ 2 := by rw [map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ = (‖ι y‖ ^ 2) ^ (M * f') := by rw [hxy, map_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ = (((p : ℝ) ^ f') ^ m) ^ (M * f) := by rw [ey, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf

end PhiModuleTheory.G.PurityOfFrobenius
end
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial

noncomputable section
namespace PhiModuleTheory.G.OneByOneMatrices
open PhiModuleTheory.G.PurityOfFrobenius
variable {p : ℕ} [Fact p.Prime]

theorem irr_one {F : Type} [Field F] (H : Subgroup G) (r : Rep 1 F) : Irr H r := by
  intro V _
  by_cases hV : V = ⊥
  · exact Or.inl hV
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have h0 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  rw [eq_top_iff]
  intro w _
  have : w = (w 0 / v 0) • v := funext fun i => by
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
  rw [this]; exact V.smul_mem _ hv

theorem irr_of_sub {n : ℕ} {H H' : Subgroup G} {r : Rep n (Ol p)}
    (hs : ∀ g ∈ H, ∃ h ∈ H', r h = r g) (h : Irr H (gen r)) : Irr H' (gen r) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  obtain ⟨k, hk, e⟩ := hs g hg
  have := hV k hk v hv
  rwa [show gen r k = gen r g by simp only [gen, e]] at this

theorem pureZeroMonodromy_restrict {n : ℕ} {ι : Qp p ≃+* ℂ} {w : ℤ} {H H' : Subgroup (Γ p)} {ρ : LRep p n}
    (h : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H' ρ := by
  obtain ⟨R, hR, hp⟩ := h
  exact ⟨R, wd_res hR hle ho, fun g hg => hp g (hle hg)⟩

theorem decompositionSubgroup_anti {K L : Fld} (hKL : K ≤ L) (j : Qb →+* Ql p) (P : Ideal Zb) : localGaloisComap j L P ≤ localGaloisComap j K P :=
  fun _ hg => ⟨hg.1, IntermediateField.fixingSubgroup_le hKL hg.2⟩

theorem one_eq {F : Type} [CommRing F] (M : Matrix (Fin 1) (Fin 1) F) : M = Matrix.scalar (Fin 1) (M 0 0) := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

theorem pow_apply_fin_one₂ {F : Type} [CommRing F] (N : Matrix (Fin 1) (Fin 1) F) (k : ℕ) : (N ^ k) 0 0 = N 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem mul_apply_fin_one {F : Type} [CommRing F] (A B : Matrix (Fin 1) (Fin 1) F) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_one]

theorem ext1 {F : Type} {A B : Matrix (Fin 1) (Fin 1) F} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h

theorem nil_one {F : Type} [Field F] {N : Matrix (Fin 1) (Fin 1) F} (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  have : N 0 0 ^ k = 0 := by rw [← pow_apply_fin_one₂, hk]; rfl
  exact ext1 (eq_zero_of_pow_eq_zero this)

end PhiModuleTheory.G.OneByOneMatrices
end
end
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial

noncomputable section
namespace PhiModuleTheory.G.RankOneUntwist
open PhiModuleTheory.G.PurityOfFrobenius PhiModuleTheory.G.OneByOneMatrices
variable {p : ℕ} [Fact p.Prime]

theorem charpoly1 {F : Type} [CommRing F] (M : Matrix (Fin 1) (Fin 1) F) : M.charpoly = X - C (M 0 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]

theorem kronecker_fin_one_apply_zero_zero {F : Type} [CommRing F] (M M' : Matrix (Fin 1) (Fin 1) F) : SemistableCompatibility.reindexedKronecker₂ M M' 0 0 = M 0 0 * M' 0 0 := by
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.fin_one_eq_zero]

theorem pureZeroMonodromy_of_tensor_square (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} {θ₁ τ : LRep p 1}
    {s : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)} {N : Matrix (Fin 1) (Fin 1) (Qp p)} (hc : IsWeilDeligneRepOf H θ₁ s N)
    (hten : SemistableCompatibility.IsTensorOn H θ₁ θ₁ τ) {e' : ℤ} (hp : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (2 * e') H τ) : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e' H θ₁ := by
  have hN := nil_one (hW.str 1 H θ₁ s N hc).1
  subst hN
  have ht := hW.tens 1 1 H θ₁ θ₁ τ s 0 s 0 hten hc hc
  have hk0 : (SemistableCompatibility.reindexedKronecker₂ (0 : Matrix (Fin 1) (Fin 1) (Qp p)) (1 : Matrix (Fin 1) (Fin 1) (Qp p)) +
      SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin 1) (Fin 1) (Qp p)) (0 : Matrix (Fin 1) (Fin 1) (Qp p))) = 0 := by
    ext i j; simp [SemistableCompatibility.reindexedKronecker₂]
  rw [hk0] at ht
  obtain ⟨r2, hr2, hpp⟩ := hp
  obtain ⟨Y, -, hY⟩ := hW.uq 1 H τ r2 0 _ 0 hr2 ht
  refine ⟨s, hc, fun g hg f hf hd α hα => ?_⟩
  rw [charpoly1, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hα
  have hY0 : Y.val 0 0 ≠ 0 := by
    have := congrFun (congrFun Y.mul_inv 0) 0
    rw [OneByOneMatrices.mul_apply_fin_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have h00 : r2 g 0 0 = s g 0 0 * s g 0 0 := by
    have := congrFun (congrFun (hY g hg ⟨0, f, hd⟩) 0) 0
    rw [OneByOneMatrices.mul_apply_fin_one, OneByOneMatrices.mul_apply_fin_one, kronecker_fin_one_apply_zero_zero] at this
    exact (mul_left_cancel₀ hY0 (by rw [← this, mul_comm])).symm
  have hroot : (r2 g).charpoly.IsRoot (α ^ 2) := by
    rw [charpoly1, IsRoot.def, eval_sub, eval_X, eval_C, h00, hα, sq, sub_self]
  have h2 := hpp g hg f hf hd _ hroot
  have lhs : ‖ι (α ^ 2)‖ ^ 2 = (‖ι α‖ ^ 2) ^ 2 := by rw [map_pow, norm_pow]
  have rhs : ((p : ℝ) ^ f) ^ (2 * e') = (((p : ℝ) ^ f) ^ e') ^ 2 := by rw [mul_comm, zpow_mul, zpow_two, sq]
  have hc0 : (0 : ℝ) ≤ ((p : ℝ) ^ f) ^ e' := zpow_nonneg (by positivity) _
  exact (pow_left_inj₀ (by positivity) hc0 two_ne_zero).1 (by rw [← lhs, h2, rhs])


theorem pureZeroMonodromy_of_reindex {m n : ℕ} (h : n = m) {ι : Qp p ≃+* ℂ} {w : ℤ} {H : Subgroup (Γ p)} (ρ : LRep p n)
    (hτ : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H (fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr h)).toMonoidHom (ρ g))) :
    SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ := by
  subst h
  have : (fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr rfl)).toMonoidHom (ρ g)) = ρ := by
    funext g; ext i j; simp
  rwa [this] at hτ

theorem untwist_chr (hP : SemistableCompatibility.T.PurityLaws p) (ι : Qp p ≃+* ℂ) {n : ℕ} {H : Subgroup (Γ p)} {ρ ρθ : LRep p n}
    {θ₁ : LRep p 1} {w w' : ℤ} (hrel : ∀ g ∈ H, (ρθ g).val = (θ₁ g).val 0 0 • (ρ g).val)
    (ha : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρθ) (hb : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w' H θ₁) : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (w - w') H ρ := by
  let θi : LRep p 1 := fun g => (θ₁ g)⁻¹
  have hd := ((hP.dual ι w' 1 H θ₁ θi 0 fun g _ => ext1 (by simp [θi])).2.1 hb)
  let τ : LRep p (n * 1) := fun g =>
    Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr (Nat.mul_one n).symm)).toMonoidHom (ρ g)
  have hten : SemistableCompatibility.IsTensorOn H ρθ θi τ := fun g hg => by
    have hinv : (θ₁ g).val 0 0 * (θi g).val 0 0 = 1 := by
      have := congrFun (congrFun (θ₁ g).mul_inv 0) 0
      rwa [OneByOneMatrices.mul_apply_fin_one] at this
    ext a b
    have hidx : ∀ x : Fin (n * 1), (finProdFinEquiv.symm x).1 = (finCongr (Nat.mul_one n).symm).symm x :=
      fun x => Fin.ext (by simp [finProdFinEquiv, Fin.divNat])
    change (ρ g).val ((finCongr (Nat.mul_one n).symm).symm a) ((finCongr (Nat.mul_one n).symm).symm b) =
      SemistableCompatibility.reindexedKronecker₂ (ρθ g).val (θi g).val a b
    simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hidx, hrel g hg,
      Matrix.smul_apply, smul_eq_mul, Fin.fin_one_eq_zero]
    rw [mul_right_comm, hinv, one_mul]
  have := (hP.tens ι w (2 * 0 - w') n 1 H ρθ θi τ hten).2.2 ha hd
  rw [show w + (2 * 0 - w') = w - w' by ring] at this
  exact pureZeroMonodromy_of_reindex (Nat.mul_one n).symm ρ this

end PhiModuleTheory.G.RankOneUntwist

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PhiModuleTheory.G.ResidueFieldCardinality₂
open PhiModuleTheory.G.ShiftCommutationVanishing PhiModuleTheory.G.PurityOfFrobenius

theorem norm_satake_eq_one_of_spherical (T : DeRhamReciprocity.SharedTransferHypotheses) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {e : ℤ}
    {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep n (Ol p)} {π : Cusp K (Fin n)} (hn : 0 < n) (A : DeRhamReciprocity.Aut K ι e μ r π)
    {P : Ideal Zb} (hP : P.IsMaximal) (hs : PolarisedDeformation.Sph π P) :
    ∀ β ∈ AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v), ‖β‖ = 1 := by
  intro β hβ
  obtain ⟨u, cm, -⟩ := A.conjSelfDual₂
  have nice : RegularReciprocity.Nice K := ⟨inferInstance, Or.inr cm⟩
  have alg : RegularReciprocity.World.Alg (W := RegularReciprocity.W0) ({RegularReciprocity.ofUnitaryCuspForm π hn u} : Multiset _) e := by
    intro j z hz
    have hz' : z ∈ π.inf (j.comp (algebraMap K Qb)) := by
      rw [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
      exact hz
    obtain ⟨j', hj'⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι (j.comp (algebraMap K Qb))
    rw [← hj', A.inf j', Multiset.mem_map] at hz'
    obtain ⟨a, -, rfl⟩ := hz'
    exact ⟨a, rfl⟩
  refine (T.win.laws.ram K nice (RegularReciprocity.ofUnitaryCuspForm π hn u) e alg).1 P hP hs β ?_
  rw [show RegularReciprocity.W0.sat (RegularReciprocity.ofUnitaryCuspForm π hn u) P = AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) from dif_pos hP]
  exact hβ


theorem regularAlgebraic_of_automorphic {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {μ : LocalLiftingRing.HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {π : Cusp K (Fin n)} (A : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ r π) : π.IsRegularAlgebraic := by
  apply AutomorphyLifting.E.IsobaricFrobeniusEigenvalues.regularAlgebraic_of_inf_eq_map_nodup π
  · intro τ
    obtain ⟨j, e⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
    rw [← e, A.inf j, Multiset.card_map, (A.reg j).2]
  · intro τ
    obtain ⟨j, e⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
    refine ⟨(μ j).map fun a => (n : ℤ) - 1 - a, (A.reg j).1.map fun a b h => by omega, ?_⟩
    rw [← e, A.inf j, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp, AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring

theorem hp_norm {k : Fld} [NumberField k] (m : ℕ) (w : AdelicSymplecticBasics.Pl k) {s : Multiset ℂ} (hs : ∀ β ∈ s, ‖β‖ = 1)
    (hq : 0 < SymplecticTransfer.qv w) {z : ℂ} (hz : (UnitaryTraceFormula.NormalizedHeckePolynomial (m + 1) w s).IsRoot z) : ‖z‖ ^ 2 = SymplecticTransfer.qv w ^ m := by
  rw [IsRoot.def, UnitaryTraceFormula.NormalizedHeckePolynomial, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hz
  obtain ⟨α, hα, h0⟩ := hz
  simp only [Function.comp, eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  rw [h0, norm_mul, hs α hα, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hq]
  have : (((((m + 1 : ℕ) : ℂ) - 1) / 2).re) = (m : ℝ) / 2 := by simp
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast]
  congr 1; ring

theorem f_pos {p : ℕ} {k : Fld} [NumberField k] {w : AdelicSymplecticBasics.Pl k} {f : ℕ} (hf : UnitarySimilitudeShimura.qw w = p ^ f) : 0 < f := by
  rcases Nat.eq_zero_or_pos f with rfl | h
  · exfalso
    rw [pow_zero, UnitarySimilitudeShimura.qw, Nat.card_eq_one_iff_unique] at hf
    have : Subsingleton (𝓞 k ⧸ w.asIdeal) := hf.1
    exact w.isPrime.ne_top (Ideal.Quotient.subsingleton_iff.1 this)
  · exact h

theorem residueCard_eq_cast {k : Fld} [NumberField k] (w : AdelicSymplecticBasics.Pl k) : SymplecticTransfer.qv w = (UnitarySimilitudeShimura.qw w : ℝ) := by
  rw [SymplecticTransfer.qv, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]

end PhiModuleTheory.G.ResidueFieldCardinality₂

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PhiModuleTheory.G.PurityAtSphericalPlace
open PhiModuleTheory.G.ShiftCommutationVanishing PhiModuleTheory.G.PurityOfFrobenius PhiModuleTheory.G.ResidueFieldCardinality₂

theorem core (T : DeRhamReciprocity.SharedTransferHypotheses) (L : SemistableCompatibility.T.SemistableLocalLaws) (E : EichlerShimuraIwahori.EsW) (W : EichlerShimuraIwahori.WdW) (D : EichlerShimuraIwahori.RDw) {p m : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep (m + 1) (Ol p)} {π : Cusp K (Fin (m + 1))}
    (A : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf (m + 1)) μ r π) (irr : Irr (Gal K) (gen r)) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (p : Zb) ∈ P) (hs : PolarisedDeformation.Sph π P) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) :
    ∃ H ≤ localGaloisComap j K P, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (m : ℤ) H (localPullbackRep j r) := by
  obtain ⟨-, cm, hcj⟩ := A.conjSelfDual₂
  have wa : π.IsRegularAlgebraic := regularAlgebraic_of_automorphic (Nat.succ_pos m) ι A
  obtain ⟨rep, B, hB⟩ := A.att
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K p := (UnitarySimilitudeShimura.Cg.nat_over v p).2 hl
  have hram := norm_satake_eq_one_of_spherical T ι (Nat.succ_pos m) A hP hs
  obtain ⟨hP', hsph⟩ := hs
  have fr := AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB
  have hE := E K p ι m π r ⟨wa, hcj⟩ rep (Crystallinity.ResidualFieldFrobenius.semis irr) fr _ v hw hsph
  have hWd := W K p ι m π r ⟨wa, hcj⟩ rep (Crystallinity.ResidualFieldFrobenius.semis irr) fr _ v hw hsph
  obtain ⟨⟨f, hf⟩, hD⟩ := D p K _ v hl
  obtain ⟨-, φ, hφ, hdφ, -⟩ := hD j hj f hf
  obtain ⟨hN, hWD, -⟩ := L p
  have hc : Crys (localGaloisComap j K P) (localPullbackRep j r) := hE.1.2 j hj
  obtain ⟨R, J, hR⟩ := hWD.ex (m + 1) _ _ _ hc.1 le_rfl (hN.cris _ _ _ hc)
  refine pure_of_frob hWD ι hR hφ (f_pos hf) hdφ m fun x hx => ?_
  have hz := (hWd j hj f hf R _ φ hR hφ hdφ).1
  have hroot := (root_of_aeval hz hx).map (f := ι.toRingHom)
  rw [Polynomial.map_map, show ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ by ext; simp,
    Polynomial.map_id] at hroot
  have hq : 0 < SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v := by
    rw [residueCard_eq_cast]; erw [hf]; exact_mod_cast pow_pos (Fact.out : p.Prime).pos f
  have := hp_norm m _ hram hq hroot
  rw [residueCard_eq_cast] at this; erw [hf] at this
  simpa using this

end PhiModuleTheory.G.PurityAtSphericalPlace
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PhiModuleTheory.G.CyclotomicUntwistPurity
open PhiModuleTheory.G.CyclotomicPowerTwist
variable {p : ℕ} [Fact p.Prime]

theorem irr_tw {n : ℕ} {H : Subgroup G} {r : Rep n (Ol p)} (θ : G → (Ol p)ˣ) (h : Irr H (gen r)) :
    Irr H (gen (TensorProductLifting.tw r θ)) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  have e := hV g hg v hv
  rw [show (gen (TensorProductLifting.tw r θ) g).val = _ from DeRhamReciprocity.TwistPolarisedPure.map_tw_val _ r θ g, Matrix.smul_mulVec] at e
  have hu : IsUnit ((algebraMap (Ol p) (Ql p)) (θ g : Ol p)) := (θ g).isUnit.map _
  have := V.smul_mem (hu.unit⁻¹ : (Ql p)ˣ).val e
  rwa [smul_smul, hu.val_inv_mul, one_smul] at this

theorem pull_tw {n : ℕ} (j : Qb →+* Ql p) (r : Rep n (Ol p)) (c : ℤ) (g : Γ p) :
    (localPullbackRep j r g).val = ((epsL g ^ (-c) : (Qp p)ˣ) : Qp p) • (localPullbackRep j (TensorProductLifting.tw r (cyclotomicZPowUnit p c)) g).val := by
  have e : (localPullbackRep j (TensorProductLifting.tw r (cyclotomicZPowUnit p c)) g).val = eps p (res j g) ^ c • (localPullbackRep j r g).val := by
    rw [← coe_cyclotomicZPowUnit]; exact DeRhamReciprocity.TwistPolarisedPure.map_tw_val _ r _ _
  rw [e, smul_smul, Units.val_zpow_eq_zpow_val, ← eps_res j g, ← zpow_add₀ (eps_ne' _), neg_add_cancel,
    zpow_zero, one_smul]

theorem untwist {n : ℕ} (ι : Qp p ≃+* ℂ) {H : Subgroup (Γ p)} (j : Qb →+* Ql p)
    (r : Rep n (Ol p)) (c : ℤ) (m : ℤ) (h : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι m H (localPullbackRep j (TensorProductLifting.tw r (cyclotomicZPowUnit p c)))) :
    SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (m + 2 * c) H (localPullbackRep j r) := by
  obtain ⟨R, hR, hp⟩ := h
  refine ⟨_, PhiModuleTheory.G.wdTwist p n H _ _ (-c) R 0 (fun g _ => pull_tw j r c g) hR, fun g hg f hf hd x hx => ?_⟩
  rw [WeilGroupDegree.weilDegree_eq_sub hd] at hx
  have ht : ((p : Qp p) ^ (-c * ((0 : ℕ) - (f : ℤ)))) ≠ 0 :=
    zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly] at hx
  have e : (p : Qp p) ^ (-c * ((0 : ℕ) - (f : ℤ))) • R g = (Units.mk0 _ ht) • R g := rfl
  rw [e, spectrum.unit_smul_eq_smul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := hp g hg f hf hd y (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hy)
  simp only [Units.val_mk0, smul_eq_mul]
  rw [map_mul, norm_mul, mul_pow, hy', map_zpow₀, map_natCast,
    norm_zpow, Complex.norm_natCast]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  push_cast
  ring


theorem even (T : DeRhamReciprocity.SharedTransferHypotheses) (L : SemistableCompatibility.T.SemistableLocalLaws) (E : EichlerShimuraIwahori.EsW) (W : EichlerShimuraIwahori.WdW) (D : EichlerShimuraIwahori.RDw) {n : ℕ} (ι : Ql p ≃+* ℂ)
    {K : Fld} [NumberField K] {e c : ℤ} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep n (Ol p)} {π : Cusp K (Fin n)} (hn : 0 < n)
    (he : e = (n : ℤ) - 1 + 2 * c) (A : DeRhamReciprocity.Aut K ι e μ r π) (irr : Irr (Gal K) (gen r)) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (p : Zb) ∈ P) (hs : PolarisedDeformation.Sph π P) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) :
    ∃ H ≤ localGaloisComap j K P, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H (localPullbackRep j r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have A' := aut_eps A c
  have e0 : e - 2 * c = AutomorphyLifting.E.hf (m + 1) := by simp [AutomorphyLifting.E.hf]; omega
  rw [e0] at A'
  obtain ⟨H, hH, hpure⟩ := PhiModuleTheory.G.PurityAtSphericalPlace.core T L E W D ι A' (irr_tw _ irr) hP hl hs hj
  refine ⟨H, hH, ?_⟩
  have := untwist ι j r c m hpure
  rwa [show (m : ℤ) + 2 * c = e by omega] at this

end PhiModuleTheory.G.CyclotomicUntwistPurity

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PhiModuleTheory.G.TensorSquarePurity
open PhiModuleTheory.G.PurityOfFrobenius PhiModuleTheory.G.CyclotomicUntwistPurity PhiModuleTheory.G.OneByOneMatrices PhiModuleTheory.G.RankOneUntwist
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_of_pureZeroMonodromy {n : ℕ} {ι : Qp p ≃+* ℂ} {w : ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ) :
    IsOpen (H : Set (Γ p)) := by
  obtain ⟨_, hR, _⟩ := h
  exact hR.1.1

theorem c1_val (j : Qb →+* Ql p) (θ : G → (Ol p)ˣ) (g : Γ p) :
    (localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 = algebraMap (Ol p) (Ql p) (θ (res j g) : Ol p) := by
  simp [localPullbackRep, gen, PolarisedDeformation.c1, TensorProductLifting.dg]

theorem tw_rel {n : ℕ} (j : Qb →+* Ql p) (r : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : Γ p) :
    (localPullbackRep j (TensorProductLifting.tw r θ) g).val = (localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • (localPullbackRep j r g).val := by
  rw [c1_val]; exact DeRhamReciprocity.TwistPolarisedPure.map_tw_val _ r θ _

theorem isTensor_pullback_character_square (j : Qb →+* Ql p) (θ : G → (Ol p)ˣ) (H : Set (Γ p)) :
    SemistableCompatibility.IsTensorOn H (localPullbackRep j (PolarisedDeformation.c1 θ)) (localPullbackRep j (PolarisedDeformation.c1 θ)) (localPullbackRep j (TensorProductLifting.tw (PolarisedDeformation.c1 θ) θ)) := fun g _ => by
  apply ext1
  rw [kronecker_fin_one_apply_zero_zero, tw_rel, Matrix.smul_apply, smul_eq_mul]


theorem exists_pureZeroMonodromy_of_spherical (T : DeRhamReciprocity.SharedTransferHypotheses) (C : DeRhamReciprocity.ExistsCrystallineAlgebraicCharacter) (Tw : DeRhamReciprocity.TwX) (L : SemistableCompatibility.T.SemistableLocalLaws) (E : EichlerShimuraIwahori.EsW) (W : EichlerShimuraIwahori.WdW) (D : EichlerShimuraIwahori.RDw)
    {n : ℕ} (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {e : ℤ} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (hn : 0 < n) (fd : PolarisedDeformation.Fd K) (A : DeRhamReciprocity.Aut K ι e μ r π) (irr : Irr (Gal K) (gen r))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (p : Zb) ∈ P) (hs : PolarisedDeformation.Sph π P) {j : Qb →+* Ql p}
    (hj : PadicHodge.Ind j P) : ∃ H ≤ localGaloisComap j K P, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H (localPullbackRep j r) := by
  obtain ⟨hN, hWD, -, hPur, -⟩ := L p
  obtain ⟨Y, av, -, hfr⟩ := T.frattiniAvoidField₂ p K Unit (fun _ => n) (fun _ => r) K fd (fun _ => A.att.1) inferInstance
  set e' : ℤ := (n : ℤ) - 1 - e
  obtain ⟨L', hL', θ, χ, htw, fdL, disj, Aχ, sphχ, -, hcr⟩ :=
    C p ι K Y e' (DeRhamReciprocity.WeightFamilyOverP.CMTypeWeights.wt K e') fd av (DeRhamReciprocity.WeightFamilyOverP.CMTypeWeights.cmType_singleton_weights K e' fd)
  have hKL : K ≤ L' := T.avoidFieldsTransfer.2.2.2.1 K L' Y (T.avoidFieldsTransfer.2.2.1 K L' Y fd htw disj)
  have irrL : Irr (Gal L') (gen r) := irr_of_sub (fun g hg => by
    obtain ⟨h, hh, -, -, hρ⟩ := hfr L' hKL inferInstance disj g hg
    exact ⟨h, hh, hρ ()⟩) irr
  obtain ⟨π₁, A₁, hs₁⟩ := T.bc p n ι K L' e μ r π hn fd fdL hKL A irrL
  obtain ⟨π₂, A₂, hs₂⟩ := Tw p n ι L' e e' μ _ r θ π₁ χ hn fdL A₁ Aχ irrL
  obtain ⟨χ₂, A₃, hs₃⟩ := Tw p 1 ι L' e' e' _ _ (PolarisedDeformation.c1 θ) θ χ χ one_pos fdL Aχ Aχ (irr_one _ _)
  have sχ := sphχ P hP hl
  obtain ⟨H₁, hH₁, p₁⟩ := even T L E W D ι hn (c := 0) (by simp [e']) A₂ (irr_tw θ irrL) hP hl
    (hs₂ P hP (hs₁ P hP hs) sχ) hj
  obtain ⟨H₂, hH₂, p₂⟩ := even T L E W D ι one_pos (c := e') (by push_cast; ring) A₃
    (irr_tw θ (irr_one _ _)) hP hl (hs₃ P hP sχ sχ) hj
  have hc : Crys (localGaloisComap j L' P) (localPullbackRep j (PolarisedDeformation.c1 θ)) := (hcr P hP hl).1.2 j hj
  obtain ⟨s, J, hsw⟩ := hWD.ex 1 _ _ _ hc.1 le_rfl (hN.cris _ _ _ hc)
  have ho : IsOpen ((H₁ ⊓ H₂ : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact (isOpen_of_pureZeroMonodromy p₁).inter (isOpen_of_pureZeroMonodromy p₂)
  have q₁ := pureZeroMonodromy_restrict p₁ inf_le_left ho
  have q₂ := pureZeroMonodromy_restrict p₂ inf_le_right ho
  rw [show e' + e' = 2 * e' by ring] at q₂
  have hθ := pureZeroMonodromy_of_tensor_square hWD ι (wd_res hsw (inf_le_left.trans hH₁) ho) (isTensor_pullback_character_square j θ _) q₂
  have hr := untwist_chr hPur ι (fun g _ => tw_rel j r θ g) q₁ hθ
  refine ⟨H₁ ⊓ H₂, (inf_le_left.trans hH₁).trans (decompositionSubgroup_anti hKL j P), ?_⟩
  rwa [show e + e' - e' = e by ring] at hr

end PhiModuleTheory.G.TensorSquarePurity

end
end
section

namespace PhiModuleTheory.G

theorem matOf : SemistableCompatibility.T.MatOf := by
  intro T C Tw L E W _ D p n _ ι K _ e μ r π hn fd A irr P hP hl hs j hj
  exact PhiModuleTheory.G.TensorSquarePurity.exists_pureZeroMonodromy_of_spherical T C Tw L E W D ι hn fd A irr hP hl hs hj

end PhiModuleTheory.G
end
