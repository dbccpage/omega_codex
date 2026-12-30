import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.AuxiliaryField
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.PowerSums

noncomputable section

open NumberField Filter Topology MeasureTheory Set
open Polynomial (nthRoots)

namespace FontaineMazurTheory.Local.Parameters.Count

theorem exists_eq_pow {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (int : ∀ a : k, IsIntegral ℤ a) (f : k →+* k)
    {s : Set k} (fin : s.Finite) : ∃ n, ∀ a ∈ s, f a = a ^ p ^ n := by
  let := ZMod.algebra k p
  have := fin.to_subtype
  let L := IntermediateField.adjoin (ZMod p) s
  have : FiniteDimensional (ZMod p) L := IntermediateField.finiteDimensional_adjoin fun a _ => (int a).tower_top
  have : Finite L := Module.finite_of_finite (ZMod p)
  let F : k →ₐ[ZMod p] k := ⟨f, DFunLike.congr_fun (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) k)) (algebraMap _ k))⟩
  obtain ⟨n, e⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) L).2 (F.restrictNormal L)
  refine ⟨n, fun a m => (F.restrictNormal_commutes L ⟨a, IntermediateField.subset_adjoin _ _ m⟩).symm.trans ?_⟩
  rw [← e, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]; rfl

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {j n : ℕ} {φ : 𝔓.group}
  {t t' : ℕ → 𝔓.group → ℂ}

variable (𝔓) in
theorem dense_degree : Dense {φ : 𝔓.group | ∃ j, HasDegree j φ} := fun x => by
  let := Ideal.Quotient.field 𝔓.ideal
  have := Fact.mk p.2
  have : CharP (𝓞 Ω ⧸ 𝔓.ideal) p := (CharP.charP_iff_prime_eq_zero p.2).2 (Ideal.Quotient.eq_zero_iff_mem.2 𝔓.mem)
  obtain ⟨y, mem, same⟩ := (isClosed_closure (s := {φ : 𝔓.group | ∃ j, HasDegree j φ})).isCompact.inter_iInter_nonempty
    (fun a : 𝓞 Ω => {y | x.val⁻¹ • a - y.val⁻¹ • a ∈ 𝔓.ideal})
    (fun a => by
      simpa using (PrimeAbove.isClosed_setOf fun b c => b = a → x.val⁻¹ • a - c ∈ 𝔓.ideal).preimage
        (continuous_subtype_val (p := (· ∈ 𝔓.group))))
    fun s => by
      obtain ⟨n, e⟩ := exists_eq_pow (k := 𝓞 Ω ⧸ 𝔓.ideal) (p := p)
        (Ideal.Quotient.mk_surjective.forall.2 fun a => map_isIntegral_int (Ideal.Quotient.mk 𝔓.ideal) (RingOfIntegers.isIntegral a))
        (Ideal.quotientMap 𝔓.ideal (MulSemiringAction.toRingHom _ (𝓞 Ω) x.val⁻¹) fun a => (𝔓.mem_group_iff.1 x.2 a).2)
        (s.finite_toSet.image (Ideal.Quotient.mk 𝔓.ideal))
      obtain ⟨y, deg⟩ := 𝔓.exists_degree n
      exact ⟨y, subset_closure ⟨n, deg⟩, mem_iInter₂.2 fun a m =>
        Ideal.Quotient.eq.1 ((e _ ⟨a, m, rfl⟩).trans (isFrobeniusPow_iff.1 deg a).symm)⟩
  have zero : HasDegree 0 (y⁻¹ * x) := fun a => by simpa [mul_smul] using mem_iInter.1 same (y.val • a)
  rw [← mul_inv_cancel_left y x]
  exact map_mem_closure (f := (· * (y⁻¹ * x))) (continuous_mul_const (y⁻¹ * x)) mem fun _ ⟨j, deg⟩ => ⟨_, deg.mul zero⟩

omit [IsGalois ℚ Ω] in
theorem eventually_eq (h : IsWeilFunction t) (pos : 0 < j) (deg : HasDegree j φ) : ∀ᶠ ψ in 𝓝 φ, HasDegree j ψ → t j ψ = t j φ :=
  (((continuous_const_mul φ⁻¹).tendsto' φ 1 (inv_mul_cancel φ)).eventually h.smooth).mono fun ψ k d => by
    simpa using k (deg.inv_mul (j := 0) d) j φ pos deg

theorem integrable (h : IsWeilFunction t) (pos : 0 < j) : Integrable (t j) (𝔓.measure j) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {φ | HasDegree j φ}) (𝔓.ae_degree j)]
  exact ContinuousOn.integrableOn_compact (𝔓.isClosed_degree j).isCompact fun φ deg =>
    tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_iff.2 (eventually_eq h pos deg))

theorem conj_eq (h : IsWeilFunction t) (pos : 0 < j) (deg : HasDegree j φ) (x : 𝔓.group) : t j (x⁻¹ * φ * x) = t j φ := by
  have short {i} {x φ : 𝔓.group} (le : i ≤ j) (hx : HasDegree i x) (deg : HasDegree j φ) : t j (x⁻¹ * φ * x) = t j φ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [← h.comm pos hx (hx.inv_mul deg), mul_inv_cancel_left]
  have weil i : ∀ x, HasDegree i x → t j (x⁻¹ * φ * x) = t j φ := by
    induction i with
    | zero => exact fun x hx => short pos.le hx deg
    | succ i ih =>
      intro x hx
      obtain ⟨y, hy⟩ := 𝔓.exists_degree i
      rw [← ih y hy, ← short pos (hy.inv_mul hx) (deg.conj y)]; simp [mul_assoc]
  obtain ⟨y, ⟨i, hy⟩, e⟩ := (dense_degree 𝔓).inter_nhds_nonempty <|
    ((show Continuous fun y : 𝔓.group => y⁻¹ * φ * y by fun_prop).tendsto x).eventually (eventually_eq h pos (deg.conj x))
  exact (e (deg.conj y)).symm.trans (weil i y hy)

def Keeps (t : ℕ → 𝔓.group → ℂ) (ι : 𝔓.group) : Prop := HasDegree 0 ι → ∀ j φ, 0 < j → HasDegree j φ → t j (φ * ι) = t j φ

theorem exists_generator {S : Subgroup 𝔓.group} (hS : IsOpen (S : Set 𝔓.group)) : ∃ f > 0, ∃ φ, HasDegree f φ ∧
    ∀ {t n E}, (∀ ι ∈ S, Keeps t ι) → HasEigenvalues t n f φ E → ∀ j > 0,
      ∫ ψ, (S : Set 𝔓.group).indicator (t j) ψ ∂𝔓.measure j = ((𝔓.measure 0).real S / f : ℝ) * powers (E.bind (nthRoots f)) j := by
  classical
  have ex : ∃ f > 0, ∃ φ ∈ S, HasDegree f φ := by
    have := S.quotient_finite_of_isOpen hS
    obtain ⟨φ, deg⟩ := 𝔓.exists_degree 1
    obtain ⟨f, pos, -, m⟩ := S.exists_pow_mem_of_index_ne_zero S.index_ne_zero_of_finite φ
    exact ⟨_, by omega, _, m, deg.pow f⟩
  obtain ⟨f, ⟨pos, φ, mem, deg⟩, least⟩ := Nat.findX ex
  refine ⟨f, pos, φ, deg, fun {t n E} keeps hE j j0 => ?_⟩
  rw [powers_roots pos]
  split_ifs with dvd
  · obtain ⟨m, rfl⟩ := dvd
    have := PrimeAbove.integral_mul_left (deg.pow m) 0 ((S : Set 𝔓.group).indicator (t (f * m)))
    rw [add_zero] at this
    rw [← this, Nat.mul_div_cancel_left _ pos, powers, ← hE.pow_eq m (Nat.pos_of_mul_pos_left j0),
      PrimeAbove.integral_congr (g := (S : Set 𝔓.group).indicator fun _ => t (f * m) (φ ^ m)), integral_indicator_const _ hS.measurableSet]
    · have : (f : ℂ) ≠ 0 := mod_cast pos.ne'
      rw [Complex.real_smul]; push_cast; field_simp
    intro ι d
    simp only [indicator_apply, SetLike.mem_coe, S.mul_mem_cancel_left (pow_mem mem m)]
    exact ite_congr rfl (fun k => keeps ι k d _ _ j0 (deg.pow m)) fun _ => rfl
  · rw [mul_zero]
    refine integral_eq_zero_of_ae ((𝔓.ae_degree j).mono fun ψ d => indicator_of_notMem (fun k => ?_) _)
    exact least (j % f) (Nat.mod_lt _ pos) ⟨Nat.emod_pos_of_not_dvd dvd, _, S.mul_mem (S.inv_mem (pow_mem mem (j / f))) k,
      (deg.pow _).inv_mul (by rwa [Nat.div_add_mod])⟩

theorem one_sub_mul_special {p : ℕ} (pos : 0 < p) (i j : ℕ) :
    (1 - (p : ℂ) ^ j) * special p i j = (((√p : ℝ) : ℂ) ^ i)⁻¹ ^ j - (((√p : ℝ) : ℂ) ^ (i + 2)) ^ j := by
  have ne : ((√p : ℝ) : ℂ) ≠ 0 := mod_cast by positivity
  have sq : (p : ℂ) = ((√p : ℝ) : ℂ) ^ 2 := mod_cast (Real.sq_sqrt p.cast_nonneg).symm
  rw [special, ← mul_div_assoc, mul_neg_geom_sum, sq, inv_pow]
  field_simp; ring

variable (t) in
def primitive {ω : ℂ} (ne : ω ≠ 0) : ℝ := (coeff ne fun j => (1 - ((p : ℕ) : ℂ) ^ j) * ∫ φ, t j φ ∂𝔓.measure j).re

theorem eq_of_primitive_le [IsAlgClosed Ω] (h : IsTemperedCharacter t n) (h' : IsWeilFunction t')
    (eigen : ∀ j φ, ∃ E, HasEigenvalues t' n j φ E ∧ E.map flip = E)
    (le : ∀ (i : ℕ) (H : Subgroup Gal(Ω/ℚ)), IsOpen (H : Set Gal(Ω/ℚ)) → ∀ (ω : ℂ) (ne : ω ≠ 0), ‖ω‖ = 1 →
      primitive (fun j φ => t j φ * special p i j * fixedCount H φ.val) ne ≤
        primitive (fun j φ => t' j φ * special p i j * fixedCount H φ.val) ne)
    (pos : 0 < j) (deg : HasDegree j φ) : t j φ = t' j φ := by
  refine eq_of_means deg pos (h.smooth.and h'.smooth)
    (fun x => conj_eq h.1 pos deg x ▸ eventually_eq h.1 pos (deg.conj x))
    (fun x => conj_eq h' pos deg x ▸ eventually_eq h' pos (deg.conj x)) fun H hH deep => ?_
  let := @Fintype.ofFinite _ (H.quotient_finite_of_isOpen hH)
  have hq : 1 < √(p : ℕ) := Real.lt_sqrt_of_sq_lt (by simpa using p.2.one_lt)
  have q0 : ((√(p : ℕ) : ℝ) : ℂ) ≠ 0 := mod_cast (one_pos.trans hq).ne'
  choose f f0 ψ hψ mackey using fun x : _ ⧸ H => exists_generator (isOpen_fixer (𝔓 := 𝔓) hH x)
  choose E hE symm int using fun x => h.eigenvalues (f0 x) (hψ x)
  choose E' hE' symm' using fun x => eigen (f x) (ψ x)
  let c (x : _ ⧸ H) : ℝ := (𝔓.measure 0).real (decompositionSubgroupAt 𝔓 x) / f x
  have mean {t : ℕ → 𝔓.group → ℂ} {E : _ ⧸ H → Multiset ℂ} (h : IsWeilFunction t) (keeps : ∀ x : _ ⧸ H, ∀ ι ∈ decompositionSubgroupAt 𝔓 x, Keeps t ι)
      (hE : ∀ x, HasEigenvalues t n (f x) (ψ x) (E x)) j (pos : 0 < j) :
      ∫ φ, t j φ * fixedCount H φ.val ∂𝔓.measure j = ∑ x, c x * powers ((E x).bind (nthRoots (f x))) j := by
    simp only [mul_fixedCount]
    rw [integral_finset_sum _ fun x _ => (integrable h pos).indicator (isOpen_fixer hH x).measurableSet]
    exact Finset.sum_congr rfl fun x _ => mackey x (keeps x) (hE x) j pos
  have a := mean h.1 (fun x ι m d => (deep x ι m d).1 d) hE
  have b := mean h' (fun x ι m d => (deep x ι m d).2 d) hE'
  rw [a j pos, b j pos]
  refine sum_eq_of_le (fun x => by positivity) hq (fun x => by rw [card_roots (f0 x), card_roots (f0 x), (hE x).1, (hE' x).1])
    (fun x => flip_roots (f0 x) (symm x)) (fun x => flip_roots (f0 x) (symm' x)) (fun x γ m => ?_) (fun i ω one => ?_) j
  · obtain ⟨β, m, root⟩ := Multiset.mem_bind.1 m
    refine (int x β m).imp fun k e => (pow_left_inj₀ (norm_nonneg _) (by positivity) (f0 x).ne').1 ?_
    rw [← norm_pow, (Polynomial.mem_nthRoots (f0 x)).1 root, e, ← zpow_natCast, zpow_comm, zpow_natCast]
  have ne : ω ≠ 0 := norm_ne_zero_iff.1 (one.trans_ne one_ne_zero)
  have value {t : ℕ → 𝔓.group → ℂ} {R : _ ⧸ H → Multiset ℂ}
      (e : ∀ j, 0 < j → ∫ φ, t j φ * fixedCount H φ.val ∂𝔓.measure j = ∑ x, c x * powers (R x) j) :
      primitive (fun j φ => t j φ * special p i j * fixedCount H φ.val) ne =
        mass c R (ω * (√(p : ℕ) : ℝ) ^ i) - mass c R (ω / (√(p : ℕ) : ℝ) ^ (i + 2)) := by
    refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
    rw [Complex.ofReal_sub, ← div_inv_eq_mul ω, ← coeff_mul_sum ne (inv_ne_zero (pow_ne_zero _ q0)), ← coeff_mul_sum ne (pow_ne_zero _ q0), ← map_sub]
    refine coeff_congr ne fun j pos => ?_
    simp only [mul_right_comm _ (special ..), integral_mul_const, e j pos, Pi.sub_apply]
    rw [← sub_mul, ← one_sub_mul_special p.2.pos]; ring
  rw [← value a, ← value b]
  exact le i H hH ω ne one

end FontaineMazurTheory.Local.Parameters.Count
