import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open PadicHodge

namespace SemistableCompatibility.WeilGroupFrobeniusDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_near {K : Type} [NormedField K] [IsUltrametricDist K] {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ < 1) (k : ℕ) :
    ‖u ^ k - v ^ k‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u ^ (k + 1) - v ^ (k + 1) = u ^ k * (u - v) + (u ^ k - v ^ k) * v by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans_lt h
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ih

theorem pth_near {u v : Qp p} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u ^ p - v ^ p‖ < 1) : ‖u - v‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  let f := algebraMap (Qp p) ℂ_[p]
  have nf : ∀ x, ‖f x‖ = ‖x‖ := fun x => by rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]
  let U : PadicComplexIntegers₃ p := ⟨f u, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [nf])⟩
  let V : PadicComplexIntegers₃ p := ⟨f v, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [nf])⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp V (U - V)
  have e := congrArg (fun z : PadicComplexIntegers₃ p => (z : ℂ_[p])) hr
  rw [add_sub_cancel] at e
  push_cast at e
  have sub_le : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have hr1 : ‖(r : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 r.2
  have hv1 : ‖(V : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 V.2
  have hw1 : ‖(U : ℂ_[p]) - V‖ ≤ 1 := by
    rw [← map_sub]; rw [nf]
    have := IsUltrametricDist.norm_add_le_max u (-v)
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le hu hv)
  have hpn : ‖((p : ℕ) : ℂ_[p])‖ < 1 := by
    have := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
    push_cast at this
    rw [this]; exact Padic.norm_p_lt_one
  have k : ((U : ℂ_[p]) - V) ^ p = ((U : ℂ_[p]) ^ p - (V : ℂ_[p]) ^ p) - p * V * (U - V) * r := by
    linear_combination (-1 : ℂ_[p]) * e
  have k2 : ‖((U : ℂ_[p]) - V) ^ p‖ < 1 := by
    rw [k]
    refine (sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [show (U : ℂ_[p]) ^ p - (V : ℂ_[p]) ^ p = f (u ^ p - v ^ p) by simp [U, V, f], nf]; exact h
    · rw [norm_mul, norm_mul, norm_mul]
      calc _ ≤ ‖((p : ℕ) : ℂ_[p])‖ * 1 * 1 * 1 := by gcongr
        _ < 1 := by simpa using hpn
  rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero] at k2
  rwa [show (U : ℂ_[p]) - V = f (u - v) by simp [U, V, f], nf] at k2

theorem deg_up {g : Γ p} {a b : ℕ} (h : Deg g a b) : Deg g (a + 1) (b + 1) := fun x hx => by
  have := pow_near (u := g x ^ p ^ b) (v := x ^ p ^ a) (by rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hx)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) (h x hx) p
  rwa [← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ] at this

theorem deg_down {g : Γ p} {a b : ℕ} (h : Deg g (a + 1) (b + 1)) : Deg g a b := fun x hx => by
  refine pth_near (by rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hx)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) ?_
  have := h x hx
  rwa [pow_succ, pow_succ, pow_mul, pow_mul] at this

theorem deg_inv {g : Γ p} {a b : ℕ} (h : Deg g a b) : Deg g⁻¹ b a := fun x hx => by
  have := h (g⁻¹ x) (by rwa [norm_gal])
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, norm_sub_rev] at this
  exact this

theorem deg_one : Deg (1 : Γ p) 0 0 := fun x _ => by simp

theorem deg_mul {g h : Γ p} {a b a' b' : ℕ} (hg : Deg g a b) (hh : Deg h a' b') :
    Deg (g * h) (a + a') (b + b') := fun x hx => by
  rw [AlgEquiv.mul_apply]
  have hy : ‖h x‖ ≤ 1 := by rwa [norm_gal]
  have n1 := pow_near (u := g (h x) ^ p ^ b) (v := h x ^ p ^ a)
    (by rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hy)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) (hg (h x) hy) (p ^ b')
  have n2 := pow_near (u := h x ^ p ^ b') (v := x ^ p ^ a')
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) (hh x hx) (p ^ a)
  have e : g (h x) ^ p ^ (b + b') - x ^ p ^ (a + a') =
      ((g (h x) ^ p ^ b) ^ p ^ b' - (h x ^ p ^ a) ^ p ^ b') + ((h x ^ p ^ b') ^ p ^ a - (x ^ p ^ a') ^ p ^ a) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm (p ^ b') (p ^ a),
      mul_comm (p ^ a') (p ^ a), ← pow_add]
    ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n1 n2)

theorem deg_norm {g : Γ p} {a b : ℕ} (h : Deg g a b) : ∃ k, Deg g k 0 ∨ Deg g 0 k := by
  induction a generalizing b with
  | zero => exact ⟨b, .inr h⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨a + 1, .inl h⟩
    | succ b => exact ih (deg_down h)

end
end SemistableCompatibility.WeilGroupFrobeniusDegree
end
section

open Ideal
open PadicHodge PadicHodge.Z

namespace SemistableCompatibility
noncomputable section
namespace PPowerRootsOfUnity
variable {p : ℕ} [Fact p.Prime]

theorem pPowRoot_add_pow (k m : ℕ) (x : Fl p) : rt (k + m) x ^ p ^ m = rt k x := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', pow_mul, tiltRoot_succ_pow, ih]

def zk (k : ℕ) : PadicComplexIntegers₃ p := (rt k (ep p ^ p)).untilt
theorem primitiveRoot_zk_pow (k : ℕ) : zk (p := p) k ^ p ^ k = 1 := by
  rw [zk, ← map_pow, tiltRoot_pow₂]; exact untilt_epsilonRoot_pow_eq_one_and_ne_one.1
theorem primitiveRoot_zk_succ (k : ℕ) : zk (p := p) (k + 1) ^ p = zk k := by
  rw [zk, ← map_pow, tiltRoot_succ_pow]; rfl
theorem isPrimitiveRoot_zk (k : ℕ) : IsPrimitiveRoot (zk (p := p) k) (p ^ k) := by
  have hp := (Fact.out : p.Prime)
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  cases k with
  | zero => simpa using primitiveRoot_zk_pow (p := p) 0
  | succ k =>
    refine orderOf_eq_prime_pow (p := p) ?_ (primitiveRoot_zk_pow _)
    have h2 : rt 1 (ep p ^ p) = ep p := by simpa using tiltRoot_apply_pow (p := p) 1 (ep p)
    have : rt (k + 1) (ep p ^ p) ^ p ^ k = ep p := by
      rw [add_comm, pPowRoot_add_pow, h2]
    rw [zk, ← map_pow, this]
    exact untilt_epsilonRoot_pow_eq_one_and_ne_one.2

theorem p_pow_dvd_sub_natCast_iff_toZModPow {k : ℕ} {a : ℤ_[p]} {n : ℕ} : (p : ℤ_[p]) ^ k ∣ a - n ↔
    PadicInt.toZModPow k a = (n : ZMod (p ^ k)) := by
  rw [← mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]

theorem aux_indexed_eq {k i j : ℕ} : zk (p := p) k ^ i = zk k ^ j ↔ (i : ZMod (p ^ k)) = (j : ZMod (p ^ k)) := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h := isPrimitiveRoot_zk (p := p) k
  rw [(h.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← h.eq_orderOf, ZMod.natCast_eq_natCast_iff]

theorem ex_a (e : Fl p) (he : e.untilt = 1) :
    ∃ a : ℤ_[p], ∀ k, (rt k e).untilt = zk k ^ (PadicInt.toZModPow k a).val := by
  have hp := (Fact.out : p.Prime)
  have hz : ∀ k, NeZero (p ^ k) := fun k => ⟨(pow_pos hp.pos k).ne'⟩
  have hu : ∀ k, (rt k e).untilt ^ p ^ k = 1 := fun k => by rw [← map_pow, tiltRoot_pow₂, he]
  choose n _ hn using fun k => (isPrimitiveRoot_zk (p := p) k).eq_pow_of_pow_eq_one (hu k)
  have : IsPrecomplete (span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  obtain ⟨a, ha⟩ := prec_dvd (p : ℤ_[p]) (fun k => (n k : ℤ_[p])) fun k => by
    refine p_pow_dvd_sub_natCast_iff_toZModPow.2 ?_
    rw [map_natCast]
    refine aux_indexed_eq.1 ?_
    rw [hn k, ← primitiveRoot_zk_succ, ← pow_mul, mul_comm, pow_mul, hn (k + 1), ← map_pow, tiltRoot_succ_pow]
  refine ⟨a, fun k => ?_⟩
  rw [← hn k]
  refine aux_indexed_eq.2 ?_
  rw [ZMod.natCast_zmod_val]
  exact (p_pow_dvd_sub_natCast_iff_toZModPow.1 (ha k)).symm

def padicKummerCocycle (g : Γ p) : ℤ_[p] := (ex_a (kummerCocycle₃ g) (galois_pb_eq_kum_mul_and_untilt_kum g).2).choose
theorem untilt_root_kummer_eq_pow_kummerExponent (g : Γ p) (k : ℕ) :
    (rt k (kummerCocycle₃ g)).untilt = zk k ^ (PadicInt.toZModPow k (padicKummerCocycle g)).val :=
  (ex_a (kummerCocycle₃ g) (galois_pb_eq_kum_mul_and_untilt_kum g).2).choose_spec k
theorem log_teichmuller_kummer_eq_kummerExponent_mul_t (g : Γ p) :
    logT (kummerCocycle₃ g) = algebraMap (Ainf p) _ (algebraMap _ _ (padicKummerCocycle g)) * tC p :=
  logTeichmuller_eq_padicInt_mul_t _ fun k => by
    rw [untilt_root_kummer_eq_pow_kummerExponent, zk]
    exact (map_pow PreTilt.untilt _ _).symm.trans (congrArg _ (map_pow (rt k) _ _).symm)

def pk (k : ℕ) : PadicComplexIntegers₃ p := (rt k (pb p)).untilt
theorem rootOfP_ne_zero (k : ℕ) : pk (p := p) k ≠ 0 := fun h => by
  have : pk (p := p) k ^ p ^ k = p := by rw [pk, ← map_pow, tiltRoot_pow₂, untilt_pb_eq_p]
  rw [h, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne'] at this
  exact p_ne_zero (p := p) (by simpa using congrArg Subtype.val this.symm)
theorem p_pow_dvd_kummerExponent_of_fixes_root {g : Γ p} {k : ℕ} (h : σO g (pk k) = pk k) : (p : ℤ_[p]) ^ k ∣ padicKummerCocycle g := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1 : (rt k (kummerCocycle₃ g)).untilt = 1 := by
    have := congrArg (fun y => (rt k y).untilt) (galois_pb_eq_kum_mul_and_untilt_kum g).1
    simp only [rt_galois_comm, untilt_σF, map_mul] at this
    exact mul_right_cancel₀ (rootOfP_ne_zero k) ((h.symm.trans this).symm.trans (one_mul _).symm |>.trans rfl)
  rw [untilt_root_kummer_eq_pow_kummerExponent] at h1
  have h2 := (isPrimitiveRoot_zk (p := p) k).dvd_of_pow_eq_one _ h1
  have h3 := (ZMod.natCast_eq_zero_iff _ _).2 h2
  rw [ZMod.natCast_zmod_val] at h3
  have := p_pow_dvd_sub_natCast_iff_toZModPow (k := k) (a := padicKummerCocycle g) (n := 0)
  simpa [h3] using this
end PPowerRootsOfUnity
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z

namespace SemistableCompatibility
noncomputable section
namespace CyclotomicCharacterNontrivial
open PPowerRootsOfUnity
variable {p : ℕ} [Fact p.Prime]

theorem ex_U (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, σO g (pk k) = pk k := by
  have hp := (Fact.out : p.Prime)
  have hk : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
  have : NeZero (p ^ k) := ⟨hk⟩
  let ι : Qp p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qp p) (pow_pos hp.pos k)
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) k
  have hι : Function.Injective ι := ι.injective
  have h1 : ((pk (p := p) k : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ k = p := by
    have : pk (p := p) k ^ p ^ k = p := by rw [pk, ← map_pow, tiltRoot_pow₂, untilt_pb_eq_p]
    simpa using congrArg Subtype.val this
  have hy0 : ι y ≠ 0 := fun h => p_ne_zero (p := p) (by
    have := congrArg ι hy
    rw [map_pow, h, zero_pow hk, map_natCast] at this
    exact this.symm)
  have h2 : (((pk (p := p) k : PadicComplexIntegers₃ p) : ℂ_[p]) / ι y) ^ p ^ k = 1 := by
    rw [div_pow, h1, ← map_pow, hy, map_natCast, div_self p_ne_zero]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective hι).eq_pow_of_pow_eq_one h2
  have h3 : ((pk (p := p) k : PadicComplexIntegers₃ p) : ℂ_[p]) = ι (y * ζ ^ i) := by
    rw [map_mul, map_pow, hi, mul_div_cancel₀ _ hy0]
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {y * ζ ^ i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine ⟨(IntermediateField.adjoin ℚ_[p] {y * ζ ^ i}).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _, fun g hg => Subtype.ext ?_⟩
  have h4 : g (y * ζ ^ i) = y * ζ ^ i :=
    hg ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h5 : ((σO g (pk k) : PadicComplexIntegers₃ p) : ℂ_[p]) = σC g ((pk (p := p) k : PadicComplexIntegers₃ p) : ℂ_[p]) := rfl
  rw [h5, h3]
  exact (σC_coe g _).trans (congrArg ι h4)

theorem galois_apply_comm_of_Fb (g h : Γ p) {z : Fl p} (hz : IsFrobeniusPeriodic z) : σF g (σF h z) = σF h (σF g z) := by
  have hp := (Fact.out : p.Prime)
  by_cases z0 : z = 0
  · simp [z0]
  obtain ⟨n, hn, e⟩ := hz
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by have := pow_pos hp.pos n; omega⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := Nat.one_lt_pow hn.ne' hp.one_lt
    omega
  have : NeZero m := ⟨hm0⟩
  have hzm : z ^ m = 1 := mul_left_cancel₀ z0 (by rw [← pow_succ', ← hm, e, mul_one])
  obtain ⟨w, hw⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity m (Fl p))
  have key : ∀ y : Fl p, y ^ m = 1 → ∃ i : ℕ, y = ((w : (Fl p)ˣ) : Fl p) ^ i := fun y hy => by
    have hu : Units.ofPowEqOne y m hy hm0 ∈ rootsOfUnity m (Fl p) := by
      rw [mem_rootsOfUnity]; exact Units.ext (by simp)
    obtain ⟨i, hi⟩ := hw ⟨_, hu⟩
    exact ⟨i, by simpa using (congrArg (fun v : rootsOfUnity m (Fl p) => ((v : (Fl p)ˣ) : Fl p)) hi).symm⟩
  set W : Fl p := ((w : (Fl p)ˣ) : Fl p) with hW
  have hWm : W ^ m = 1 := by
    have := (mem_rootsOfUnity _ _).1 w.2
    simpa using congrArg Units.val this
  obtain ⟨a, ha⟩ := key (σF g W) (by rw [← map_pow, hWm, map_one])
  obtain ⟨b, hb⟩ := key (σF h W) (by rw [← map_pow, hWm, map_one])
  obtain ⟨c, rfl⟩ := key z hzm
  simp only [map_pow, ha, hb, ← pow_mul]
  rw [show a * (b * c) = b * (a * c) by ring]

theorem deg_comm (g h : Γ p) : Deg (g * h * g⁻¹ * h⁻¹) 0 0 := (deg_iff _).2 fun z hz => by
  simp only [σF_mul]
  rw [galois_apply_comm_of_Fb g h ((hz.σ _).σ _), ← σF_mul g, mul_inv_cancel, σF_one, ← σF_mul h, mul_inv_cancel, σF_one]

theorem geom_dvd (x : ℤ_[p]) (r : ℕ) : x - 1 ∣ (∑ i ∈ Finset.range r, x ^ i) - r := by
  have : (∑ i ∈ Finset.range r, x ^ i) - r = ∑ i ∈ Finset.range r, (x ^ i - 1) := by simp
  rw [this]
  exact Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one x i

theorem not_p_one : ¬ (p : ℤ_[p]) ∣ 1 := fun h => by
  have := (PadicInt.pow_p_dvd_int_iff 1 (1 : ℤ)).1 (by simpa using h)
  have h1 := Int.le_of_dvd one_pos (by simpa using this)
  have := (Fact.out : p.Prime).one_lt
  simp at h1
  omega

theorem tors_p {x : ℤ_[p]} (hx : x ≠ 1) (h2 : (p : ℤ_[p]) ^ 2 ∣ x - 1) : x ^ p ≠ 1 := fun e => by
  have hp := (Fact.out : p.Prime)
  have h0 : (x - 1) * ∑ i ∈ Finset.range p, x ^ i = 0 := by rw [mul_geom_sum, e, sub_self]
  have h1 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hx)
  obtain ⟨c, hc⟩ := geom_dvd x p
  obtain ⟨d, hd⟩ := h2
  rw [h1, hd] at hc
  have pne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine not_p_one (p := p) ⟨-(d * c), mul_left_cancel₀ pne ?_⟩
  linear_combination -hc

theorem tors (M : ℕ) (hM : 0 < M) (x : ℤ_[p]) (hx : x ≠ 1) (h2 : (p : ℤ_[p]) ^ 2 ∣ x - 1) : x ^ M ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  induction M using Nat.strong_induction_on generalizing x with
  | _ M ih =>
  by_cases hd : p ∣ M
  · obtain ⟨M', rfl⟩ := hd
    have h0 : 0 < M' := Nat.pos_of_mul_pos_left hM |> fun h => by
      rcases Nat.eq_zero_or_pos M' with r | r
      · simp [r] at hM
      · exact r
    rw [pow_mul]
    exact ih M' (by nlinarith [hp.two_le]) h0 _ (tors_p hx h2) (h2.trans (sub_one_dvd_pow_sub_one x p))
  · intro e
    have h0 : (x - 1) * ∑ i ∈ Finset.range M, x ^ i = 0 := by rw [mul_geom_sum, e, sub_self]
    have h1 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hx)
    have h3 := geom_dvd x M
    rw [h1, zero_sub, dvd_neg] at h3
    have h4 : (p : ℤ_[p]) ∣ (M : ℤ_[p]) := ((dvd_pow_self _ two_ne_zero).trans h2).trans h3
    have := (PadicInt.pow_p_dvd_int_iff 1 (M : ℤ)).1 (by simpa using h4)
    exact hd (by simpa using Int.natCast_dvd_natCast.1 (by simpa using this))

theorem ex_chi {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ h ∈ U, chi h ≠ 1 := by
  obtain ⟨g, h1, h2⟩ := exists_chi_ne (p := p) 1
  have : Finite (Γ p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  obtain ⟨n, h0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) g
  refine ⟨_, hn, ?_⟩
  rw [chi_pow]
  refine tors n h0 _ h1 ?_
  rw [← mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact h2
end CyclotomicCharacterNontrivial
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.SemiInvariantPeriodPolynomials
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem g_taylor (g : Γ p) (f : SemistablePeriodRing₂ p A) :
    galoisActionPolynomial A g f = taylor (logKummerCocycle A g) (f.map (gB A g)) := by
  have : galoisActionPolynomial A g = (taylorAlgHom (logKummerCocycle A g)).toRingHom.comp (mapRingHom (gB A g)) :=
    Polynomial.ringHom_ext (fun b => by simp [gSp_C]) (by simp [gSp_X])
  rw [this]; rfl

theorem g_coeff (g : Γ p) (f : SemistablePeriodRing₂ p A) (i : ℕ) (hi : f.natDegree ≤ i + 1) :
    (galoisActionPolynomial A g f).coeff i = gB A g (f.coeff i) + (i + 1) * gB A g (f.coeff (i + 1)) * logKummerCocycle A g := by
  rw [g_taylor, taylor_coeff, eval_eq_sum_range' (n := 2) (by
      have := natDegree_hasseDeriv_le (f.map (gB A g)) i
      have := natDegree_map_le (p := f) (f := gB A g)
      omega)]
  simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm]

variable {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
def Phi (c : Fin d → B0 p) : BmaxPlusWithCoefficients p A := ∑ k, aB A (e k) * periodRingBaseChange₂ A (c k)
theorem Phi_g (g : Γ p) (c : Fin d → B0 p) : gB A g (Phi e c) = Phi e fun k => gB _ g (c k) := by
  simp only [Phi, map_sum, map_mul, RingHom.comp_apply, σ_a, coeffMap_galois_comm]
theorem Phi_lin (c c' : Fin d → B0 p) (z : B0 p) :
    Phi e (fun k => c k + z * c' k) = Phi e c + periodRingBaseChange₂ A z * Phi e c' := by
  simp only [Phi, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Phi_mul (c : Fin d → B0 p) (z : B0 p) : Phi e (fun k => z * c k) = periodRingBaseChange₂ A z * Phi e c := by
  simp only [Phi, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem top (hC : T.LogCocycleLaws p) (hF : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (dd : ℕ) (f : SemistablePeriodRing₂ p A)
    (h : ∀ g ∈ K.fixingSubgroup, galoisActionPolynomial A g f = C (W.zB p A (chi g)) ^ dd * f) : f.natDegree = 0 := by
  have hI := BreuilKisin.iv' p A K hF inferInstance
  by_contra h0
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have k : ∀ g ∈ K.fixingSubgroup, ∀ i, D ≤ i → W.zB p A (chi g) ^ dd * f.coeff i =
      gB A g (f.coeff i) + (i + 1) * gB A g (f.coeff (i + 1)) * logKummerCocycle A g := fun g hg i hi => by
    rw [← g_coeff g f i (by omega), h g hg, ← C_pow, coeff_C_mul]
  have k1 : ∀ g ∈ K.fixingSubgroup, gB A g (f.coeff (D + 1)) = W.zB p A (chi g) ^ dd * f.coeff (D + 1) :=
    fun g hg => by
      have := k g hg (D + 1) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (p := f) (n := D + 1 + 1) (by omega)] at this
      simpa using this.symm
  obtain ⟨b1, hb1, e1⟩ := hI.B dd _ k1
  have fix1 := (hI.fix b1 hb1).2.2
  have := hF.1; have := hF.2
  have bij := ((BreuilKisin.fn p A hF).2 _ (Module.finBasis ℤ_[p] A)).B
  obtain ⟨y, hy⟩ := bij.2 (f.coeff D)
  obtain ⟨β, hβ⟩ := bij.2 b1
  change Phi _ y = _ at hy
  change Phi _ β = _ at hβ
  have hc := fun g => hC.map ℤ_[p] A (Algebra.ofId ℤ_[p] A) g
  have kc : ∀ g ∈ K.fixingSubgroup, ∀ i, gB ℤ_[p] g (y i) + ((D + 1 : ℕ) * (zB p ℤ_[p] (chi g) ^ dd * tB p ℤ_[p] ^ dd *
      logKummerCocycle ℤ_[p] g)) * β i = zB p ℤ_[p] (chi g) ^ dd * y i := fun g hg => congrFun (bij.1 (by
    change Phi _ _ = Phi _ _
    rw [Phi_lin _ (fun i => gB ℤ_[p] g (y i)) β, Phi_mul, ← Phi_g, hy, hβ]
    simp only [map_mul, map_pow, map_natCast, baseChange_padicInt_scalar, coeffMap_period_t, hc]
    rw [k g hg D le_rfl, e1, map_mul, galois_t_pow, fix1 g hg]
    push_cast; ring))
  have kβ : ∀ g ∈ K.fixingSubgroup, ∀ i, gB ℤ_[p] g (β i) = β i := fun g hg => congrFun (bij.1 (by
    change Phi _ _ = Phi _ _
    rw [← Phi_g, hβ, fix1 g hg])) 
  have kz : ∀ i, β i = 0 := fun i => by
    obtain ⟨u, hu⟩ := (tT_unit (p := p) (A := ℤ_[p])).pow dd
    have hinv : (↑u⁻¹ : BmaxInvertT p ℤ_[p]) * bT p ℤ_[p] (tB p ℤ_[p]) ^ dd = 1 := by rw [← hu, Units.inv_mul]
    have hn := eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer (K_open K) (b := bT p ℤ_[p] ((D + 1 : ℕ) * β i)) (b' := bT p ℤ_[p] (y i) * ↑u⁻¹)
      (fun g hg => by rw [σT_b, map_mul, map_natCast, kβ g hg]) fun g hg => ?_
    · have h3 := congrArg ιp (bT_injective coef_padicInt₂ (hn.trans (map_zero _).symm))
      rw [map_mul, map_natCast, map_zero] at h3
      exact ιp_inj (((nat_unit (p := p) (n := D + 1) (by omega)).mul_right_eq_zero.1 h3).trans (map_zero _).symm)
    · have e2 : σT ℤ_[p] g (↑u : BmaxInvertT p ℤ_[p]) = bT p ℤ_[p] (zB p ℤ_[p] (chi g) ^ dd) * ↑u := by
        rw [hu, map_pow, σT_b, W.σ_t, map_mul, mul_pow, map_pow]
      have hv : IsUnit (bT p ℤ_[p] (zB p ℤ_[p] (chi g) ^ dd) * ↑u) :=
        (((chi_unit g).pow dd).map (bT p ℤ_[p])).mul u.isUnit
      refine hv.mul_right_cancel ?_
      have e3 : σT ℤ_[p] g (bT p ℤ_[p] (y i) * ↑u⁻¹) * (bT p ℤ_[p] (zB p ℤ_[p] (chi g) ^ dd) * ↑u) =
          bT p ℤ_[p] (gB ℤ_[p] g (y i)) := by
        rw [← e2, ← map_mul, mul_assoc, Units.inv_mul, mul_one, σT_b]
      have kc' := congrArg (bT p ℤ_[p]) (kc g hg i)
      rw [add_mul, e3, hu]
      simp only [map_add, map_mul, map_pow, map_natCast] at kc' ⊢
      change _ + _ * bT p ℤ_[p] (logKummerCocycle ℤ_[p] g) * _ = _
      linear_combination kc' - (bT p ℤ_[p] (zB p ℤ_[p] (chi g)) ^ dd * bT p ℤ_[p] (y i)) * hinv
  have hb : b1 = 0 := by rw [← hβ, show β = 0 from funext kz]; simp [Phi]
  have : f.leadingCoeff = 0 := by rw [leadingCoeff, hD, Nat.succ_eq_add_one, e1, hb, mul_zero]
  exact h0 (by rw [leadingCoeff_eq_zero.1 this, natDegree_zero])

theorem inv (hC : T.LogCocycleLaws p) (hF : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (dd : ℕ) (f : SemistablePeriodRing₂ p A)
    (h : ∀ g ∈ K.fixingSubgroup, galoisActionPolynomial A g f = C (W.zB p A (chi g)) ^ dd * f) :
    ∃ b' ∈ K0 A K, f = C (tB p A ^ dd * b') := by
  have e0 := eq_C_of_natDegree_eq_zero (top hC hF dd f h)
  obtain ⟨b', h1, h2⟩ := (BreuilKisin.iv' p A K hF inferInstance).B dd (f.coeff 0) fun g hg => by
    have := h g hg
    rw [e0, gSp_C, ← C_pow, ← C_mul] at this
    exact C_injective this
  exact ⟨b', h1, by rw [e0, h2]⟩
end
end SemistableCompatibility.SemiInvariantPeriodPolynomials
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.SemiInvariantPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem g_f (hC : T.LogCocycleLaws p) (g : Γ p) (f : SemistablePeriodRing₂ p A) : galoisActionPolynomial A g (fSp p A f) = fSp p A (galoisActionPolynomial A g f) := by
  have : (galoisActionPolynomial A g).comp (fSp p A) = (fSp p A).comp (galoisActionPolynomial A g) := Polynomial.ringHom_ext
    (fun b => by simp [gSp_C, fSp_C, σB_φB]) (by simp [gSp_X, fSp_X, fSp_C, hC.phi]; ring)
  exact RingHom.congr_fun this f
theorem g_a (g : Γ p) (a : A) : galoisActionPolynomial A g (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a := (gSp_C g _).trans (congrArg C (W.σ_a g a))
theorem f_a (a : A) : fSp p A (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a := (fSp_C _).trans (congrArg C (frobenius_coefficient a))
theorem g_t (g : Γ p) (c : ℕ) : galoisActionPolynomial A g (tSp p A ^ c) = C (W.zB p A (chi g)) ^ c * tSp p A ^ c := by
  rw [map_pow, gSp_C, W.σ_t, map_mul, mul_pow]
theorem C_mem_nonZeroDivisors_of_mem₂ {B : Type} [CommRing B] {t : B} (ht : t ∈ nonZeroDivisors B) :
    (C t : B[X]) ∈ nonZeroDivisors B[X] := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
  ext k
  have := congrArg (fun f => coeff f k) hx
  simp only [coeff_mul_C, coeff_zero] at this
  simpa using mem_nonZeroDivisors_iff_right.1 ht _ this
theorem t_pow_mem_nonZeroDivisors₄ (hA : Coef p A) (c : ℕ) : tSp p A ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A) :=
  pow_mem (C_mem_nonZeroDivisors_of_mem₂ (PadicHodge.max A hA).t_nzd) c
theorem p_unit : IsUnit (p : SemistablePeriodRing₂ p A) := by simpa using (PadicHodge.isUnit_p_bmaxPlusWithCoefficients (A := A)).map (C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A)

variable {n d : ℕ}
theorem d_mulC (X' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) (R : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) :
    (X' * R.map C).map derivative = X'.map derivative * R.map C := by
  ext i j; simp [Matrix.mul_apply, derivative_mul]
theorem map_derivative_C_mul (R : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (X' : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) :
    (R.map C * X').map derivative = R.map C * X'.map derivative := by
  ext i j; simp [Matrix.mul_apply, derivative_mul]
theorem C_inj {R R' : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)} (h : R.map C = R'.map C) : R = R' :=
  Matrix.map_injective C_injective h

theorem semi_mat (hC : T.LogCocycleLaws p) (hF : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {c : ℕ}
    (M : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A))
    (h : ∀ g ∈ K.fixingSubgroup, M.map (galoisActionPolynomial A g) = (C (W.zB p A (chi g)) ^ c * 1) • M) :
    ∃ m : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A), (∀ i j, m i j ∈ K0 A K) ∧ M = tSp p A ^ c • m.map C := by
  have : ∀ i j, ∃ b' ∈ K0 A K, M i j = C (tB p A ^ c * b') := fun i j =>
    SemiInvariantPeriodPolynomials.inv hC hF c (M i j) fun g hg => by simpa using congrFun (congrFun (h g hg) i) j
  choose m h1 h2 using this
  exact ⟨Matrix.of m, h1, Matrix.ext fun i j => by simp [h2, map_mul, map_pow]⟩

theorem per (hC : T.LogCocycleLaws p) (hF : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {c : ℕ}
    {ρ : Γ p → GL (Fin n) A} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)}
    (h1 : HasInvariantPeriodColumns K.fixingSubgroup ρ P) (h : P * Q = tSp p A ^ c • (1 : Matrix (Fin n) (Fin n) _)) :
    ∃ a0 b0 n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), (∀ i j, a0 i j ∈ K0 A K ∧ b0 i j ∈ K0 A K ∧ n0 i j ∈ K0 A K) ∧
      P.map (fSp p A) = P * a0.map C ∧ a0 * b0 = (p : BmaxPlusWithCoefficients p A) ^ c • (1 : Matrix (Fin n) (Fin n) _) ∧
      P.map derivative = P * n0.map C := by
  have hA := (BreuilKisin.fn p A hF).1
  have ht := t_pow_mem_nonZeroDivisors₄ hA c
  have hf : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map (fSp p A)).map (galoisActionPolynomial A g) =
      P.map (fSp p A) := fun g hg => by
    have hρf : ((ρ g).val.map (coeffToPolynomialPeriods p A)).map (fSp p A) = (ρ g).val.map (coeffToPolynomialPeriods p A) :=
      Matrix.ext fun i j => f_a _
    have hgf : (P.map (fSp p A)).map (galoisActionPolynomial A g) = (P.map (galoisActionPolynomial A g)).map (fSp p A) :=
      Matrix.ext fun i j => g_f hC g _
    rw [hgf, ← hρf, ← Matrix.map_mul, h1 g hg]
  have hd : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map derivative).map (galoisActionPolynomial A g) =
      P.map derivative := fun g hg => by
    have hρC : (ρ g).val.map (coeffToPolynomialPeriods p A) = ((ρ g).val.map (aB A)).map C := rfl
    have hgd : (P.map derivative).map (galoisActionPolynomial A g) = (P.map (galoisActionPolynomial A g)).map derivative :=
      Matrix.ext fun i j => (derivative_gSp g _).symm
    rw [hgd, hρC, ← map_derivative_C_mul, ← hρC, h1 g hg]
  obtain ⟨a0, ha0, eA⟩ := semi_mat hC hF (Q * P.map (fSp p A)) fun g hg =>
    GaloisInvariantsOfPeriods.quot_semi ht (galoisActionPolynomial A g) h (g_t g c) (h1 g hg) (by rw [one_smul]; exact hf g hg)
  obtain ⟨n0, hn0, eN⟩ := semi_mat hC hF (Q * P.map derivative) fun g hg =>
    GaloisInvariantsOfPeriods.quot_semi ht (galoisActionPolynomial A g) h (g_t g c) (h1 g hg) (by rw [one_smul]; exact hd g hg)
  have fA : P.map (fSp p A) = P * a0.map C := GaloisInvariantsOfPeriods.smul_cancel ht (by
    rw [← Matrix.mul_smul, ← eA, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul])
  have fN : P.map derivative = P * n0.map C := GaloisInvariantsOfPeriods.smul_cancel ht (by
    rw [← Matrix.mul_smul, ← eN, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul])
  have htt : ((p : SemistablePeriodRing₂ p A) * tSp p A) ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A) :=
    pow_mem (mul_mem p_unit.mem_nonZeroDivisors (C_mem_nonZeroDivisors_of_mem₂ (PadicHodge.max A hA).t_nzd)) c
  have h' : P.map (fSp p A) * Q.map (fSp p A) = ((p : SemistablePeriodRing₂ p A) * tSp p A) ^ c • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      map_pow, fSp_C, t_phi, map_mul, map_natCast]
  obtain ⟨b0, hb0, eB⟩ := semi_mat hC hF (Q.map (fSp p A) * P) fun g hg =>
    GaloisInvariantsOfPeriods.quot_semi htt (galoisActionPolynomial A g) h' (u := C (W.zB p A (chi g)) ^ c) (by rw [map_pow, map_mul, map_natCast, gSp_C, W.σ_t, map_mul]; ring)
      (hf g hg) (by rw [one_smul]; exact h1 g hg)
  have e1 : tSp p A ^ c • (P * (a0 * b0).map C) = tSp p A ^ c • (P * ((p : BmaxPlusWithCoefficients p A) ^ c •
      (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C) := by
    have e2 := congrArg (P.map (fSp p A) * ·) eB
    change P.map (fSp p A) * (Q.map (fSp p A) * P) = P.map (fSp p A) * (tSp p A ^ c • b0.map C) at e2
    rw [← Matrix.mul_assoc, h', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, fA] at e2
    have e3 : ((p : BmaxPlusWithCoefficients p A) ^ c • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C = (p : SemistablePeriodRing₂ p A) ^ c • 1 := by
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← e2, e3, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_pow, mul_comm]
  refine ⟨a0, b0, n0, fun i j => ⟨ha0 i j, hb0 i j, hn0 i j⟩, fA, C_inj (GaloisInvariantsOfPeriods.left_cancel ht h
    (GaloisInvariantsOfPeriods.smul_cancel ht e1)), fN⟩
end
end SemistableCompatibility.SemiInvariantPeriodMatrix
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods BreuilKisin.CoefficientPeriodRings Polynomial Matrix

namespace SemistableCompatibility.DualPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem g_C (g : Γ p) (b : BmaxPlusWithCoefficients p A) : galoisActionPolynomial A g (C b) = C (gB A g b) := by simp [galoisActionPolynomial]
theorem g_X (g : Γ p) : galoisActionPolynomial A g X = X + C (logKummerCocycle A g) := by simp [galoisActionPolynomial]
theorem g_a (g : Γ p) (a : A) : galoisActionPolynomial A g (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a :=
  (g_C g _).trans (congrArg C (W.σ_a g a))
theorem f_C (b : BmaxPlusWithCoefficients p A) : fSp p A (C b) = C (fB A b) := by simp [fSp]
theorem f_X : fSp p A X = (p : SemistablePeriodRing₂ p A) * X := by simp [fSp]
theorem polynomial_C_mem_nonZeroDivisors {B : Type} [CommRing B] {t : B} (ht : t ∈ nonZeroDivisors B) :
    (C t : B[X]) ∈ nonZeroDivisors B[X] := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
  ext k
  have := congrArg (fun f => coeff f k) hx
  simp only [coeff_mul_C, coeff_zero] at this
  simpa using mem_nonZeroDivisors_iff_right.1 ht _ this
theorem tSp_pow_mem_nonZeroDivisors₂ (hA : Coef p A) (d : ℕ) : tSp p A ^ d ∈ nonZeroDivisors (SemistablePeriodRing₂ p A) :=
  pow_mem (polynomial_C_mem_nonZeroDivisors (PadicHodge.max A hA).t_nzd) d
theorem g_t (g : Γ p) : galoisActionPolynomial A g (tSp p A) = C (W.zB p A (chi g)) * tSp p A := by
  rw [g_C, W.σ_t, map_mul]
theorem smul_dualTwist_eq_transpose_inv {n : ℕ} (h : ℕ) (ρ : Γ p → GL (Fin n) A) (g : Γ p) :
    C (W.zB p A (chi g)) ^ h • (dualCyclotomicTwist h ρ g).val.map (coeffToPolynomialPeriods p A) = ((ρ g)⁻¹.val.map (coeffToPolynomialPeriods p A))ᵀ := by
  refine Matrix.ext fun i j => ?_
  have e := congrArg C (congrFun (congrFun (zB_chi_pow_smul_dtw_val_map (A := A) h ρ g) i) j)
  simpa [Matrix.smul_apply, map_mul, map_pow] using e

theorem z_unit (g : Γ p) (h : ℕ) : IsUnit (C (W.zB p A (chi g)) ^ h : SemistablePeriodRing₂ p A) :=
  (((show IsUnit (chi g) from Units.isUnit _).map (W.zB p A)).map C).pow h

theorem dual (hA : Coef p A) {n h : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
    (e : IsSemistableBoundedWeights H ρ h) : IsSemistableBoundedWeights H (dualCyclotomicTwist h ρ) h := by
  obtain ⟨P, Q, h1, h2⟩ := e
  have ht := tSp_pow_mem_nonZeroDivisors₂ hA h
  refine ⟨Qᵀ, Pᵀ, fun g hg => ?_, by rw [← transpose_mul, h2]; simp⟩
  obtain ⟨c', hc⟩ := (z_unit (A := A) g h).exists_left_inv
  have e0 := dual_abs ht (galoisActionPolynomial A g) h2 (c := C (W.zB p A (chi g)) ^ h) (c' := c')
    (R := (ρ g).val.map (coeffToPolynomialPeriods p A)) (R' := (ρ g)⁻¹.val.map (coeffToPolynomialPeriods p A))
    (by rw [map_pow, g_t, mul_pow]) hc (W.map_inv_mul _ _) (h1 g hg)
  rw [← smul_dualTwist_eq_transpose_inv, smul_smul, hc, one_smul] at e0
  exact e0

theorem sq_main (hI : T.PeriodInvariants₂ p) : T.SqP p := by
  rintro A _ _ n h H ρ hA - ho ⟨d, P, Q, h1, h2⟩ ⟨d', P', Q', h1', h2'⟩
  obtain ⟨K, _, rfl⟩ := ex_K ho
  have hC := (BreuilKisin.fn p A hA).1
  have : ∀ i j, ∃ b ∈ K0 A K, (P'ᵀ * P) i j = C (tB p A ^ h * b) := fun i j =>
    hI.inv A K h _ hA inferInstance fun g hg => by
    have e0 := congrArg (C (W.zB p A (chi g)) ^ h • ·) (h1' g hg)
    simp only [← Matrix.smul_mul, smul_dualTwist_eq_transpose_inv] at e0
    have e1 := congrArg transpose e0
    simp only [transpose_mul, transpose_transpose, transpose_smul] at e1
    have e2 : (P'ᵀ * P).map (galoisActionPolynomial A g) = C (W.zB p A (chi g)) ^ h • (P'ᵀ * P) := by
      rw [← Matrix.smul_mul, ← e1, Matrix.map_mul, Matrix.mul_assoc, transpose_map]
      congr 1
      conv_rhs => rw [← h1 g hg, ← Matrix.mul_assoc, ← Matrix.map_mul]
      simp
    exact congrFun (congrFun e2 i) j
  choose G g1 g2 using this
  have ht := tSp_pow_mem_nonZeroDivisors₂ hC h
  let G' : Matrix (Fin d') (Fin d) (SemistablePeriodRing₂ p A) := of fun a b => C (G a b)
  have e : P'ᵀ * P = tSp p A ^ h • G' := Matrix.ext fun a b => by
    rw [g2]; simp [G', Matrix.smul_apply]
  let _ := ((C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A).comp (qA A)).toAlgebra
  let S : Subalgebra ℚ_[p] (SemistablePeriodRing₂ p A) :=
    { carrier := {b | ∀ g ∈ K.fixingSubgroup, galoisActionPolynomial A g b = b}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      algebraMap_mem' := fun a g _ => (g_C g _).trans (congrArg C (gB_qA_eq g a)) }
  have hS : ∀ x ∈ S, IsIntegral ℚ_[p] x := fun x hx => by
    obtain ⟨b, -, rfl⟩ := hI.inv A K 0 x hA inferInstance fun g hg => by simpa using hx g hg
    rw [pow_zero, one_mul]
    have hb : ∀ g ∈ K.fixingSubgroup, gB A g b = b := fun g hg => C_injective (by
      have := hx g hg
      rw [pow_zero, one_mul, g_C] at this
      exact this)
    obtain ⟨Pl, m1, m2⟩ := int_inv (BreuilKisin.fn p) hA ho hb
    refine ⟨Pl, m1, ?_⟩
    have := congrArg C m2
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨C', Cm, c1, c2⟩ := BreuilKisin.GaloisInvariantsOfPeriods.sq_abs S hS ht G'
    (fun a b g hg => (g_C g _).trans (congrArg C (galois_fixes_coefficientUnramifiedSubring (g1 a b) hg))) Q'ᵀ Q (BreuilKisin.CoefficientPeriodRings.smul_cancel ht (by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← transpose_mul, h2',
        Matrix.mul_assoc, h2]
      simp))
  refine ⟨P * Cm, C' * P'ᵀ, fun g hg => ?_, swap ht ?_⟩
  · have : Cm.map (galoisActionPolynomial A g) = Cm := Matrix.ext fun a b => c1 a b g hg
    rw [Matrix.map_mul, this, ← Matrix.mul_assoc, h1 g hg]
  · rw [← c2, Matrix.mul_assoc, ← Matrix.mul_assoc P'ᵀ, e, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
end
end SemistableCompatibility.DualPeriodMatrix
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.CoefficientPeriodRings Polynomial Matrix

namespace SemistableCompatibility.PeriodPolynomialRestriction
noncomputable section
open SemistableCompatibility.DualPeriodMatrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']

theorem x_C (x : A →ₐ[ℤ_[p]] A') (b : BmaxPlusWithCoefficients p A) : xSp x (C b) = C ((mx x).B b) := by simp [xSp]
theorem x_X (x : A →ₐ[ℤ_[p]] A') : xSp x (X : SemistablePeriodRing₂ p A) = X := by simp [xSp]
theorem x_a (x : A →ₐ[ℤ_[p]] A') (a : A) : xSp x (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A' (x a) := by
  refine (x_C x _).trans (congrArg C ?_)
  rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
theorem x_g (hc : T.LogCocycleLaws p) (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (f : SemistablePeriodRing₂ p A) :
    xSp x (galoisActionPolynomial A g f) = galoisActionPolynomial A' g (xSp x f) := by
  have : (xSp x).comp (galoisActionPolynomial A g) = (galoisActionPolynomial A' g).comp (xSp x) := Polynomial.ringHom_ext
    (fun b => by simp only [RingHom.comp_apply, g_C, x_C, coeffMap_galois_comm])
    (by simp only [RingHom.comp_apply, g_X, x_X, map_add, x_C, hc.map])
  exact congrArg (· f) this
theorem x_f (x : A →ₐ[ℤ_[p]] A') (f : SemistablePeriodRing₂ p A) : xSp x (fSp p A f) = fSp p A' (xSp x f) := by
  have : (xSp x).comp (fSp p A) = (fSp p A').comp (xSp x) := Polynomial.ringHom_ext
    (fun b => by simp only [RingHom.comp_apply, f_C, x_C, coeffMap_frobenius_comm])
    (by simp only [RingHom.comp_apply, f_X, x_X, map_mul, map_natCast])
  exact congrArg (· f) this
theorem x_d (x : A →ₐ[ℤ_[p]] A') (f : SemistablePeriodRing₂ p A) : xSp x (derivative f) = derivative (xSp x f) :=
  (derivative_map f _).symm

variable (A) in
abbrev oS : SemistablePeriodRing₂ p ℤ_[p] →+* SemistablePeriodRing₂ p A := xSp (Algebra.ofId ℤ_[p] A)
theorem oS_aSp (z : ℤ_[p]) : oS A (coeffToPolynomialPeriods p _ z) = coeffToPolynomialPeriods p A (algebraMap _ _ z) := x_a _ z

variable {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
def SemistableRingCoords : (Fin d → SemistablePeriodRing₂ p ℤ_[p]) →+ SemistablePeriodRing₂ p A where
  toFun b := ∑ k, coeffToPolynomialPeriods p A (e k) * oS A (b k)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
theorem FS_app (b) : SemistableRingCoords e b = ∑ k, coeffToPolynomialPeriods p A (e k) * oS A (b k) := rfl
theorem FS_mul (x b) : SemistableRingCoords e (fun i => x * b i) = oS A x * SemistableRingCoords e b := by
  simp only [FS_app, map_mul, Finset.mul_sum, mul_left_comm]
theorem FS_coeff (b m) : (SemistableRingCoords e b).coeff m = PeriodRingCoordinateMap e fun k => (b k).coeff m := by
  simp [FS_app, FB_eq_sum, coeff_C_mul, coeff_map]
theorem FS_bij : Function.Bijective (SemistableRingCoords (p := p) e) := by
  refine ⟨fun a b h => funext fun k => Polynomial.ext fun m => ?_, fun y => ?_⟩
  · have := congrArg (fun f => coeff f m) h
    simp only [FS_coeff] at this
    exact congrFun ((bijective_FB e).1 this) k
  · induction y using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, map_add _ _ _⟩
    | monomial m b =>
      obtain ⟨c, rfl⟩ := (bijective_FB e).2 b
      refine ⟨fun k => monomial m (c k), Polynomial.ext fun l => ?_⟩
      rw [FS_coeff, coeff_monomial]
      split_ifs with h
      · simp [h]
      · simp [coeff_monomial, h, map_zero (PeriodRingCoordinateMap e), show (fun _ : Fin d => (0 : BmaxPlusWithCoefficients p ℤ_[p])) = 0 from rfl]

theorem res_S (hC : T.LogCocycleLaws p) (n d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] A) :
    ∃ (r : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A) →+* Matrix (Fin (n * d)) (Fin (n * d)) (SemistablePeriodRing₂ p ℤ_[p]))
      (r₀ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p])
      (c : (Fin (n * d) → SemistablePeriodRing₂ p ℤ_[p]) ≃+ (Fin n → SemistablePeriodRing₂ p A)),
      (∀ y i, c y i = ∑ k, coeffToPolynomialPeriods p A (e k) * xSp (Algebra.ofId ℤ_[p] A) (y (finProdFinEquiv (i, k)))) ∧
      (∀ P y, c (r P *ᵥ y) = P *ᵥ c y) ∧ (∀ a, r (a.map (coeffToPolynomialPeriods p A)) = (r₀ a).map (coeffToPolynomialPeriods p ℤ_[p])) ∧
      (∀ P g, r (P.map (galoisActionPolynomial A g)) = (r P).map (galoisActionPolynomial _ g)) ∧ (∀ P, r (P.map (fSp p A)) = (r P).map (fSp p _)) ∧
      (∀ P, r (P.map fun f => derivative f) = (r P).map fun f => derivative f) ∧
      ∀ b : SemistablePeriodRing₂ p ℤ_[p], r (xSp (Algebra.ofId ℤ_[p] A) b • (1 : Matrix _ _ _)) = b • 1 := by
  let c : (Fin (n * d) → SemistablePeriodRing₂ p ℤ_[p]) ≃+ (Fin n → SemistablePeriodRing₂ p A) :=
    (cu n d _).trans
      (AddEquiv.piCongrRight fun _ => AddEquiv.ofBijective (SemistableRingCoords e) (FS_bij e))
  let c₀ : (Fin (n * d) → ℤ_[p]) ≃+ (Fin n → A) :=
    (cu n d _).trans
      (AddEquiv.piCongrRight fun _ => e.equivFun.symm.toAddEquiv)
  have hc : ∀ y i, c y i = ∑ k, coeffToPolynomialPeriods p A (e k) * oS A (y (finProdFinEquiv (i, k))) := fun _ _ => rfl
  have hc₀ : ∀ y i, c₀ y i = ∑ k, y (finProdFinEquiv (i, k)) • e k :=
    fun _ _ => e.equivFun_symm_apply _
  have hl : ∀ (b : SemistablePeriodRing₂ p ℤ_[p]) y, c (b • y) = oS A b • c y := fun b y => by
    ext1 i; simp [hc, Finset.mul_sum, mul_left_comm]
  obtain ⟨r, h1, h2⟩ := res_abs (oS A) c hl
  obtain ⟨r₀, k1, -⟩ := res_abs (algebraMap ℤ_[p] A) c₀ fun b y => by
    ext i; simp [hc₀, Finset.mul_sum, Algebra.smul_def, mul_assoc]
  have h3 : ∀ {B : Type} [CommRing B] (X : Matrix (Fin (n * d)) (Fin (n * d)) B) j,
      (fun i => X i j) = X *ᵥ Pi.single j 1 := fun X j => by ext i; simp
  have hs : ∀ {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (j : Fin (n * d)),
      f ∘ (Pi.single j 1 : _ → B) = Pi.single j 1 := fun f j => by
    ext i; simp [Pi.single_apply, apply_ite f]
  have hm : ∀ (m : SemistablePeriodRing₂ p A →+* SemistablePeriodRing₂ p A) (m' : SemistablePeriodRing₂ p ℤ_[p] →+* SemistablePeriodRing₂ p ℤ_[p]), (∀ a, m (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a) →
      (∀ b, oS A (m' b) = m (oS A b)) → ∀ P, r (P.map m) = (r P).map m' := by
    intro m m' a b P
    have e1 : ∀ y, c (m' ∘ y) = m ∘ c y := fun y => by
      ext1 i; simp only [hc, Function.comp, map_sum, map_mul, a, b]
    refine h2 _ _ fun j => ?_
    change c (m' ∘ fun i => r P i j) = _
    rw [e1, h3, h1]
    conv_rhs => rw [← hs m' j, e1]
    ext1 i; exact RingHom.map_mulVec _ _ _ _
  refine ⟨r, r₀, c, hc, h1, fun a => h2 _ _ fun j => ?_,
    fun P g => hm _ _ (g_a g) (fun b => (x_g hC _ g b)) P, hm _ _ (fun a => ?_) (fun b => x_f _ b),
    fun P => h2 _ _ fun j => ?_, fun b => h2 _ _ fun j => ?_⟩
  · have e1 : ∀ y, c (coeffToPolynomialPeriods p _ ∘ y) = coeffToPolynomialPeriods p A ∘ c₀ y := fun y => by
      ext1 i; simp only [hc, hc₀, Function.comp, oS_aSp, map_sum, Algebra.smul_def, map_mul, mul_comm]
    change c (coeffToPolynomialPeriods p _ ∘ fun i => r₀ a i j) = _
    rw [e1, h3, k1, ← hs (coeffToPolynomialPeriods p ℤ_[p]) j, e1]
    ext1 i; exact RingHom.map_mulVec _ _ _ _
  · exact (f_C _).trans (congrArg C (by rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl))
  · have e1 : ∀ y, c ((fun f => derivative f) ∘ y) = (fun f => derivative f) ∘ c y := fun y => by
      ext1 i
      simp [hc, Function.comp, derivative_mul, x_d]
    have e2 : ∀ i, derivative (c (Pi.single j 1) i) = 0 := fun i => by
      have := congrFun (e1 (Pi.single j 1)) i
      rw [show (fun f : SemistablePeriodRing₂ p ℤ_[p] => derivative f) ∘ Pi.single j 1 = 0 from funext fun l => by
        simp [Pi.single_apply, apply_ite], map_zero] at this
      exact this.symm
    change c ((fun f => derivative f) ∘ fun i => r P i j) = _
    rw [e1, h3, h1]
    ext1 i
    simp [mulVec, dotProduct, derivative_mul, e2]
  · rw [h3, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, hl]
end
end SemistableCompatibility.PeriodPolynomialRestriction
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.CoefficientPeriodRings Polynomial Matrix

namespace SemistableCompatibility.PointInjectivityPeriodRing
noncomputable section
open SemistableCompatibility.DualPeriodMatrix SemistableCompatibility.PeriodPolynomialRestriction
section abs
variable {B B' B₀ : Type} [CommRing B] [CommRing B'] [CommRing B₀]
def pM (ψ : B →+ B') : B[X] →+ B'[X] where
  toFun y := y.sum fun k a => monomial k (ψ a)
  map_zero' := sum_zero_index _
  map_add' a b := sum_add_index _ _ _ (fun k => by simp) (fun k x y => by simp)
theorem pM_monomial (ψ : B →+ B') (k a) : pM ψ (monomial k a) = monomial k (ψ a) := by
  change (monomial k a : B[X]).sum (fun k a => (monomial k (ψ a) : B'[X])) = _
  exact sum_monomial_index _ _ (by simp)
theorem pM_apply_C (ψ : B →+ B') (a) : pM ψ (C a) = C (ψ a) := pM_monomial ψ 0 a
theorem polynomial_map_addHom_map_mul (ψ : B →+ B') (o : B₀ →+* B) (o' : B₀ →+* B') (h : ∀ b y, ψ (o b * y) = o' b * ψ y)
    (b : B₀[X]) (y : B[X]) : pM ψ (b.map o * y) = b.map o' * pM ψ y := by
  induction b using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.map_add, add_mul, map_add, hf, hg]
  | monomial m c =>
    induction y using Polynomial.induction_on' with
    | add f g hf hg => simp only [mul_add, map_add, hf, hg]
    | monomial k a => simp only [map_monomial, monomial_mul_monomial, pM_monomial, h]
theorem pM_C_mul (ψ : B →+ B') {a : B} {a' : B'} (h : ∀ y, ψ (a * y) = a' * ψ y) (y : B[X]) :
    pM ψ (C a * y) = C a' * pM ψ y := by
  induction y using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial k c => simp only [C_mul_monomial, pM_monomial, h]
end abs

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {O : Type} [CommRing O] [Algebra ℤ_[p] O]

structure IsEquivariantRetraction (x : A →ₐ[ℤ_[p]] O) (ψ : BmaxPlusWithCoefficients p O →+ BmaxPlusWithCoefficients p A) : Prop where
  h2 : ∀ b y, ψ (oB O b * y) = oB A b * ψ y
  h3 : ∀ a y, ψ (aB O (x a) * y) = aB A a * ψ y
  h4 : ∀ g y o, ψ (gB O g y * aB O o) = gB A g (ψ (y * aB O o))

theorem IsEquivariantRetraction.s2 {x : A →ₐ[ℤ_[p]] O} {ψ : BmaxPlusWithCoefficients p O →+ BmaxPlusWithCoefficients p A} (h : IsEquivariantRetraction x ψ) (b y) :
    pM ψ (oS O b * y) = oS A b * pM ψ y := polynomial_map_addHom_map_mul ψ _ _ h.h2 b y
theorem IsEquivariantRetraction.s3 {x : A →ₐ[ℤ_[p]] O} {ψ : BmaxPlusWithCoefficients p O →+ BmaxPlusWithCoefficients p A} (h : IsEquivariantRetraction x ψ) (a y) :
    pM ψ (coeffToPolynomialPeriods p O (x a) * y) = coeffToPolynomialPeriods p A a * pM ψ y := pM_C_mul ψ (h.h3 a) y
theorem X_pow_o (hC : T.LogCocycleLaws p) (g : Γ p) (k : ℕ) :
    (X + C (logKummerCocycle O g) : SemistablePeriodRing₂ p O) ^ k = oS O ((X + C (logKummerCocycle ℤ_[p] g)) ^ k) := by
  rw [map_pow, map_add, x_X, x_C, hC.map]
theorem IsEquivariantRetraction.s4 {x : A →ₐ[ℤ_[p]] O} {ψ : BmaxPlusWithCoefficients p O →+ BmaxPlusWithCoefficients p A} (h : IsEquivariantRetraction x ψ) (hC : T.LogCocycleLaws p) (g : Γ p)
    (y : SemistablePeriodRing₂ p O) (o : O) : pM ψ (galoisActionPolynomial O g y * coeffToPolynomialPeriods p O o) = galoisActionPolynomial A g (pM ψ (y * coeffToPolynomialPeriods p O o)) := by
  induction y using Polynomial.induction_on' with
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']
  | monomial k b =>
    have ea : coeffToPolynomialPeriods p O o = C (aB O o) := rfl
    have e1 : galoisActionPolynomial O g (monomial k b) * coeffToPolynomialPeriods p O o =
        oS O ((X + C (logKummerCocycle ℤ_[p] g)) ^ k) * C (gB O g b * aB O o) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, g_C, g_X, X_pow_o hC, map_mul C, ea]
      ring
    have e2 : (monomial k b : SemistablePeriodRing₂ p O) * coeffToPolynomialPeriods p O o = monomial k (b * aB O o) := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul C, ea]
      ring
    rw [e1, h.s2, e2, pM_monomial, pM_apply_C, h.h4]
    generalize ψ (b * aB O o) = v
    rw [← C_mul_X_pow_eq_monomial, map_mul (galoisActionPolynomial A g), map_pow (galoisActionPolynomial A g), g_C, g_X, X_pow_o (O := A) hC, mul_comm]

variable (A) in
def awayToPeriodRing : Localization.Away (p : A) →+* BmaxPlusWithCoefficients p A :=
  IsLocalization.Away.lift (p : A) (g := aB A) (by simpa using isUnit_p_bmaxPlusWithCoefficients)
theorem jL_apply_coefficient (a : A) : awayToPeriodRing (p := p) A (algebraMap A _ a) = aB A a :=
  IsLocalization.Away.lift_eq _ _ a
theorem galois_fixes_localization_away_p (g : Γ p) (s : Localization.Away (p : A)) : gB A g (awayToPeriodRing (p := p) A s) = awayToPeriodRing A s := by
  obtain ⟨k, c, e⟩ := loc_surj s
  have e1 := congrArg (awayToPeriodRing (p := p) A) e
  rw [jL_apply_coefficient, map_mul, map_pow, map_natCast] at e1
  refine eq_of_prime_pow_mul_eq (n := k) ?_
  have e2 := congrArg (gB A g) e1
  rw [map_mul, map_pow, map_natCast] at e2
  rw [e1, e2]; exact W.σ_a g c

theorem exists_isEquivariantRetraction (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (x : A →ₐ[ℤ_[p]] OE E)
    (r : OE E →+ Localization.Away (p : A))
    (hr : ∀ a o, r (x a * o) = algebraMap A _ a * r o) :
    ∃ ψ : BmaxPlusWithCoefficients p (OE E) →+ BmaxPlusWithCoefficients p A, ψ 1 = awayToPeriodRing A (r 1) ∧ IsEquivariantRetraction x ψ := by
  obtain ⟨ψ, p1, p2, p3, p4⟩ := ex_ψ (Module.finBasis ℤ_[p] (OE E)) x ((awayToPeriodRing (p := p) A).toAddMonoidHom.comp r)
    (fun a o => by
      change awayToPeriodRing A (r (x a * o)) = aB A a * awayToPeriodRing A (r o)
      rw [hr, map_mul, jL_apply_coefficient])
    (fun g o => galois_fixes_localization_away_p g _)
  exact ⟨ψ, p1, p2, p3, p4⟩

theorem ret_core (hA : FF p A) (Pr : ∀ E : PadicCoeffField p, (A →ₐ[ℤ_[p]] OE E) → Prop)
    (hx : ∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ Pr E x) (𝔞 : Ideal (Localization.Away (p : A)))
    (step : ∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E), FiniteDimensional ℚ_[p] E → Pr E x →
      ∀ r : OE E →+ Localization.Away (p : A), (∀ a o, r (x a * o) = algebraMap A _ a * r o) → r 1 ∈ 𝔞) :
    (1 : Localization.Away (p : A)) ∈ 𝔞 := by
  have : IsReduced A := ⟨fun a ha => by
    by_contra h0
    obtain ⟨E, x, -, h1, -⟩ := hx a h0
    exact h1 (ha.map x).eq_zero⟩
  have := hA.1
  have := isSemisimpleRing_localization_away_of_isReduced (p := p) (A := A)
  set S := Localization.Away (p : A)
  obtain ⟨𝔟, h𝔟⟩ := exists_isCompl 𝔞
  suffices 𝔟 = ⊥ by
    have e := h𝔟.sup_eq_top
    rw [this, sup_bot_eq] at e
    exact e ▸ Submodule.mem_top
  refine eq_bot_iff.2 fun s hs => ?_
  by_contra h0
  obtain ⟨m, a, e⟩ := loc_surj s
  obtain ⟨E, x, _, hxa, hP⟩ := hx a fun h => h0 (by
    rw [h, map_zero] at e; exact (loc_unit.pow m).mul_right_eq_zero.1 e)
  let φ : S →+* Qp p := IsLocalization.Away.lift (p : A)
    (g := (OE E).val.toRingHom.comp x.toRingHom) (by simpa using G.natCast_p_ne_zero_algClosure)
  have hφ : ∀ a, φ (algebraMap A S a) = x a := IsLocalization.Away.lift_eq _ _
  obtain ⟨r, r1, r2⟩ := ex_ret φ (s := algebraMap A S a) (by rw [hφ]; simpa using hxa)
  have h1 : r 1 ∈ 𝔞 := step E x inferInstance hP (r.comp (OE E).val.toAddMonoidHom) (fun a o => by
    change r (((x a * o : OE E) : Qp p)) = algebraMap A S a * r ((o : OE E) : Qp p)
    rw [← r1, hφ]; rfl)
  exact r2 (h𝔟.disjoint.le_bot ⟨Ideal.mul_mem_left _ _ h1, Ideal.mul_mem_right _ _ (e ▸ Ideal.mul_mem_left _ _ hs)⟩)

theorem baseChange_periodInclusion (x : A →ₐ[ℤ_[p]] O) (b) : (mx x).B (oB A b) = oB O b := by
  rw [mx_B_mx_B_eq_comp]
  exact congrArg (fun y => (mx y).B b) (AlgHom.ext fun z => x.commutes z)

theorem baseChange_coeffInclusion (x : A →ₐ[ℤ_[p]] O) (a : A) : (mx x).B (aB A a) = aB O (x a) := by
  rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem inj_pts (hA : FF p A) (Pr : ∀ E : PadicCoeffField p, (A →ₐ[ℤ_[p]] OE E) → Prop)
    (hx : ∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ Pr E x) (b : BmaxPlusWithCoefficients p A)
    (h : ∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E), FiniteDimensional ℚ_[p] E → Pr E x → (mx x).B b = 0) :
    b = 0 := by
  have := hA.1; have := hA.2
  let 𝔞 : Ideal (Localization.Away (p : A)) :=
    { carrier := {s | awayToPeriodRing A s * b = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by
        change awayToPeriodRing A (u + v) * b = 0
        rw [map_add, add_mul, show awayToPeriodRing A u * b = 0 from hu, show awayToPeriodRing A v * b = 0 from hv, add_zero]
      smul_mem' := fun c s hs => by
        change awayToPeriodRing A (c * s) * b = 0
        rw [map_mul, mul_assoc, show awayToPeriodRing A s * b = 0 from hs, mul_zero] }
  have h1 : (1 : Localization.Away (p : A)) ∈ 𝔞 := ret_core hA Pr hx 𝔞 fun E x _ hP r hr => by
    obtain ⟨ψ, p1, hψ⟩ := exists_isEquivariantRetraction E x r hr
    obtain ⟨c, rfl⟩ := (bijective_FB (Module.finBasis ℤ_[p] A)).2 b
    change awayToPeriodRing A (r 1) * _ = 0
    have e0 := h E x inferInstance hP
    have e1 := congrArg ψ e0
    simp only [FB_eq_sum, map_sum, map_mul, baseChange_periodInclusion, map_zero] at e1
    rw [← p1, mul_comm, FB_eq_sum, Finset.sum_mul, ← e1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e2 : ψ (oB _ (c k)) = oB A (c k) * ψ 1 := by simpa using hψ.h2 (c k) 1
    rw [baseChange_coeffInclusion, hψ.h3, e2, mul_assoc]
  simpa [𝔞] using show awayToPeriodRing A 1 * b = 0 from h1
end
end SemistableCompatibility.PointInjectivityPeriodRing
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.CoefficientPeriodRings Polynomial Matrix

namespace SemistableCompatibility.PeriodPolynomialPoints
noncomputable section
open SemistableCompatibility.DualPeriodMatrix SemistableCompatibility.PeriodPolynomialRestriction SemistableCompatibility.PointInjectivityPeriodRing
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {O : Type} [CommRing O] [Algebra ℤ_[p] O]

theorem x_t (x : A →ₐ[ℤ_[p]] O) (h : ℕ) : xSp x (tSp p A ^ h) = tSp p O ^ h := by
  rw [map_pow, x_C, coeffMap_period_t]

theorem pts_S (hC : T.LogCocycleLaws p) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A) (hA : FF p A)
    (hx : ∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ IsSpannedByInvariantPeriods H (psh x.toRingHom ρ) h) : IsSpannedByInvariantPeriods H ρ h := by
  let V : Set (Fin n → SemistablePeriodRing₂ p A) := {v | ∀ g ∈ H, (ρ g).val.map (coeffToPolynomialPeriods p A) *ᵥ (galoisActionPolynomial A g ∘ v) = v}
  let 𝔞 : Ideal (Localization.Away (p : A)) :=
    { carrier := {s | ∀ l, (C (awayToPeriodRing A s) * tSp p A ^ h) • Pi.single l 1 ∈ Submodule.span (SemistablePeriodRing₂ p A) V}
      zero_mem' := fun l => by simp
      add_mem' := fun a b l => by rw [map_add, map_add, add_mul, add_smul]; exact add_mem (a l) (b l)
      smul_mem' := fun c s a l => by
        rw [smul_eq_mul, map_mul, map_mul, mul_assoc, mul_smul]; exact Submodule.smul_mem _ _ (a l) }
  have h1 : (1 : Localization.Away (p : A)) ∈ 𝔞 :=
    ret_core hA (fun E x => IsSpannedByInvariantPeriods H (psh x.toRingHom ρ) h) hx 𝔞 fun E x _ hP r hr l => by
    obtain ⟨d, P, Q, hP, hQ⟩ := hP
    obtain ⟨ψ, p1, hψ⟩ := exists_isEquivariantRetraction E x r hr
    have p1' : pM ψ 1 = C (awayToPeriodRing A (r 1)) := by rw [← map_one C, pM_apply_C, p1]
    let b := Module.finBasis ℤ_[p] (OE E)
    choose q hq using fun i => (FS_bij b).2 (Q i l)
    have e1 : (C (awayToPeriodRing A (r 1)) * tSp p A ^ h) • Pi.single l 1 =
        ∑ i, ∑ k, oS A (q i k) • fun m => pM ψ (P m i * coeffToPolynomialPeriods p _ (b k)) := by
      refine funext fun m => ?_
      have e2 := congrArg (pM ψ) (congrFun (congrFun hQ m) l)
      rw [Matrix.smul_apply, smul_eq_mul, ← x_t (Algebra.ofId _ _), hψ.s2, x_t, mul_apply] at e2
      simp only [← hq, FS_app, Finset.mul_sum, map_sum, ← mul_assoc] at e2
      simp only [mul_comm _ (oS (OE E) _), hψ.s2] at e2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e2, one_apply, Pi.single_apply]
      split_ifs
      · rw [p1', mul_one, mul_comm]
      · simp
    rw [e1]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span fun g hg => funext fun m => ?_)
    rw [← congrFun (congrFun (hP g hg) m) i, mul_apply, Finset.sum_mul, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_assoc]
    exact (congrArg (coeffToPolynomialPeriods p A ((ρ g).val m m') * ·) (hψ.s4 hC g (P m' i) (b k)).symm).trans (hψ.s3 _ _).symm
  have h1' : ∀ l, tSp p A ^ h • Pi.single l 1 ∈ Submodule.span (SemistablePeriodRing₂ p A) V := fun l => by
    simpa using h1 l
  choose T h2 h3 using fun l => Submodule.mem_span_finite_of_mem_span (h1' l)
  let U := Finset.univ.biUnion T
  let v : Fin U.card → Fin n → SemistablePeriodRing₂ p A := fun i => U.equivFin.symm i
  have h4 : ∀ l, ∃ c : Fin U.card → SemistablePeriodRing₂ p A, ∑ i, c i • v i = tSp p A ^ h • Pi.single l 1 := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun]
    refine Submodule.span_mono (fun y hy => ?_) (by simpa using h3 l)
    exact ⟨U.equivFin ⟨y, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hy⟩⟩, by simp [v]⟩
  choose c hc using h4
  refine ⟨U.card, of fun m i => v i m, of fun i l => c l i, fun g hg => ?_, ?_⟩
  · refine Matrix.ext fun m i => ?_
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 (U.equivFin.symm i).2
    exact congrFun (h2 l hl g hg) m
  · refine Matrix.ext fun m l => ?_
    simpa [mul_apply, mul_comm, one_apply, Pi.single_apply] using congrFun (hc l) m
end
end SemistableCompatibility.PeriodPolynomialPoints
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial Matrix

namespace SemistableCompatibility.PeriodMatrixPointsMonodromy
noncomputable section
open SemistableCompatibility.DualPeriodMatrix SemistableCompatibility.PeriodPolynomialRestriction SemistableCompatibility.PointInjectivityPeriodRing SemistableCompatibility.PeriodPolynomialPoints
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {O : Type} [CommRing O] [Algebra ℤ_[p] O]

theorem inv_psh (hC : T.LogCocycleLaws p) (x : A →ₐ[ℤ_[p]] O) {n d : ℕ} {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) A} {P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)} (h : HasInvariantPeriodColumns H ρ P) :
    HasInvariantPeriodColumns H (psh x.toRingHom ρ) (P.map (xSp x)) := fun g hg => by
  have e := congrArg (·.map (xSp x)) (h g hg)
  simp only [Matrix.map_mul] at e
  have e1 : (psh x.toRingHom ρ g).val.map (coeffToPolynomialPeriods p O) = ((ρ g).val.map (coeffToPolynomialPeriods p A)).map (xSp x) :=
    Matrix.ext fun i j => (x_a x _).symm
  have e2 : (P.map (xSp x)).map (galoisActionPolynomial O g) = (P.map (galoisActionPolynomial A g)).map (xSp x) :=
    Matrix.ext fun i j => (x_g hC x g _).symm
  rw [e1, e2]
  exact e
theorem matrix_map_smul_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)).map f = f c • (1 : Matrix (Fin n) (Fin n) S) :=
  Matrix.ext fun i j => by simp [one_apply, apply_ite f]
theorem map_mul_map_eq_t_pow_smul_one (x : A →ₐ[ℤ_[p]] O) {n d h : ℕ} {P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)}
    {Q : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p A)} (e : P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _)) :
    P.map (xSp x) * Q.map (xSp x) = tSp p O ^ h • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [← Matrix.map_mul, e, matrix_map_smul_one, x_t]

theorem admissible_monodromy_of_points (hI : T.PeriodInvariants₂ p) (hC : T.LogCocycleLaws p) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) A)
    (J : Matrix (Fin n) (Fin n) ℤ) (hA : FF p A) (ho : IsOpen (H : Set (Γ p)))
    (hx : ∀ a : A, a ≠ 0 → ∃ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E),
      FiniteDimensional ℚ_[p] E ∧ x a ≠ 0 ∧ IsSemistableBoundedWeights H (psh x.toRingHom ρ) h ∧
        IsSpannedByInvariantsMonodromyLe J H (psh x.toRingHom ρ) h) : IsSpannedByInvariantsMonodromyLe J H ρ h := by
  obtain ⟨d, P, Q, hP, hQ⟩ := pts_S hC n h H ρ hA fun a ha => by
    obtain ⟨E, x, f, h1, ⟨Ps, Qs, i1, i2⟩, -⟩ := hx a ha
    exact ⟨E, x, f, h1, n, Ps, Qs, i1, i2⟩
  refine ⟨d, P, Q, hP, hQ, fun i r c => Polynomial.ext fun k => ?_⟩
  rw [coeff_zero]
  refine inj_pts hA (fun E x => IsSemistableBoundedWeights H (psh x.toRingHom ρ) h ∧ IsSpannedByInvariantsMonodromyLe J H (psh x.toRingHom ρ) h)
    hx _ fun E x fE hE => ?_
  obtain ⟨⟨Ps, Qs, s1, s2⟩, d₁, P₁, Q₁, t1, t2, t3⟩ := hE
  have hF : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have th1 := hI.theta (OE E) H n d h _ Ps Qs (P.map (xSp x)) (Q.map (xSp x)) hF ho s1 (inv_psh hC x hP)
    s2 (map_mul_map_eq_t_pow_smul_one x hQ)
  have th2 := hI.theta (OE E) H n d₁ h _ Ps Qs P₁ Q₁ hF ho s1 t1 s2 t2
  have e1 : ((P.map fun f => derivative f : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) * Q).map (xSp x) =
      (P₁.map fun f => derivative f : Matrix (Fin n) (Fin d₁) _) * Q₁ := by
    rw [← th2, th1, Matrix.map_mul]
    congr 1
    exact Matrix.ext fun a b => x_d x _
  have e2 := t3 i r c
  rw [← e1] at e2
  have e3 : (xSp x) (((((P.map fun f => derivative f : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) * Q) ^ i).submatrix r c).det) = 0 := by
    rw [RingHom.map_det, ← e2]
    congr 1
    rw [show (((P.map fun f => derivative f : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) * Q).map (xSp x)) =
      (xSp x).mapMatrix ((P.map fun f => derivative f : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)) * Q) from rfl, ← map_pow]
    rfl
  have e4 := congrArg (fun f => coeff f k) e3
  simpa [xSp, coeff_map] using e4
end
end SemistableCompatibility.PeriodMatrixPointsMonodromy

namespace SemistableCompatibility
theorem sqP {p : ℕ} [Fact p.Prime] (hI : T.PeriodInvariants₂ p) : T.SqP p := DualPeriodMatrix.sq_main hI
theorem opsP {p : ℕ} [Fact p.Prime] (hI : T.PeriodInvariants₂ p) (hC : T.LogCocycleLaws p) : T.PeriodFormalOperations p :=
  ⟨fun _ _ _ n d e => PeriodPolynomialRestriction.res_S hC n d e, fun _ _ _ _ _ _ _ hA e => DualPeriodMatrix.dual hA e,
    fun _ _ _ => PeriodPolynomialPoints.pts_S hC, fun _ _ _ => PeriodMatrixPointsMonodromy.admissible_monodromy_of_points hI hC⟩
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Polynomial Matrix

namespace SemistableCompatibility.WeilDeligneFrobeniusIterate
open W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

abbrev NegDerivativeMatrix (V : Matrix (Fin n) (Fin n) (TT p)[X]) : Matrix (Fin n) (Fin n) (TT p)[X] :=
  V.map fun f => -derivative f

theorem φk_mul (k : ℕ) (A B : Matrix (Fin n) (Fin n) (TT p)[X]) :
    (A * B).map (⇑φX)^[k] = A.map (⇑φX)^[k] * B.map (⇑φX)^[k] := by
  rw [← AlgHom.coe_pow, Matrix.map_mul]

theorem φk_alg (k : ℕ) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (M.map (algebraMap _ (TT p)[X])).map (⇑φX)^[k] = M.map (algebraMap _ _) := by
  rw [← AlgHom.coe_pow, Matrix.map_map]
  congr 1; funext x; exact (φX ^ k).commutes x

theorem φk_σ (g : Γ p) (k : ℕ) (x : (TT p)[X]) : (⇑φX)^[k] (σX g x) = σX g ((⇑φX)^[k] x) :=
  (Function.Semiconj.iterate_right (f := σX g) (fun y => (σX_φ g y)) k x).symm

theorem ac_φk (g : Γ p) (k : ℕ) (V : Matrix (Fin n) (Fin n) (TT p)[X]) :
    (acT σX ρ g V).map (⇑φX)^[k] = acT σX ρ g (V.map (⇑φX)^[k]) := by
  rw [acT, acT, φk_mul, φk_alg, Matrix.map_map, Matrix.map_map]
  congr 2; funext x; exact φk_σ g k x

theorem der_φk (k : ℕ) (x : (TT p)[X]) :
    derivative ((⇑φX)^[k] x) = (p : (TT p)[X]) ^ k * (⇑φX)^[k] (derivative x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', φX_der, ih, map_mul, map_pow, map_natCast, Function.iterate_succ_apply',
      pow_succ]
    ring

theorem negDerivative_φk (k : ℕ) (V : Matrix (Fin n) (Fin n) (TT p)[X]) :
    NegDerivativeMatrix (V.map (⇑φX)^[k]) = ((p : (TT p)[X]) ^ k) • (NegDerivativeMatrix V).map (⇑φX)^[k] := by
  refine Matrix.ext fun i j => ?_
  simp only [NegDerivativeMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [der_φk, iterate_map_neg]
  ring

theorem iterΨ (k : ℕ) : (⇑φX)^[k] ∘ ⇑ΨX = ⇑ΨX ∘ (⇑(algClosureTensorMap (φS (p := p))))^[k] :=
  funext fun x => (Function.Semiconj.iterate_right (f := ΨX) (fun y => ΨX_φ y) k x).symm

theorem wd_full {r N} (h : IsWeilDeligneRepOf H ρ r N) : ∃ (H' : Subgroup (Γ p)) (V : GL (Fin n) (TT p)[X]),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', acT σX ρ g V.val = V.val) ∧
    NegDerivativeMatrix V.val = V.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ H, ∀ a b, Deg g a b →
      (acT σX ρ g V.val).map (⇑φX)^[b] = V.val.map (⇑φX)^[a] * (r g).map (algebraMap _ _) := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨H', GeneralLinearGroup.map ΨX.toRingHom W, h1, h2, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · exact (ac_Ψ g _).trans (congrArg (·.map ΨX) (h3 g hg))
  · have := congrArg (·.map ΨX) h4
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_N] at this
    exact this
  · have e := congrArg (·.map ΨX) (h5 g hg a b hd)
    simp only [Matrix.map_mul, Matrix.map_map] at e
    change (acT σX ρ g (W.val.map ΨX)).map _ = (W.val.map ΨX).map _ * _
    rw [ac_Ψ, Matrix.map_map, Matrix.map_map, iterΨ, iterΨ, e]
    congr 1
    exact Matrix.ext fun i j => ΨX.commutes _

end
end SemistableCompatibility.WeilDeligneFrobeniusIterate
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Polynomial Matrix

namespace SemistableCompatibility.WeilDeligneStructure
open W WeilDeligneFrobeniusIterate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

abbrev Φmat (m : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)[X]) : Matrix (Fin n) (Fin n) (TT p)[X] := M.map (⇑φX)^[m]

theorem Φ_add (m m' : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)[X]) : Φmat m (Φmat m' M) = Φmat (m + m') M := by
  rw [Φmat, Φmat, Matrix.map_map, ← Function.iterate_add]

theorem det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {M : Matrix (Fin n) (Fin n) R}
    (h : IsUnit M.det) : IsUnit (M.map f).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.map f

theorem unitΦ (m : ℕ) {M : Matrix (Fin n) (Fin n) (TT p)[X]} (h : IsUnit M) : IsUnit (Φmat m M) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Φmat, ← AlgHom.coe_pow]
  exact det_map (φX ^ m : (TT p)[X] →ₐ[Qp p] (TT p)[X]).toRingHom h

theorem unit_ac (g : Γ p) {M : Matrix (Fin n) (Fin n) (TT p)[X]}
    (h : IsUnit M) : IsUnit (acT σX ρ g M) := by
  rw [acT]
  refine IsUnit.mul ?_ ?_
  · rw [Matrix.isUnit_iff_isUnit_det]
    exact det_map (algebraMap (Qp p) (TT p)[X]) ((Matrix.isUnit_iff_isUnit_det _).1 (ρ g).isUnit)
  · rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    exact det_map (σX g : (TT p)[X] →ₐ[Qp p] (TT p)[X]).toRingHom h

theorem alg_unit {M : Matrix (Fin n) (Fin n) (Qp p)} (h : IsUnit (M.map (algebraMap (Qp p) (TT p)[X]))) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, map_zero] at h
  exact not_isUnit_zero h

theorem Φ_mul_alg (m : ℕ) (A : Matrix (Fin n) (Fin n) (TT p)[X]) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    Φmat m (A * M.map (algebraMap _ _)) = Φmat m A * M.map (algebraMap _ _) := by
  rw [Φmat, φk_mul, φk_alg]

theorem Φ_ac (g : Γ p) (m : ℕ) (A : Matrix (Fin n) (Fin n) (TT p)[X]) :
    Φmat m (acT σX ρ g A) = acT σX ρ g (Φmat m A) := ac_φk g m A

theorem Φ_zero (M : Matrix (Fin n) (Fin n) (TT p)[X]) : Φmat 0 M = M := Matrix.ext fun _ _ => rfl

theorem matrixDerivative_galoisAction (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)[X]) : NegDerivativeMatrix (acT σX ρ g V) = acT σX ρ g (NegDerivativeMatrix V) :=
  ac_der g V

theorem matrixDerivative_mul_map_algebraMap (A : Matrix (Fin n) (Fin n) (TT p)[X]) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    NegDerivativeMatrix (A * M.map (algebraMap _ _)) = NegDerivativeMatrix A * M.map (algebraMap _ _) := by
  rw [Z.map_algebraMap_polynomial_eq_map_C]; exact der_mul A _

theorem map_psmul (k : ℕ) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (((p : Qp p) ^ k) • M).map (algebraMap (Qp p) (TT p)[X]) = ((p : (TT p)[X]) ^ k) • M.map (algebraMap _ _) := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]

theorem wd_str {r N} (h : IsWeilDeligneRepOf H ρ r N) : IsNilpotent N ∧ (∀ g ∈ H, InWeilGroup g → IsUnit (r g)) ∧
    (∀ g ∈ H, ∀ h ∈ H, InWeilGroup g → InWeilGroup h → r (g * h) = r g * r h) ∧
    (∀ g ∈ H, ∀ a b, Deg g a b → (p : Qp p) ^ b • (r g * N) = (p : Qp p) ^ a • (N * r g)) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → Deg g 0 0 → r g = 1 := by
  have hρ := h.1
  obtain ⟨H', V, h1, h2, h3, h4, h5⟩ := wd_full h
  have hV : IsUnit V.val := V.isUnit
  have cancel : ∀ m {A B : Matrix (Fin n) (Fin n) (Qp p)}, Φmat m V.val * A.map (algebraMap _ _) =
      Φmat m V.val * B.map (algebraMap _ _) → A = B := fun m A B e => alg_inj ((unitΦ m hV).mul_left_cancel e)
  have h5' : ∀ g ∈ H, ∀ a b, Deg g a b → Φmat b (acT σX ρ g V.val) = Φmat a V.val * (r g).map (algebraMap _ _) := h5
  refine ⟨?_, fun g hg ⟨a, b, hd⟩ => ?_, fun g hg g' hg' ⟨a, b, hd⟩ ⟨a', b', hd'⟩ => ?_,
    fun g hg a b hd => ?_, H', h1, fun g hg hgH hd => ?_⟩
  · have h4' : V.val.map (fun f => -derivative f) = V.val * N.map (algebraMap _ _) := h4
    have it : ∀ k, V.val.map (fun f => (-1) ^ k * derivative^[k] f) = V.val * (N ^ k).map (algebraMap _ _) :=
      fun k => by
      induction k with
      | zero => simp [Matrix.map_one _ (map_zero _) (map_one _)]
      | succ k ih =>
        rw [pow_succ' N, Matrix.map_mul, ← mul_assoc, ← h4', Z.map_algebraMap_polynomial_eq_map_C, ← der_mul, ← Z.map_algebraMap_polynomial_eq_map_C, ← ih]
        ext1 i j
        simp [Function.iterate_succ_apply', pow_succ, derivative_pow]
        ring
    obtain ⟨k, hk⟩ := (Set.finite_range fun x : Fin n × Fin n => (V.val x.1 x.2).natDegree).bddAbove
    exact ⟨k + 1, alg_inj (by
      simpa using V.isUnit.mul_right_eq_zero.1 ((it (k + 1)).symm.trans (Matrix.ext fun i j => by
        rw [map_apply, iterate_derivative_eq_zero (Nat.lt_succ_of_le (hk ⟨(i, j), rfl⟩)), mul_zero]; rfl)))⟩
  · have u := unitΦ b (unit_ac (ρ := ρ) g hV)
    rw [h5' g hg a b hd, Matrix.isUnit_iff_isUnit_det, det_mul] at u
    exact alg_unit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right u))
  · refine cancel (a + a') ?_
    rw [← h5' _ (mul_mem hg hg') _ _ (WeilGroupFrobeniusDegree.deg_mul hd hd'), semilinearAction_mul σX_mul (hρ.2.1 g hg g' hg'),
      ← Φ_add b b', Φ_ac g b', h5' g' hg' a' b' hd', ac_alg, Φ_mul_alg, Φ_ac g b, Φ_add b a', add_comm b a',
      ← Φ_add a' b, ← Φ_ac g a', ← Φ_ac g b, h5' g hg a b hd, Φ_mul_alg, Φ_add a' a, add_comm a' a,
      Matrix.map_mul, mul_assoc]
  · refine cancel a ?_
    have e := congrArg NegDerivativeMatrix (h5' g hg a b hd)
    rw [negDerivative_φk, matrixDerivative_galoisAction, h4, ac_alg, φk_mul, φk_alg, h5 g hg a b hd, matrixDerivative_mul_map_algebraMap, negDerivative_φk, h4, φk_mul, φk_alg] at e
    rw [map_psmul, map_psmul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc,
      ← mul_assoc, e, Matrix.smul_mul]
  · have e := h5' g hgH 0 0 hd
    rw [Φ_zero, Φ_zero, h3 g hg] at e
    exact alg_inj ((hV.mul_left_cancel (e.symm.trans (mul_one _).symm)).trans
      (Matrix.map_one _ (map_zero _) (map_one _)).symm)

end
end SemistableCompatibility.WeilDeligneStructure
end
section

open scoped TensorProduct Matrix
open PadicHodge Matrix

namespace SemistableCompatibility.WeilDeligneMatrixConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

abbrev BstTensorQpBar (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bst p

theorem lin_mul (L : BstTensorQpBar p →ₗ[Qp p] BstTensorQpBar p) (A : Matrix (Fin n) (Fin n) (BstTensorQpBar p)) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (A * M.map (algebraMap _ _)).map L = A.map L * M.map (algebraMap _ _) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ (x : BstTensorQpBar p) (m : Qp p), x * algebraMap (Qp p) (BstTensorQpBar p) m = m • x := fun x m => by
    rw [mul_comm]; exact (Algebra.smul_def m x).symm
  rw [e, LinearMap.map_smul, e]

theorem alg_mul (f : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p) (A : Matrix (Fin n) (Fin n) (BstTensorQpBar p)) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (A * M.map (algebraMap _ _)).map f = A.map f * M.map (algebraMap _ _) := lin_mul f.toLinearMap A M

theorem iter_mul (k : ℕ) (A : Matrix (Fin n) (Fin n) (BstTensorQpBar p)) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (A * M.map (algebraMap _ _)).map (⇑(algClosureTensorMap (φS (p := p))))^[k] =
      A.map (⇑(algClosureTensorMap (φS (p := p))))^[k] * M.map (algebraMap _ _) := by
  rw [← AlgHom.coe_pow]; exact alg_mul _ A M

theorem act_mul (g : Γ p) (A : Matrix (Fin n) (Fin n) (BstTensorQpBar p)) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    act σS ρ g (A * M.map (algebraMap _ _)) = act σS ρ g A * M.map (algebraMap _ _) := by
  rw [act, act, alg_mul, mul_assoc]

theorem wd_conj {r N} (Y : GL (Fin n) (Qp p)) (h : IsWeilDeligneRepOf H ρ r N) :
    IsWeilDeligneRepOf H ρ (fun g => Y⁻¹.val * r g * Y.val) (Y⁻¹.val * N * Y.val) := by
  obtain ⟨hρ, H', W, h1, h2, h3, h4, h5⟩ := h
  have hY : Y.val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) * Y⁻¹.val.map (algebraMap _ _) = 1 := by
    rw [← Matrix.map_mul, Y.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨hρ, H', W * GeneralLinearGroup.map (algebraMap (Qp p) (BstTensorQpBar p)) Y, h1, h2, fun g hg => ?_, ?_,
    fun g hg a b hd => ?_⟩
  · change act σS ρ g (W.val * Y.val.map _) = W.val * Y.val.map _
    rw [act_mul, h3 g hg]
  · change (W.val * Y.val.map _).map _ = (W.val * Y.val.map _) * _
    rw [lin_mul, h4, Matrix.map_mul, Matrix.map_mul]
    simp only [← mul_assoc]
    rw [mul_assoc _ (Y.val.map _) (Y⁻¹.val.map _), hY, mul_one]
  · change (act σS ρ g (W.val * Y.val.map _)).map _ = (W.val * Y.val.map _).map _ * _
    rw [act_mul, iter_mul, iter_mul, h5 g hg a b hd, Matrix.map_mul, Matrix.map_mul]
    simp only [← mul_assoc]
    rw [mul_assoc _ (Y.val.map _) (Y⁻¹.val.map _), hY, mul_one]

end
end SemistableCompatibility.WeilDeligneMatrixConjugation
end
section

open PadicHodge PadicHodge.Z

namespace SemistableCompatibility.GaloisActionAsFrobeniusIterate
open G W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tilt_condition_pow {x : Fl p} (h : IsFrobeniusPeriodic x) (n : ℕ) : IsFrobeniusPeriodic (x ^ n) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem frob_π {g : Γ p} {a b : ℕ} (hg : Deg g a b) (x : Fl p) :
    σF g (pi0 p x) ^ p ^ b = pi0 p x ^ p ^ a := by
  refine IsFrobeniusPeriodic.eq (tilt_condition_pow (IsFrobeniusPeriodic.σ (pi0_spec x).2 g) _) (tilt_condition_pow (pi0_spec x).2 _) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨q, hq⟩ := exists_padicAlgClosure_norm_sub_lt ((pi0 p x).untilt : ℂ_[p]) one_pos
  have h1 : ‖((pi0 p x).untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [map_pow, map_pow, untilt_σF]
  push_cast
  change ‖σC g ((pi0 p x).untilt : ℂ_[p]) ^ p ^ b - _‖ < 1
  generalize ((pi0 p x).untilt : ℂ_[p]) = c at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖q‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max c (-(c - q))).trans (max_le h1 (by rw [norm_neg]; exact hq.le))
    rwa [show c + -(c - (q : ℂ_[p])) = q by ring, PadicComplex.norm_extends] at this
  have h3 := hg q h2
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_pow, ← PadicComplex.coe_eq,
    ← PadicComplex.coe_eq, ← σC_coe] at h3
  have n1 := WeilGroupFrobeniusDegree.pow_near (u := σC g c) (v := σC g (q : ℂ_[p])) (by rwa [norm_σC])
    (by rwa [norm_σC, PadicComplex.norm_extends]) (by rw [← map_sub, norm_σC]; exact hq) (p ^ b)
  have n2 := WeilGroupFrobeniusDegree.pow_near (u := (q : ℂ_[p])) (v := c) (by rwa [PadicComplex.norm_extends]) h1
    (by rw [norm_sub_rev]; exact hq) (p ^ a)
  have := U (U n1 h3) n2
  rwa [show σC g c ^ p ^ b - σC g (q : ℂ_[p]) ^ p ^ b + (σC g (q : ℂ_[p]) ^ p ^ b - (q : ℂ_[p]) ^ p ^ a) +
    ((q : ℂ_[p]) ^ p ^ a - c ^ p ^ a) = σC g c ^ p ^ b - c ^ p ^ a by ring] at this

def FrobeniusIterateComp : ℕ → Mor p ℤ_[p] ℤ_[p] → Mor p ℤ_[p] ℤ_[p]
  | 0, m => m
  | k + 1, m => (mφ p _).comp (FrobeniusIterateComp k m)

theorem frobeniusIterateComp_bmaxPlus_apply (k : ℕ) (m : Mor p ℤ_[p] ℤ_[p]) (r : B0 p) : (mφ p _).B^[k] (m.B r) = (FrobeniusIterateComp k m).B r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Mor.B_comp (FrobeniusIterateComp k m) (mφ p _) ((mφ p _).comp (FrobeniusIterateComp k m)) (fun _ => rfl) (fun _ => rfl) r

theorem frobeniusIterateComp_coeff_apply (k : ℕ) (m : Mor p ℤ_[p] ℤ_[p]) (a) : (FrobeniusIterateComp k m).x a = m.x a := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem frobeniusIterateComp_ainf_apply (k : ℕ) (m : Mor p ℤ_[p] ℤ_[p]) (a) : (FrobeniusIterateComp k m).f a = φA^[k] (m.f a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]; rfl

theorem φA_coeff (k n : ℕ) (w : Ainf p) : (φA^[k] w).coeff n = (w.coeff n) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (WittVector.map (frobenius (Fl p) p) _).coeff n = _
    rw [WittVector.map_coeff, ih, frobenius_def, ← pow_mul, ← pow_succ]

theorem galois_eq_frobenius_iterate_proj_of_degree {g : Γ p} {k : ℕ} (hg : Deg g k 0) (x : B0 p) :
    (mσ _ g).B (πB x) = (mφ p _).B^[k] (πB x) := by
  change _ = (mφ p _).B^[k] ((mP p).B x)
  rw [frobeniusIterateComp_bmaxPlus_apply]
  refine Mor.B_comp (mP p) (mσ _ g) (FrobeniusIterateComp k (mP p)) (fun a => by rw [frobeniusIterateComp_coeff_apply]; rfl) (fun a => ?_) x
  rw [frobeniusIterateComp_ainf_apply]
  refine WittVector.ext fun n => ?_
  rw [φA_coeff]
  have := frob_π hg ((a.coeff n))
  rw [pow_zero, pow_one] at this
  change (WittVector.map (σF g) (WittVector.map (pi0 p) a)).coeff n = (WittVector.map (pi0 p) a).coeff n ^ p ^ k
  rw [WittVector.map_coeff, WittVector.map_coeff, this]

theorem frobenius_iterate_galois_proj_of_degree {g : Γ p} {k : ℕ} (hg : Deg g 0 k) (x : B0 p) :
    (mφ p _).B^[k] ((mσ _ g).B (πB x)) = πB x := by
  rw [frobeniusIterateComp_bmaxPlus_apply]
  refine Mor.B_comp (mP p) (FrobeniusIterateComp k (mσ _ g)) (mP p) (fun a => frobeniusIterateComp_coeff_apply k _ _) (fun a => ?_) x
  rw [frobeniusIterateComp_ainf_apply]
  refine WittVector.ext fun n => ?_
  rw [φA_coeff]
  have := frob_π hg ((a.coeff n))
  rw [pow_zero, pow_one] at this
  change (WittVector.map (σF g) (WittVector.map (pi0 p) a)).coeff n ^ p ^ k = (WittVector.map (pi0 p) a).coeff n
  rw [WittVector.map_coeff, WittVector.map_coeff, this]

variable {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
include hU

theorem conj_open (g : Γ p) : IsOpen ((U ⊓ U.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup (Γ p)) : Set (Γ p)) :=
  hU.inter (hU.preimage (by change Continuous fun x => g⁻¹ * x * g⁻¹⁻¹; fun_prop))

theorem galois_eq_frobenius_iterate_of_invariant {y : B1 p} (hy : ∀ u ∈ U, σT _ u y = y) {g : Γ p} {k : ℕ} (hg : Deg g k 0) :
    σT _ g y = φT^[k] y := by
  obtain ⟨j, w, e⟩ := inv_plus (y := y) hU fun g hg => ⟨0, by simp [hy g hg]⟩
  have h1 := π_inv hU (x := w) fun u hu => bT_injective coef_padicInt₂ (by rw [← σT_b, ← e, σT_φm, hy u hu])
  by_contra h
  have := (T_unit (conj_open hU g) (sub_ne_zero.2 h) fun u hu => by
      rw [map_sub, ← σT_mul, show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group, σT_mul, hy (g⁻¹ * u * g⁻¹⁻¹) hu.2,
        σT_φm, hy u hu.1]).map (φT ^ j)
  refine this.ne_zero ?_
  rw [AlgHom.coe_pow, iterate_map_sub, ← σT_φm, ← Function.iterate_add_apply, add_comm,
    Function.iterate_add_apply, e, σT_b, φm_b, ← h1, galois_eq_frobenius_iterate_proj_of_degree hg, sub_self]

theorem frobenius_iterate_galois_of_invariant {y : B1 p} (hy : ∀ u ∈ U, σT _ u y = y) {g : Γ p} {k : ℕ} (hg : Deg g 0 k) :
    φT^[k] (σT _ g y) = y := by
  obtain ⟨j, w, e⟩ := inv_plus (y := y) hU fun g hg => ⟨0, by simp [hy g hg]⟩
  have h1 := π_inv hU (x := w) fun u hu => bT_injective coef_padicInt₂ (by rw [← σT_b, ← e, σT_φm, hy u hu])
  by_contra h
  have := (T_unit (conj_open hU g) (sub_ne_zero.2 h) fun u hu => by
      rw [map_sub, σT_φm, ← σT_mul, show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group, σT_mul, hy (g⁻¹ * u * g⁻¹⁻¹) hu.2,
        hy u hu.1]).map (φT ^ j)
  refine this.ne_zero ?_
  rw [AlgHom.coe_pow, iterate_map_sub, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    ← σT_φm, e, σT_b, φm_b, ← h1, frobenius_iterate_galois_proj_of_degree hg, sub_self]

theorem tensor_galois_eq_frobenius_iterate_of_invariant {x : TT p} (h : ∀ u ∈ U, algClosureTensorMap (σT _ u) x = x) {g : Γ p} {k : ℕ} (hg : Deg g k 0) :
    algClosureTensorMap (σT _ g) x = (algClosureTensorMap φT)^[k] x :=
  co_ext q1 fun l => by
    rw [co_tmap_eq_map_co, φm_co]; exact galois_eq_frobenius_iterate_of_invariant hU (fun u hu => by rw [← co_tmap_eq_map_co, h u hu]) hg

theorem tensor_frobenius_iterate_galois_of_invariant {x : TT p} (h : ∀ u ∈ U, algClosureTensorMap (σT _ u) x = x) {g : Γ p} {k : ℕ} (hg : Deg g 0 k) :
    (algClosureTensorMap φT)^[k] (algClosureTensorMap (σT _ g) x) = x :=
  co_ext q1 fun l => by
    rw [φm_co, co_tmap_eq_map_co]; exact frobenius_iterate_galois_of_invariant hU (fun u hu => by rw [← co_tmap_eq_map_co, h u hu]) hg

end
end SemistableCompatibility.GaloisActionAsFrobeniusIterate
end
