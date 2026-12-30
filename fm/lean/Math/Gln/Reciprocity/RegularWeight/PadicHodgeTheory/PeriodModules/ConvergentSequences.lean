import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.AbstractEigenvectors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
section

open Filter Topology

namespace PeriodModule
namespace ConvergentSequenceRing₂
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_qpBar_eq_norm_padic : ‖(p : Qp p)‖ = ‖(p : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)) p]
  exact PadicAlgCl.norm_extends p _

theorem norm_prime_qpBar_pos : 0 < ‖(p : Qp p)‖ := by
  rw [norm_prime_qpBar_eq_norm_padic, Padic.norm_p]; exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem norm_prime_qpBar_lt_one : ‖(p : Qp p)‖ < 1 := by
  rw [norm_prime_qpBar_eq_norm_padic]; exact Padic.norm_p_lt_one

theorem p_ne : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

def ConvergentSequenceRing₃ (F : ℕ → PadicCoeffField p) (E : PadicCoeffField p) : Subalgebra ℤ_[p] ((ℕ → Qp p) × Qp p) where
  carrier := {a | (∀ n, a.1 n ∈ OE (F n)) ∧ a.2 ∈ OE E ∧ Tendsto a.1 atTop (𝓝 a.2)}
  mul_mem' := fun {_a _b} ha hb =>
    ⟨fun n => mul_mem (ha.1 n) (hb.1 n), mul_mem ha.2.1 hb.2.1, ha.2.2.mul hb.2.2⟩
  add_mem' := fun {_a _b} ha hb =>
    ⟨fun n => add_mem (ha.1 n) (hb.1 n), add_mem ha.2.1 hb.2.1, ha.2.2.add hb.2.2⟩
  algebraMap_mem' := fun c =>
    ⟨fun n => (OE (F n)).algebraMap_mem c, (OE E).algebraMap_mem c, tendsto_const_nhds⟩

variable (F : ℕ → PadicCoeffField p) (E : PadicCoeffField p)

def ev (n : ℕ) : ConvergentSequenceRing₃ F E →ₐ[ℤ_[p]] OE (F n) :=
  AlgHom.codRestrict (((Pi.evalAlgHom ℤ_[p] (fun _ : ℕ => Qp p) n).comp
    (AlgHom.fst ℤ_[p] _ _)).comp (ConvergentSequenceRing₃ F E).val) (OE (F n)) fun a => a.2.1 n

def evI : ConvergentSequenceRing₃ F E →ₐ[ℤ_[p]] OE E :=
  AlgHom.codRestrict ((AlgHom.snd ℤ_[p] _ _).comp (ConvergentSequenceRing₃ F E).val) (OE E) fun a => a.2.2.1

theorem ev_val (n : ℕ) (a : ConvergentSequenceRing₃ F E) : ((ev F E n a : OE (F n)) : Qp p) = (a : (ℕ → Qp p) × Qp p).1 n := rfl
theorem coe_evalLimit (a : ConvergentSequenceRing₃ F E) : ((evI F E a : OE E) : Qp p) = (a : (ℕ → Qp p) × Qp p).2 := rfl

theorem lim (a : ConvergentSequenceRing₃ F E) : Tendsto (fun n => ((ev F E n a : OE (F n)) : Qp p)) atTop
    (𝓝 ((evI F E a : OE E) : Qp p)) := a.2.2.2

theorem ext_ev {a b : ConvergentSequenceRing₃ F E} (h : ∀ n, ev F E n a = ev F E n b) : a = b := by
  have h1 : (a : (ℕ → Qp p) × Qp p).1 = (b : (ℕ → Qp p) × Qp p).1 :=
    funext fun n => congrArg Subtype.val (h n)
  apply Subtype.ext; apply Prod.ext h1
  exact tendsto_nhds_unique a.2.2.2 (by rw [h1]; exact b.2.2.2)

theorem mat_ext {ι : Type} {M N : Matrix ι ι (ConvergentSequenceRing₃ F E)} (h : ∀ n, M.map (ev F E n) = N.map (ev F E n)) : M = N := by
  exact Matrix.ext fun i j => ext_ev F E fun n => congrFun (congrFun (h n) i) j

def diagonalSequenceMap (E₀ : PadicCoeffField p) (h : ∀ n, E₀ ≤ F n) (h' : E₀ ≤ E) : OE E₀ →ₐ[ℤ_[p]] ConvergentSequenceRing₃ F E :=
  AlgHom.codRestrict (((Pi.constAlgHom ℤ_[p] ℕ (Qp p)).prod (AlgHom.id ℤ_[p] (Qp p))).comp (OE E₀).val) _
    fun a => ⟨fun n => ⟨h n a.2.1, a.2.2⟩, ⟨h' a.2.1, a.2.2⟩, tendsto_const_nhds⟩

theorem eval_comp_const (E₀ : PadicCoeffField p) (h : ∀ n, E₀ ≤ F n) (h' : E₀ ≤ E) (n : ℕ) :
    (ev F E n).comp (diagonalSequenceMap F E E₀ h h') = inc (h n) := by
  ext a; rfl

theorem evalLimit_comp_const (E₀ : PadicCoeffField p) (h : ∀ n, E₀ ≤ F n) (h' : E₀ ≤ E) :
    (evI F E).comp (diagonalSequenceMap F E E₀ h h') = inc h' := by
  ext a; rfl


section coef
variable {F E}

theorem norm_ev_le (n : ℕ) (a : ConvergentSequenceRing₃ F E) : ‖((ev F E n a : OE (F n)) : Qp p)‖ ≤ 1 := (ev F E n a).2.2

theorem norm_evalLimit_le {a : ConvergentSequenceRing₃ F E} {r : ℝ} (h : ∀ n, ‖((ev F E n a : OE (F n)) : Qp p)‖ ≤ r) :
    ‖((evI F E a : OE E) : Qp p)‖ ≤ r :=
  le_of_tendsto' (lim F E a).norm h

theorem ev_pmul (n k : ℕ) (c : ConvergentSequenceRing₃ F E) :
    ((ev F E n ((p : ConvergentSequenceRing₃ F E) ^ k * c) : OE (F n)) : Qp p) = (p : Qp p) ^ k * ((ev F E n c : OE (F n)) : Qp p) := by
  simp

theorem dvd_iff (k : ℕ) (a : ConvergentSequenceRing₃ F E) :
    (p : ConvergentSequenceRing₃ F E) ^ k ∣ a ↔ ∀ n, ‖((ev F E n a : OE (F n)) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k := by
  constructor
  · rintro ⟨c, rfl⟩ n
    rw [ev_pmul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_ev_le n c)
  · intro h
    have hk : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos norm_prime_qpBar_pos k
    have hpk : ((p : Qp p) ^ k) ≠ 0 := pow_ne_zero _ p_ne
    have hI := norm_evalLimit_le h
    let y : (ℕ → Qp p) × Qp p := (fun n => (a : (ℕ → Qp p) × Qp p).1 n / (p : Qp p) ^ k,
      (a : (ℕ → Qp p) × Qp p).2 / (p : Qp p) ^ k)
    have hy : y ∈ ConvergentSequenceRing₃ F E := by
      refine ⟨fun n => ⟨div_mem (a.2.1 n).1 (pow_mem (natCast_mem _ _) _), ?_⟩,
        ⟨div_mem a.2.2.1.1 (pow_mem (natCast_mem _ _) _), ?_⟩, a.2.2.2.div_const _⟩
      · show ‖(a : (ℕ → Qp p) × Qp p).1 n / (p : Qp p) ^ k‖ ≤ 1
        rw [norm_div, norm_pow, div_le_one hk]; exact h n
      · show ‖(a : (ℕ → Qp p) × Qp p).2 / (p : Qp p) ^ k‖ ≤ 1
        rw [norm_div, norm_pow, div_le_one hk]; exact hI
    refine ⟨⟨y, hy⟩, ext_ev F E fun n => Subtype.ext ?_⟩
    rw [ev_pmul]
    show (a : (ℕ → Qp p) × Qp p).1 n = (p : Qp p) ^ k * ((a : (ℕ → Qp p) × Qp p).1 n / (p : Qp p) ^ k)
    field_simp

theorem zero_of_le {z : Qp p} (h : ∀ n : ℕ, ‖z‖ ≤ ‖(p : Qp p)‖ ^ n) : z = 0 := by
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_qpBar_lt_one (p := p))) h
  exact norm_le_zero_iff.1 this

theorem sT {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
  rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]

theorem smod_iff (n : ℕ) (x y : ConvergentSequenceRing₃ F E) :
    x ≡ y [SMOD (Ideal.span {(p : ConvergentSequenceRing₃ F E)} ^ n • ⊤ : Submodule (ConvergentSequenceRing₃ F E) (ConvergentSequenceRing₃ F E))] ↔ (p : ConvergentSequenceRing₃ F E) ^ n ∣ x - y := by
  rw [SModEq.sub_mem, sT, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem cauchy_lim {K : Set (Qp p)} (hK : IsComplete K) {u : ℕ → Qp p} (hu : ∀ n, u n ∈ K)
    (hb : ∀ m n, m ≤ n → ‖u m - u n‖ ≤ ‖(p : Qp p)‖ ^ m) :
    ∃ v ∈ K, Tendsto u atTop (𝓝 v) ∧ ∀ m, ‖u m - v‖ ≤ ‖(p : Qp p)‖ ^ m := by
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_prime_qpBar_lt_one (p := p))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (hb N n hn).trans_lt hN
  obtain ⟨v, hv, ht⟩ := cauchySeq_tendsto_of_isComplete hK hu hc
  refine ⟨v, hv, ht, fun m => ?_⟩
  exact le_of_tendsto ((tendsto_const_nhds.sub ht).norm) (eventually_atTop.2 ⟨m, fun n hn => hb m n hn⟩)

end coef

section coef2
variable {F E}

theorem isComplete_of_finiteDimensional_padic {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) : IsComplete (K : Set (Qp p)) := by
  have : FiniteDimensional ℚ_[p] K.toSubalgebra.toSubmodule := hK
  exact Submodule.complete_of_finiteDimensional K.toSubalgebra.toSubmodule

theorem ev_sub_val (n : ℕ) (a b : ConvergentSequenceRing₃ F E) : ((ev F E n (a - b) : OE (F n)) : Qp p) =
    ((ev F E n a : OE (F n)) : Qp p) - ((ev F E n b : OE (F n)) : Qp p) := by
  rw [map_sub]; rfl

theorem coe_evalLimit_sub (a b : ConvergentSequenceRing₃ F E) : ((evI F E (a - b) : OE E) : Qp p) =
    ((evI F E a : OE E) : Qp p) - ((evI F E b : OE E) : Qp p) := by
  rw [map_sub]; rfl

variable (F E) in
theorem coef (hF : ∀ n, FiniteDimensional ℚ_[p] (F n)) (hE : FiniteDimensional ℚ_[p] E) : Coef p (ConvergentSequenceRing₃ F E) := by
  refine ⟨fun a ha => ?_, { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }⟩
  · refine ext_ev F E fun n => Subtype.ext ?_
    have h2 := ev_pmul n 1 a
    rw [pow_one, ha, pow_one] at h2
    have h3 : ((ev F E n 0 : OE (F n)) : Qp p) = 0 := by rw [map_zero]; rfl
    rw [h3] at h2
    rw [h3]
    exact (mul_eq_zero.1 h2.symm).resolve_left p_ne
  · refine ext_ev F E fun n => Subtype.ext ?_
    have h3 : ((ev F E n 0 : OE (F n)) : Qp p) = 0 := by rw [map_zero]; rfl
    rw [h3]
    refine zero_of_le fun m => ?_
    have := (dvd_iff m _).1 ((smod_iff m x 0).1 (hx m)) n
    rwa [sub_zero] at this
  · have hb : ∀ j m n, m ≤ n → ‖((ev F E j (f m) : OE (F j)) : Qp p) - ((ev F E j (f n) : OE (F j)) : Qp p)‖ ≤
        ‖(p : Qp p)‖ ^ m := fun j m n hmn => by
      have := (dvd_iff m _).1 ((smod_iff m _ _).1 (hf hmn)) j
      rwa [ev_sub_val] at this
    have hbI : ∀ m n, m ≤ n → ‖((evI F E (f m) : OE E) : Qp p) - ((evI F E (f n) : OE E) : Qp p)‖ ≤
        ‖(p : Qp p)‖ ^ m := fun m n hmn => by
      have := norm_evalLimit_le ((dvd_iff m _).1 ((smod_iff m _ _).1 (hf hmn)))
      rwa [coe_evalLimit_sub] at this
    choose v hvK hvt hvb using fun j => cauchy_lim (isComplete_of_finiteDimensional_padic (hF j)) (fun m => (ev F E j (f m)).2.1) (hb j)
    obtain ⟨w, hwK, hwt, hwb⟩ := cauchy_lim (isComplete_of_finiteDimensional_padic hE) (fun m => (evI F E (f m)).2.1) hbI
    have hv1 : ∀ j, ‖v j‖ ≤ 1 := fun j => le_of_tendsto' (hvt j).norm fun m => norm_ev_le j (f m)
    have hw1 : ‖w‖ ≤ 1 := le_of_tendsto' hwt.norm fun m => (evI F E (f m)).2.2
    have hvw : Tendsto v atTop (𝓝 w) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity) (norm_prime_qpBar_lt_one (p := p))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (lim F E (f m)) (ε / 3) (by positivity)
      refine ⟨N, fun j hj => ?_⟩
      have a1 : ‖v j - ((ev F E j (f m) : OE (F j)) : Qp p)‖ < ε / 3 := by
        rw [norm_sub_rev]; exact (hvb j m).trans_lt hm
      have a2 := hN j hj
      rw [dist_eq_norm] at a2 ⊢
      have a3 : ‖((evI F E (f m) : OE E) : Qp p) - w‖ < ε / 3 := (hwb m).trans_lt hm
      have e : v j - w = (v j - ((ev F E j (f m) : OE (F j)) : Qp p)) +
          (((ev F E j (f m) : OE (F j)) : Qp p) - ((evI F E (f m) : OE E) : Qp p)) +
          (((evI F E (f m) : OE E) : Qp p) - w) := by ring
      rw [e]
      linarith [norm_add₃_le (a := v j - ((ev F E j (f m) : OE (F j)) : Qp p))
        (b := ((ev F E j (f m) : OE (F j)) : Qp p) - ((evI F E (f m) : OE E) : Qp p))
        (c := ((evI F E (f m) : OE E) : Qp p) - w)]
    let L : ConvergentSequenceRing₃ F E := ⟨(v, w), fun j => ⟨hvK j, hv1 j⟩, ⟨hwK, hw1⟩, hvw⟩
    refine ⟨L, fun n => (smod_iff n _ _).2 ((dvd_iff n _).2 fun j => ?_)⟩
    rw [ev_sub_val]
    exact hvb j n

end coef2

end
end ConvergentSequenceRing₂
end PeriodModule
end
section

open Filter Topology
open scoped Classical

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ConvergentSequenceRep
noncomputable section
open PadicHodge ConvergentSequenceRing₂ BaseCoefficientField
variable {p : ℕ} [Fact p.Prime]

section fam
variable {ι : Type} [DecidableEq ι] (F : ℕ → PadicCoeffField p) (E : PadicCoeffField p) (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι (OE E)) (V' : ∀ n, Γ p → Matrix ι ι (OE (F n)))
  (hc : ∀ γ ∈ H, ∀ i j, Tendsto (fun n => ((V' n γ i j : OE (F n)) : Qp p)) atTop (𝓝 ((V γ i j : OE E) : Qp p)))

def ConvergentSequenceFamily : Γ p → Matrix ι ι (ConvergentSequenceRing₃ F E) := fun γ i j =>
  if hγ : γ ∈ H then ⟨(fun n => ((V' n γ i j : OE (F n)) : Qp p), ((V γ i j : OE E) : Qp p)),
    fun n => (V' n γ i j).2, (V γ i j).2, hc γ hγ i j⟩ else (1 : Matrix ι ι (ConvergentSequenceRing₃ F E)) i j

theorem sequenceRep_map_eval (n : ℕ) (γ : Γ p) (hγ : γ ∈ H) : (ConvergentSequenceFamily F E H V V' hc γ).map (ev F E n) = V' n γ := by
  ext i j
  simp only [Matrix.map_apply, ConvergentSequenceFamily, dif_pos hγ]
  rfl

theorem sequenceRep_map_evalLimit (γ : Γ p) (hγ : γ ∈ H) : (ConvergentSequenceFamily F E H V V' hc γ).map (evI F E) = V γ := by
  ext i j
  simp only [Matrix.map_apply, ConvergentSequenceFamily, dif_pos hγ]
  rfl

end fam

theorem map_mulM {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {ι : Type} [Fintype ι]
    (f : A →ₐ[ℤ_[p]] B) (M N : Matrix ι ι A) : (M * N).map f = M.map f * N.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum]

theorem matrix_one_map_algHom {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {ι : Type}
    [DecidableEq ι] (f : A →ₐ[ℤ_[p]] B) : (1 : Matrix ι ι A).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

theorem fin_inter (U : ℕ → Subgroup (Γ p)) (hU : ∀ n, IsOpen (U n : Set (Γ p))) (N : ℕ) :
    ∃ W : Subgroup (Γ p), IsOpen (W : Set (Γ p)) ∧ ∀ n < N, W ≤ U n := by
  induction N with
  | zero => exact ⟨⊤, isOpen_univ, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨W, hW, hWU⟩ := ih
    refine ⟨W ⊓ U N, hW.inter (hU N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
    · exact inf_le_left.trans (hWU n h)
    · subst h; exact inf_le_right

theorem nb {F : PadicCoeffField p} (k : ℕ) (x : OE F) (h : (p : OE F) ^ k ∣ x) : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨c, rfl⟩ := h
  have : (((p : OE F) ^ k * c : OE F) : Qp p) = (p : Qp p) ^ k * (c : Qp p) := by simp
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) c.2.2

section fam2
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : ℕ → PadicCoeffField p) (E : PadicCoeffField p) (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι (OE E)) (V' : ∀ n, Γ p → Matrix ι ι (OE (F n)))
  (hc : ∀ γ ∈ H, ∀ i j, Tendsto (fun n => ((V' n γ i j : OE (F n)) : Qp p)) atTop (𝓝 ((V γ i j : OE E) : Qp p)))

theorem rp_Rm_of_convergent (hRF : ∀ n, Rp H (V' n)) (hV : Rp H V)
    (hu : ∀ K : ℕ, ∃ N, ∀ n ≥ N, ∀ γ ∈ H, ∀ i j,
      ‖((V' n γ i j : OE (F n)) : Qp p) - ((V γ i j : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ K) :
    Rp H (ConvergentSequenceFamily F E H V V' hc) := by
  refine ⟨hV.op, ?_, fun a ha b hb => ?_, fun K => ?_⟩
  · refine mat_ext F E fun n => ?_
    rw [sequenceRep_map_eval F E H V V' hc n 1 H.one_mem, (hRF n).one, matrix_one_map_algHom]
  · refine mat_ext F E fun n => ?_
    rw [map_mulM, sequenceRep_map_eval F E H V V' hc n _ (H.mul_mem ha hb), sequenceRep_map_eval F E H V V' hc n a ha,
      sequenceRep_map_eval F E H V V' hc n b hb, (hRF n).mul a ha b hb]
  · obtain ⟨U₀, hU₀, hU₀d⟩ := hV.cts K
    obtain ⟨N, hN⟩ := hu K
    choose U hU hUd using fun n => (hRF n).cts K
    obtain ⟨W, hW, hWU⟩ := fin_inter U hU N
    refine ⟨U₀ ⊓ W, hU₀.inter hW, fun γ hγ hγH i j => (dvd_iff K _).2 fun n => ?_⟩
    have h1 : ev F E n (ConvergentSequenceFamily F E H V V' hc γ i j) = V' n γ i j := by
      have := congrFun (congrFun (sequenceRep_map_eval F E H V V' hc n γ hγH) i) j
      simpa using this
    have e1 : ev F E n ((ConvergentSequenceFamily F E H V V' hc γ - 1) i j) = (V' n γ - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, h1, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e1]
    by_cases hn : n < N
    · exact nb K _ (hUd n γ (hWU n hn (Subgroup.mem_inf.1 hγ).2) hγH i j)
    · have a1 := hN n (not_lt.1 hn) γ hγH i j
      have a2 := nb K _ (hU₀d γ (Subgroup.mem_inf.1 hγ).1 hγH i j)
      have e2 : (((V' n γ - 1) i j : OE (F n)) : Qp p) = (((V' n γ i j : OE (F n)) : Qp p) -
          ((V γ i j : OE E) : Qp p)) + (((V γ - 1) i j : OE E) : Qp p) := by
        simp only [Matrix.sub_apply, Matrix.one_apply]
        split_ifs <;> push_cast <;> ring
      rw [e2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 a2)

end fam2

theorem per_congrV {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] {E : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {V W : Γ p → Matrix ι ι A} (hVW : ∀ γ ∈ H, V γ = W γ)
    {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p A} (hx : Per H V o g k x) : Per H W o g k x := by
  obtain ⟨a, b, c⟩ := hx
  exact ⟨a, fun γ hγ => by rw [← hVW γ hγ]; exact b γ hγ, c⟩

end
end ConvergentSequenceRep

open PadicHodge

theorem perLim (p : ℕ) [Fact p.Prime] (h : PerCl p) : PerLim p := by
  intro ι _ _ H E _ V r ε g k hB hV hk hε hr hQ
  choose F hFd V' hc using hQ
  have hBF : ∀ n, Big H (F n) := fun n => (hc n).1
  have hRF : ∀ n, Rp H (V' n) := fun n => (hc n).2.1
  have hrv : ∀ n, ∀ γ ∈ H, ∀ i j, ((V' n γ i j : OE (F n)) : Qp p) = r n γ i j :=
    fun n γ hγ i j => congrFun (congrFun ((hc n).2.2.1 γ hγ) i) j
  have hP : ∀ n, HasPer H (V' n) (AlgHom.id ℤ_[p] (OE (F n))) g (BaseCoefficientField.kS k (F n)) :=
    fun n => (hc n).2.2.2
  have hcv : ∀ γ ∈ H, ∀ i j, Tendsto (fun n => ((V' n γ i j : OE (F n)) : Qp p)) atTop
      (𝓝 ((V γ i j : OE E) : Qp p)) := by
    intro γ hγ i j
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hε)
    rw [hrv n γ hγ i j]; exact hr n γ hγ i j
  have hu : ∀ K : ℕ, ∃ N, ∀ n ≥ N, ∀ γ ∈ H, ∀ i j,
      ‖((V' n γ i j : OE (F n)) : Qp p) - ((V γ i j : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ K := by
    intro K
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hε.eventually (gt_mem_nhds (pow_pos (ConvergentSequenceRing₂.norm_prime_qpBar_pos (p := p)) K)))
    exact ⟨N, fun n hn γ hγ i j => by rw [hrv n γ hγ i j]; exact (hr n γ hγ i j).trans (hN n hn).le⟩
  have hE0 := BaseCoefficientField.finiteDimensional_commonSubfield E F
  have hB0 : Big H (BaseCoefficientField.E0 E F) := BaseCoefficientField.big_commonSubfield E F hB hBF
  have hRm := ConvergentSequenceRep.rp_Rm_of_convergent F E H V V' hcv hRF hV hu
  obtain ⟨S, hS, -⟩ := h (ConvergentSequenceRing₂.ConvergentSequenceRing₃ F E) (BaseCoefficientField.E0 E F)
    (ConvergentSequenceRing₂.diagonalSequenceMap F E _ (BaseCoefficientField.commonSubfield_le_seq E F) (BaseCoefficientField.commonSubfield_le_left E F)) ι H
    (ConvergentSequenceRep.ConvergentSequenceFamily F E H V V' hcv) g (BaseCoefficientField.kS k (BaseCoefficientField.E0 E F)) (ConvergentSequenceRing₂.coef F E hFd inferInstance) hB0 hRm
  have hn : ∀ n, ∀ s ∈ S, ConvergentSequenceRing₂.ev F E n s = 0 := by
    intro n
    refine (hS (F n) (BaseCoefficientField.commonSubfield_le_seq E F n) (ConvergentSequenceRing₂.ev F E n) (hFd n) (ConvergentSequenceRing₂.eval_comp_const F E _ _ _ n)).1 ?_
    obtain ⟨x, hx, hx0⟩ := hP n
    refine ⟨x, ConvergentSequenceRep.per_congrV (fun γ hγ => (ConvergentSequenceRep.sequenceRep_map_eval F E H V V' hcv n γ hγ).symm) ?_, hx0⟩
    exact BaseCoefficientField.per_coarse (BaseCoefficientField.commonSubfield_le_seq E F n) _ _ (BaseCoefficientField.kS_eq_kS_rs k (BaseCoefficientField.commonSubfield_le_seq E F n) hB0 hk) hx
  have hI : ∀ s ∈ S, ConvergentSequenceRing₂.evI F E s = 0 := by
    intro s hs
    refine Subtype.ext ?_
    have h0 : (fun n => ((ConvergentSequenceRing₂.ev F E n s : OE (F n)) : Qp p)) = fun _ => 0 :=
      funext fun n => by rw [hn n s hs]; rfl
    have := ConvergentSequenceRing₂.lim F E s
    rw [h0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  obtain ⟨x, hx, hx0⟩ := (hS E (BaseCoefficientField.commonSubfield_le_left E F) (ConvergentSequenceRing₂.evI F E) inferInstance (ConvergentSequenceRing₂.evalLimit_comp_const F E _ _ _)).2 hI
  refine ⟨x, ?_, hx0⟩
  exact BaseCoefficientField.per_fine (BaseCoefficientField.commonSubfield_le_left E F) _ _ (BaseCoefficientField.kS_eq_kS_rs k (BaseCoefficientField.commonSubfield_le_left E F) hB0 hk)
    (ConvergentSequenceRep.per_congrV (fun γ hγ => ConvergentSequenceRep.sequenceRep_map_evalLimit F E H V V' hcv γ hγ) hx)

end PeriodModule
end
section

open Filter Topology
open scoped Classical

namespace PeriodModule
namespace IntegerRingInclusionRefl
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem inc_refl (E : PadicCoeffField p) : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by
  ext a; rfl

end
end IntegerRingInclusionRefl

open PadicHodge

theorem perLimE (p : ℕ) [Fact p.Prime] (h : PerCl p) : PerLimE p := by
  intro ι _ _ H E _ V F hFd hF r ε g k hB hV hRF hε hr hP
  have hcv : ∀ γ ∈ H, ∀ i j, Tendsto (fun n => ((r n γ i j : OE (F n)) : Qp p)) atTop
      (𝓝 ((V γ i j : OE E) : Qp p)) := by
    intro γ hγ i j
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => hr n γ hγ i j) hε)
  have hu : ∀ K : ℕ, ∃ N, ∀ n ≥ N, ∀ γ ∈ H, ∀ i j,
      ‖((r n γ i j : OE (F n)) : Qp p) - ((V γ i j : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ K := by
    intro K
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hε.eventually (gt_mem_nhds (pow_pos (ConvergentSequenceRing₂.norm_prime_qpBar_pos (p := p)) K)))
    exact ⟨N, fun n hn γ hγ i j => (hr n γ hγ i j).trans (hN n hn).le⟩
  have hRm := ConvergentSequenceRep.rp_Rm_of_convergent F E H V r hcv hRF hV hu
  obtain ⟨S, hS, -⟩ := h (ConvergentSequenceRing₂.ConvergentSequenceRing₃ F E) E (ConvergentSequenceRing₂.diagonalSequenceMap F E E hF (le_refl E)) ι H
    (ConvergentSequenceRep.ConvergentSequenceFamily F E H V r hcv) g k (ConvergentSequenceRing₂.coef F E hFd inferInstance) hB hRm
  have hn : ∀ n, ∀ s ∈ S, ConvergentSequenceRing₂.ev F E n s = 0 := by
    intro n
    refine (hS (F n) (hF n) (ConvergentSequenceRing₂.ev F E n) (hFd n) (ConvergentSequenceRing₂.eval_comp_const F E E hF (le_refl E) n)).1 ?_
    obtain ⟨x, hx, hx0⟩ := hP n
    refine ⟨x, ConvergentSequenceRep.per_congrV (fun γ hγ => (ConvergentSequenceRep.sequenceRep_map_eval F E H V r hcv n γ hγ).symm) ?_, hx0⟩
    exact BaseCoefficientField.per_coarse (hF n) k _ (fun σ => rfl) hx
  have hI : ∀ s ∈ S, ConvergentSequenceRing₂.evI F E s = 0 := by
    intro s hs
    refine Subtype.ext ?_
    have h0 : (fun n => ((ConvergentSequenceRing₂.ev F E n s : OE (F n)) : Qp p)) = fun _ => 0 :=
      funext fun n => by rw [hn n s hs]; rfl
    have := ConvergentSequenceRing₂.lim F E s
    rw [h0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  obtain ⟨x, hx, hx0⟩ := (hS E (le_refl E) (ConvergentSequenceRing₂.evI F E) inferInstance
    (ConvergentSequenceRing₂.evalLimit_comp_const F E E hF (le_refl E))).2 hI
  refine ⟨x, ?_, hx0⟩
  rw [← IntegerRingInclusionRefl.inc_refl E]
  exact ConvergentSequenceRep.per_congrV (fun γ hγ => ConvergentSequenceRep.sequenceRep_map_evalLimit F E H V r hcv γ hγ) hx

end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace CharacterEigenbasisInvariant
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ}

theorem mulVec_fin_one {R : Type} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) (u : Fin 1 → R) : (M *ᵥ u) 0 = M 0 0 * u 0 := by
  simp [Matrix.mulVec, dotProduct]

theorem invariant_rankOne_iff (N : ℕ) (y : Fin 1 → BmaxPlusWithCoefficients p (OE E)) :
    IsTwistedInvariant H (fun h => (RankOnePeriodScalar.rOne ψ h).val) N y ↔ IsTwistedInvariantPeriod p H ψ N (y 0) := by
  constructor
  · intro h g hg
    have := congrFun (h g hg) 0
    rw [mulVec_fin_one] at this
    simpa [CharacterMatrixEntry.r1_val] using this
  · intro h g hg
    funext i
    rw [show i = 0 from Subsingleton.elim _ _, mulVec_fin_one]
    simpa [CharacterMatrixEntry.r1_val] using h g hg

theorem ne_zero1 {R : Type} [Zero R] (y : Fin 1 → R) : y ≠ 0 ↔ y 0 ≠ 0 := by
  constructor
  · intro h h0; exact h (funext fun i => by fin_cases i; exact h0)
  · intro h h0; exact h (congrFun h0 0)

theorem bdRPlusEigenbasis_of_character {w : Γ p → ℤ} (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (δ : Γ p) :
    HasBdRPlusEigenbasis (fun h => (RankOnePeriodScalar.rOne ψ h).val) δ (fun _ => w δ) := by
  obtain ⟨U, M, hU, hM⟩ := hw δ
  refine ⟨U, M, hU, fun g hg => ?_⟩
  have := hM g hg
  refine Eq.trans ?_ this
  congr 2
  · ext i j; fin_cases i; fin_cases j; simp [CharacterMatrixEntry.r1_val, chL, dgL]
  · funext l; fin_cases l; simp

theorem cl_e (hT : PerTr p) (hF : FrobeniusPowerDescent p) (hO : InvariantGivesPeriod p) [FiniteDimensional ℚ_[p] E] {f g : ℕ} {β : Qp p}
    {w : Γ p → ℤ} (hB : Big H E) (hRx : RDx H f) (hc : Crys H (chL ψ))
    (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β)) (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (h1 : β = 1)
    (hg : ∀ δ, 0 ≤ (g : ℤ) + w δ) :
    ∃ z, z ≠ 0 ∧ IsTwistedInvariantPeriod p H ψ g z ∧ fB (OE E) z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z := by
  have hRp := CharacterMatrixEntry.isContinuousRep_rankOne hc.1
  obtain ⟨Wm, hWσ, hWφ⟩ := hFm
  have := PadicHodge.V.nontrivial_tens (p := p) |>.1
  have hw0 : Wm.val 0 0 ≠ 0 := by
    have h : Wm.val 0 0 * Wm⁻¹.val 0 0 = 1 := by
      have := congrFun (congrFun Wm.mul_inv 0) 0
      simpa [Matrix.mul_apply] using this
    intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  obtain ⟨N, y, hy0, hyI, hyφ⟩ := hT E H 1 f (RankOnePeriodScalar.rOne ψ) hB hRp (by rw [RankOnePeriodScalar.toQpBarRep_rankOne_eq_character]; exact hc) hRx
    ⟨fun _ => Wm.val 0 0, fun h0 => hw0 (congrFun h0 0), fun h hh => by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _, mulVec_fin_one, RankOnePeriodScalar.toQpBarRep_rankOne_eq_character]
      have := congrFun (congrFun (hWσ h hh) 0) 0
      simpa [act, Matrix.mul_apply, chL, dgL] using this, by
      funext i
      have := congrFun (congrFun hWφ 0) 0
      simpa [EichlerShimuraIwahori.phi, Matrix.mul_apply, h1, ← Algebra.TensorProduct.one_def] using this⟩
  obtain ⟨x, hx0, hxI, hxφ⟩ := hF E (Fin 1) H _ f N y hB hRp hRx hy0 hyI hyφ
  rw [invariant_rankOne_iff] at hxI
  rw [ne_zero1] at hx0
  have hI' : IsTwistedInvariant H (fun h => (RankOnePeriodScalar.rOne ψ h).val) (N + g) (fun _ => tB p (OE E) ^ g * x 0) := by
    rw [invariant_rankOne_iff]
    intro h hh
    rw [map_mul, map_pow]
    change _ * ((mσ (OE E) h).B (tB p _) ^ g * _) = _
    rw [PadicHodge.W.σ_t]
    calc _ = (PadicHodge.W.zB p _ (chi h) * tB p _) ^ g * (aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (x 0)) := by ring
      _ = _ := by rw [hxI h hh]; ring
  obtain ⟨z, hz, hz0⟩ := hO E (Fin 1) H _ g (N + g) (fun _ => 0) (fun δ _ => w δ) _ hB hRp (bdRPlusEigenbasis_of_character hw)
    (fun δ _ => by have := hg δ; omega) (fun δ σ _ _ => by have := hg δ; simpa using this) (Nat.le_add_left _ _)
    ((ne_zero1 _).2 (fun h0 => hx0 (RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ g _ h0))) hI' (fun l => by
      change (mφ p _).B (tB p _ ^ g * x 0) = _
      rw [map_mul, map_pow, t_phi]
      change _ * fB _ (x 0) = _
      rw [hxφ 0]; ring)
  refine ⟨z 0, (ne_zero1 z).1 hz0, (invariant_rankOne_iff g z).1 hz.2.1, hz.1 0⟩

end
end CharacterEigenbasisInvariant

theorem perChr_of (p : ℕ) [Fact p.Prime] (hX : EichlerShimuraIwahori.FixPhi p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hT : PerTr p) (hF : FrobeniusPowerDescent p)
    (hO : InvariantGivesPeriod p) : PerChr p := by
  intro E _ H f g ψ β w hB hH hRx hc hFm hw
  obtain ⟨S⟩ := RankOnePeriodData.setup hX hD hH hRx.1 hB hc hFm hw
  exact ⟨fun h1 z hz hφ => RankOnePeriodData.cl_a hX S hH hRx.1 h1 g z hz hφ,
    fun h1 z hz => RankOnePeriodData.cl_b hX S hH hRx.1 h1 g z hz,
    fun z z' hz hz' hφ hφ' => RankOneEigenperiod.cl_c hX S hH hRx.1 g z z' hz hz' hφ hφ',
    fun z hz0 hz hφ δ σ hδσ => RankOnePeriodOrder.cl_d hX hD S hH hRx.1 hc hw g z hz0 hz hφ δ σ hδσ,
    fun h1 hg => CharacterEigenbasisInvariant.cl_e hT hF hO hB hRx hc hFm hw h1 hg⟩
end PeriodModule
end
section

open PadicHodge PadicHodge.G

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace SmallBoundedPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def IsPadicallySmallMod (m κ : ℕ) (y : BdRPlus p) : Prop := ∃ r d, y = (p : BdRPlus p) ^ m * aD p r + aD p (xi p) ^ κ * d
def Bd (N κ : ℕ) (y : BdRPlus p) : Prop := ∃ r d, (p : BdRPlus p) ^ N * y = aD p r + aD p (xi p) ^ κ * d

theorem Sm_add_of_Sm {m κ : ℕ} {y z : BdRPlus p} (hy : IsPadicallySmallMod m κ y) (hz : IsPadicallySmallMod m κ z) : IsPadicallySmallMod m κ (y + z) := by
  obtain ⟨r, d, rfl⟩ := hy
  obtain ⟨r', d', rfl⟩ := hz
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem Sm_zero_holds (m κ : ℕ) : IsPadicallySmallMod (p := p) m κ 0 := ⟨0, 0, by simp⟩

theorem isSmall_sum {ι : Type} (s : Finset ι) {m κ : ℕ} (f : ι → BdRPlus p) (h : ∀ i ∈ s, IsPadicallySmallMod m κ (f i)) :
    IsPadicallySmallMod m κ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sm_zero_holds m κ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Sm_add_of_Sm (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isSmall_mul_of_bounded {m N κ : ℕ} {y z : BdRPlus p} (hy : IsPadicallySmallMod (m + N) κ y) (hz : Bd N κ z) : IsPadicallySmallMod m κ (y * z) := by
  obtain ⟨r, d, rfl⟩ := hy
  obtain ⟨r', d', hz⟩ := hz
  refine ⟨r * r', (p : BdRPlus p) ^ m * aD p r * d' + d * z, ?_⟩
  rw [map_mul]
  linear_combination ((p : BdRPlus p) ^ m * aD p r) * hz

theorem Bd_mul {N N' κ : ℕ} {y z : BdRPlus p} (hy : Bd N κ y) (hz : Bd N' κ z) : Bd (N + N') κ (y * z) := by
  obtain ⟨r, d, hy⟩ := hy
  obtain ⟨r', d', hz⟩ := hz
  refine ⟨r * r', aD p r * d' + d * (p : BdRPlus p) ^ N' * z, ?_⟩
  rw [map_mul, pow_add]
  linear_combination ((p : BdRPlus p) ^ N' * z) * hy + aD p r * hz

theorem Bd_mono {N N' κ : ℕ} {y : BdRPlus p} (h : N ≤ N') (hy : Bd N κ y) : Bd N' κ y := by
  obtain ⟨r, d, hy⟩ := hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(p : Ainf p) ^ k * r, (p : BdRPlus p) ^ k * d, ?_⟩
  rw [map_mul, map_pow, map_natCast, pow_add]
  linear_combination (p : BdRPlus p) ^ k * hy

theorem Bd_add {N κ : ℕ} {y z : BdRPlus p} (hy : Bd N κ y) (hz : Bd N κ z) : Bd N κ (y + z) := by
  obtain ⟨r, d, hy⟩ := hy
  obtain ⟨r', d', hz⟩ := hz
  exact ⟨r + r', d + d', by rw [map_add]; linear_combination hy + hz⟩

theorem bounded_zero_ainf (r : Ainf p) (κ : ℕ) : Bd 0 κ (aD p r) := ⟨r, 0, by simp⟩

theorem Bd_ex (y : BdRPlus p) (κ : ℕ) : ∃ N, Bd N κ y := by
  obtain ⟨c, r, d, h⟩ := D_bdd y κ
  exact ⟨c, r, d, h⟩

theorem Bd_σ (g : Γ p) {N κ : ℕ} {y : BdRPlus p} (hy : Bd N κ y) : Bd N κ (σDp g y) := by
  obtain ⟨r, d, hy⟩ := hy
  obtain ⟨c, hc⟩ := σDp_xi g
  refine ⟨σA g r, c ^ κ * σDp g d, ?_⟩
  have := congrArg (σDp g) hy
  rw [map_mul, map_pow, map_natCast, map_add, map_mul, map_pow, galois_ainfToBdRPlus, galois_ainfToBdRPlus] at this
  rw [this, ← galois_ainfToBdRPlus g (xi p), show σDp g (aD p (xi p)) = aD p (xi p) * c from hc]
  ring

theorem Sm_prime_pow_mul_of_Bd {m N κ : ℕ} (z : BdRPlus p) (hz : Bd N κ z) : IsPadicallySmallMod m κ ((p : BdRPlus p) ^ (m + N) * z) := by
  obtain ⟨r, d, hz⟩ := hz
  exact ⟨r, (p : BdRPlus p) ^ m * d, by rw [pow_add, mul_assoc, hz]; ring⟩

end
end SmallBoundedPeriods
end PeriodModule
end
section

open PadicHodge PadicHodge.G
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace InvariantBasisEntryBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem dmat_inv_eq_diagonal_mul (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) :
    (CyclotomicPeriodPowers.invariantBasisMatrix M.val w)⁻¹ = Matrix.diagonal (fun l => CyclotomicPeriodPowers.tz p (-w l)) * (M⁻¹).val.map (W.dD p) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [CyclotomicPeriodPowers.invariantBasisMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc ((M⁻¹).val.map (W.dD p)), ← Matrix.map_mul,
    Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext l
  rw [← CyclotomicPeriodPowers.t_zpow_add, neg_add_cancel]
  simp [CyclotomicPeriodPowers.tz]

theorem cc_entry (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (R₁ : Matrix (Fin m) (Fin m) (BdRPlus p)) (g : Γ p)
    (a b : Fin m) :
    DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (fun _ => R₁.map (W.dD p)) g a b =
      CyclotomicPeriodPowers.tz p (w b - w a) * CyclotomicPeriodPowers.auxChoiceValue g (w b) *
        W.dD p (((M⁻¹).val * R₁ * M.val.map (σDp g)) a b) := by
  rw [DeRhamOfCoboundary.cc, dmat_inv_eq_diagonal_mul, CyclotomicPeriodPowers.galois_dmat_eq_mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sum, map_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show CyclotomicPeriodPowers.tz p (w b - w a) = CyclotomicPeriodPowers.tz p (w b) * CyclotomicPeriodPowers.tz p (-w a) by
    rw [← CyclotomicPeriodPowers.t_zpow_add, sub_eq_add_neg]]
  simp only [CyclotomicPeriodPowers.auxChoiceValue, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem φσ_bd (σ : Sg E) (κ : ℕ) : ∃ N, ∀ z : OE E, SmallBoundedPeriods.Bd N κ (DualNumberInvariantKernel.φσ σ z) := by
  let b := DualNumberPeriodSplitting.bO E
  choose N hN using fun j => SmallBoundedPeriods.Bd_ex (DualNumberInvariantKernel.φσ σ (b j)) κ
  refine ⟨∑ j, N j, fun z => ?_⟩
  rw [← b.sum_repr z, map_sum]
  refine Finset.sum_induction _ (SmallBoundedPeriods.Bd (∑ j, N j) κ) (fun x y hx hy => SmallBoundedPeriods.Bd_add hx hy)
    ⟨0, 0, by simp⟩ fun j _ => ?_
  rw [Algebra.smul_def, map_mul, UnramifiedDeformationCoboundary.embeddingToDeRham_algebraMap_padicInt]
  have := SmallBoundedPeriods.Bd_mul (SmallBoundedPeriods.bounded_zero_ainf (p := p) (algebraMap ℤ_[p] (Ainf p) (b.repr z j)) κ) (hN j)
  rw [zero_add] at this
  exact SmallBoundedPeriods.Bd_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ j)) this

theorem chi_bd (g : Γ p) (n : ℤ) (κ : ℕ) : SmallBoundedPeriods.Bd 0 κ (fD p ((epsL g ^ n : (Qp p)ˣ) : Qp p)) := by
  have e : ((epsL g ^ n : (Qp p)ˣ) : Qp p) =
      algebraMap ℤ_[p] (Qp p) (((cyclotomicCharacter (Qp p) p g.toRingEquiv) ^ n : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [epsL, ← map_zpow]; rfl
  rw [e, algClosureToBdRPlus_padicInt]
  exact SmallBoundedPeriods.bounded_zero_ainf _ κ

theorem mat_bd (A : Matrix (Fin m) (Fin m) (BdRPlus p)) (κ : ℕ) : ∃ N, ∀ i j, SmallBoundedPeriods.Bd N κ (A i j) := by
  choose N hN using fun ij : Fin m × Fin m => SmallBoundedPeriods.Bd_ex (A ij.1 ij.2) κ
  refine ⟨∑ ij, N ij, fun i j => SmallBoundedPeriods.Bd_mono ?_ (hN (i, j))⟩
  exact Finset.single_le_sum (fun ij _ => Nat.zero_le (N ij)) (Finset.mem_univ (i, j))

theorem f_small (σ : Sg E) (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (n : ℕ) (b : Fin m) (κ μ : ℕ) :
    ∃ k : ℕ, ∀ (h : Γ p) (D : Matrix (Fin m) (Fin m) (OE E)), (∀ i j, (p : OE E) ^ k ∣ D i j) → ∀ a,
      SmallBoundedPeriods.IsPadicallySmallMod μ κ (W.tD p ^ n * fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) *
        ((M⁻¹).val * D.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h)) a b) := by
  obtain ⟨Nφ, hφ⟩ := φσ_bd σ κ
  obtain ⟨Ni, hi⟩ := mat_bd (M⁻¹).val κ
  obtain ⟨Nm, hm⟩ := mat_bd M.val κ
  obtain ⟨Nt, ht⟩ := SmallBoundedPeriods.Bd_ex (W.tD p ^ n) κ
  refine ⟨μ + Nt + 0 + Nm + Ni + Nφ, fun h D hD a => ?_⟩
  have e : W.tD p ^ n * fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) *
      ((M⁻¹).val * D.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h)) a b =
      (∑ j, ∑ l, DualNumberInvariantKernel.φσ σ (D j l) * (M⁻¹).val a j * σDp h (M.val l b)) *
        fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) * W.tD p ^ n := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  refine SmallBoundedPeriods.isSmall_mul_of_bounded (N := Nt) ?_ ht
  refine SmallBoundedPeriods.isSmall_mul_of_bounded (N := 0) ?_ (chi_bd h (w b) κ)
  refine SmallBoundedPeriods.isSmall_sum _ _ fun j _ => SmallBoundedPeriods.isSmall_sum _ _ fun l _ => ?_
  refine SmallBoundedPeriods.isSmall_mul_of_bounded (N := Nm) ?_ (SmallBoundedPeriods.Bd_σ h (hm l b))
  refine SmallBoundedPeriods.isSmall_mul_of_bounded (N := Ni) ?_ (hi a j)
  obtain ⟨z, hz⟩ := hD j l
  rw [hz, map_mul, map_pow, map_natCast]
  exact SmallBoundedPeriods.Sm_prime_pow_mul_of_Bd (m := μ + Nt + 0 + Nm + Ni) (DualNumberInvariantKernel.φσ σ z) (hφ z)

end
end InvariantBasisEntryBound
end PeriodModule
end
section

open PadicHodge PadicHodge.G TrivSqZeroExt
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberMatrixCocycle
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ}

theorem snd_mul_mat {R : Type} [CommRing R] (A B : Matrix (Fin m) (Fin m) (DualNumber R)) :
    (A * B).map snd = A.map fst * B.map snd + A.map snd * B.map fst := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, snd_sum, snd_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← Finset.sum_add_distrib]

theorem fst_mul_mat {R : Type} [CommRing R] (A B : Matrix (Fin m) (Fin m) (DualNumber R)) :
    (A * B).map fst = A.map fst * B.map fst := by
  ext i j
  simp [Matrix.mul_apply, fst_sum]

abbrev R0 (σ : Sg E) (ρ₀ : Γ p → GL (Fin m) (OE E)) (h : Γ p) : Matrix (Fin m) (Fin m) (BdR p) :=
  (ρ₀ h).val.map (DualNumberInvariantKernel.ψ σ)
abbrev R1 (σ : Sg E) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) (h : Γ p) : Matrix (Fin m) (Fin m) (BdR p) :=
  ((ρ h).map epsP).map (DualNumberInvariantKernel.ψ σ)

theorem R1_mul (σ : Sg E) {H : Subgroup (Γ p)} (ρ₀ : Γ p → GL (Fin m) (OE E)) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E))
    (hD : IsFirstOrderDeformation H ρ₀ ρ) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    R1 σ ρ (a * b) = R0 σ ρ₀ a * R1 σ ρ b + R1 σ ρ a * R0 σ ρ₀ b := by
  have e := hD.1.mul a ha b hb
  have hf : ∀ c ∈ H, (ρ c).map fst = (ρ₀ c).val := fun c hc => hD.2 c hc
  simp only [R1, R0]
  rw [e]
  have : (ρ a * ρ b).map epsP = (ρ a).map fst * (ρ b).map snd + (ρ a).map snd * (ρ b).map fst :=
    snd_mul_mat _ _
  rw [this, hf a ha, hf b hb, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
  rfl

theorem R_fix (σ : Sg E) {g : Γ p} (hg : g ∈ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E) (A : Matrix (Fin m) (Fin m) (OE E)) :
    (A.map (DualNumberInvariantKernel.ψ σ)).map (PeriodRingGaloisLift.σR g) = A.map (DualNumberInvariantKernel.ψ σ) := by
  ext i j; exact UnramifiedDeformationCoboundary.σR_ψ σ hg _

section
variable (σ : Sg E) (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (ρ₀ : Γ p → GL (Fin m) (OE E))
  (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) {H U : Subgroup (Γ p)} (hD : IsFirstOrderDeformation H ρ₀ ρ) (hUH : U ≤ H)
  (hUE : U ≤ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E)
  (hUM : ∀ g ∈ U, (ρ₀ g).val.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp g) *
    Matrix.diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val)
include hD hUH hUE hUM

theorem hR0 {g : Γ p} (hg : g ∈ U) :
    R0 σ ρ₀ g * (CyclotomicPeriodPowers.invariantBasisMatrix M.val w).map (PeriodRingGaloisLift.σR g) = CyclotomicPeriodPowers.invariantBasisMatrix M.val w :=
  CyclotomicPeriodPowers.hR σ M.val w _ g (hUM g hg)

theorem cc_cocycle {g h : Γ p} (hg : g ∈ U) (hh : h ∈ U) :
    DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) (g * h) =
      DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) g +
        (DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) h).map (PeriodRingGaloisLift.σR g) :=
  DeRhamOfCoboundary.cc_mul _ _ (CyclotomicPeriodPowers.isUnit_det_dmat M w) (R0 σ ρ₀) (R1 σ ρ) g h (PeriodRingGaloisLift.σR_mul g h)
    (R1_mul σ ρ₀ ρ hD (hUH hg) (hUH hh)) (R_fix σ (hUE hg) _) (R_fix σ (hUE hg) _)
    (hR0 σ M w ρ₀ ρ hD hUH hUE hUM hg) (hR0 σ M w ρ₀ ρ hD hUH hUE hUM hh)
end

section
variable (σ : Sg E) (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (ρ₀ : Γ p → GL (Fin m) (OE E))
  (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E)) {H U : Subgroup (Γ p)} (hD : IsFirstOrderDeformation H ρ₀ ρ) (hUH : U ≤ H)
  (hUE : U ≤ PeriodCoefficientDivisibility.ConjugatesFixingSubgroup E)
  (hUM : ∀ g ∈ U, (ρ₀ g).val.map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp g) *
    Matrix.diagonal (fun l => fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val)

theorem R1_eq (h : Γ p) : R1 σ ρ h = (((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ)).map (W.dD p) := by
  rw [Matrix.map_map]; rfl

theorem cc_ab (h : Γ p) (a b : Fin m) (n : ℕ) (hn : (n : ℤ) = w b - w a) :
    DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) h a b =
      W.dD p (W.tD p ^ n * fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) *
        ((M⁻¹).val * ((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h)) a b) := by
  have := InvariantBasisEntryBound.cc_entry M w (((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ)) h a b
  simp only [DeRhamOfCoboundary.cc] at this ⊢
  rw [R1_eq, this, ← hn, CyclotomicPeriodPowers.tz_natCast, CyclotomicPeriodPowers.auxChoiceValue, map_mul, map_mul, map_pow]

include hD hUH hUE hUM in
theorem upper (h1t : H1t p) (hUo : IsOpen (U : Set (Γ p))) {a b : Fin m} (hab : w a < w b) :
    ∃ y : BdRPlus p, aD p (xi p) ^ (w b - w a).toNat ∣ y ∧ ∀ h ∈ U,
      DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) h a b =
        PeriodRingGaloisLift.σR h (W.dD p y) - W.dD p y := by
  set n := (w b - w a).toNat
  have hn : (n : ℤ) = w b - w a := Int.toNat_of_nonneg (by omega)
  let f : Γ p → BdRPlus p := fun h => W.tD p ^ n * fD p ((epsL h ^ w b : (Qp p)ˣ) : Qp p) *
    ((M⁻¹).val * ((ρ h).map epsP).map (DualNumberInvariantKernel.φσ σ) * M.val.map (σDp h)) a b
  have hcf : ∀ h, DeRhamOfCoboundary.cc (fun g => PeriodRingGaloisLift.σR g) (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (R1 σ ρ) h a b = W.dD p (f h) :=
    fun h => cc_ab σ M w ρ h a b n hn
  have hcoc : ∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + σDp g (f h) := fun g hg h hh => W.dD_injective (by
    have := congrFun (congrFun (cc_cocycle σ M w ρ₀ ρ hD hUH hUE hUM hg hh) a) b
    rw [Matrix.add_apply, Matrix.map_apply, hcf, hcf, hcf] at this
    rw [this, map_add, PeriodRingGaloisLift.σR_d])
  have hdiv : ∀ h ∈ U, aD p (xi p) ^ n ∣ f h := fun h _ => by
    obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
    have ht : W.tD p = xiBdRPlus p * ((u⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
    rw [ht, mul_pow]
    exact dvd_mul_right _ _
  have hcont : ∀ κ μ : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ h ∈ U, h ∈ V →
      ∃ r d, f h = (p : BdRPlus p) ^ μ * aD p r + aD p (xi p) ^ κ * d := by
    intro κ μ
    obtain ⟨k, hk⟩ := InvariantBasisEntryBound.f_small σ M w n b κ μ
    obtain ⟨V, hV, hVρ⟩ := hD.1.cts k
    refine ⟨V, hV, fun h hh hv => hk h ((ρ h).map epsP) (fun i j => ?_) a⟩
    obtain ⟨z, hz⟩ := hVρ h hv (hUH hh) i j
    refine ⟨z.snd, ?_⟩
    have e := congrArg TrivSqZeroExt.snd hz
    simp only [Matrix.sub_apply, snd_sub, Matrix.one_apply] at e
    have e1 : (if i = j then (1 : IntegralDualNumber E) else 0).snd = 0 := by split_ifs <;> simp
    rw [e1, sub_zero] at e
    rw [Matrix.map_apply, epsP, e]
    simp [snd_mul]
  obtain ⟨y, hy, hyf⟩ := h1t U n f hUo (by omega) hcoc hdiv hcont
  exact ⟨y, hy, fun h hh => by rw [hcf, hyf h hh, map_sub, PeriodRingGaloisLift.σR_d]⟩
end

end
end DualNumberMatrixCocycle
end PeriodModule
end
section

open PadicHodge PadicHodge.G PeriodModule.DualNumberPeriodSplitting
open scoped Matrix Classical

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodExactOrderDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem inv_B {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (y : BdR p) (hy : ∀ g ∈ U, PeriodRingGaloisLift.σR g y = y) :
    ∃ a, y = W.dD p a := by
  obtain ⟨z, hz⟩ := PeriodRingGaloisLift.lift hU 0 y fun g hg => ⟨0, by rw [hy g hg, sub_self, mul_zero, map_zero]⟩
  exact ⟨z, by rw [← hz, pow_zero, one_mul]⟩

theorem unit_of_ne {y : BdR p} (h : y ≠ 0) : IsUnit y := PeriodModulesAndTowers.PeriodRingRegularity.D_field h

theorem div_of_Φ (σ : Sg E) (y : BmaxPlusWithCoefficients p (OE E)) (n : ℕ) (z : BdRPlus p) (h : PeriodEmbeddingComponent.Φ σ y = W.tD p ^ n * z) :
    xiD p (OE E) ^ n ∣ eS E σ * iota p (OE E) y := by
  rw [PeriodCoefficientDivisibility.xi_pow_dvd_embeddingIdempotent_mul_iff, ← PeriodEmbeddingComponent.Φ_eq, h]
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  have ht : W.tD p = xiBdRPlus p * ((u⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [ht, mul_pow, mul_assoc]
  exact dvd_mul_right _ _

theorem alpha_unit (σ : Sg E) {H U : Subgroup (Γ p)} (hUo : IsOpen (U : Set (Γ p))) {m i g : ℕ} (hi : i ≤ m)
    (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : Γ p → (OE E)ˣ) (ρ : Γ p → Matrix (Fin m) (Fin m) (IntegralDualNumber E))
    (η : Γ p → (IntegralDualNumber E)ˣ) (hD : IsFirstOrderDeformation H ρ₀ ρ) (hη : IsUnramifiedDeformation H η₀ η) (k : Sg E → ℕ)
    (x : Sub m i → BmaxPlusWithCoefficients p (IntegralDualNumber E)) (hx : Per H (twistedExteriorPower₂ i ρ η) (inE E) g k x) (hx0 : baseChangePeriodVector (prE E) x ≠ 0)
    (hnp : ¬ HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) (AlgHom.id _ _) g (Function.update k σ (k σ + 1)))
    (M : GL (Fin m) (BdRPlus p)) (w : Fin m → ℤ) (hw : StrictMono w) (q : (BdRPlus p)ˣ) (e : ℤ)
    (hK : (k σ : ℤ) = g - e + ∑ l ∈ (CoboundaryLowerPart.top i hi).1, w l)
    (hinv : ∀ I, ∀ h ∈ U, PeriodRingGaloisLift.σR h (DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (g - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
      (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ fun J => pE E (x J)) I) =
      DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (g - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
        (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ fun J => pE E (x J)) I) :
    IsUnit (DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (g - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
      (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ fun J => pE E (x J)) (CoboundaryLowerPart.top i hi)) := by
  by_contra hc
  have h0 : DeRhamOfCoboundary.al i (CyclotomicPeriodPowers.tz p (g - e) * W.dD p ((q⁻¹ : (BdRPlus p)ˣ) : BdRPlus p))
      (CyclotomicPeriodPowers.invariantBasisMatrix M.val w) (DualNumberInvariantKernel.DeRhamImage σ fun J => pE E (x J)) (CoboundaryLowerPart.top i hi) = 0 := by
    by_contra h; exact hc (unit_of_ne h)
  have hdiv := DualNumberCompoundDivisibility.high_div σ hi M w hw q g e (k σ) hK (fun J => pE E (x J))
    (fun I => inv_B hUo _ (hinv I)) h0
  have hr := DualNumberPeriodReduction.red_per H i g ρ₀ η₀ ρ η hD hη k x hx
  refine hnp ⟨baseChangePeriodVector (prE E) x, ⟨hr.1, hr.2.1, fun σ' J => ?_⟩, hx0⟩
  rw [xD_id_apply]
  by_cases hσ : σ' = σ
  · subst hσ
    rw [Function.update_self]
    obtain ⟨z, hz⟩ := hdiv J
    exact div_of_Φ σ' _ _ z hz
  · rw [Function.update_of_ne hσ]
    exact DualNumberCompoundDivisibility.red_div hx.2.2 σ' J
end
end PeriodExactOrderDivisibility
end PeriodModule
end
