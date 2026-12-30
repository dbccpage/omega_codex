import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.QuasiLogarithm
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Factors

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries
open scoped NNReal
set_option linter.unusedSectionVars false

variable {ι σ : Type} [Fintype ι] {C D : ℝ≥0} {f g : MvPowerSeries σ Qbar} {Q Q' : MvPowerSeries ι Qbar} {φ : Qbar →+* Qbar}

namespace QPlace
variable (P : QPlace)

theorem exists_radius : ∃ ρ < 1, ∀ x : P.ring, P.res x = 0 → P.v x ≤ ρ := by
  obtain ⟨w, i⟩ := IsDiscreteValuationRing.exists_irreducible P.ring
  refine ⟨P.v w, P.not_isUnit_iff.1 i.not_isUnit, fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (i.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff x).1 z)
  simpa using mul_le_of_le_one_right' (P.v_le y)

variable (σ) in
def ball (C : ℝ≥0) : AddSubgroup (MvPowerSeries σ Qbar) where
  carrier := {f | ∀ d, P.v (coeff d f) ≤ C}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b d := P.v.map_add_le (a d) (b d)

variable {P}

theorem ball_mono (h : C ≤ D) : P.ball σ C ≤ P.ball σ D := fun _ a d => (a d).trans h

theorem mul_mem_ball (a : f ∈ P.ball σ C) (b : g ∈ P.ball σ D) : f * g ∈ P.ball σ (C * D) := fun d => open Classical in
  coeff_mul d f g ▸ P.v.map_sum_le fun _ _ => (map_mul ..).trans_le (mul_le_mul' (a _) (b _))

theorem smul_mem_ball (x : Qbar) (a : f ∈ P.ball σ C) : x • f ∈ P.ball σ (P.v x * C) := fun d => by rw [coeff_smul, map_mul]; gcongr; exact a d
theorem add_mem_ball (a : f ∈ P.ball σ C) (b : g ∈ P.ball σ D) : f + g ∈ P.ball σ (max C D) := add_mem (ball_mono (by simp) a) (ball_mono (by simp) b)
theorem map_mem_ball (f : MvPowerSeries σ P.ring) : f.map P.ring.subtype ∈ P.ball σ 1 := fun _ => P.v_le _

variable (P σ) in
def unitBall : Subring (MvPowerSeries σ Qbar) :=
  { P.ball σ 1 with one_mem' := by simpa using map_mem_ball (P := P) (σ := σ) 1, mul_mem' a b := mul_one (1 : ℝ≥0) ▸ mul_mem_ball a b }

variable (P σ) in
def bounded : Submodule Qbar (MvPowerSeries σ Qbar) where
  carrier := {f | P.Bounded f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, add_mem_ball a b⟩
  smul_mem' := fun x _ ⟨_, a⟩ => ⟨_, smul_mem_ball x a⟩

theorem mono_mem_ball (ψ : Germ σ ι P.ring) (d) : (ψ.map P.ring.subtype).mono d ∈ P.ball σ 1 :=
  (P.unitBall σ).prod_mem fun _ _ => (P.unitBall σ).pow_mem (map_mem_ball _) _

theorem pull_mem_ball (ψ : Germ σ ι P.ring) (a : Q ∈ P.ball ι C) : (ψ.map P.ring.subtype).pull Q ∈ P.ball σ C := fun e => by
  rw [Germ.coeff_pull]; exact P.v.map_sum_le fun d _ => by simpa using mul_le_mul' (a d) (mono_mem_ball ψ d e)

theorem exists_pow_sub_mem {ρ} (h : ρ < 1) : ∃ C, ∀ {σ : Type} (x y : P.unitBall σ), x.1 - y ∈ P.ball σ ρ →
    ∀ j, x.1 ^ P.p ^ j - y ^ P.p ^ j ∈ P.ball σ (P.v P.p ^ j * C) := by
  obtain ⟨k, l⟩ := NNReal.exists_pow_lt_of_lt_one P.v_p_pos (max_lt P.v_lt h)
  have p := pow_pos P.v_p_pos k
  refine ⟨(P.v P.p ^ k)⁻¹, fun {σ} x y m => ?_⟩
  have step {j C D} (a : x.1 ^ P.p ^ j - y ^ P.p ^ j ∈ P.ball σ C) (b : x.1 ^ P.p ^ j - y ^ P.p ^ j ∈ P.ball σ D) :
      x.1 ^ P.p ^ (j + 1) - y ^ P.p ^ (j + 1) ∈ P.ball σ (C * max (P.v P.p) D) := by
    obtain ⟨u, w, e⟩ := exists_pow_sub_pow (x ^ P.p ^ j) (y ^ P.p ^ j) P.p
    replace e := congrArg Subtype.val e
    push_cast at e
    simpa [pow_succ, pow_mul, e, Nat.cast_smul_eq_nsmul] using mul_mem_ball a (add_mem_ball (smul_mem_ball (C := 1) P.p u.2) (mul_mem_ball (D := 1) b w.2))
  have a j : x.1 ^ P.p ^ j - y ^ P.p ^ j ∈ P.ball σ (max (P.v P.p) ρ ^ j) := by
    induction j with
    | zero => simpa using! (x - y).2
    | succ j a =>
      obtain ⟨w, e⟩ := sub_dvd_pow_sub_pow x y (P.p ^ j)
      exact step a (by rw [show x.1 ^ _ - y.1 ^ _ = _ from congrArg Subtype.val e]; simpa using mul_mem_ball (D := 1) m w.2)
  have small {j} (g : j ≤ k) : x.1 ^ P.p ^ j - y ^ P.p ^ j ∈ P.ball σ (P.v P.p ^ j * (P.v P.p ^ k)⁻¹) :=
    ball_mono (C := 1) ((one_le_div p).2 (pow_le_pow_of_le_one zero_le P.v_lt.le g)) (x ^ P.p ^ j - y ^ P.p ^ j).2
  intro j
  induction j with
  | zero => exact small zero_le
  | succ j b =>
    obtain g | g := lt_or_ge j k
    · exact small g
    · simpa only [max_self, mul_right_comm, pow_succ] using step b (ball_mono ((pow_le_pow_of_le_one zero_le (max_lt P.v_lt h).le g).trans l.le) (a j))

variable (P) in
def Lacunary (Q : MvPowerSeries ι Qbar) : Prop := ∀ d, coeff d Q ≠ 0 → ∃ i j, .single i (P.p ^ j) = d ∧ P.v (coeff d Q) * P.v P.p ^ j ≤ 1

theorem Lacunary.near (h : P.Lacunary Q) {ρ} (l : ρ < 1) : ∃ C, ∀ {σ : Type} {x y : Germ σ ι Qbar}, (∀ i, y i ∈ P.unitBall σ) → (∀ i, x i - y i ∈ P.ball σ ρ) →
    x.pull Q - y.pull Q ∈ P.ball σ C := (P.exists_pow_sub_mem l).imp fun C k σ x y b m e => by
  simp only [map_sub, Germ.coeff_pull, ← Finset.sum_sub_distrib, ← mul_sub]
  refine P.v.map_sum_le fun d _ => ?_
  by_cases z : coeff d Q = 0; · simp [z]
  obtain ⟨i, j, rfl, u⟩ := h d z
  have := k ⟨x i, (add_mem_cancel_right (neg_mem (b i))).1 (by rw [← sub_eq_add_neg]; exact ball_mono l.le (m i))⟩ ⟨y i, b i⟩ (m i) j e
  simpa using (mul_le_mul' le_rfl this).trans ((mul_assoc ..).ge.trans (mul_le_of_le_one_left' u))

variable (P φ) in
def twist : MvPowerSeries σ Qbar →+* MvPowerSeries σ Qbar := (expand P.p P.prime.ne_zero).toRingHom.comp (map φ)

theorem twist_apply : P.twist φ f = expand P.p P.prime.ne_zero (f.map φ) := rfl
theorem twist_eq [Finite σ] : P.twist φ f = (Germ.pow P.p).pull (f.map φ) := by rw [twist_apply, Germ.pow_pull]
theorem coeff_twist (d) : coeff (P.p • d) (P.twist φ f) = φ (coeff d f) := coeff_expand_smul _ P.prime.ne_zero ..
theorem twist_smul (x : Qbar) : P.twist φ (x • f) = φ x • P.twist φ f := by simp [twist, smul_eq_C_mul, expand_C]

theorem coeff_twist_single (i j) : coeff (.single i (P.p ^ (j + 1))) (P.twist φ f) = φ (coeff (.single i (P.p ^ j)) f) := by
  simp [← P.coeff_twist, pow_succ']

theorem exists_of_twist {d} (h : coeff d (P.twist φ f) ≠ 0) : ∃ e, coeff e f ≠ 0 ∧ P.p • e = d :=
  (support_expand_subset _ P.prime.ne_zero _ h).imp fun _ k => ⟨(map_ne_zero φ).1 k.1, k.2⟩

theorem twist_mem (o : P.Frobenius 1 φ) (h : f ∈ P.bounded σ) : P.twist φ f ∈ P.bounded σ := Exists.imp (fun C h d => by
  by_cases z : coeff d (P.twist φ f) = 0; · simp [z]
  obtain ⟨e, -, rfl⟩ := exists_of_twist z
  simpa [coeff_twist, o.v_eq] using h e) h

theorem Lacunary.map (h : P.Lacunary Q) (o : P.Frobenius 1 φ) : P.Lacunary (Q.map φ) := by simpa [Lacunary, o.v_eq] using h

theorem exists_twist_sub_aux (o : P.Frobenius 1 φ) (n : ∀ x ∈ P.K, φ x ∈ P.K) :
    ∃ ρ < 1, ∀ g : MvPowerSeries σ Qbar, (∀ d, coeff d g ∈ P.ring) → ∀ d, P.v (coeff d (P.twist φ g - g ^ P.p)) ≤ ρ := by
  refine P.exists_radius.imp fun ρ => And.imp_right fun k g m d => ?_
  obtain ⟨g, rfl⟩ : ∃ w : MvPowerSeries σ P.ring, w.map P.ring.subtype = g := ⟨fun d => ⟨_, m d⟩, rfl⟩
  have e : P.res.comp (o.restrict n) = (frobenius _ P.p).comp P.res := RingHom.ext fun x => (o.res_restrict n x).trans (by simp [frobenius_def])
  have a : (expand P.p P.prime.ne_zero (g.map (o.restrict n)) - g ^ P.p).map P.res = 0 := by
    rw [map_sub, map_pow, ← map_frobenius_expand _ P.prime.ne_zero, map_expand, map_expand, MvPowerSeries.map_map, MvPowerSeries.map_map, e, sub_self]
  have := k _ ((coeff_map P.res d _).symm.trans ((congrArg (coeff d) a).trans (map_zero _)))
  rwa [← Subring.subtype_apply, ← coeff_map, map_sub (MvPowerSeries.map _), map_pow, map_expand, MvPowerSeries.map_map,
    show P.ring.subtype.comp (o.restrict n) = φ.comp P.ring.subtype from RingHom.ext (o.coe_restrict n), ← MvPowerSeries.map_map, ← twist_apply] at this

theorem exists_twist_sub (o : P.Frobenius 1 φ) :
    ∃ ρ < 1, ∀ g : MvPowerSeries σ Qbar, (∀ d, coeff d g ∈ P.ring) → ∀ d, P.v (coeff d (P.twist φ g - g ^ P.p)) ≤ ρ := by
  obtain ⟨K, l, n⟩ := exists_normal P.K
  obtain ⟨ρ, r, k⟩ := exists_twist_sub_aux (σ := σ) (P := { P with K }) o (n φ)
  refine ⟨ρ, r, fun g m => ?_⟩
  rw [show P.twist (σ := σ) φ = twist φ { P with K } from rfl]
  exact k g fun d => (mem_ring _).2 ((P.mem_ring.1 (m d)).imp_right fun h σ i => h σ ⟨fun x m => i.fix x (l m), i.near⟩)

theorem Lacunary.pull_twist [Finite σ] (h : P.Lacunary Q) (o : P.Frobenius 1 φ) (ψ : Germ σ ι P.ring) :
    P.twist φ ((ψ.map P.ring.subtype).pull Q) - (ψ.map P.ring.subtype).pull (P.twist φ Q) ∈ P.bounded σ := by
  obtain ⟨ρ, r, k⟩ := exists_twist_sub (σ := σ) o
  rw [twist_eq, twist_eq, Germ.map_pull, ← Germ.comp_pull, ← Germ.comp_pull]
  obtain ⟨C, b⟩ := (h.map o).near r
  refine ⟨C, b (fun i => by simpa using (P.unitBall σ).pow_mem (map_mem_ball (ψ i)) P.p) fun i => ?_⟩
  rw [Germ.comp_apply, Germ.comp_apply, Germ.pow_apply, map_pow, Germ.pull_X, Germ.map_apply, ← twist_eq]
  exact k _ fun d => (coeff d (ψ i)).2

end QPlace

namespace Model
open QPlace
variable {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} {Λ : Submodule ℤ V} {P : QPlace} (X : Model A Λ P)

abbrev ev (x : X.law.Pt σ) : MvPowerSeries ι Qbar →ₐ[Qbar] MvPowerSeries σ Qbar := (x.germ.map P.ring.subtype).pull

structure IsQuasi (C : ℝ≥0) (Q : MvPowerSeries ι Qbar) : Prop where
  lin (i : ι) : P.v (coeff (.single i 1) Q) ≤ C
  add {σ : Type} (x y : X.law.Pt σ) : X.ev (x + y) Q - (X.ev x Q + X.ev y Q) ∈ P.ball σ C
  congr {σ : Type} (x y : X.law.Pt σ) : x.germ.map P.res = y.germ.map P.res → X.ev x Q - X.ev y Q ∈ P.ball σ C

def quasiLogarithms : Submodule Qbar (MvPowerSeries ι Qbar) where
  carrier := {Q | ∃ C, X.IsQuasi C Q}
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨max C D, fun i => (P.v.map_add ..).trans (max_le_max (a.lin i) (b.lin i)),
    fun x y => by convert add_mem_ball (a.add x y) (b.add x y) using 1; simp only [map_add]; abel,
    fun x y e => by simpa only [map_add, add_sub_add_comm] using add_mem_ball (a.congr x y e) (b.congr x y e)⟩
  smul_mem' := fun c _ ⟨C, a⟩ => ⟨P.v c * C, fun i => by rw [coeff_smul, map_mul]; gcongr; exact a.lin i,
    fun x y => by simpa only [map_smul, smul_sub, smul_add] using smul_mem_ball c (a.add x y),
    fun x y e => by simpa only [map_smul, smul_sub] using smul_mem_ball c (a.congr x y e)⟩

variable {X}

theorem IsQuasi.mono (h : X.IsQuasi C Q) (l : C ≤ D) : X.IsQuasi D Q :=
  ⟨fun i => (h.lin i).trans l, fun x y => ball_mono l (h.add x y), fun x y e => ball_mono l (h.congr x y e)⟩

def IsQuasi.pt (h : X.IsQuasi C Q) : X.law.Pt σ →+ MvPowerSeries σ Qbar ⧸ P.ball σ C :=
  .mk' (fun x => X.ev x Q) fun x y => QuotientAddGroup.eq_iff_sub_mem.2 (h.add x y)

theorem IsQuasi.sum (h : X.IsQuasi C Q) {I : Type} (s : Finset I) (x : I → X.law.Pt σ) : X.ev (∑ a ∈ s, x a) Q - ∑ a ∈ s, X.ev (x a) Q ∈ P.ball σ C :=
  QuotientAddGroup.eq_iff_sub_mem.1 ((map_sum h.pt x s).trans (QuotientAddGroup.mk_sum ..).symm)

variable (X) in
def cobound (Q : MvPowerSeries ι Qbar) : MvPowerSeries (ι ⊕ ι) Qbar := (X.law.add.map P.ring.subtype).pull Q - (Germ.proj .inl).pull Q - (Germ.proj .inr).pull Q

theorem cobound_mem (h : Q ∈ X.quasiLogarithms) : X.cobound Q ∈ P.bounded _ := Exists.imp (fun C h => by
  have e : Germ.pair (.proj .inl) (.proj .inr) = (.id : Germ (ι ⊕ ι) _ P.ring) := by ext1 i; cases i <;> rfl
  show _ ∈ P.ball _ C
  simpa [ev, Law.Pt.germ_add, Law.sum, e, cobound, sub_sub] using IsQuasi.add h ⟨.proj .inl⟩ ⟨.proj (σ := ι ⊕ ι) .inr⟩) h

theorem mem_quasiLogarithms (a : X.cobound Q ∈ P.bounded _) (l : P.Lacunary Q) : Q ∈ X.quasiLogarithms := by
  obtain ⟨C, a⟩ := a
  obtain ⟨ρ, r, k⟩ := P.exists_radius
  obtain ⟨D, b⟩ := l.near r
  obtain ⟨E, c⟩ := Finite.exists_le fun i => P.v (coeff (.single i 1) Q)
  refine ⟨max C (max D E), fun i => by simp [c], fun x y => ball_mono (le_max_left ..) ?_, fun x y e => ball_mono (by simp)
    (b (fun i => map_mem_ball _) fun i d => k (coeff d (x.germ i) - coeff d (y.germ i)) ((map_sub ..).trans (sub_eq_zero.2 congr(coeff d ($e i)))))⟩
  simpa [cobound, ← Germ.comp_pull, ev, Law.Pt.germ_add, Law.sum, sub_sub] using pull_mem_ball (x.germ.pair y.germ) (C := C) a

theorem twist_mem_quasiLogarithms (h : Q ∈ X.quasiLogarithms) (l : P.Lacunary Q) (o : P.Frobenius 1 φ) : P.twist φ Q ∈ X.quasiLogarithms := by
  refine (Submodule.smul_mem_iff _ P.p_ne_zero).1 (mem_quasiLogarithms ?_ fun d z => ?_)
  · convert Submodule.smul_mem _ (P.p : Qbar) (sub_mem (twist_mem o (cobound_mem h))
      (sub_mem (sub_mem (l.pull_twist o X.law.add) (l.pull_twist o (.proj .inl))) (l.pull_twist o (.proj .inr)))) using 1
    simp only [cobound, map_sub, map_smul, Germ.map_proj]; module
  · obtain ⟨e, n, rfl⟩ := exists_of_twist (right_ne_zero_of_mul ((coeff_smul ..).symm.trans_ne z))
    obtain ⟨i, j, rfl, u⟩ := l e n
    exact ⟨i, j + 1, by simp [pow_succ'], by
      rw [coeff_smul, coeff_twist, map_mul, o.v_eq]; exact le_of_eq_of_le (by ring) (mul_le_one' u (mul_le_one' P.v_lt.le P.v_lt.le))⟩

theorem pull_mem_quasiLogarithms (h : Q ∈ X.quasiLogarithms) {ψ : Germ ι ι P.ring} (o : (X.law.map P.res).IsHom (X.law.map P.res) (ψ.map P.res)) :
    (ψ.map P.ring.subtype).pull Q ∈ X.quasiLogarithms := by
  obtain ⟨C, h⟩ := h
  obtain ⟨E, c⟩ := Finite.exists_le fun i => P.v (coeff (.single i 1) ((ψ.map P.ring.subtype).pull Q))
  replace h := h.mono (le_max_left C E)
  have e {σ} (x : X.law.Pt σ) : X.ev x ((ψ.map P.ring.subtype).pull Q) = X.ev ⟨ψ.comp x.germ⟩ Q := by simp [ev, Germ.comp_pull]
  refine ⟨max C E, fun i => by simp [c], fun x y => ?_, fun x y k => ?_⟩ <;> simp only [e]
  · simpa only [sub_add_sub_cancel] using add_mem (h.congr ⟨ψ.comp (x + y).germ⟩ (⟨ψ.comp x.germ⟩ + ⟨ψ.comp y.germ⟩) (by
      simpa [Law.Pt.germ_add, Law.sum] using o.sum (x.germ.map P.res) (y.germ.map P.res))) (h.add ⟨ψ.comp x.germ⟩ ⟨ψ.comp y.germ⟩)
  · exact h.congr _ _ (by simp [k])

end Model
end SteinbergForms.Abelian
