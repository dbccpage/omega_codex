import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.ConvergentOrders
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.Main

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Filling Filling.Poles Lifting Finset AddMonoidAlgebra Filter Submodule
open Exp (order term)
open scoped NNReal NNRat
variable {n : ℕ}

structure Marked (A : Cox n) (q : ℕ) where
  Low : Bool → ℚ≥0 → A.R → Prop
  low_zero {D a} (p) : a ∈ A.sec D → Low p 0 a
  low_mono {p s t a} : Low p t a → s ≤ t → Low p s a
  low_mul {p s t a b} : Low p s a → Low p t b → Low p (s + t) (a * b)
  ϖ : ℚ≥0 → A.R
  ϖ_mem (t) : ϖ t ∈ A.sec 0
  ϖ_comm (t a) : Commute (ϖ t) a
  low_ϖ (p t) : Low p t (ϖ t)
  divide {D a t} : a ∈ A.sec D → (∀ p, Low p t a) → ∃ b ∈ A.sec D, ϖ t * b = a
  one_mem (e) : 1 ∈ A.sec (ofExp e)
  relation {J : ℕ} {ε : ℚ≥0} (k) : 2 ≤ J → 0 < ε → letI F := ofExp ((degree n q * (J * ε)) • term q k); letI E := ofExp ((2 * (J * ε)) • term q k)
    ∃ t > 0, ∃ (σ : Bool → A.R) (a : grid k J (degree n q * J) → A.R), ∃ h ∈ A.sec (F - E), (∀ m, a m ∈ A.sec (F - ofExp (∑ l, (m.1 l * ε) • term q l))) ∧
      ∀ p, σ p ∈ A.sec E ∧ Low p (3 * q * (J * ε)) (σ p) ∧ Low p t ((σ true + σ false) * h + ∑ m, a m - 1)

theorem deg_smul (t : ℚ≥0) (e : Exp n) : (t • e).deg = t • e.deg := by ext k; simp [Exp.deg, mul_sum]

namespace Marked
variable {A : Cox n} {q : ℕ} (γ : Marked A q) {p : Bool} {w w' u u' t η : ℚ≥0} {d d' : Weight} {s s' : A.Sum}

def ideal (p : Bool) (w u : ℚ≥0) (d : Weight) : Submodule ℚ A.Sum := span ℚ
  {s | ∃ D e, ∃ a ∈ A.sec D, γ.Low p u a ∧ 0 ≤ deg D ∧ (∀ k, deg D k < w) ∧ (∀ k, deg (D + ofExp e) k = d k) ∧ single (D + ofExp e) a = s}

def principal (t : ℚ≥0) (d : Weight) : Submodule ℚ A.Sum := (A.form d 0).map (.mulLeft ℚ (single 0 (γ.ϖ t)))

theorem ideal_mono (a : w ≤ w') (b : u' ≤ u) : γ.ideal p w u d ≤ γ.ideal p w' u' d :=
  span_mono fun _ ⟨D, e, x, m, l, p, h, s⟩ => ⟨D, e, x, m, γ.low_mono l b, p, fun k => (h k).trans_le a, s⟩

theorem ideal_le : γ.ideal p w u d ≤ A.form d 0 := span_mono fun _ ⟨D, e, x, m, _, p, _, d, s⟩ => ⟨D, e, x, m, p, d, zero_le, s⟩

theorem split (D D' : Poles n) (e e') : D + D' + ofExp (e + e') = D + ofExp e + (D' + ofExp e') := by rw [map_add]; abel

theorem ideal_mul : γ.ideal p w u d * γ.ideal p w' u' d' ≤ γ.ideal p (w + w') (u + u') (d + d') := (span_mul_span ..).trans_le <| span_mono <| by
  rintro _ ⟨_, ⟨D, e, a, m, l, p, h, d, rfl⟩, _, ⟨D', e', a', m', l', p', h', d', rfl⟩, rfl⟩
  exact ⟨D + D', e + e', _, A.mul_mem m m', γ.low_mul l l', by simpa using add_nonneg p p', fun k => by simpa using add_lt_add (h k) (h' k),
    fun k => by rw [split, map_add, Pi.add_apply, d, d']; rfl, by simp only [split, single_mul_single]⟩

theorem comm (t s) : Commute (single 0 (γ.ϖ t) : A.Sum) s := single_commute (fun _ => .all ..) (γ.ϖ_comm t) s

theorem mem_principal {D e a} (m : a ∈ A.sec D) (l : ∀ p, γ.Low p t a) (p : 0 ≤ deg D) (h : ∀ k, deg (D + ofExp e) k = d k) :
    single (D + ofExp e) a ∈ γ.principal t d :=
  let ⟨b, m, z⟩ := γ.divide m l; ⟨_, subset_span ⟨D, e, b, m, p, h, zero_le, rfl⟩, by simp [single_mul_single, z]⟩

theorem cover : γ.ideal p w u d * γ.ideal (!p) w' u d' ≤ γ.principal u (d + d') := (span_mul_span ..).trans_le <| span_le.2 <| by
  rintro _ ⟨_, ⟨D, e, a, m, l, o, -, d, rfl⟩, _, ⟨D', e', a', m', l', o', -, d', rfl⟩, rfl⟩
  simp only [single_mul_single, ← split]
  refine γ.mem_principal (A.mul_mem m m') (fun r => ?_) (by simpa using add_nonneg o o') fun k => by rw [split, map_add, Pi.add_apply, d, d']; rfl
  obtain rfl | rfl := r.eq_or_eq_not p
  exacts [by simpa using γ.low_mul l (γ.low_zero _ m'), by simpa using γ.low_mul (γ.low_zero _ m) l']

theorem scalar_mem (t) : single 0 (γ.ϖ t) ∈ A.form 0 0 := Cox.single_mem (γ.ϖ_mem t) (by simp)

theorem exists_pow (p : 0 < u) (t) : ∃ k : ℕ, ∃ r ∈ A.form 0 0, single 0 (γ.ϖ u) ^ k = single 0 (γ.ϖ t) * r := by
  obtain ⟨k, l⟩ := Archimedean.arch t p
  have H (k : ℕ) : γ.ϖ u ^ k ∈ A.sec 0 ∧ ∀ p, γ.Low p (k • u) (γ.ϖ u ^ k) := by
    induction k with
    | zero => simpa only [pow_zero, zero_smul] using ⟨A.one_mem, fun p => γ.low_zero p A.one_mem⟩
    | succ k h => rw [pow_succ, succ_nsmul]; exact ⟨by simpa using A.mul_mem h.1 (γ.ϖ_mem u), fun p => γ.low_mul (h.2 p) (γ.low_ϖ p u)⟩
  obtain ⟨b, m, e⟩ := γ.divide (H k).1 fun p => γ.low_mono ((H k).2 p) l
  exact ⟨k, single 0 b, Cox.single_mem m (by simp), by simp [single_mul_single, e]⟩

variable [NeZero n]

theorem mul_ideal (h : s ∈ γ.ideal p w u d) (k : s' ∈ A.form d' 0) (left : Bool) : cond left (s' * s) (s * s') ∈ γ.ideal p w u (d + d') := by
  let f : A.Sum →ₗ[ℚ] A.Sum →ₗ[ℚ] A.Sum := cond left (LinearMap.mul ℚ _).flip (LinearMap.mul ℚ _)
  suffices f s s' ∈ γ.ideal p w u (d + d') by cases left <;> exact this
  refine (span_le (p := (γ.ideal p w u (d + d')).comap (f.flip s'))).2 ?_ h
  rintro _ ⟨D, e, a, m, l, o, h, x, rfl⟩
  obtain ⟨j, top⟩ := Finite.exists_max (deg D)
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt (sub_pos.2 (h j)) (n : ℚ)
  lift δ to ℚ≥0 using pos.le
  refine A.form_le (T := (γ.ideal p w u (d + d')).comap (f _)) (δ := δ) pos (fun D' e' a' m' o' x' _ small => subset_span
    ⟨D + D', e + e', cond left (a' * a) (a * a'), ?_, ?_, by simpa using add_nonneg o o', fun k => ?_, fun k => by rw [split, map_add, Pi.add_apply, x, x']; rfl, ?_⟩) k
  · cases left; exacts [A.mul_mem m m', add_comm D' D ▸ A.mul_mem m' m]
  · cases left; exacts [by simpa using γ.low_mul l (γ.low_zero _ m'), by simpa using γ.low_mul (γ.low_zero _ m') l]
  · rw [map_add, Pi.add_apply]; linarith [top k, small k]
  · rw [split]; cases left <;> simp [f, single_mul_single, add_comm (D + _)]

theorem isIdeal (p w u) : A.scheme.forms.IsIdeal (γ.ideal p w u) :=
  ⟨fun _ => γ.ideal_le, fun h k => by rw [add_comm]; exact γ.mul_ideal k h true, fun h k => γ.mul_ideal h k false⟩

theorem isPrincipal (t) : A.scheme.forms.IsIdeal (γ.principal t) where
  le d := by rintro _ ⟨r, m, rfl⟩; simpa using A.scheme.forms.mul_mem (γ.scalar_mem t) m
  mul_left h := by rintro ⟨r, m, rfl⟩; exact ⟨_, A.scheme.forms.mul_mem h m, (γ.comm ..).left_comm _⟩
  mul_right := by rintro _ _ _ _ ⟨r, m, rfl⟩ h; exact ⟨_, A.scheme.forms.mul_mem m h, (mul_assoc ..).symm⟩

def weak (w u : ℚ≥0) : A.scheme.Cut 0 where
  ϖ := single 0 (γ.ϖ u)
  ϖ_mem := γ.scalar_mem u
  ϖ_comm := γ.comm u
  ideal p t d := if t = 0 then A.form d 0 else γ.ideal p w u d
  ideal_zero := by simp
  ideal_anti p d s t l := by dsimp only; split_ifs <;> simp_all [ideal_le]
  mul_mem {p _ _ _ _ _ _} h k := by
    split_ifs at h k with a b b
    · rw [ite_eq_left (by simp [a, b])]; exact A.scheme.forms.mul_mem h k
    · rw [ite_eq_right (by simp [b])]; exact (γ.isIdeal ..).mul_left h k
    · rw [ite_eq_right (by simp [a])]; exact (γ.isIdeal ..).mul_right h k
    · rw [ite_eq_right (by simp [a])]; exact (γ.isIdeal ..).mul_right h (γ.ideal_le k)
  cover h k := by simp only [one_ne_zero, ite_false] at h k; exact (γ.cover (mul_mem_mul h k)).imp fun _ => And.imp_right Eq.symm
  incidence := ⟨0, fun ε p => (exists_between p).imp fun δ h => ⟨h.1, h.2, fun i => ⟨0, by simp, mem_iSup_of_mem true (by
    simpa [deg_smul] using! A.scheme.mono_sec (δ • term 0 i))⟩⟩⟩

@[simp] theorem deg_term_one (i : Fin n) : (term q i).deg = ![(q : ℚ≥0), 1] := by ext k; fin_cases k <;> simp [Exp.deg, term]

theorem deg_term (t : ℚ≥0) (i : Fin n) : (t • term q i).deg = t • ![(q : ℚ≥0), 1] := by ext k; fin_cases k <;> simp [Exp.deg, term, ← mul_sum]

theorem incident {δ κ : ℚ≥0} (pos : 0 < δ) (lt : κ < 1) (k) [NeZero q] : letI N : ℕ := 8 * n * (q + 2) + 2
    ∃ u > 0, ∀ t ≤ u, ∃ c : Fin n → A.Sum, (∀ l, c l ∈ A.form ((N * δ) • term q k).deg ((κ : ℝ≥0) • order fun j => (N * δ) • term q j)) ∧
      A.scheme.mono (((N + 1) * δ) • term q k) - ∑ l ∈ {k}ᶜ, A.scheme.mono (δ • term q l) * c l ∈
        ⨆ p, γ.ideal p (3 * q * δ) (3 * q * δ) (((N + 1) * δ) • term q k).deg ⊔ γ.principal t (((N + 1) * δ) • term q k).deg := by
  obtain ⟨J, two, big⟩ := ((eventually_ge_atTop 2).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (NNRat.coe_lt_coe.2 lt))).eventually_ge_atTop (2 * n + 1))).exists
  obtain ⟨ε, pε, rfl⟩ : ∃ ε > 0, J * ε = δ := ⟨δ / J, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨u, pu, σ, a, h, mh, ma, H⟩ := γ.relation k two pε
  obtain ⟨N, hN, one⟩ : ∃ N, 8 * n * (q + 2) + 2 = N ∧ 1 ≤ N := ⟨_, rfl, by omega⟩
  have eN : degree n q = N + 1 := hN ▸ rfl
  simp only [hN, show (degree n q : ℚ≥0) = N + 1 by rw [eN, Nat.cast_succ]] at mh ma ⊢
  generalize hF : ((N + 1) * (J * ε)) • term q k = F at *
  have up {a e} (m : a ∈ A.sec (ofExp F - ofExp e)) : a ∈ A.sec (ofExp F) := by simpa using A.mul_mem m (γ.one_mem e)
  have C (m : grid k J (degree n q * J)) : ∃ l ≠ k, single (ofExp F - ofExp ((J * ε) • term q l)) (a m) ∈
      A.form ((N * (J * ε)) • term q k).deg ((κ : ℝ≥0) • order fun j => (N * (J * ε)) • term q j) := by
    obtain ⟨-, hi, lo, l, ne, le⟩ := mem_filter.1 m.2
    obtain ⟨x, e⟩ := exists_add_of_le (show Pi.single l J ≤ m.1 from fun i => by rw [Pi.single_apply]; split <;> simp [*])
    have mem := ma m
    simp only [e, Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at hi lo; rw [eN] at hi lo
    refine ⟨l, ne, Cox.single_mem_form (∑ l, (x l * ε) • term q l) ?_ (fun j => ?_) (fun j => ?_) fun v => ?_⟩
    · rw [sub_sub, ← map_add]; convert mem using 4; simp [e, add_mul, add_smul, sum_add_distrib, Pi.single_apply]
    · rw [← NNRat.coe_le_coe, ← deg_ofExp]; simp only [map_sum, Finset.sum_apply, deg_ofExp, deg_term, Pi.smul_apply, smul_eq_mul, ← NNRat.cast_sum, ← sum_mul, ← mul_assoc]
      gcongr; norm_cast; linarith
    · simp [← hF, deg_term]; ring
    · have this (l) : order (term q) v ≤ ∑ j, ∑ i, term q l j i * v.1 j i := ciInf_le' _ l
      rw [order_smul]
      calc _ = (κ * (N * J) : ℚ≥0) * (ε * order (term q) v) := by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
        _ ≤ (∑ l, x l : ℚ≥0) * (ε * order (term q) v) := by
          gcongr ((?_ : ℚ≥0) : ℝ≥0) * _; rw [← NNRat.coe_le_coe]; qify at lo one; push_cast at big ⊢; nlinarith
        _ ≤ ∑ l, x l * (ε * ∑ j, ∑ i, term q l j i * v.1 j i) := by push_cast; rw [sum_mul]; gcongr with l; exact this l
        _ = _ := by
          simp only [order, ciInf_const, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast; simp only [sum_mul, mul_sum, mul_assoc]
          rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  choose l ne C using C
  refine ⟨u, pu, fun t le => ⟨fun j => ∑ m with l m = j, single (ofExp F - ofExp ((J * ε) • term q j)) (a m), fun j => sum_mem fun m e => (mem_filter.1 e).2 ▸ C m, ?_⟩⟩
  simp only [mul_sum, single_mul_single, add_sub_cancel, one_mul]
  rw [sum_fiberwise_of_maps_to (by simp [ne])]
  have P := γ.mem_principal (t := t) (d := F.deg) (D := ofExp F) (e := 0) (sub_mem (add_mem (by simpa using A.mul_mem (add_mem (H true).1 (H false).1) mh)
    (sum_mem fun m _ => up (ma m))) (γ.one_mem F)) (fun p => γ.low_mono (H p).2.2 le) (fun _ => by simp) (by simp)
  have S (p) : single (ofExp F) (σ p * h) ∈ γ.ideal p (3 * q * (J * ε)) (3 * q * (J * ε)) F.deg := by
    obtain ⟨N, rfl⟩ := exists_add_of_le one
    have o : (1 : ℚ≥0) ≤ q := Nat.one_le_cast.2 NeZero.one_le
    have := γ.mul_ideal (w := 3 * q * (J * ε)) (d := (2 * (J * ε)) • ![(q : ℚ≥0), 1]) (d' := (N * (J * ε)) • ![(q : ℚ≥0), 1]) (subset_span ⟨_, 0, _, (H p).1, (H p).2.1, fun _ => by rw [deg_ofExp]; exact NNRat.coe_nonneg _,
      fun j => by rw [deg_ofExp, deg_term, NNRat.coe_lt_coe]; have : 0 < J * ε := (by positivity); generalize J * ε = δ at this; qify at this o; fin_cases j <;> simp <;> qify <;> nlinarith, by simp only [map_zero, add_zero, deg_ofExp, deg_term, implies_true], rfl⟩)
      (Cox.single_mem mh fun j => by simp only [← hF, map_sub, Pi.sub_apply, deg_ofExp, deg_term, Pi.smul_apply, smul_eq_mul]; push_cast; ring) false
    convert this using 2; exacts [by rw [← hF, deg_term]; push_cast; module, by simp [single_mul_single]]
  convert add_mem (mem_iSup_of_mem true (sub_mem (mem_sup_left (S true)) (mem_sup_right P)))
    (mem_iSup_of_mem (p := fun p => γ.ideal p _ _ F.deg ⊔ γ.principal t F.deg) false (mem_sup_left (S false))) using 1
  simp only [map_zero, add_zero, add_mul, ← lsingle_apply (R := ℚ), map_sub, map_add, map_sum]; abel

def step (η : ℚ≥0) (p : Bool) (t : ℚ≥0) (d : Weight) := if t = 0 then A.form d 0 else ⨆ u : Set.Icc (t ⊓ η) (2 * η), γ.ideal p u u d

omit [NeZero n] in
theorem step_le : γ.step η p t d ≤ A.form d 0 := by unfold step; split; exacts [le_rfl, iSup_le fun _ => γ.ideal_le]

omit [NeZero n] in
theorem le_step (a : t ⊓ η ≤ u) (b : u ≤ 2 * η) : γ.ideal p u u d ≤ γ.step η p t d := by
  unfold step; split; exacts [γ.ideal_le, le_iSup_of_le ⟨u, a, b⟩ le_rfl]

theorem step_mul : γ.step η p t d * γ.step η p u d' ≤ γ.step η p (t + u) (d + d') := by
  have L {x} : A.form d 0 * γ.ideal p x x d' ≤ γ.ideal p x x (d + d') := mul_le.2 fun _ h _ => (γ.isIdeal ..).mul_left h
  have R {x} : γ.ideal p x x d * A.form d' 0 ≤ γ.ideal p x x (d + d') := mul_le.2 fun _ h _ => (γ.isIdeal ..).mul_right h
  rw [step, step]; split_ifs with a b b <;> simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, a, b, zero_add, add_zero]
  · rw [step, ite_eq_left rfl]; exact mul_le.2 fun _ h _ => A.scheme.forms.mul_mem h
  · exact fun x => L.trans (γ.le_step x.2.1 x.2.2)
  · exact fun x => R.trans (γ.le_step x.2.1 x.2.2)
  intro y x
  obtain h | h := le_total η x; · grw [γ.ideal_le (d := d'), R]; exact γ.le_step (inf_le_of_right_le h) x.2.2
  obtain k | k := le_total η y; · grw [γ.ideal_le (d := d), L]; exact γ.le_step (inf_le_of_right_le k) y.2.2
  refine γ.ideal_mul.trans (γ.le_step ?_ (by grw [h, k, two_mul]))
  obtain h | h := inf_le_iff.1 x.2.1; swap; · exact inf_le_of_right_le (le_add_right h)
  exact inf_le_iff.2 ((inf_le_iff.1 y.2.1).imp (add_le_add h) le_add_left)

omit [NeZero n] in
theorem step_last (pos : 0 < η) : γ.step η p η d ≤ γ.ideal p (2 * η) η d := by
  rw [step, ite_eq_right pos.ne']; exact iSup_le fun u => γ.ideal_mono u.2.2 (by simpa using u.2.1)

def cut [NeZero q] (pos : 0 < η) (small : η * degree n q ≤ 3) (τ : ℕ → ℚ≥0) (lim : ∀ u > 0, ∀ᶠ j in atTop, τ j ≤ u) : (closed A).Cut q where
  ϖ := ↑(fun j => (single 0 (γ.ϖ (τ j)) : A.Sum))
  ϖ_mem := (near_zero _).ge (mem_eventualSubmodule.2 (.of_forall fun _ => γ.scalar_mem _))
  ϖ_comm g := g.inductionOn fun _ => congrArg Germ.ofFun (funext fun _ => γ.comm ..)
  ideal p t d := late A fun j => γ.step η p (η * t) d ⊔ γ.principal (τ j) d
  ideal_zero p d := .trans (congrArg _ (funext fun _ => by simpa [step] using (γ.isPrincipal _).le d)) (near_zero d).symm
  ideal_anti p d s t l := monotone_eventualSubmodule fun _ => sup_le_sup_right (by
    rw [step]; split_ifs with z
    · rw [step, ite_eq_left (le_zero_iff.1 (z ▸ by gcongr))]
    · exact iSup_le fun u => γ.le_step (le_trans (by gcongr) u.2.1) u.2.2) _
  mul_mem := mul_mem_eventualSubmodule fun j => mul_le.1 <| by
    rw [Submodule.sup_mul, Submodule.mul_sup, mul_add, sup_assoc]
    exact sup_le_sup γ.step_mul (sup_le (mul_le.2 fun _ h _ => (γ.isPrincipal _).mul_left (γ.step_le h))
      (mul_le.2 fun _ h _ k => (γ.isPrincipal _).mul_right h (sup_le γ.step_le ((γ.isPrincipal _).le _) k)))
  cover := by
    rintro p d d' _ _ ⟨a, rfl, h⟩ ⟨b, rfl, k⟩
    obtain ⟨r, h⟩ := Eventually.choice (r := fun j r => r ∈ A.form (d + d') 0 ∧ single 0 (γ.ϖ (τ j)) * r = a j * b j) (l := atTop) <| by
      filter_upwards [h, k, lim η pos] with j h k l
      refine (?_ : _ ≤ γ.principal (τ j) _) (mul_mem_mul h k)
      rw [Submodule.sup_mul, Submodule.mul_sup, mul_one]
      exact sup_le (sup_le ((mul_le_mul' ((γ.step_last pos).trans (γ.ideal_mono le_rfl l)) ((γ.step_last pos).trans (γ.ideal_mono le_rfl l))).trans γ.cover)
        (mul_le.2 fun _ h _ => (γ.isPrincipal _).mul_left (γ.step_le h))) (mul_le.2 fun _ h _ k => (γ.isPrincipal _).mul_right h (sup_le γ.step_le ((γ.isPrincipal _).le _) k))
    exact ⟨r, (near_zero _).ge (mem_eventualSubmodule.2 (h.mono fun _ => And.left)), Germ.coe_eq.2 (h.mono fun _ h => h.2.symm)⟩
  incidence := ⟨8 * n * (q + 2) + 2, fun ε p => by
    have := NeZero.pos q
    obtain ⟨δ, pδ, lt⟩ := exists_between (show 0 < ε ⊓ 2 * η / (3 * q) by positivity)
    refine ⟨δ, pδ, lt.trans_le inf_le_left, fun k => ?_⟩
    have H := fun κ h => γ.incident (κ := κ) pδ h k
    replace small : η * ((8 * n * (q + 2) + 2 : ℕ) + 1) ≤ 3 := mod_cast small
    generalize 8 * n * (q + 2) + 2 = N at *
    obtain ⟨c, m, h⟩ := exists_near (P := fun j c => A.scheme.mono (((N + 1) * δ) • term q k) - ∑ l ∈ {k}ᶜ, A.scheme.mono (δ • term q l) * c l ∈
      ⨆ p, γ.step η p (η * (q * (N + 1) * δ)) (((N + 1) * δ) • term q k).deg ⊔ γ.principal (τ j) (((N + 1) * δ) • term q k).deg) fun κ h =>
        let ⟨u, p, h⟩ := H κ h.2; (lim u p).mono fun j l => (h _ l).imp fun _ => And.imp_right fun h => iSup_mono (fun p => sup_le_sup_right (γ.le_step
          (inf_le_of_left_le (by grw [← small]; exact le_of_eq (by ring))) ((le_div_iff₀' (by positivity)).1 (lt.le.trans inf_le_right))) _) h
    simp only [iSup_bool_eq, mem_sup (p := _ ⊔ _)] at h
    obtain ⟨a, h⟩ := h.choice
    simp only [← deg_smul]
    refine ⟨(c ·), m, ?_⟩
    rw [Limit.coe_sum, ← add_sub_cancel (a : Germs A) (_ - _)]
    exact add_mem (mem_iSup_of_mem true (mem_eventualSubmodule.2 (h.mono fun _ => And.left))) (mem_iSup_of_mem false ⟨_ - _ - a, rfl, h.mono fun j ⟨_, z, m, e⟩ => by
      rwa [eq_sub_of_add_eq' e] at m⟩)⟩

end Marked
end SteinbergForms.Canonical.Limit
