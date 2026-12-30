import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.FirstLinePairing
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SheafSlices

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube Global NumberField IsDedekindDomain Filter Topology Space Cusp Finset
open Grand.Limit (Divisors IsConvex)
variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] {c : P → Chain n} {τ : P → ℝ → ℝ} {σ : ℝ}

variable (n N) in
structure Good where
  v : HeightOneSpectrum (𝓞 (Fld n))
  ϖ : 𝓞 (Fld n)
  b : (Fld n)ˣ
  p : ℕ
  gen : v.asIdeal = .span {ϖ}
  eq : b.1 = ϖ
  prime : p.Prime
  mem : ↑p ∈ v.asIdeal
  good : ¬p ∣ N

namespace Good
variable (G : Good n N)

variable (Ω c) in
def Z : Ω → ℝ := fun p => (c p).fieldAnomaly G.b

variable (Ω c) in
def Z' : Ω → ℝ := fun p => max ((c p).fieldMirror.fieldAnomaly G.b) 0

variable (Ω c) in
abbrev S : Ω → ℝ := G.Z Ω c ⊓ G.Z' Ω c

def coeff (j : ℕ) : ℝ := (-1) ^ j * G.v.asIdeal.absNorm ^ j.choose 2

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem flat (h : Places Ω c τ) : (G.Z Ω c ∈ (space Ω).Convex ∧ -G.Z Ω c ∈ (space Ω).Convex) ∧
    ∃ u, G.Z' Ω c = u ⊔ 0 ∧ u ∈ (space Ω).Convex ∧ -u ∈ (space Ω).Convex := by
  have k (φ) : (fun p : Ω => (c p).G φ) ∈ (space Ω).Convex ∧ (-fun p : Ω => (c p).G φ) ∈ (space Ω).Convex :=
    ⟨⟨_, Divisors.unit_mem (h.units.unit φ), rfl⟩, _, Divisors.unit_mem (neg_mem (h.units.unit φ)), rfl⟩
  exact ⟨k _, fun p => (c p).fieldMirror.fieldAnomaly G.b, rfl, by unfold Chain.fieldAnomaly; simpa only [Chain.fieldMirror_G] using k _⟩

theorem div' (h : Places Ω c τ) : G.Z' Ω c ∈ (space Ω).Div := let ⟨_, e, c, _⟩ := (G.flat h).2; e ▸ sup_div (mem_div c) (zero_mem _)

theorem div (h : Places Ω c τ) : G.S Ω c ∈ (space Ω).Div := inf_div (mem_div (G.flat h).1.1) (G.div' h)

theorem flatOn (h : Places Ω c τ) : (space Ω).FlatOn {p | 0 < G.S Ω c p} (G.Z' Ω c) := by
  obtain ⟨u, e, a, b⟩ := (G.flat h).2
  have k (p) (s : 0 < G.S Ω c p) : G.Z' Ω c p = u p := e ▸ max_eq_left (le_of_lt (by simpa [e] using (lt_inf_iff.1 s).2))
  exact ⟨⟨u, a, k⟩, _, b, fun p s => congrArg Neg.neg (k p s)⟩

theorem eventually_flat (h : Places Ω c τ) : ∀ᶠ T in (space Ω).rich, T.Flat (G.S Ω c) (G.Z Ω c) ∧ T.Flat (G.S Ω c) (G.Z' Ω c) :=
  (Sheaves.Flat.eventually (G.div h) (mem_div (G.flat h).1.1) ⟨⟨_, (G.flat h).1.1, fun _ _ => rfl⟩, _, (G.flat h).1.2, fun _ _ => rfl⟩).and
    (Sheaves.Flat.eventually (G.div h) (G.div' h) (G.flatOn h))

theorem nonneg (h : Places Ω c τ) : 0 ≤ G.Z Ω c ∧ 0 ≤ G.Z' Ω c :=
  ⟨fun p => (h.fixed p).fieldAnomaly_nonneg (h.sharp p) (G.eq ▸ HeightOneSpectrum.valuation_le_one ..), fun _ => le_max_right ..⟩

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem not_mem : ↑N ∉ G.v.asIdeal := fun m =>
  let ⟨a, b, e⟩ := ((Nat.Prime.coprime_iff_not_dvd G.prime).2 G.good).cast (R := 𝓞 (Fld n))
  G.v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ a G.mem) (Ideal.mul_mem_left _ b m))

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem exists_zp_eq_mul_fieldAnomaly {d : ℕ} (z : d ≠ 0) : ∃ C : ℝ, (C ≠ 0 ↔ ↑d ∈ G.v.asIdeal) ∧
    ∀ c : Chain n, c.IsFixed → c.z = 0 → 0 < c.fieldAnomaly G.b → c.zp d = C * c.fieldAnomaly G.b := by
  have k {a : 𝓞 (Fld n)} (z : (a : Fld n) ≠ 0) : Real.log (FinitePlace.mk G.v (a : Fld n)) ≠ 0 ↔ a ∈ G.v.asIdeal := by
    have p : 0 < FinitePlace.mk G.v (a : Fld n) := FinitePlace.pos_iff.2 z
    rw [← (Real.log_nonpos p.le (Chain.Period.mk_le_one.2 (G.v.valuation_le_one a))).lt_iff_ne, Real.log_neg_iff p, Chain.Period.mk_lt_one]
    exact G.v.valuation_lt_one_iff_mem a
  have ne := (k (G.eq ▸ G.b.ne_zero)).2 (by simp [G.gen, Ideal.mem_span_singleton])
  refine ⟨Real.log (FinitePlace.mk G.v (d : Fld n)) / Real.log (FinitePlace.mk G.v (G.ϖ : Fld n)), ?_, fun c f s pos => ?_⟩
  · rw [div_ne_zero_iff, and_iff_left ne]; exact k (a := d) (by simpa)
  rw [← anomaly_eq s z, ← c.fieldAnomaly_rat (a := .mk0 d (by simpa)) (by simp), f.fieldAnomaly_of_sharp s]
  rw [f.fieldAnomaly_of_sharp s, G.eq] at pos ⊢
  have lt := (c.prime.valuation_lt_one_iff_mem G.ϖ).1 <| Chain.Period.mk_lt_one.1 <| not_le.1 fun l =>
    (neg_pos.1 pos).not_ge (mul_nonneg (c.zFin_nonneg c.prime) (Real.log_nonneg l))
  rw [← HeightOneSpectrum.ext (G.v.isMaximal.eq_of_le c.prime.isPrime.ne_top (by rwa [G.gen, Ideal.span_singleton_le_iff_mem])), Units.val_mk0]
  field_simp

variable [NeZero N] [NeZero n]

theorem isFibre (h : Places Ω c τ) (mass : ∀ (p : Ω) s, 0 < τ p s → min (G.Z Ω c p) (Real.exp (-s) * G.Z' Ω c p) ≤ τ p s) : IsFibre N c τ (G.S Ω c) where
  toPlaces := h
  div := G.div h
  convexOn := let ⟨_, c, e⟩ := (G.flatOn h).2; ⟨_, (space Ω).sup_mem (G.flat h).1.2 c, fun p s => (neg_inf ..).trans (congrArg _ (e s))⟩
  nonneg := le_inf (G.nonneg h).1 (G.nonneg h).2
  level p s := by
    obtain ⟨C, z, e⟩ := G.exists_zp_eq_mul_fieldAnomaly (NeZero.ne N)
    rw [e _ (h.fixed p) (h.sharp p) (lt_inf_iff.1 s).1, of_not_not (mt z.1 G.not_mem), zero_mul]
  under σ := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.exp (σ + 1))] with C a b p s _ l pos
    grw [← mass p s pos, mul_min_of_nonneg _ _ (by positivity), ← mul_assoc]
    refine min_le_min (le_mul_of_one_le_left ((G.nonneg h).1 p) a) (le_mul_of_one_le_left ((G.nonneg h).2 p) ?_)
    grw [← b, ← Real.exp_add]; exact Real.one_le_exp (by linarith [(abs_le.1 l).2])

attribute [local instance] Ideal.Quotient.field

instance : Fintype (Subspace n G.v.asIdeal) :=
  have := G.v.asIdeal.finiteQuotientOfFreeOfNeBot G.v.ne_bot; @Fintype.ofFinite _ (.of_injective _ SetLike.coe_injective)

def windows : Windows n G.v.asIdeal G.b G.p := (exists_windows G.gen G.eq G.mem).choose

def codim (s : Subspace n G.v.asIdeal) : ℕ := frank n - Module.finrank (𝓞 (Fld n) ⧸ G.v.asIdeal) s

theorem add_codim (s : Subspace n G.v.asIdeal) : Module.finrank (𝓞 (Fld n) ⧸ G.v.asIdeal) s + G.codim s = frank n :=
  Nat.add_sub_cancel' (s.finrank_le.trans (by simp))

variable {G} (h : IsFibre N c τ (G.S Ω c)) {f : Lattices n N → ℝ}

def test (s : Subspace n G.v.asIdeal) (T : Sheaves Ω) (f : Lattices n N → ℝ) (χ : T.Ob → ℝ) : T.Ob → ℝ :=
  (h.window (G.windows.linear s)).charts.net.test T f (G.S Ω c) χ

theorem isTest (w : IsSmall f σ) : ∀ᶠ T in (space Ω).rich, ∀ s a χ, T.IsTest (T.LiesOn (G.S Ω c)) a χ → ∃ b, T.IsTest (T.LiesOn (G.S Ω c)) b (test h s T f χ) :=
  eventually_all.2 fun s => (h.window (G.windows.linear s)).isTest _ w.weight fun _ => w.spot

theorem slight_leg (w : IsSmall f σ) : ∀ᶠ T in (space Ω).rich, T.HasAngles (G.S Ω c) → ∀ a χ, T.IsTest (T.LiesOn (G.S Ω c)) a χ →
    T.Slight (G.S Ω c) (G.Z' Ω c) (G.Z Ω c) (∑ s, G.coeff (G.codim s) • test h s T f χ) := by
  classical
  have := G.v.asIdeal.finiteQuotientOfFreeOfNeBot G.v.ne_bot
  have := Fintype.ofFinite (𝓞 (Fld n) ⧸ G.v.asIdeal)
  let L := {l : Fin (frank n) → 𝓞 (Fld n) ⧸ G.v.asIdeal // l ≠ 0}
  let u (x : L × Subspace n G.v.asIdeal) (i : Bool) := bif i then x.2 ⊔ .span _ {x.1.1} else x.2
  choose R sl using fun x => exists_slight_sum (fun i => h.window (G.windows.linear (u x i))) (fun i => (h.window (G.windows.linear (u x i))).charts)
    (fun i => (bif i then 1 else -1) / absDet (G.windows.u (u x i)) ^ (frank n - 1)) (fun _ => w) fun i => absDet_pos (G.windows.u (u x i))
  obtain ⟨R₀, hR⟩ := Finite.exists_le R
  obtain ⟨t, cv, ag⟩ := G.windows.exists_times G.gen G.eq h.units G.prime G.mem G.good R₀ σ
  obtain ⟨K, pK, ag⟩ := ((eventually_ge_atTop 1).and ag).exists
  have dZ := mem_div (G.flat h.1).1.1; have dZ' := G.div' h.1; have dt (l) := mem_div (Y := space Ω) ⟨_, cv l, rfl⟩
  obtain ⟨pZ, pZ'⟩ := G.nonneg h.1
  let E := G.Z Ω c - K • G.Z' Ω c
  have dE : E ∈ (space Ω).Div := by unfold E; divisor
  let F (l : L) : Ω → ℝ := K⁻¹ • G.Z Ω c - ∑ l', (t l ∘ Subtype.val - t l' ∘ Subtype.val) ⊔ 0
  have dF (l) : F l ∈ (space Ω).Div := sub_mem (Submodule.smul_mem _ _ dZ) (sum_mem fun _ _ => sup_div (sub_mem (dt _) (dt _)) (zero_mem _))
  filter_upwards [isTest h w, G.eventually_flat h.1, eventually_eff dE, eventually_inf h.div dE,
    eventually_cover F (inf_div h.div dE) dF K (fun p _ => by
      have : Nonempty L := ⟨1, fun e => one_ne_zero (congrFun e ⟨0, by linarith [h.two]⟩)⟩
      refine (Finite.exists_min (t · p)).imp fun l m => ?_
      simp [F, m, (one_pos.trans_le pK).ne', -Subtype.forall]),
    eventually_all.2 fun x : {x : L × Subspace n G.v.asIdeal // x.1.1 ∉ x.2} => sl x.1 (V := 0) (C := 0) (d := 1) (zero_mem _) le_rfl (inf_div (inf_div h.div dE) (dF x.1.1))
      (fun i => ((h.window (G.windows.linear (u x i))).under σ).mono fun _ k p s a b c => inf_le_left.trans (inf_le_left.trans (k p s a b c))) fun p s d β y m r => by
      obtain ⟨⟨-, e⟩, d⟩ := (lt_inf_iff.1 d).imp_left lt_inf_iff.1
      rw [zero_mul]
      obtain ⟨C, z, eq⟩ := G.exists_zp_eq_mul_fieldAnomaly G.prime.ne_zero
      have z' : 0 ≤ (c p).fieldMirror.fieldAnomaly G.b := ((lt_max_iff.1 (lt_inf_iff.1 s).2).resolve_right (lt_irrefl _)).le
      refine ag p x.1.1 (h.fixed p) (h.sharp p) ((Chain.fibreWeight_nonneg ..).lt_of_ne' ?_) z' (by rw [← max_eq_left z']; exact sub_pos.1 e) (fun l => ?_) x.1.2 x.2 f β y m (r.trans (hR _))
      · exact eq _ (h.fixed p) (h.sharp p) (lt_inf_iff.1 s).1 ▸ mul_ne_zero (z.2 G.mem) (lt_inf_iff.1 s).1.ne'
      simp only [F, Pi.sub_apply, Finset.sum_apply, sub_pos] at d
      rw [div_eq_inv_mul, ← sub_lt_iff_lt_add']
      exact (le_sup_left.trans (single_le_sum (f := fun l => (t x.1.1 p - t l p) ⊔ 0) (fun _ _ => le_sup_right) (mem_univ l))).trans_lt d]
    with T ts fl eff inf cover sl an a χ hχ
  obtain ⟨b, ts⟩ := exists_isTest_sum univ (G.coeff <| G.codim ·) fun s => ts s a χ hχ
  have zero := cover _ (ts.additive.mono fun _ m => m.mono fun _ _ => inf_le_left) fun l M m => by
    have on : T.LiesOn (G.S Ω c) M := m.mono fun _ _ => inf_le_left.trans inf_le_left
    obtain ⟨d, m⟩ := m
    rw [Finset.sum_apply]
    refine sum_eq_zero l.2 fun s out => ?_
    obtain ⟨C, -, k⟩ := sl ⟨(l, s), out⟩ (an.keeps .zero le_rfl) a χ hχ d
    replace k := k M on m
    rw [T.kills_zero.1 (by simpa using T.kills_cone (D := 0) ⟨zero_mem _, le_rfl⟩ M), mul_zero, abs_nonpos_iff, Fintype.sum_bool] at k
    change 1 / absDet (G.windows.u (s ⊔ _)) ^ _ * test h (s ⊔ _) T f χ M + -1 / absDet (G.windows.u s) ^ _ * test h s T f χ M = 0 at k
    have e₁ := G.add_codim s; have e₂ := G.add_codim (s ⊔ .span _ {l.1})
    have q : (G.v.asIdeal.absNorm : ℝ) ≠ 0 := mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm G.v).ne_bot
    have p := (absDet_pos (G.windows.u s)).ne'
    rw [finrank_sup_line out] at e₂
    rw [G.windows.absDet_eq, finrank_sup_line out, pow_succ', mul_div_assoc, ← G.windows.absDet_eq, mul_pow] at k
    have k : test h (s ⊔ .span _ {l.1}) T f χ M = G.v.asIdeal.absNorm ^ (frank n - 1) * test h s T f χ M := by field_simp at k; linarith
    simp only [Pi.smul_apply, smul_eq_mul, k, coeff]
    rw [show G.codim s = G.codim (s ⊔ .span _ {l.1}) + 1 by omega, show frank n - 1 = Module.finrank _ s + G.codim (s ⊔ .span _ {l.1}) from
      (Nat.sub_eq_of_eq_add (e₂.symm.trans (add_right_comm ..))), Nat.choose_succ_succ, Nat.choose_one_right,
      show Nat.card (𝓞 (Fld n) ⧸ G.v.asIdeal) = G.v.asIdeal.absNorm from rfl]
    ring
  have kp := an.keeps fl.2 pZ'
  refine (kp.add eff kp.eff ts.additive (Sheaves.Slight.zero.congr fun M a b => zero M (inf M a (by rwa [Sheaves.liesOn_sup_zero] at b)))
    (kp.slight_self ts)).of_le K (by positivity) fun p _ => ?_
  change _ ≤ K * (max (G.Z Ω c p - K * G.Z' Ω c p) 0 + _)
  linarith [le_max_left (G.Z Ω c p - K * G.Z' Ω c p) 0, le_mul_of_one_le_left (le_max_right (G.Z Ω c p - K * G.Z' Ω c p) 0) pK]

omit h in
theorem spot_hecke {v j} (g : ↑N ∉ v.asIdeal) (s : ∀ {z}, f z ≠ 0 → |spot z - σ| ≤ 1 / 4) {z} (o : hecke v j f z ≠ 0) : |spot z - (σ + j * Real.log v.asIdeal.absNorm)| ≤ 1 / 4 := by
  obtain ⟨y, o, e⟩ := exists_of_hecke g o
  simpa only [e, sub_sub, add_comm] using s o

variable (K : Charts Ω c τ N)

theorem slight_hecke_sub_sum_test {j : ℕ} {B} (w : IsSmall f σ) (w' : IsSmall (hecke G.v j f) (σ + j * Real.log G.v.asIdeal.absNorm)) (d : B ∈ (space Ω).Div)
    (un : Under τ (G.S Ω c) B (σ + j * Real.log G.v.asIdeal.absNorm)) : ∀ᶠ T in (space Ω).rich, T.HasAngles (G.S Ω c) →
    ∀ a χ, T.IsTest (T.LiesOn (G.S Ω c)) a χ → T.Slight (G.S Ω c) (G.Z Ω c) B (K.net.test T (hecke G.v j f) (G.S Ω c) χ - ∑ s with G.codim s = j, test h s T f χ) := by
  let J := Option {s // G.codim s = j}
  let u (α : J) := α.elim 1 (G.windows.u ·)
  have lin : ∀ α, reframe (u α) ∈ linearGL n := by rintro (_ | s); exacts [by simp [u], G.windows.linear _]
  have det (s : {s // G.codim s = j}) : Real.log (absDet (G.windows.u s)) = -(j * Real.log G.v.asIdeal.absNorm) := by
    have q : (G.v.asIdeal.absNorm : ℝ) ≠ 0 := mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm G.v).ne_bot
    have e := congrArg (Nat.cast (R := ℝ)) (G.add_codim s)
    rw [G.windows.absDet_eq, Real.log_div (pow_ne_zero _ q) (pow_ne_zero _ q), Real.log_pow, Real.log_pow, ← e, Nat.cast_add, s.2]; ring
  obtain ⟨R, sl⟩ := exists_slight_sum (J := J) (S := G.S Ω c) (N := N) (c := fun α => α.elim c fun s p => inWindow (G.windows.u s) (c p))
    (τ := fun α => α.elim τ fun s p t => τ p (t - Real.log (absDet (G.windows.u s)))) (Option.rec h fun s => h.window (G.windows.linear s))
    (Option.rec K fun s => (h.window (G.windows.linear s)).charts) (f := fun α => α.elim (hecke G.v j f) fun _ => f) (r := 1)
    (σ := fun α => σ + j * Real.log G.v.asIdeal.absNorm + Real.log (absDet (u α))) (fun α => α.elim 1 fun _ => -1)
    (by rintro (_ | s) <;> simpa [u, det]) fun _ => one_pos
  obtain ⟨C, -, eq⟩ := G.exists_zp_eq_mul_fieldAnomaly (d := G.p * G.p * N) (by simp [G.prime.ne_zero, NeZero.ne])
  filter_upwards [G.eventually_flat h.1, sl (C := C) (d := G.p) (mem_div (G.flat h.1).1.1) (G.nonneg h.1).1 d (by
      rintro (_ | s)
      · simpa [u]
      · exact un.mono fun _ k p t a b => k p _ a (by simpa [u, det] using b)) fun p s _ => by
    have cl (s s') := G.windows.clears (s := s) (s' := s') G.gen G.eq G.mem
    rw [show (fun α : J => view (α.elim c (fun s p => inWindow (G.windows.u s) (c p)) p) 1) = fun α => view (inWindow (u α) (c p)) 1 by
      funext α; obtain _ | s := α; exacts [by simp [u, inWindow], rfl]]
    refine agree_of_shifts (u := u) (f := fun α : J => (α.elim 1 fun _ => -1 : ℝ) • α.elim (hecke G.v j f) fun _ => f)
      (σ := σ + j * Real.log G.v.asIdeal.absNorm) (R := R) (h.fixed p) lin (by rintro (_ | s); exacts [map_one _, G.windows.real_eq _]) G.prime.ne_zero
      (by rintro (_ | s) (_ | t); exacts [fun _ m => nsmul_mem m _, (cl t t).1, (cl s s).2.1, (cl t s).2.2])
      (eq _ (h.fixed p) (h.sharp p) (lt_inf_iff.1 s).1).le fun β x m => ?_
    choose y my sh using fun α => exists_shifts (u := (u β)⁻¹ * u α) m (by simpa using mul_mem (inv_mem (lin β)) (lin α))
    choose y' _ sh' using fun s => exists_shifts (u := (u β)⁻¹ * G.windows.u s) m (by simpa using mul_mem (inv_mem (lin β)) (G.windows.linear s))
    refine ⟨fun α => α.elim (y none) (y' ·), by rintro (_ | s); exacts [sh none, sh' s], ?_⟩
    have e := (exists_windows G.gen G.eq G.mem).choose_spec N G.not_mem _ (my none) y' (fun s => by
      obtain ⟨⟨γ, a⟩, δ, b⟩ := And.intro (sh none) (sh' s)
      refine ⟨γ⁻¹ * δ, mul_left_cancel (a := (u β)⁻¹) ?_⟩
      change _ = _ * 1 * _ at a
      rw [mul_one] at a
      rw [← mul_assoc, ← a, map_mul, map_inv, mul_assoc, mul_inv_cancel_left, b, mul_assoc]; rfl) j f
    rw [sum_subtype (p := (G.codim · = j)) (F := inferInstance) _ fun s => by have := G.add_codim s; simp only [mem_filter_univ]; omega] at e
    simp [J, e]] with T fl sl an a χ t
  rw [sum_subtype (p := (G.codim · = j)) (F := inferInstance) _ (by simp)]
  simpa [J, sub_eq_add_neg, test] using sl (an.keeps fl.1 (G.nonneg h.1).1) a χ t

end Good
end FormsAsCovers.Tests.Hecke
