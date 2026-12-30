import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ParameterRescaling
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Weisner

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube Global NumberField IsDedekindDomain Filter
open Grand.Limit (Divisors IsConvex)
open scoped Matrix Matrix.Norms.Operator
variable {n N p : ℕ} {c : Chain n} {x : Frame n} {g u u₀ : GL (Fin n) 𝔸} {y : Fin n → 𝔸} {r w R : ℝ}

attribute [local irreducible] duration age start stop

theorem sparse_of_stays (one : realGL u = 1) (le : win u₀ ≤ win u) (s : Stays (look (u⁻¹ • c) x)) (A : c.Atomic r) (z : p ≠ 0)
    (l : (look (u⁻¹ • c) x).time 1 r < stop (look (u⁻¹ • c) x)) (hR : ‖x.1⁻¹.1‖ ≤ R) (hw : R * (p * w) < 1) : Sparse c u₀ p w r := fun y m k b => by
  rw [look_smul] at s l
  obtain ⟨v, e⟩ := s.points_le l (x := real ((u * adelic x)⁻¹.1 *ᵥ p • y)) ⟨_, by
    rw [(atomic_smul.2 A).group_time (M := 1), mem_stab_inv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]; exact nsmul_mem m p, rfl,
    mem_window_iff_mem_lattice.1 (adelicLattice_mul_adelic.ge (le k))⟩
  have re (g : GL (Fin n) 𝔸) (y) : (real (g.1 *ᵥ y)).ofLp = (realGL g).1 *ᵥ (real y).ofLp := by rw [real_mulVec]; rfl
  replace e := congrArg WithLp.ofLp e
  rw [re, map_inv, map_mul, one, one_mul, realGL_adelic] at e
  have : ‖(ι v).ofLp‖ < 1 := by
    have := (norm_nonneg _).trans hR
    grw [e, Matrix.linfty_opNorm_mulVec, hR, Flat.norm_ofLp_le, map_nsmul, norm_nsmul_le, b, hw]
  obtain rfl : v = 0 := funext fun i => Int.abs_lt_one_iff.1 (by exact_mod_cast show |(v i : ℝ)| < 1 from (norm_le_pi_norm _ i).trans_lt this)
  have := congrArg (x.1.1 *ᵥ ·) e.symm
  simpa [z, -Matrix.coe_units_inv, -nsmul_eq_mul] using this

theorem exists_radii {A} (i : IsInt g A) (le : win u₀ ≤ win u) : ∀ᶠ K : ℝ in atTop, ∀ (c : Chain n) x z z', 0 ≤ z' → Fixes (look (u⁻¹ • c) x) g z z' →
    Stays (look (u⁻¹ • c) x) → K * z' < z → ∃ r r', c.Atomic r ∧ c.Atomic r' ∧ Early (look (u⁻¹ • c) x) r ∧ Early (look (u⁻¹ • c) x) r' ∧
      (u₀⁻¹ • c).time 1 r + z / K ≤ (u₀⁻¹ • c).time 1 r' ∧ ∃ y ∈ c.fwd.stab r, real y = 0 ∧ y ∉ win u₀ := by
  obtain ⟨a, pa, ha⟩ := i.exists_early
  obtain ⟨b, pb, hb⟩ := exists_hour_le u
  obtain ⟨d, pd, hd⟩ := exists_le_hour u₀
  filter_upwards [eventually_ge_atTop (2 * a + 1), eventually_ge_atTop (2 * a * (b * d))] with K l₁ l₂ c x z z' pz f s lt
  rw [look_smul] at f s ⊢
  have sh : c.z = 0 := by simpa using s.sharp
  have az := mul_nonneg pa.le pz
  grw [← l₁] at lt
  have z₀ : 0 < z := by linarith
  have pos : 0 < z / a := by positivity
  obtain ⟨y, m, re, out⟩ := ha f s (by linarith)
  have E : duration ((u * adelic x)⁻¹ • c) ≤ z / a / 2 :=
    (not_lt.1 fun l : z' < _ => by linarith [f.eq i s (min_lt_of_right_lt l)]).trans (by rw [div_div, le_div_iff₀ (by positivity)]; linarith)
  have dp := s.duration_pos
  unfold duration at dp
  obtain ⟨r, A, e⟩ := exists_time _ (s.mem_times (t := start ((u * adelic x)⁻¹ • c) - z / a) (by linarith))
  obtain ⟨r', A', e'⟩ := exists_time _ (s.mem_times (t := start ((u * adelic x)⁻¹ • c) - z / a / 2) (by linarith))
  have l := ((time_lt s.sharp A A').1 (by linarith)).le
  rw [← e, A.group_time (M := 1), mem_stab_inv] at m
  rw [atomic_smul] at A A'
  refine ⟨r, r', A, A', by unfold Early; linarith, by unfold Early; linarith, ?_, _, m, by rw [real_mulVec, re, map_zero],
    fun k => out (mulVec_mem_adelicLattice_iff.1 (adelicLattice_mul_adelic.ge (le k)))⟩
  have eq {r} (A : c.Atomic r) : hour c u r = hour c (u * adelic x) r := le_antisymm (hour_le sh A (by simp)) (hour_le sh A (by simp))
  have := hb sh A' l
  grw [hd sh A' l, eq A, eq A'] at this
  simp only [hour, add_sub_add_right_eq_sub] at this
  grw [← l₂, ← le_sub_iff_add_le', mul_comm 2 a, ← div_div, ← div_div z, div_le_iff₀ (by positivity)]
  linarith

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {b b' : (Fld n)ˣ} {a ϖ : 𝓞 (Fld n)} {v : HeightOneSpectrum (𝓞 (Fld n))}
  {t : Fin (frank n) → 𝓞 (Fld n)}

abbrev times (b : (Fld n)ˣ) : GL (Fin n) 𝔸 := reframe.symm (multGL n b)

def vector : (Fin (frank n) → 𝓞 (Fld n)) →+ Fin n → 𝔸 := Tube.diag.comp (coords n).vec.toAddMonoidHom

theorem vector_smul (e : b.1 = a) : vector (a • t) = (times b).1 *ᵥ vector t := by
  rw [isInt_mult e, ← Matrix.one_mulVec (a • t), Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  exact (congrArg Tube.diag (toInt_mulVec ..).symm).trans (funext ((Int.castRingHom 𝔸).map_mulVec _ _))

theorem keeps_times (f : c.IsFixed) (s : c.z = 0) (e : b.1 = a) : Tube.Keeps (view c 1) (times b) := by
  rw [times, ← conj_mult (one_mem _)]; exact (keeps_mult f s e).conj _

theorem Entered.smul (h : Entered (view c 1) (times b) r (vector t)) (f : c.IsFixed) (s : c.z = 0) (A : (view c 1).Atomic r) (a : 𝓞 (Fld n)) :
    Entered (view c 1) (times b) r (vector (a • t)) := by
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨0, by simp⟩
  obtain ⟨b', e⟩ : IsUnit (a : Fld n) := by simpa
  obtain ⟨y, m, re, k⟩ := h
  refine ⟨_, keeps_times f s e r A y m, by rw [real_mulVec, re, map_zero], ?_⟩
  have : (times b)⁻¹ * times b' = times b' * (times b)⁻¹ := by simp only [← map_inv, ← map_mul, mul_comm]
  rw [vector_smul e, ← Matrix.mulVec_sub, mem_window_iff_mem_lattice, Matrix.mulVec_mulVec, ← Units.val_mul, this, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact (isInt_mult e).le (mulVec_mem_adelicLattice_iff.2 (mem_window_iff_mem_lattice.1 k))

theorem exists_line (f : c.IsFixed) (s : c.z = 0) (e : b.1 = ϖ) (pos : 0 < c.fieldAnomaly b) (A : (view c 1).Atomic r) (m : y ∈ (view c 1).fwd.stab r)
    (re : real y = 0) (out : y ∉ win (times b)) : ∃ t, vector t ∉ win (times b) ∧ Entered (view c 1) (times b) r (vector t) := by
  obtain ⟨j, k⟩ : ∃ j : ℕ, (times b ^ j).1 *ᵥ y ∈ win (times b) := by
    have A : c.Atomic r := atomic_smul.1 A
    have lt : c.prime.valuation _ b.1 < 1 := Period.mk_lt_one.1 <| not_le.1 fun l => by
      linarith [f.fieldAnomaly_of_sharp s b, mul_nonneg (c.zFin_nonneg c.prime) (Real.log_nonneg l)]
    have cj (j : ℕ) := conj_mult (n := n) (one_mem _) (b ^ j)
    rw [view, mem_stab_inv, ← A.group_time (M := 1)] at m
    generalize 1 * ratGL (coords n).mat = Q at m cj
    have t := f.tendsto_of_mem_group 1 s (A.time_mem ..) m (by rw [real_mulVec, re, map_zero]) lt
    replace t := ((continuous_const.matrix_mulVec (A := fun _ => ((times b)⁻¹ * Q⁻¹).1.map Prod.snd) continuous_id).tendsto' 0 0 (Matrix.mulVec_zero _)).comp t
    refine (t.eventually_mem ((isOpen_lattice one_ne_zero).mem_nhds (zero_mem _))).exists.imp fun j k => ?_
    have : multIn n 𝔸f (b.1 ^ j) = (multGL n (b ^ j)).1.map Prod.snd := by rw [val_multGL, Units.val_pow_eq_pow_val]; exact Matrix.ext fun _ _ => by simp only [multIn, AlgHom.comp_apply]; rfl
    rw [Function.comp, id, this, ← finite_mulVec, ← finite_mulVec] at k
    rw [mem_window_iff_mem_lattice, times, ← map_pow, ← map_pow, ← cj]
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_assoc, SetLike.mem_coe] using k
  induction j generalizing y with
  | zero => simp [out] at k
  | succ j ih =>
    by_cases h : (times b).1 *ᵥ y ∈ win (times b)
    · obtain ⟨t, k⟩ := (isInt_mult e).dense (mulVec_mem_adelicLattice_iff.1 h)
      obtain ⟨t, rfl⟩ := (coords n).vec.surjective t
      exact ⟨t, fun h => out (by simpa [vector] using add_mem k h), y, m, re, by simpa [vector] using neg_mem k⟩
    · exact ih (keeps_times f s e r A y m) (by rw [real_mulVec, re, map_zero]) h (by rwa [Matrix.mulVec_mulVec, ← Units.val_mul, ← pow_succ])

namespace Windows
variable (W : Windows n v.asIdeal b p) {s s' : Subspace n v.asIdeal}

theorem mem : y ∈ win (W.u s) ↔ ∃ t, (fun i => Ideal.Quotient.mk _ (t i)) ∈ s ∧ y - vector t ∈ win (times b) := W.memWindow

theorem mono (l : s ≤ s') : win (W.u s) ≤ win (W.u s') := fun _ m => W.mem.2 ((W.mem.1 m).imp fun _ => .imp_left (l ·))

variable (gen : v.asIdeal = .span {ϖ}) (e : b.1 = ϖ)
include gen e

theorem vector_mem (h : ∀ i, t i ∈ v.asIdeal) : vector t ∈ win (times b) := by
  choose t' k using fun i => Ideal.mem_span_singleton.1 (gen ▸ h i)
  rw [show t = ϖ • t' from funext k, vector_smul e]
  exact mulVec_mem_adelicLattice_iff.2 (finite_diag_mem _)

theorem adelicLattice_bot_eq : win (W.u ⊥) = win (times b) := AddSubgroup.ext fun y => W.mem.trans
  ⟨fun ⟨t, z, m⟩ => by simpa using add_mem m (vector_mem gen e fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun z i)), fun m => ⟨0, by simpa using ⟨rfl, m⟩⟩⟩

theorem clears (m : ↑p ∈ v.asIdeal) : Clears p 1 (W.u s) ∧ Clears p (W.u s) 1 ∧ Clears p (W.u s') (W.u s) := by
  have le {s y} (m : y ∈ win (W.u s)) : y ∈ win 1 :=
    let ⟨t, _, m⟩ := W.mem.1 m; mem_adelicLattice_one_iff.2 (integral_of_sub (N := 1) (by simpa [vector] using (isInt_mult e).le m))
  have k : Clears p 1 (W.u s) := fun y k => by
    obtain ⟨t, k⟩ := (isInt_mult e).dense (mem_adelicLattice_one_iff.1 k)
    obtain ⟨t, rfl⟩ := (coords n).vec.surjective t
    refine W.mem.2 ⟨p • t, ?_, by rw [map_nsmul, ← nsmul_sub]; exact nsmul_mem k p⟩
    convert zero_mem s using 1
    exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using Ideal.mul_mem_right (t i) _ m)
  exact ⟨k, fun _ m => nsmul_mem (le m) _, fun _ m => k _ (le m)⟩

attribute [local instance] Ideal.Quotient.field

theorem exists_times {P : Type} [Divisors P] [NeZero N] {c : P → Chain n} (U : Flat.IsUnits c) (pp : p.Prime) (m : ↑p ∈ v.asIdeal) (good : ¬p ∣ N) (R σ : ℝ) :
    ∃ T : {l : Fin (frank n) → 𝓞 (Fld n) ⧸ v.asIdeal // l ≠ 0} → P → ℝ, (∀ l, IsConvex (T l)) ∧ ∀ᶠ K : ℝ in atTop, ∀ q l, (c q).IsFixed → (c q).z = 0 →
      0 < (c q).zp p → 0 ≤ (c q).fieldMirror.fieldAnomaly b → K * (c q).fieldMirror.fieldAnomaly b < (c q).fieldAnomaly b → (∀ l', T l q < T l' q + (c q).fieldAnomaly b / K) →
      ∀ s, l.1 ∉ s → let u (i : Bool) := W.u (bif i then s ⊔ .span _ {l.1} else s); ∀ f : Lattices n N → ℝ,
      Agree (fun i => view (inWindow (u i) (c q)) 1) (fun i => ((bif i then 1 else -1) / absDet (u i) ^ (frank n - 1)) • f) (fun _ => σ) (absDet <| u ·) 1 R 0 := by
  have := NeZero.mk pp.ne_zero
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨w, pw, hw⟩ := exists_pos_mul_lt one_pos (R * p)
  choose t ht using (Ideal.Quotient.mk_surjective (I := v.asIdeal)).comp_left (α := Fin (frank n))
  dsimp only at ht
  have bot {t} : vector t ∈ win (times b) ↔ Ideal.Quotient.mk v.asIdeal ∘ t = 0 := by
    refine ⟨fun m => ?_, fun z => vector_mem gen e fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun z i)⟩
    obtain ⟨y, k⟩ := (isInt_mult e).exists_of_mem m
    obtain ⟨y, rfl⟩ := (coords n).vec.surjective y
    obtain rfl : ϖ • y = t := by simpa [Matrix.smul_mulVec] using k
    exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (by simp [gen, Ideal.mem_span_singleton])
  choose T cv hT using fun l : {l : Fin (frank n) → 𝓞 (Fld n) ⧸ v.asIdeal // l ≠ 0} => exists_entry (p := p) (v := vector (t l)) (isUnits_view U 1) (W.real_eq ⊥) pw
    (by rw [W.adelicLattice_bot_eq gen e, bot, ht]; exact l.2) ((W.clears (s' := ⊥) gen e m).1 _ (mem_adelicLattice_one_iff.2 (finite_diag_mem _)))
  obtain ⟨K, pK, hK⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s => exists_radii (isInt_mult e) (W.mono (bot_le (a := s))))).exists
  refine ⟨T, cv, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_all.2 fun s => eventually_ge_atTop (K * (absDet (W.u s) * Real.exp (1 - σ)))]
    with L l₁ l₂ q l fix sh leg pz lt first s out u f i x lin hR inn _ near
  have ev : look ((u i)⁻¹ • view (c q) 1) x = view (c q) (reframe (u i) * Frame.toGL x) := by
    rw [look_smul, ← view_reframe, one_mul, map_mul]; rfl
  simp only [view_inWindow] at inn ⊢
  have fx := (ev ▸ inn.1).fixes_view fix (mul_mem (W.linear _) lin) e
  have det : absDet (reframe (u i) * Frame.toGL x) ≤ absDet (u i) * Real.exp (1 - σ) := by
    have : |x.1.1.det| ≤ Real.exp (1 - σ) := Real.le_exp_of_log_le (by rw [spot_span] at near; linarith [(abs_lt.1 near).1])
    simpa [reframe, Frame.toGL, absDet_adelic, absDet_pos] using this
  obtain ⟨r, r', A, A', E, E', le, y, my, re, o⟩ := hK _ (view (c q) 1) x _ _ (mul_nonneg (absDet_pos _).le pz) (ev.symm ▸ fx) inn.1
    (by grw [det, ← mul_assoc, l₂, lt])
  have sp {r} (A : (view (c q) 1).Atomic r) (E : Early (look ((u i)⁻¹ • view (c q) 1) x) r) : Sparse (view (c q) 1) (W.u ⊥) p w r :=
    sparse_of_stays (W.real_eq _) (W.mono bot_le) inn.1 A pp.ne_zero (by have := inn.1.duration_pos; unfold Early at E; unfold duration at E this; linarith) hR (by linarith)
  obtain ⟨t', z, y, my, re, k⟩ := exists_line fix sh e ((mul_nonneg (pK.le.trans l₁) pz).trans_lt lt) A my re (by rwa [← W.adelicLattice_bot_eq gen e])
  have a := (hT ⟨_, mt bot.2 z⟩ q (by simpa) r A (sp A E)).1 ⟨y, my, re, by
    rw [W.adelicLattice_bot_eq gen e, ← sub_add_sub_cancel _ (vector t'), ← map_sub]
    exact add_mem (bot.2 (by rw [map_comp_sub, ht, sub_self])) k⟩
  have en := (hT l q (by simpa) r' A' (sp A' E')).2 (by
    have := (mul_nonneg (pK.le.trans l₁) pz).trans_lt lt
    grw [← le, ← a, l₁]; exact first _)
  simp only [Entered, W.adelicLattice_bot_eq gen e] at en
  obtain ⟨i₀, i₁, r₁, r₀⟩ := related_of_entered (u := u false) (u' := u true) (x := x) (by simpa) A' pp (by simpa) good (W.real_eq _) (W.real_eq _)
    (fun y => by simpa [u, IsLocal, smul_sub, -nsmul_eq_mul] using Tendsto.sub (W.isLocal (s ⊔ .span _ {l.1}) y) (W.isLocal s y)) (W.mono le_sup_left) (fun y m => by
      obtain ⟨t', m, k⟩ := W.mem.1 m
      obtain ⟨z, mz, _, ml, eq⟩ := Submodule.mem_sup.1 m
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ml
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y', my, re, k'⟩ := Entered.smul en fix sh A' a
      refine ⟨y', my, re, W.mem.2 ⟨t' - a • t l, ?_, by convert add_mem k k' using 1; rw [map_sub]; abel⟩⟩
      change _ ∈ s
      convert mz using 1
      funext j; simp [← congrFun eq j, ← congrFun (ht l) j]) (by cases i; exacts [.inl ⟨inn, E'⟩, .inr ⟨inn, E'⟩])
  refine ⟨fun _ => x, by simp [← mul_assoc, mul_div_cancel₀, (absDet_pos _).ne'], fun j => ⟨by cases j; exacts [i₀, i₁], near, ?_⟩⟩
  have same {c g} : Related c c x x 1 (absDet (ι := Fin n) g / absDet g) 0 := by
    rw [div_self (absDet_pos g).ne']; exact related_of_scale (by simp) (by simp) (by simp)
  cases i <;> cases j
  exacts [same, r₁, r₀, same]

end Windows
end FormsAsCovers.Tests.Hecke
