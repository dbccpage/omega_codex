import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Smooth

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter IsLocalRing MvPowerSeries Module

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H : Matrix ι ι ℂ} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {f g : Fn ι} {q : ℕ}
  {O : ValuationSubring ℂ}

theorem Pos.exists_attains (p : Pos A H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ L : Submodule ℤ V, L.FG ∧ ∀ (q : ℕ) (O : ValuationSubring ℂ), Good A q O →
    ∀ f ∈ A.theta Λ H, nrm A q O H f = 1 → ∃ a ∈ L, 1 ≤ O.valuation (val A H f a) := by
  obtain ⟨n, K, L, θ, rfl, le, P⟩ := p.exists_smul_isPrincipalTheta Λ
  refine ⟨_, (isLattice_divide P.lattice (r := (((n + 2) * (n + 3)) ^ 2 * 2 : ℕ)) (by positivity)).fg, fun q O G f mem one => ?_⟩
  obtain ⟨m, u, big, r, dvd⟩ : ∃ m : ℕ, O.valuation m = 1 ∧ n + 2 ≤ m ∧ m ∣ (n + 2) * (n + 3) := by
    obtain h | h := isUnit_or_isUnit_of_add_one (a := -((n + 2 : ℕ) : O)) (b := (n + 3 : ℕ)) (by push_cast; ring)
    exacts [⟨n + 2, (O.valuation_eq_one_iff _).1 ((IsUnit.neg_iff _).1 h), le_rfl, by simp⟩, ⟨n + 3, (O.valuation_eq_one_iff _).1 h, by omega, by simp⟩]
  obtain ⟨θ, P, norm⟩ := G.exists_isPrincipalTheta_norm_eq_one P
  have pk := P.sec.1
  obtain ⟨k, pos, sum⟩ : ∃ k, 0 < k ∧ m ^ 2 = n + k + 1 := have := Nat.le_self_pow two_ne_zero m; ⟨m ^ 2 - n - 1, by omega, by omega⟩
  have z : (-((n + k : ℕ) : ℚ)) ≠ 0 := neg_ne_zero.2 (by positivity)
  have S := P.sec.dilate z
  have := G.neBot
  obtain ⟨x, hx, hy⟩ := ((P.sec.eventually (q := q) (O := O)).and S.eventually).exists
  replace hy := (G.le_nrm S ((-((n + k : ℕ) : ℚ))⁻¹ • x)).trans hy.ge
  rw [val_dilate, val_dilate, smul_inv_smul₀ z, hx, norm, neg_smul, Nat.cast_smul_eq_nsmul] at hy
  have T := (P.sec.tr x).pow (n := n + k) (by omega)
  have s : Sec A (n • K) f := ⟨p, Λ, ‹_›, mem⟩
  have orb := G.mem_orbit_of_le (f := tr A K x θ ^ (n + k) * tr A K (-((n + k) • x)) θ) (g := f * θ ^ (k + 1)) P u
    (by rw [sum, succ_nsmul]; exact T.mul (P.sec.tr _)) (by rw [sum, add_assoc, add_nsmul]; exact s.mul (P.sec.pow k.succ_pos))
    (fun l i => by
      obtain ⟨c, sq, e⟩ := P.signs l i
      refine ⟨c ^ (n + k + 1), by rw [pow_right_comm, sq, one_pow], ?_⟩
      have : root (A.form K x l) ^ (n + k) * root (A.form K (-((n + k) • x)) l) = 1 := by
        rw [← root_mul, ← root_add, Torus.form_neg_left, form_nsmul, root_eq_one]; exact ⟨0, by simp⟩
      rw [sum, succ_nsmul, tr_mul, tr_pow, tr_comm pk.2.1 l, tr_comm pk.2.1 l, e, map_smul, map_smul, smul_smul, smul_smul, smul_pow, smul_mul_smul_comm, mul_pow,
        mul_mul_mul_comm, this, one_mul, pow_succ])
    (by rw [sum, add_assoc, add_nsmul]; exact (Signs.of (Torus.theta_mono le mem)).mul (P.signs.pow _)) (by
      nth_rw 1 [sum, succ_nsmul, sum, add_assoc, add_nsmul K n (k + 1)]
      rw [G.nrm_mul T (P.sec.tr _), G.nrm_mul s (P.sec.pow k.succ_pos), G.nrm_pow (P.sec.tr _) (by omega), G.nrm_pow P.sec k.succ_pos, G.nrm_tr P.sec, G.nrm_tr P.sec, norm, one]
      simp)
  obtain ⟨a, i, l⟩ := exists_le_of_mem_orbit (.proj 0) orb
  refine ⟨a, ?_, le_trans ?_ (l.trans ?_)⟩
  · rw [mem_divide, Nat.cast_smul_eq_nsmul] at i ⊢
    rw [dvd, mul_pow, mul_right_comm, mul_nsmul]; exact nsmul_mem i _
  · simpa [← val_apply, hx, norm] using hy
  rw [LinearMap.proj_apply, ← val_apply, sum, add_assoc, add_nsmul, val_mul, val_pow, map_mul, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' (norm ▸ G.le_nrm P.sec a) _)

variable [DecidableEq ι] {log : Germ ι ι ℂ}

namespace Good
variable (G : Good A q O) (t : Coord A Λ O log)
include G t

theorem exists_linear (am : A.Ample Λ H) (x : V) (i : ι) :
    ∃ f ∈ integralSections A H Λ O, val A H f x = 0 ∧ ∀ j, coeff (.single j 1) (log.pull (A.jet H f x)) = if j = i then 1 else 0 := by
  obtain ⟨D, hD⟩ : ∃ D : MvPowerSeries ι ℂ →ₗ[ℂ] ι → ℂ, ∀ u j, D u j = coeff (.single j 1) (log.pull u) :=
    ⟨.pi fun j => coeff (.single j 1) ∘ₗ log.pull.toLinearMap, fun _ _ => rfl⟩
  have mul (u v) : D (u * v) = constantCoeff u • D v + constantCoeff v • D u := funext fun i => by simp [hD, coeff_single_mul]
  let L : Submodule O (ι → ℂ) :=
    { carrier := {c | ∃ f ∈ integralSections A H Λ O, val A H f x = 0 ∧ D (A.jet H f x) = c}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨f, i, z, e⟩ ⟨g, j, w, k⟩ => ⟨_, add_mem i j, by simp [z, w], by rw [jet_add i.1.1 j.1.1, map_add, e, k]⟩
      smul_mem' := fun c _ ⟨f, i, z, e⟩ => ⟨c.1 • f, Submodule.smul_mem _ c i, by simp [z], by rw [jet_smul i.1.1, map_smul, e]; rfl⟩ }
  obtain ⟨u, ⟨H', am', f, mf, g, mg, unit, ratio⟩, hu⟩ := t.onto i
  suffices D u ∈ L from let ⟨f, m, z, e⟩ := this; ⟨f, m, z, fun j => by rw [← hD, e, hD, hu, coeff_index_single_X]⟩
  obtain ⟨ζ, flat⟩ : ∃ ζ, ∀ f ∈ integralSections A H Λ O, D (A.jet H f x) - val A H f x • ζ ∈ L := by
    obtain ⟨g, i, one⟩ := G.exists_one (.of am) (am.2.of_dvd (by decide)) x
    exact ⟨D (A.jet H g x), fun f j => ⟨f + (-val A H f x) • g, add_mem j (smul_mem_of_le (by simpa using mem_bdd.1 j.2 x) i), by simp [one],
      by rw [jet_add j.1.1 (i.1.1.const_smul _), jet_smul i.1.1, map_add, map_smul]; module⟩⟩
  clear_value L
  obtain ⟨K, p, dv, rfl⟩ := (Pos.of am).exists_part 3 (d := 4) (am.2.of_dvd (by decide))
  rw [three'_nsmul] at flat
  choose e mem one using G.exists_one p dv
  obtain ⟨z, hz⟩ : ∃ z : V → ι → ℂ, ∀ a, D (A.jet K (e a) a) = z a := ⟨_, fun _ => rfl⟩
  choose c fin hc using p.tr_tr
  have jet {f} (i : f ∈ integralSections A K Λ O) (a b) : A.jet K (tr A K b f) a = c a b • A.jet K f (a + b) := by rw [jet_eq, hc, ← map_smul, ← jet_eq, jet_smul i.1.1]
  have three {f} (i : f ∈ integralSections A K Λ O) (a b) : D (A.jet K f a) + val A K f a • (z b + z (3 • x - (a + b)) - ζ) ∈ L := by
    have m := p.cube_mem i (mem b) (mem (3 • x - (a + b))) (a - x) (b - x)
    have h := flat _ m
    have d {f} (i : f ∈ integralSections A K Λ O) := differentiable_tr (A := A) (H := K) i.1.1
    rw [← constantCoeff_jet m.1.1, jet_mul ((d i _).mul (d (mem _) _)) (d (mem _) _), jet_mul (d i _) (d (mem _) _), jet i, jet (mem _), jet (mem _),
      smul_mul_smul_comm, smul_mul_smul_comm, add_sub_cancel, add_sub_cancel, show x + -(a - x + (b - x)) = 3 • x - (a + b) by abel,
      map_smul, constantCoeff_smul, smul_assoc, ← smul_sub] at h
    have r := ((fin x (a - x)).mul (fin x (b - x))).mul (fin x (-(a - x + (b - x))))
    replace h := smul_mem_of_le ((map_inv₀ ..).trans (inv_eq_one.2 (valuation_root O r))).le h
    rw [inv_smul_smul₀ r.isUnit.ne_zero] at h
    simp only [mul, map_mul, constantCoeff_jet i.1.1, constantCoeff_jet (mem _).1.1, one, hz] at h
    convert h using 1; module
  have all {f} (i : f ∈ integralSections A K Λ O) (a) : D (A.jet K f a) - val A K f a • z a ∈ L := by
    convert sub_mem (three i a 0) (smul_mem_of_le (mem_bdd.1 i.2 a) (three (mem a) a 0)) using 1
    rw [hz, one]; module
  have lin (b) (n : ℕ) : z (n • b) - z 0 - (n : ℂ) • (z b - z 0) ∈ L := by
    induction n with
    | zero => simp
    | succ n ih =>
      convert add_mem ih (sub_mem (three (mem (n • b + b)) (n • b + b) 0) (three (mem (n • b)) (n • b) b)) using 1
      rw [hz, hz, one, one, succ_nsmul, add_zero]; push_cast; module
  obtain ⟨r, an⟩ := (am.eventually_sub am'.1.1 am'.2).exists
  obtain ⟨j, k, -, sum⟩ := G.exists_square (r * 3)
  have um : O.valuation (q ^ j : ℕ) = 1 := by simp [G.valuation_eq]
  generalize q ^ j = m at um sum
  have big {f} (i : f ∈ integralSections A (m ^ 2 • K) Λ O) : D (taylor f) - f 0 • (m : ℂ) • z 0 ∈ L := by
    refine And.right (a := Differentiable ℂ f) ?_
    replace i := p.mem_span_dilate (dv.of_dvd (by decide)) um i
    induction i using Submodule.span_induction with
    | zero => exact ⟨differentiable_const _, by simp⟩
    | add f g _ _ a b => exact ⟨a.1.add b.1, by rw [taylor_add a.1 b.1, map_add, Pi.add_apply]; convert add_mem a.2 b.2 using 1; module⟩
    | smul c f _ a =>
      rw [show c • f = c.1 • f from rfl, taylor_smul _ a.1, map_smul, Pi.smul_apply, smul_assoc, ← smul_sub]
      exact ⟨a.1.const_smul _, L.smul_mem c a.2⟩
    | mem f h =>
      obtain ⟨b, d, g, i, rfl⟩ := h
      have T : HasTaylor (dilate m (tr A K b g)) ((Germ.ofMatrix ((m : ℂ) • 1)).pull (A.jet K g b)) := by
        convert (hasTaylor_jet (A := A) (H := K) i.1.1 b).linear ((m : ℂ) • 1)
        rw [dilate_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      have scale (u) : D ((Germ.ofMatrix ((m : ℂ) • 1)).pull u) = (m : ℂ) • D u := funext fun j => by
        let y : Germ ι Unit ℂ := ⟨fun _ => u - C (constantCoeff u), by simp⟩
        have : jacobian ((y.comp (.ofMatrix ((m : ℂ) • 1))).comp log) = (m : ℂ) • jacobian (y.comp log) := by simp
        simpa [hD, y, Germ.jacobian_apply, coeff_C, -Germ.jacobian_comp] using congrFun₂ this () j
      have h := all (p.translate_mem_integralSections (mem (m • b)) d) 0
      rw [val_zero, ← val_apply, one, jet_eq, tr_zero, ← jet_eq, hz] at h
      have m0 : (m : ℂ) ≠ 0 := fun z => by simp [z] at um
      refine ⟨T.differentiable, ?_⟩
      rw [T.taylor_eq, scale, dilate_apply, smul_zero, ← val_apply]
      convert add_mem (smul_mem_of_le um.le (all i b)) (smul_mem_of_le (mem_bdd.1 i.2 b) (sub_mem h (lin b m))) using 1; module
  obtain ⟨s, ms, s1⟩ := G.exists_one (.of an) (an.2.of_dvd (by decide)) 0
  have mw := mul_mem_integralSections ms (pow_mem_integralSections (mem 0) k)
  have w1 : (s * e 0 ^ k) 0 = 1 := by have := one 0; rw [val_zero] at s1 this; simp [s1, this]
  generalize s * e 0 ^ k = w at mw w1
  have h := big (f := f * w) (by convert mul_mem_integralSections mf mw using 2; rw [← sum]; module)
  have u0 : constantCoeff u = 0 := by simpa using congr(constantCoeff $hu)
  simp only [jet_eq, tr_zero, val_zero] at ratio unit
  rw [← constantCoeff_taylor (mf.1.1.mul mw.1.1), taylor_mul mf.1.1 mw.1.1, ratio] at h
  have g0 : g 0 ≠ 0 := fun z => by simp [z] at unit
  simpa [mul, u0, constantCoeff_taylor mg.1.1, constantCoeff_taylor mw.1.1, w1, g0] using smul_mem_of_le (c := (g 0)⁻¹) (by simp [unit]) h

omit G in
theorem _root_.SteinbergForms.Abelian.Reduction.Coord.exists_series (am : A.Ample Λ H) (i : f ∈ integralSections A H Λ O) (j : g ∈ integralSections A H Λ O) {a} (one : O.valuation (val A H g a) = 1) :
    ∃ u : MvPowerSeries ι O, log.pull (A.jet H f a) = u.map O.subtype * log.pull (A.jet H g a) := by
  obtain ⟨u, e⟩ := t.int _ (div_mem_ratios am i j one 0)
  refine ⟨u, .trans ?_ (congrArg (· * _) e.symm)⟩
  rw [← map_mul, ZeroMemClass.coe_zero, map_zero, add_zero, mul_assoc, MvPowerSeries.inv_mul_cancel, mul_one]
  rw [constantCoeff_jet j.1.1]; intro z; simp [z] at one

theorem zero_estimate (am : A.Ample Λ H) : ∃ c : ℕ, ∀ k > 0, ∀ a, ∀ f ∈ integralSections A (k • H) Λ O, nrm A q O (k • H) f = 1 → ∀ g ∈ integralSections A (k • H) Λ O,
    ∀ u : MvPowerSeries ι O, log.pull (A.jet (k • H) f a) = u.map O.subtype * log.pull (A.jet (k • H) g a) → u.map (residue O) ∉ deep ι _ (c * k) := by
  classical
  set d := Fintype.card ι with hd
  obtain ⟨c, small, c2⟩ := (((((tendsto_const_nhds (x := (d + 1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat).pow d |>.const_sub ((d + 1 : ℝ) ^ d)
    |>.mul_const (A.vol Λ H)).eventually (gt_mem_nhds (show ((d + 1) ^ d - (d + 1 - 0) ^ d) * A.vol Λ H < 1 by simp))).and (eventually_ge_atTop 2)).exists
  refine ⟨(d + 1) * c, fun k pos a f mf one g mg u hu deepU => ?_⟩
  obtain ⟨j, j0, sum⟩ : ∃ j, 0 < j ∧ k + j = (d + 1) * (c * k) := have : k < (d + 1) * (c * k) := (lt_mul_left pos c2).trans_le (Nat.le_mul_of_pos_left _ d.succ_pos); ⟨_, Nat.sub_pos_of_lt this, by omega⟩
  obtain ⟨σ, mσ, σ1⟩ := G.exists_one (.of am) (am.2.of_dvd (by decide)) a
  obtain ⟨τ, hτ⟩ : ∃ τ, log.pull (A.jet H σ a) = τ := ⟨_, rfl⟩
  have τ1 : constantCoeff τ = 1 := by simp [← hτ, constantCoeff_jet mσ.1.1, σ1]
  have τ0 (n : ℕ) : τ ^ n ≠ 0 := pow_ne_zero _ fun z => by simp [z] at τ1
  let R (n : ℕ) (f : Fn ι) (u : MvPowerSeries ι O) := f ∈ integralSections A (n • H) Λ O ∧ log.pull (A.jet (n • H) f a) = u.map O.subtype * τ ^ n
  have R1 : R 0 1 1 := ⟨by simpa using one_mem_integralSections, by simp⟩
  have Rmul {n f u m g v} (x : R n f u) (y : R m g v) : R (n + m) (f * g) (u * v) := by
    constructor <;> rw [add_nsmul]
    exacts [mul_mem_integralSections x.1 y.1, by rw [jet_mul x.1.1.1 y.1.1.1, map_mul, x.2, y.2, map_mul]; ring]
  have ex {n f} (p : 0 < n) (m : f ∈ integralSections A (n • H) Λ O) : ∃ u, R n f u :=
    (t.exists_series (a := a) (am.nsmul p) m (pow_mem_integralSections mσ n) (by rw [val_pow, σ1]; simp)).imp fun u e => ⟨m, by rw [e, jet_pow mσ.1.1, map_pow, hτ]⟩
  choose x mx x0 lin using G.exists_linear t am a
  choose y hy using fun i => ex (f := x i) one_pos (by simpa using mx i)
  have ey (i) : log.pull (A.jet H (x i) a) = τ * (y i).map O.subtype := by simpa [mul_comm] using (hy i).2
  let ξ : Germ ι ι O := ⟨y, fun i => by simpa [constantCoeff_jet (mx i).1.1, x0, τ1] using congr(constantCoeff $(ey i)).symm⟩
  have jac : jacobian ξ = 1 := by
    ext i l
    have := lin i l
    rw [ey, coeff_mul_deep (by simpa using ξ.const i), τ1, one_mul] at this
    exact this.trans (by simp [Matrix.one_apply, eq_comm, apply_ite])
  have back {S : Type} [CommRing S] (φ : O →+* S) (u) : (ξ.inv.map φ).pull ((ξ.map φ).pull u) = u := by
    rw [← Germ.comp_pull, ← Germ.map_comp, Germ.comp_inv (by simp [jac])]; simp
  let E (e : ι → Fin (c * k)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (e ·)
  have inj : E.Injective := fun _ _ h => funext fun i => Fin.ext congr($h i)
  have deg (e) : (E e).degree < k + j := by
    have : (E e).degree ≤ d * (c * k) := by simpa [E, Finsupp.degree_eq_sum] using Finset.sum_le_card_nsmul .univ (fun j => (e j).1) _ fun j _ => (e j).2.le
    nlinarith
  have mon (e) : ∃ f, R (k + j) f (ξ.pull (monomial (E e) 1)) := by
    have := Rmul (rel_prod (R := R) R1 Rmul hy (E e) .univ) (rel_pow (R := R) (a := 1) (b := σ) (c := 1) R1 Rmul ⟨by simpa, by simpa⟩ (k + j - (E e).degree))
    simp only [smul_eq_mul, mul_one, one_pow, ← Finsupp.degree_eq_sum, Nat.add_sub_cancel' (deg e).le] at this
    exact ⟨_, by simpa [monomial_one_eq, ξ] using this⟩
  choose M hM using mon
  have := Torus.finite_theta (am.nsmul j0).1 (am.nsmul j0).even
  have an := am.nsmul (Nat.add_pos_left pos j)
  have := Torus.finite_theta an.1 an.even
  let Φ := (Fintype.linearCombination ℂ fun e => (⟨M e, (hM e).1.1⟩ : A.theta Λ ((k + j) • H))).coprod
    (-(LinearMap.mulLeft ℂ f).restrict (p := A.theta Λ (j • H)) fun g m => by rw [add_nsmul]; exact Torus.mul_mem_theta mf.1 m)
  obtain ⟨⟨γ, v⟩, ker, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| Φ.ker_ne_bot_of_finrank_lt <| by
    rw [finrank_prod, ← Nat.cast_lt (α := ℝ), Nat.cast_add, Torus.finrank_theta an.1 an.even, Torus.finrank_theta (am.nsmul j0).1 (am.nsmul j0).even,
      Torus.vol_nsmul, Torus.vol_nsmul, sum, show (j : ℝ) = (d + 1 - (c : ℝ)⁻¹) * (c * k) by
        have : (k + j : ℝ) = (d + 1) * (c * k) := mod_cast sum
        field_simp; linarith]
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, ← hd]; push_cast
    rw [mul_pow, mul_pow (_ - _)]
    linarith [mul_lt_mul_of_pos_left small (by positivity : 0 < (c * k : ℝ) ^ d)]
  replace ker : ∑ e, γ e • M e = f * v := by simpa [Φ, Fintype.linearCombination_apply, add_neg_eq_zero, -nsmul_eq_mul] using congrArg Subtype.val ker
  have sf := Sec.of (am.nsmul pos) mf.1
  have sv := Sec.of (am.nsmul j0) v.2
  obtain ⟨e₀, n⟩ : ∃ e, γ e ≠ 0 := by
    contrapose! ne
    refine Prod.ext (funext ne) (Subtype.ext (not_not.1 fun n => G.nrm_ne_zero sv n (le_zero_iff.1 ?_)))
    rw [← one_mul (nrm ..), ← one, ← G.nrm_mul sf sv, G.nrm_le (sf.mul sv), ← ker]; simp [ne]
  have : Nonempty (ι → Fin (c * k)) := ⟨e₀⟩
  obtain ⟨e₁, max⟩ := Finite.exists_max fun e => O.valuation (γ e)
  have γ0 : γ e₁ ≠ 0 := fun z => n (by simpa [z] using max e₀)
  choose δ hδ using fun e => (O.valuation_le_iff ..).1 (max e)
  have total : R (k + j) (f * (γ e₁)⁻¹ • v.1) (ξ.pull (∑ e, δ e • monomial (E e) 1)) := by
    rw [mul_smul_comm, ← ker, Finset.smul_sum, map_sum]
    induction (Finset.univ : Finset (ι → Fin (c * k))) using Finset.cons_induction with
    | empty => simp [R]
    | cons e s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← hδ e, mul_comm, mul_smul, inv_smul_smul₀ γ0]
      refine ⟨add_mem (Submodule.smul_mem _ (δ e) (hM e).1) ih.1, ?_⟩
      rw [jet_add ((hM e).1.1.1.const_smul _) ih.1.1.1, jet_smul (hM e).1.1.1, map_add, map_smul, ih.2, (hM e).2]
      simp [smul_eq_C_mul, add_mul, mul_assoc]
  obtain ⟨w, hw⟩ := ex (f := (γ e₁)⁻¹ • v.1) j0 ⟨(A.theta ..).smul_mem _ v.2, (G.nrm_le_one (sv.smul _)).1 <| by
    rw [← one_mul (nrm ..)]; nth_rw 1 [← one]
    rw [← G.nrm_mul sf (sv.smul _), G.nrm_le_one (sf.mul (sv.smul _)), ← add_nsmul]; exact total.1.2⟩
  obtain ⟨z, hz⟩ := ex pos mg
  have eq := mul_right_cancel₀ (τ0 _) (total.2.symm.trans (Rmul (u := u * z) ⟨mf, by rw [hu, hz.2, map_mul, mul_assoc]⟩ hw).2)
  replace eq : ξ.pull (∑ e, δ e • monomial (E e) 1) = u * z * w := by ext d; exact congr(coeff d $eq)
  have h := (ξ.inv.map (residue O)).pull_deep (Ideal.mul_mem_right (w.map (residue O)) _ (Ideal.mul_mem_right (z.map (residue O)) _ deepU))
  rw [← map_mul, ← map_mul, ← eq, Germ.map_pull, back] at h
  have δ1 : δ e₁ = 1 := Subtype.ext ((mul_eq_right₀ γ0).1 (hδ e₁))
  have := mem_deep.1 h (E e₁) (by rw [mul_assoc, ← sum]; exact deg e₁)
  rw [coeff_map] at this
  simp [coeff_monomial, inj.eq_iff, δ1] at this

end Good
end SteinbergForms.Abelian.Reduction
