import Gln.GaussianModel.RankTwo.Multipliers.Nagata.BallMass
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import Gln.GaussianModel.RankTwo.TameSystems.Quotient.PowerQuotients

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf SubsystemClass
open Varieties (quotientConst quotientConst_pos)

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {G U : ℕ → Sys (Fun K.k)} {s t v w σ δ : ℝ} {m q : ℕ} {l : Fin q → ℕ}

theorem dot_le_quot {G U C N A} {M : K.S.SystemClass₂} (g : K.S.V.family.NormLe (fun _ => G) s) (x : K.S.Fixed U) (e : G ^ m * U = sys N A) (c : K.S.V.const C) (l : C ≤ N) (n : Nef M) :
    (1 - exc C A / exc N A) * (m * dot M (K.S.cls G) - dot M (K.S.cls (sys N (A ⊔ C)))) ≤ quotientConst * s * √m * dot (1, 0) M := by
  have f := e ▸ (Fixed.pow g.1 m).mul x
  have r := (Sys.over_sys.1 f.isOver).2.2
  have q0 := quotientConst_pos
  have s0 := g.nonneg
  refine n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X y => ?_
  have d : 0 ≤ dot (1, 0) (K.S.cls X) := (K.S.nef_rulings zero_le_one).dot_nonneg (nef_cls X)
  obtain z | p := (sub_nonneg.2 (div_le_one_of_le₀ (excess_mono₃ l (le_refl A)) r.le)).eq_or_lt
  · rw [← z, zero_mul]; positivity
  have := g.cls_le_quotient (k := m) x.over ((f.pieces (.of_forall fun _ => ⟨c, l⟩) tendsto_const_nhds).2.1 (sub_pos.1 p)) p
    (.of_forall fun _ => ⟨⟨N, A, _, inf_le_right.trans le_sup_left, rfl, e.symm⟩, by simp [e, Hulls.exc_sup_eq_sub_of_le l, _root_.sub_mul, r.ne']⟩)
  replace this := Varieties.numLe_add_rulings.1 this _ (.cls fun _ => X)
  rw [Varieties.dot_rulings_cls y, map_smul, ← y.cls_fst, ← y.cls_fst] at this
  simp only [Varieties.dot_apply, ← dot_cls, smul_eq_mul] at this
  have p1 := sub_le_self 1 (div_nonneg (exc_nonneg C A) r.le)
  generalize 1 - exc C A / exc N A = ρ at *
  have root : ρ * √(m / ρ) ≤ √m := by
    rw [Real.sqrt_div m.cast_nonneg, mul_div_left_comm, Real.div_sqrt]; exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 p1)
  grw [← root, this]
  apply le_of_eq; simp; ring

structure Room (O : Origin K) (B : Ball) (l : Fin q → ℕ) (ξ : (fam K u).Cl) (v w : ℝ) : Prop where
  pos : 0 < v
  deg : (fam K u).dot (fam K u).rulings ξ < w
  square : (fam K u).dot ξ ξ - 2 * O.weight B * ∑ i, (l i : ℝ) ^ 2 = v
  thin (i) : 4 * O.degree B * l i ≤ v / w

variable (h : O.Small B) (top : Tendsto u 𝒩 atTop) (room : Room O B l ((m : ℝ) • (fam K u).cls G) v w) {Y : ℕ → SubsystemClass (Fun (K.upow (tower q)).k)}
  (y : (K.upow (tower q)).OverSub Y) (e : ∀ᶠ n in 𝒩, up (K.diag _) (G ^ m * U) n = (Y n).whole) (share : Tendsto (fun n => (Y n).share) 𝒩 (𝓝 σ))
  (σ0 : 0 < σ) (s0 : 0 < s) (δ0 : 0 < δ) (err : ∀ i, O.error (K.centres q i) B (l i • u) Y ≤ 0)
include h top room y e share σ0 s0 δ0 err

theorem vol_le_of_terms (g : (fam K u).Converges G) (r : (fam K u).Converges U) (tame : ∀ᶠ n in 𝒩, K.S.V.family.NormLe (fun _ => G n) (s * u n))
    (small : (2 * (fam K u).dot (fam K u).rulings ((fam K u).cls U) + s + quotientConst * (2 * s) * √m) * w < σ * (δ * v)) :
    (fam _ u).vol ((fam (K.upow (tower q)) u).cls fun n => (Y n).sub) ≤ (1 + δ) ^ 3 * v / 2 := by
  let f := K.diag (tower q)
  let M n := f.cl ((m : ℝ) • old u G n) - ∑ i, (l i : ℝ) • O.divisor (K.centres q i) B
  have tg := (HasTerms.cls g).smul m
  have tu := HasTerms.cls r
  have w0 := ((Varieties.Nef.cls G).smul m.cast_nonneg).total_nonneg.trans_lt room.deg
  have sq : Tendsto (fun n => dot (M n) (M n)) 𝒩 (𝓝 v) := (room.square ▸ (tg.dot top tg).sub_const _).congr fun n => (h.dot_sub_sum ..).symm
  have whole : ∀ᶠ n in 𝒩, (K.upow _).S.Fixed (Y n).whole ∧ (K.upow _).S.cls (Y n).whole = (u n : ℝ) • f.cl ((m : ℝ) • old u G n + old u U n) := by
    filter_upwards [e, g.term, r.term, top.eventually_gt_atTop 0] with n e (g : K.S.Fixed _) (r : K.S.Fixed _) p
    refine e ▸ ⟨fixed_map f ((g.pow m).mul r), (cls_map f ((g.pow m).mul r)).trans ?_⟩
    rw [← map_smul, cls_mul (g.pow m) r, cls_pow g, old, old, smul_comm (m : ℝ), ← smul_add, smul_inv_smul₀ (by positivity)]
  obtain ⟨C, bdd⟩ := (tg.add tu).bounded top
  have quot := h.cls_quot_le top (f := f) (z := K.centres q) (m := l) (fun _ => rfl) (fun i j n => by simp [h.dot_divisor_centres, n]) ⟨y, _, (g.1.pow m).mul r.1, e.mono fun _ => Eq.symm⟩
    ⟨C, (whole.and bdd).mono fun n ⟨w, b⟩ => ⟨w.1, by grw [w.2, norm_smul, ← b, mul_comm]; simp [Prod.norm_def, -map_add, -Prod.snd_add]⟩⟩ le_rfl (fun i _ => by simpa using err i) s0
  have key : ∀ᶠ n in 𝒩, letI y := old u (fun n => (Y n).sub) n
      (K.upow _).S.Fixed (Y n).sub ∧ y.1 0 + y.1 1 ≤ 2 * w * (1 + δ) ∧ dot y y ≤ (1 + δ) ^ 3 * v := by
    filter_upwards [e, y, whole, quot, tame, r.term, top.eventually_gt_atTop 0, share.eventually_const_lt σ0, sq.eventually_const_lt room.pos,
      sq.eventually_le_const (lt_mul_of_one_lt_left room.pos (lt_add_of_pos_right 1 δ0)), (tg.degree top).eventually_le_const room.deg,
      ((tg.degree top).const_mul (v / w)).eventually_lt sq (by rw [div_mul_eq_mul_div, div_lt_iff₀ w0]; exact mul_lt_mul_of_pos_left room.deg room.pos),
      (((((tu.degree top).const_mul 2).add_const _).add_const _).mul_const w).eventually_lt (share.mul (sq.const_mul δ)) small]
      with n e y whole quot tame (r : K.S.Fixed _) u0 σ0 M0 M1 deg margin small
    replace u0 : (0 : ℝ) < u n := by positivity
    have nef : Nef (M n) := h.nef_sub_sum ((nef_term_class n).smul m.cast_nonneg) (by simp) room.thin (by
      rw [h.dot_sub_sum, dot_rulings_left] at margin; simp only [Pi.one_apply] at margin; linarith)
    replace deg : (M n).1 0 + (M n).1 1 ≤ w := by rw [h.fst_sub_sum]; simpa only [dot_rulings_left, Pi.one_apply, one_mul, add_comm] using deg
    obtain ⟨C, N, A, eq⟩ := (Y n).exists_rep
    replace quot := (quot C N A eq.symm).dot nef
    rw [Surf.div, whole.2] at quot
    have ny := nef_term_class (u := u) (X := fun n => (Y n).sub) n
    have ey : (K.upow _).S.cls (Y n).sub = (u n : ℝ) • old u (fun n => (Y n).sub) n := (smul_inv_smul₀ u0.ne' _).symm
    generalize old u (fun n => (Y n).sub) n = η at *
    rw [← eq, over_subsystemClassMk] at y
    have tame' : (K.upow _).S.V.family.NormLe (fun _ => (Fun.map f.emb).sysMap (G n)) (2 * (s * u n)) := by
      have := normLe_up (u := 1) f (G := fun _ => G n) (s := s * u n); simp only [Varieties.scale_one] at this; exact this tame
    have big := dot_le_quot (m := m) tame' (fixed_map f r) (by simpa [up_apply, ← eq] using! e) y.1 y.2.1 nef
    rw [← share_subsys, eq, cls_map f tame.1, ← smul_inv_smul₀ u0.ne' (K.S.cls _), ← old] at big
    have bezout : dot (M n) (f.cl (old u U n)) ≤ 2 * dot (1, 0) (old u U n) * ((M n).1 0 + (M n).1 1) := (nef.dot_le (f.change.nef (nef_term_class n))).trans (by
      simp only [IsChange.cl_fst, dot_rulings_left, Pi.one_apply]
      have (i : Fin 2) := mul_nonneg (nef.fst_nonneg i) ((nef_term_class (u := u) (X := U) n).fst_nonneg i)
      linarith [this 0, this 1])
    have main : dot (M n) η ≤ (1 + δ) * dot (M n) (M n) := by
      have := quotientConst_pos
      have := (K.S.nef_rulings zero_le_one).dot_nonneg (nef_term_class (u := u) (X := U) n)
      have e : dot (M n) (M n) = m * dot (M n) (f.cl (old u G n)) - dot (M n) (∑ i, (l i : ℝ) • O.divisor (K.centres q i) B) := by
        rw [← dot_smul_right, ← dot_sub_right, ← map_smul]
      grw [← deg] at small
      simp only [ey, map_add, map_smul, dot_add_right, dot_sub_right, dot_smul_right, dot_rulings_left, dot_rulings_right, Pi.one_apply] at quot big
      refine le_of_mul_le_mul_left ?_ (mul_pos σ0 u0)
      linear_combination quot + big + (u n : ℝ) * (bezout + small.le - (Y n).share * e)
    have pos := nef.dot_nonneg ny
    refine ⟨whole.1.sub ⟨C, N, A, y.1, y.2.1, by simp [← eq], by simp [← eq]⟩ (by simpa [← eq, y.2.2.2.2] using σ0), le_of_mul_le_mul_left ?_ M0, le_of_mul_le_mul_left ?_ M0⟩
    · grw [nef.sq_mul_le ny, deg, main]; apply le_of_eq; ring
    · grw [hodge M0.le, main]; linear_combination (1 + δ) ^ 2 * dot (M n) (M n) * M1
  grw [Varieties.vol_eq_dot, (Balls.sq_le_of_terms top (key.mono fun n h => ⟨h.1, (nef_term_class n).norm_le.trans h.2.1⟩)).2 _ (key.mono fun _ h => h.2.2)]

noncomputable def vanishingVolumeConst : ℝ := √(32 * Varieties.heightsConst) * (1 + 2 * quotientConst)

theorem vol_le (g : (fam K u).NormLe G s) (r : (fam K u).Rational U) (m0 : 0 < m)
    (small : (2 * (fam K u).dot (fam K u).rulings ((fam K u).cls U) + vanishingVolumeConst * s * √m) * w < σ * (δ * v)) :
    (fam (K.upow (tower q)) u).Rational (fun n => (Y n).sub) ∧ (fam _ u).vol ((fam (K.upow (tower q)) u).cls fun n => (Y n).sub) ≤ (1 + δ) ^ 3 * v / 2 := by
  let f := K.diag (tower q)
  obtain ⟨G', a, a', g', tame⟩ : ∃ G', (fam K u).Incl G G' ∧ (fam K u).Incl G' G ∧ (fam K u).Converges G' ∧
      ∀ᶠ n in 𝒩, K.S.V.family.NormLe (fun _ => G' n) (√(32 * Varieties.heightsConst) * s * u n) := by
    choose N A e using fun n => (G n).exists_rep
    obtain rfl := funext e
    obtain ⟨B, -, -, a, b, c, t⟩ := g.exists_tame_terms s0
    exact ⟨_, a, b, c, (t.and (unit_eq top K)).mono fun n h => h.2 ▸ h.1⟩
  obtain ⟨U', r', b, b'⟩ := exists_converges r
  have rat := rational_up f ((g'.1.pow m).mul r'.1)
  obtain ⟨Q, N, A, N', A', move, null, eq⟩ := exists_move (incl_up f ((a.pow m).mul b)) (over_up f ((g.1.pow m).mul r).over) rat.over
  replace rat := rat.of_eventuallyEq (eq.mono fun _ h => h.2.symm)
  obtain ⟨C, ec⟩ := ((eq.and e).mono fun n h => exists_part (X := Y n * full (Q n)) (by rw [whole_mul, whole_full, ← h.2]; exact h.1.1)).choice
  have c := isSubsystem u (C := C) (N := N) (A := A) ((ec.and (y.and null.1.over)).mono fun n ⟨e, y, q⟩ => by simpa only [e] using! y.mul (over_full.2 q))
    (share.congr' ((ec.and null.1.over).mono fun n ⟨e, q⟩ => by simp [e, SubsystemClass.share.eq_1 (full _), q.pos.ne']))
  have c' := move.isSubsystem c
  have ry := rational_sub y (rational_up f ((g.1.pow m).mul r)) e share σ0
  have p := Varieties.heightsConst_pos
  have w0 := ((Varieties.Nef.cls G).smul m.cast_nonneg).total_nonneg.trans_lt room.deg
  refine ⟨ry, (vol_le_of_terms h top ((a.cls_le g.1.over g'.1).antisymm (a'.cls_le g'.1.over g.1) ▸ room) (overSub rat.over c') (eq.mono fun _ h => by rw [whole_subsystemClassMk, h.2])
    (by simpa using c'.share) σ0 (by positivity) δ0 (fun i => ?_) g' r' tame (small.trans_le' ?_)).trans_eq' (congrArg _ ?_)⟩
  · grw [move.error_le O _ B _ c, O.error_congr _ B _ ec, O.error_mul_full _ B _ y null.1.over, err]
  · grw [(fam K u).nef_rulings.dot_mono (b'.cls_le r'.1.over r), add_assoc, vanishingVolumeConst]
    gcongr (_ + ?_) * _
    linear_combination √(32 * Varieties.heightsConst) * s * (Real.one_le_sqrt.2 (Nat.one_le_cast.2 m0))
  · simp only [sub_subsystemClassMk]
    rw [← move.cls_eq c σ0 rat, ← add_zero (Varieties.cls _ fun n => (Y n).sub), ← null.cls, ← Varieties.cls_mul ry null.1]
    exact Varieties.cls_congr (ec.mono fun n e => by simpa using congr(($e).sub))

end RankTwoForms.Nagata
