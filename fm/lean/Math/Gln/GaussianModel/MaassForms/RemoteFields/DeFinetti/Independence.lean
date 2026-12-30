import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPoints
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Limit

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory GaussianFoundations.Flag Finset MeasureTheory

variable {K L : Lin} [Tensor K] [Tensor L] {e : SitedFieldEmbedding K L} {P : Shape} {M : Model P L} {j : ℕ}

theorem isFace_max {Z : Set (Model P L)} (h : IsFace Model.cut Z) {f a} (r : Rising f) (l : ∀ M ∈ Z, f M ≤ a) : IsFace Model.cut (Z ∩ {M | a ≤ f M}) := by
  refine ⟨h.closed.inter (isClosed_le continuous_const r.1), ?_⟩
  rintro M _ _ _ ⟨c, rfl, rfl, rfl⟩ ⟨m, (k : a ≤ _)⟩
  obtain ⟨x, y⟩ := h.mem ⟨c, rfl, rfl, rfl⟩ m
  have := k.trans (r.le c); have p := c.pos false; rw [Fintype.sum_bool] at this; rw [c.w_false] at this p
  refine ⟨⟨x, show a ≤ _ from ?_⟩, y, show a ≤ _ from ?_⟩ <;> nlinarith [c.pos true, l _ x, l _ y]

theorem zero_le_const (h : P.hi (some 0) = 1) (M : Model P L) : M.y (some 0) ≤ const 1 := fun t => by
  dsimp only; rw [const_apply]; split_ifs with l; exacts [le_top, ((lawSupportedIn_Icc_iff.1 (M.modelLawSupportedInIcc _)).2 t (by simpa [h] using l)).le]

variable (M j) in
def IsPower : Prop := M.y (some j) = P.statePower (M.y (some 1)) j

theorem key_le (h : M.IsPoint) (m : M.IsModule) (zero : IsPower M 0) (ih : IsPower M j) (j0 : 0 < j) :
    key j M + j * (M.y (some (j + 1))).mean ≤ j ∧ (j ≤ key j M + j * (M.y (some (j + 1))).mean → IsPower M (j + 1)) := by
  obtain ⟨E, τ, ρ, -, y⟩ := h.exists_field
  have emb := Map.isEmb_ofEmb (ι := Unit) τ.toEmb
  have pos : Pos ρ := by simpa only [← y, Pos, LawSupportedIn, emb.law] using M.pos (some 1)
  have st : IsState (P.sites {0}) ρ := ⟨fun s => τ.on_iff.1 (by simpa only [← y] using! M.on_one s), pos.isWeight,
    by rw [← emb.mean]; exact (congrArg _ y).trans m.mean⟩
  simp only [IsPower, P.statePower_zero, ← y, ← P.img_statePower pos.isWeight] at zero ih ⊢
  have j1 : (1 : ℝ) ≤ j := by simpa
  have g := ((pos.statePower P.toSpins (j + 1)).map (.ofEmb τ.toEmb)).gibbs (M.pos (some (j + 1)))
  simp only [emb.mean, (P.isState_statePower st _).mean] at g
  have l := sum_cross_le P.toSpins st pos τ (M.y (some (j + 1))) j0
  simp only [key, zero, entropy_one, ih]
  exact ⟨by nlinarith [g.1], fun k => g.2 (by nlinarith)⟩

theorem pow_le_mean (h : M.IsPoint) (p : IsPower M j) {b t : ℝ} (r : P.Rel (some j) none b) (b0 : 0 < b) (t0 : 0 ≤ t) (n : M.y (some 1) t ≠ ⊥) :
    t ^ j ≤ b * (M.y none).mean := by
  have c : Continuous fun X : M.N.Sub Unit => P.power X j := Continuous.finset_inf_apply fun _ _ => by fun_prop
  have e s : rk (M.y none s ⊓ P.power (M.y (some 1) t) j) = rk (M.y none s) * rk (P.power (M.y (some 1) t) j) := by
    refine (M.near _).isIn (P := fun X => rk (X ⊓ P.power (M.y (some 1) t) j) = rk X * rk (P.power (M.y (some 1) t) j))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun s => ?_) _
    refine (M.near _).isIn (P := fun X => rk (M.Y none s ⊓ P.power X j) = rk (M.Y none s) * rk (P.power X j)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun t => ?_) _
    have x d : IsExpr {some 1} fun M : Model P L => P.power (M.Y (some 1) t) d := by
      induction d with
      | zero => simpa using IsExpr.const (P := P) (J := {some 1}) (⊤ : L.Sub Unit)
      | succ d ih => simpa only [P.power_succ] using ih.inf (.copy _ (.var t rfl))
    rw [← h (.var (o := none) s trivial) (x j) fun M => P.indep (M.on none s) (P.on_power (M.on_Y t) j) (by simp), ← rk_reindex (.prodPUnit Unit),
      Lin.Sub.tens_unit, Lin.Sub.pow_unit]
  replace n : rk (P.power (M.y (some 1) t) j) ≠ 0 := by
    obtain ⟨E, τ, ρ, -, y⟩ := h.exists_field
    have o := M.on_one t
    rw [← show τ (ρ t) = M.y (some 1) t from y ▸ rfl] at o n ⊢
    rw [← P.map_power, τ.rk_eq, P.rk_power (τ.on_iff.1 o), ← τ.rk_eq]; exact pow_ne_zero _ (mt rk_eq_zero.1 n)
  have l := (p ▸ P.power_le_statePower (M.pos (some 1)).isWeight t0 j).trans ((M.rel r _).trans (Flag.smul_apply _ b0 _).le)
  replace e := e (t ^ j / b)
  rw [inf_eq_right.2 l, right_eq_mul₀ n] at e
  simpa [div_le_iff₀' b0] using Shadow.le_meanOn_sub bot_le (eq_of_le_of_rk_le (le_top (a := M.y none (t ^ j / b))) (by simp [e])).ge

variable {ν : Law (Model P L)} (hi : P.hi (some 0) = 1) (mean : ∀ o, ν.mean (fun M => (M.y o).mean) = 1) (k : ∀ j, 0 ≤ ν.mean (key j))
include mean

theorem law_add {f} (c : Continuous f) (x : ℝ) (o) : ν.mean (fun M => f M + x * (M.y o).mean) = ν.mean f + x := by
  refine (integral_add (ν.integrable c) ((ν.integrable (Rising.mean (.var o)).1).const_mul x)).trans (congrArg _ ?_)
  rw [integral_const_mul]; exact (congrArg _ (mean o)).trans (mul_one x)

include hi

theorem law_zero (t) : (ν.p t).y (some 0) = const 1 := eq_of_le_of_mean_le (zero_le_const hi _) (le_trans (by simp)
  (ν.eq_of_le (Rising.mean (.var (some 0))).1 (fun t => by simpa using mean_mono (zero_le_const hi (ν.p t))) (mean _).ge t).ge)

include k

theorem law_isModule (t) : (ν.p t).norm.IsModule := by
  have m t : ((ν.p t).y (some 1)).mean = 1 :=
    ν.eq_of_le (Rising.mean (.var (some 1))).1 (fun t => by simpa using (ν.p t).thin ⊤ (Class.top _)) (mean _).ge t
  have c := (Rising.pair (P := P) (K := L) (.var (some 1)) (.copy (P.move (.swap 0 1)) (.var (some 1)))).1
  refine Model.isModule_norm _ (m t) (ν.eq_of_le c (fun t => ?_) (((le_add_of_nonneg_left (k 1)).trans (law_add mean (rising_key 1).1 1 (some 2)).ge).trans
    (integral_mono (ν.integrable ((rising_key 1).add ((Rising.mean (.var (some 2))).mul zero_le_one)).1) (ν.integrable c) fun t => ?_)) t).ge
  · refine ((integrates_pair ..).le (integrates_mean _) fun s => ?_).trans (m t).le
    simpa [m t] using (ν.p t).thin _ (P.on_compl (P.on_copy ((ν.p t).on_one s) 1))
  have p := (ν.p t).pos (some 1)
  have p' := p.map (.ofEmb (P.copy 1))
  have g := ((p.times p').gibbs ((ν.p t).pos (some 2))).1
  have e : img (perm (P.move (.swap 1 1))) ((ν.p t).y (some 1)) = (ν.p t).y (some 1) := GaussianFoundations.Flag.ext fun _ => by simp [← Equiv.Perm.one_def]
  rw [mean_times p.isWeight p'.isWeight] at g
  simp only [key, sum_range_succ, sum_range_zero, law_zero hi mean, entropy_one, e, FlagTerm.eval, Nat.cast_one, Nat.reduceAdd]
  linarith [p.cross_add_le p' ((ν.p t).y (some 2))]

theorem law_face [Complete L] (rich : Rich L) (d) : ∃ Z, IsFace Model.cut Z ∧ (∀ t, (ν.p t).norm ∈ Z) ∧ (∀ M ∈ Z, M.IsModule) ∧
    ∀ M ∈ Z, M.IsPoint → ∀ j ≤ d + 1, IsPower M j := by
  induction d with
  | zero =>
    refine ⟨_, isFace_max (a := 1) Model.isFace_module (.mean (.var (some 0))) fun M _ => by simpa using mean_mono (zero_le_const hi M),
      fun t => ⟨law_isModule hi mean k t, show 1 ≤ ((ν.p t).y _).mean by simp [law_zero hi mean]⟩, fun _ => And.left, fun M m _ j l => ?_⟩
    interval_cases j
    exacts [eq_of_le_of_mean_le (zero_le_const hi M) (by simpa using m.2), (P.statePower_one (M.pos _).isWeight).symm]
  | succ d ih =>
    obtain ⟨Z, face, mem, mod, pow⟩ := ih
    have r := (rising_key (P := P) (K := L) (d + 1)).add ((Rising.mean (.var (some (d + 1 + 1)))).mul (d + 1).cast_nonneg)
    have step M m p := key_le p (mod M m) (pow M m p 0 (by simp)) (pow M m p _ le_rfl) d.succ_pos
    have le M (m : M ∈ Z) := (exists_point (e := .id L) rich rich face mod m (M.flat.family _) r).elim fun M' ⟨m, _, l, p⟩ => l.trans (step M' m p).1
    refine ⟨_, isFace_max face r le, fun t => ⟨mem t, (ν.eq_of_le r.1 (fun t => le (ν.p t).norm (mem t)) ?_ t).ge⟩, fun M m => mod M m.1, fun M m p j l => ?_⟩
    · exact (le_add_of_nonneg_left (k _)).trans (law_add mean (rising_key _).1 _ _).ge
    obtain rfl | l := l.eq_or_lt
    exacts [(step M m.1 p).2 m.2, pow M m.1 p j (by omega)]

end Maass.Remote.DeFinettiTheory
