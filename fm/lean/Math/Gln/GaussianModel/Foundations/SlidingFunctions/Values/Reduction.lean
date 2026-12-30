import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Layers

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Stage
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (Term Light shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {I : Type*} {h u P F τ r ξ s : ℝ} {z : Z}
  {ω : PrimePlace L} {X y : L.Sub Unit}

abbrev Red (h : ℝ) (z : Z) (ω : PrimePlace L) : Type _ := (Loc ω.2 (D.thick h (Z.pos z - A.t) ω)).Sub Unit

abbrev red (h : ℝ) (z : Z) (ω : PrimePlace L) (X : L.Sub Unit) : A.Red h z ω := redAt _ _ X

structure Allows (h ξ P : ℝ) : Prop where
  thick : h ∈ Icc A.R⁻¹ (A.R / 2)
  low : A.R⁻¹ ≤ exp ξ
  far : A.R ^ 20 ≤ exp P

namespace Allows
variable {A} (a : A.Allows h ξ P)
include a
theorem pos : 0 < h := (inv_pos.2 A.R_pos).trans_le a.thick.1
theorem le : h ≤ A.R := by linarith [a.thick.2, A.big]
theorem far' : A.R ≤ exp P := (A.le_pow 20).trans a.far
theorem mono {ξ'} (l : ξ ≤ ξ') : A.Allows h ξ' P := ⟨a.1, a.2.trans (by gcongr), a.3⟩
theorem ae : ∀ᵐ z ∂onBand Z ξ, A.Allows h (Z.pos z) P := ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun _ m => a.mono m.1
end Allows

structure Maps (h : ℝ) (z : Z) (P : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop where
  light : Light (A.R ^ 6 * exp (Z.pos z - A.t)) (A.K h z) X
  lies (ω : PrimePlace L) : On A.S (U ω)
  into : Nearly (window D 1 P) A.ε fun ω =>
    exc (A.red h z ω X) (U ω ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ A.ε * (A.probe h * A.μ')

structure Matches (h : ℝ) (z : Z) (P : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop extends A.Maps h z P X U where
  rk_le : Nearly (window D 1 P) A.ε fun ω => rk (U ω) ≤ share (A.K h z) X + 2 * A.ε

omit [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.SlidingFunctions.Cells.shares_eq (N : L.Sub Unit) (x : I → L.Sub Unit) (E : Term I) : shares N x E = share N (E.eval (x · ⊔ N)) := by
  rw [share, exc, sup_of_le_left (E.le_eval fun _ => le_sup_right), shares]

theorem rk_sup_red {v : L.Place} {a} {U : (Loc v a).Sub Unit} (o : On A.S U) (k : On A.Sᶜ X) : rk (U ⊔ redAt v a X) = 1 - (1 - rk X) * (1 - rk U) := by
  have := rk_sup_add_inf U (redAt v a X); rw [rk_inf_redAt o k, Spec.rk_eq] at this; linarith

theorem share_on (p : 0 < h) (l : h ≤ A.R) (o : On A.S y) : share (A.K h z) y = rk y := by
  have := A.μ_pos; rw [share, excess_eq_rank_sub_rank_inf₂, Indep.rk_inf ⟨_, o, A.on_K h z⟩, A.rk_K p.le l, sub_sub_cancel]; field_simp; ring

variable {A} {x : I → L.Sub Unit} {U : I → ∀ ω, A.Red h z ω}

theorem At.twist (o : A.At ω) (p : 0 < h) (l : h ≤ A.R) (k : s ≤ h) (z) :
    exc (A.red h z ω (A.K s z)) (twistAt _ _ (D.thick s (Z.pos z - A.t) ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ A.ε * (A.probe h * A.μ') := by
  have ph := Marks.thick_pos o.1 p (Z.pos z - A.t); have pu := A.probe_pos_of_pos p; have := A.μ'_pos; have := A.R_pos
  have p₁ := Marks.thick_pos o.1 one_pos (Z.pos z - A.t)
  have c : A.red h z ω (A.K s z) ≤ twistAt _ _ (D.thick (s - A.probe h) (Z.pos z - A.t) ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω)) := by
    obtain n | n := le_or_gt (s - A.probe h) 0
    · simp [twistAt_eq_top ph ((thick_eq ..).trans_le (mul_nonpos_of_nonpos_of_nonneg n p₁.le))]
    · simpa only [pow_one, sup_comm] using (o.crosses (h := s) pu.le n (by simp) (k.trans l) z 1).le_sup_twistAt o.regular ph
  have d := (le_abs_self _).trans ((abs_rk_sub_le ..).trans (dist_twistAt_le (v := ω.2) ph (D.thick (s - A.probe h) (Z.pos z - A.t) ω) (D.thick s (Z.pos z - A.t) ω)))
  have e : D.thick (s - A.probe h) (Z.pos z - A.t) ω - D.thick s (Z.pos z - A.t) ω = -(A.probe h / h * D.thick h (Z.pos z - A.t) ω) := by
    unfold PrimeDivisors.thick; field_simp; ring
  rw [e, abs_neg, abs_of_pos (by positivity), mul_div_cancel_right₀ _ ph.ne'] at d
  replace d := d.trans (c := A.ε) (by grw [(testHeight_mem_Ico p).2, ← A.inv_le]; field_simp; exact A.one_le_R)
  grw [c, excess_of_ge₂ (sup_le_sup_right (twistAt_anti (sub_nonpos.1 (e.trans_le (neg_nonpos.2 (by positivity))))) _),
    A.rk_sup_red on_twistAt (A.on_K' ..), A.rk_sup_red on_twistAt (A.on_K' ..), rank_kernel_probe p l, ← d]
  linarith

theorem Maps.le_rk (a : A.Allows h (Z.pos z) P) (m : ∀ i, A.Maps h z P (x i) (U i)) (E : Term I) (n : E.size ≤ A.R) :
    Nearly (window D 1 P) (3 * E.size * A.ε) fun ω => shares (A.K h z) x E ≤ rk (E.eval (U · ω)) + 12 * E.size * A.ε := by
  have p := a.pos; have pu := A.probe_pos_of_pos p; have := A.μ'_pos; have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have := E.one_le_size
  have lies (E : Term I) (ω) := E.eval_mem (isLat_class (On A.S)) fun i => (m i).lies ω
  have into (E : Term I) : Nearly (window D 1 P) (E.size * A.ε) fun ω => exc (E.eval fun i => A.red h z ω (x i) ⊔ A.red h z ω (A.K h z))
      (E.eval (U · ω) ⊔ A.red h z ω (A.K' (A.probe h) (z * A.C.frob ω))) ≤ 2 * E.size * (A.ε * (A.probe h * A.μ')) := by
    induction E with
    | leaf i =>
      refine (m i).into.mono_ae (by simp) ((A.ae_window a.far').mono fun ω o k => (excess_sup_le₂ ..).trans ?_)
      have := o.twist p a.le le_rfl z
      rw [twistAt_eq_bot (Marks.thick_pos o.1 p _) le_rfl, bot_sup_eq] at this
      exact (add_le_add k ((excess_mono₃ le_rfl le_sup_right).trans this)).trans (by simp [two_mul])
    | sup s t u v =>
      refine (u.and v).mono (by simp [add_mul]) fun ω k => ?_
      simp only [Term.eval, Term.size]; grw [sup_sup_distrib_right, excess_sup_sup]; linarith
    | inf s t u v =>
      refine (u.and v).mono (by simp [add_mul]) fun ω k => ?_
      simp only [Term.eval, Term.size]; grw [inf_sup_redAt (lies s ω) (lies t ω) (A.on_K' ..), excess_inf_inf]; linarith
  have T := (Light.tracks (fun i => (m i).light) E).le (K := A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ)) (by
    grw [A.rk_K p.le a.le, sub_sub_cancel, n]; linarith)
  have typical := Nearly.of_meanLE (c := A.ε * (A.probe h * A.μ')) (ε := A.ε) (Marks.mean_thick (D := D) T.hasTotalLengthLeCost_dist_of_tracks p (Z.pos z - A.t) 1 P) (fun _ => dist_nonneg)
    (by positivity) (by
      grw [← a.far, ← (testHeight_mem_Ico p).1, ← A.inv_le, show A.μ ≤ 2 * A.μ' by nlinarith [A.μ_le, A.small]]
      field_simp; grw [← a.thick.1, ← A.inv_le]; field_simp; linarith [A.gap 0 8])
  refine (((into E).and typical).and (le_image (z := z) T.bdl (sub_nonneg.1 T.sharp.nonneg) a.thick a.far)).mono (by nlinarith) fun ω ⟨⟨u, v⟩, w⟩ => ?_
  have e := (excess_triangle₄ _ _ _).trans (add_le_add ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le v)) u)
  replace e := (excess_triangle₄ _ _ _).trans (add_le_add e (excess_of_ge₂ le_sup_right).le)
  rw [A.rk_sup_red (lies E ω) (A.on_K' ..), Spec.rk_eq, rank_kernel_probe p a.le] at e
  grw [shares_eq, w, share, Spec.rk_eq, rank_kernel_probe p a.le, sub_sub_cancel, e]; field_simp
  linarith [mul_le_mul_of_nonneg_left E.one_le_size (show 0 ≤ A.ε * (A.probe h * A.μ') by positivity)]

theorem Matches.same (a : A.Allows h (Z.pos z) P) (m : ∀ i, A.Matches h z P (x i) (U i)) (E : Term I) (n : E.size ≤ A.R) :
    Nearly (window D 1 P) (6 * E.size ^ 2 * A.ε) fun ω => |shares (A.K h z) x E - rk (E.eval (U · ω))| ≤ 12 * E.size ^ 2 * A.ε := by
  have one := Maps.le_rk a fun i => (m i).toMaps; have := A.ε_pos
  suffices k : Nearly (window D 1 P) (3 * E.size ^ 2 * A.ε) fun ω => rk (E.eval (U · ω)) ≤ shares (A.K h z) x E + 12 * E.size ^ 2 * A.ε by
    have := mul_le_mul_of_nonneg_right (le_self_pow₀ E.one_le_size two_ne_zero) this.le
    exact ((one E n).and k).mono (by linarith) fun ω k => abs_le.2 ⟨by linarith, by linarith⟩
  induction E with
  | leaf i => exact (m i).rk_le.mono (by simp; linarith) fun ω k => by simp [shares_eq]; linarith
  | sup s t u v | inf s t u v =>
    have l : (s.size + t.size) * A.ε ≤ 2 * (s.size * t.size) * A.ε := by gcongr ?_ * _; nlinarith [s.one_le_size, t.one_le_size]
    have e : shares (A.K h z) x (.sup s t) + shares (A.K h z) x (.inf s t) = shares (A.K h z) x s + shares (A.K h z) x t := by
      simp only [shares, Term.eval, ← add_div, sub_add_sub_comm, rk_sup_add_inf]
    have k := (u ((le_add_of_nonneg_right t.size_pos.le).trans n)).and (v ((le_add_of_nonneg_left s.size_pos.le).trans n))
    have i := k.and (one (.inf s t) n); have j := k.and (one (.sup s t) n)
    simp only [Term.size, Term.eval] at i j ⊢
    first
    | (refine i.mono (by linarith) fun ω k => ?_; linarith [rk_sup_add_inf (s.eval (U · ω)) (t.eval (U · ω))])
    | (refine j.mono (by linarith) fun ω k => ?_; linarith [rk_sup_add_inf (s.eval (U · ω)) (t.eval (U · ω))])

theorem ht_K_le (a : A.Allows h ξ P) (z) : ht (A.K h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (1 - rk (A.K h z)) := by
  simpa [A.rk_K a.pos.le a.le] using (A.ht_K a.pos.le a.le z).2

theorem Allows.flag (a : A.Allows h ξ P) (o : On A.S y) (b : Bdl y) (t : ht y ≤ A.R * exp (Z.pos z - A.t)) : A.Matches h z P y (A.red h z · y) where
  light := (Light.of_indep ⟨_, o, A.on_K ..⟩ b (A.ht_K a.pos.le a.le z).1 t (ht_K_le a z)).mono <| by
    rw [← add_mul]; gcongr; linarith [A.gap 1 6, A.gap 3 6, A.le_pow 6, A.big]
  lies _ := on_redAt o
  into := .of_forall (fun _ => (excess_eq_zero₂.2 le_sup_left).trans_le (mul_pos A.ε_pos (mul_pos (probe_pos_of_pos a.pos) A.μ'_pos)).le) A.ε_pos.le
  rk_le := .of_forall (by simp [A.share_on a.pos a.le o, A.ε_pos.le]) A.ε_pos.le

theorem Allows.average (a : A.Allows h ξ P) (z τ) : A.Matches h z P (A.Y z τ) (A.red h z · (A.Y z τ)) := a.flag (A.on_Y ..) (A.cellSubbundle ..) (A.ht_Y ..)

theorem Allows.constant (a : A.Allows h ξ P) (o : On A.S y) (n : Neutral y) (z) : A.Matches h z P y (A.red h z · y) :=
  a.flag o n.1 (n.2.trans_le (mul_pos A.R_pos (exp_pos _)).le)

theorem Allows.twist (a : A.Allows h ξ P) (m : s ∈ Icc 0 h) (z) : A.Matches h z P (A.K s z) fun ω => twistAt _ _ (D.thick s (Z.pos z - A.t) ω) := by
  have k := A.K_anti m.1 m.2 a.le z; have t := A.ht_K m.1 (m.2.trans a.le) z; have := A.μ_pos; have := A.R_pos; have p := a.pos
  refine ⟨⟨.of_le k t.1 (by grw [t.2, A.rk_K p.le a.le, sub_sub_cancel, m.2, A.pow_le 3 6]), by simp,
    .of_ae ((A.ae_window a.far').mono fun _ o => o.twist p a.le m.2 z) A.ε_pos.le⟩, .of_ae (Marks.ae_lies.mono fun ω o => ?_) A.ε_pos.le⟩
  rw [rk_twistAt _ (thick_eq (D := D) s _ ω ▸ mul_nonneg m.1 (Marks.thick_pos o one_pos _).le) (Marks.thick_le o m.1 m.2 le_rfl), thick_eq s, thick_eq h,
    mul_div_mul_right _ _ (Marks.thick_pos o one_pos _).ne', share, excess_of_ge₂ k, A.rk_K p.le a.le, A.rk_K m.1 (m.2.trans a.le), sub_sub_cancel]
  exact le_add_of_le_of_nonneg (by field_simp; linarith) (by linarith [A.ε_pos])

theorem Low.mono (l : A.Low F τ X) {F'} (k : F ≤ F') : A.Low F' τ X := ⟨l.1, l.2, fun a b c => l.3 a b (k.trans c)⟩

variable (A) in
theorem translates {Q : Z → Prop} (f : A.R ≤ exp P) (h : ∀ ξ' ≥ ξ + P, Nearly (onBand Z ξ') (A.ε ^ 2) Q) :
    Nearly (onBand Z ξ) (2 * A.ε) fun z => Nearly (window D 1 P) A.ε fun ω => Q (z * A.C.frob ω) :=
  .translates (ε := A.ε ^ 2) (fun p : Nat.Primes => log p) A.C.measurable_frob measurable_fst A.C.pos_frob
    (Marks.ae_window fun p m => .of_forall fun _ => h _ (by simpa using m.1)) A.ε_pos (by grw [A.window_le f]; linarith)

theorem Low.maps (l : A.Low F τ X) (a : A.Allows h ξ P) (f : F ≤ ξ + P) : Nearly (onBand Z ξ) (2 * A.ε) fun z =>
    ∀ γ ∈ Aut.on (L := L) A.S, A.Maps h z P (γ • X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) τ) := by
  have p := a.pos; have := A.R_pos; have := A.probe_pos_of_pos p
  refine (A.translates a.far' fun ξ' k => l.under (probe_le_inv p a.le) ?_ (f.trans k)).mono_ae le_rfl (a.ae.mono fun z a k γ o => ?_)
  · grw [k, exp_add, ← a.low, ← a.far, ← (testHeight_mem_Ico p).1, ← a.thick.1]; field_simp; linarith [A.gap 0 10]
  have n := (A.ht_K p.le a.le z).1
  refine ⟨.of_ht (by simpa using l.trimmed.bdl) n ?_, fun _ => on_redAt (Aut.on_smul o (A.on_Y ..)), k.imp fun ω k => ?_⟩
  · have e := l.trimmed.ht_sub_ht_inf_le_mul_exc n
    rw [← Aut.ht_smul γ (Bdl.inf l.trimmed.bdl n), Aut.smul_inf, Aut.smul_eq_self o (A.on_K ..)] at e
    grw [Aut.ht_smul γ l.trimmed.bdl, add_sub_right_comm, e, ht_K_le a, exc, rk_le_one (X ⊔ _), ← add_mul]
    gcongr; exact sub_nonneg.2 (rk_le_one _)
    have : 1 ≤ A.R * exp (Z.pos z) := (inv_le_iff_one_le_mul₀' A.R_pos).1 a.low
    rw [sub_eq_add_neg, exp_add]; field_simp; nlinarith [A.gap 0 3, A.gap 2 3, exp_pos (Z.pos z)]
  · rw [Under, rank_kernel_probe p a.le, sub_sub_cancel, ← Aut.excess_smul₄ γ, Aut.smul_sup, Aut.smul_eq_self o (A.on_K' ..), sup_comm] at k
    rw [← redAt_sup_indep ⟨_, Aut.on_smul o (A.on_Y ..), A.on_K' ..⟩]; exact (excess_redAt_le ..).trans k

theorem share_smul {γ : Aut L} (o : γ ∈ Aut.on A.S) : share (A.K h z) (γ • X) = share (A.K h z) X := by
  rw [share, share, ← Aut.excess_smul₄ γ (X := X), Aut.smul_eq_self o (A.on_K ..)]

theorem Level.matches (l : A.Level τ r X) (a : A.Allows h ξ P) : Nearly (onBand Z ξ) (5 * A.ε) fun z => Z.pos z ∈ A.free →
    ∀ γ ∈ Aut.on (L := L) A.S, A.Matches h z P (γ • X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) τ) := by
  have := A.R_pos
  have f : A.R ^ 7 ≤ exp (ξ + P) := by grw [exp_add, ← a.low, ← a.far]; field_simp; exact one_le_pow₀ A.one_le_R
  exact (((l.maps a (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).and (A.translates (ξ := ξ) a.far' fun _ k => l.rk_eq (by grw [k, f]))).and
    (l.le_share ξ ⟨a.thick.1, a.le⟩)).mono (by linarith) fun z ⟨⟨u, v⟩, w⟩ m γ o =>
      ⟨u γ o, v.imp fun ω k => by rw [share_smul o, Spec.rk_eq, Aut.rk_smul]; linarith [w m, le_of_abs_le k]⟩

theorem Level.share_le {Ξ} (l : A.Level τ r X) (k : A.Low F τ Ξ) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (low : A.R⁻¹ ≤ exp ξ) :
    Nearly (onBand Z ξ) (4 * A.ε) fun z => share (A.K h z) Ξ ≤ r + 13 * A.ε := by
  obtain ⟨P, f, g, e⟩ := ((tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20)).and ((tendsto_atTop_add_const_left _ ξ tendsto_id).eventually
    ((eventually_ge_atTop F).and (tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 7))))).exists
  have a : A.Allows h ξ P := ⟨m, low, f⟩
  refine ((k.maps a g).and (A.translates (ξ := ξ) a.far' fun _ k => l.rk_eq (e.trans (exp_le_exp.2 k)))).mono_ae (by linarith) (a.ae.mono fun z a ⟨u, v⟩ => ?_)
  obtain ⟨ω, x, y⟩ := ((Maps.le_rk a (fun _ : Unit => u 1 (one_mem _)) (.leaf ()) A.one_le_R).and v).exists
    (by simp; linarith [(abs_le.1 (A.weight a.far')).1, A.small])
  simp [shares_eq] at x; linarith [le_of_abs_le y]

theorem HasLevels.grid (l : A.HasLevels) {δ : ℝ} (k : A.ε ≤ δ) (c : ℝ) :
    ∃ (τ r : ℕ → ℝ) (X : ℕ → L.Sub Unit), (∀ k : ℕ, τ k ∈ Icc (c - δ + k * δ) (c + k * δ)) ∧ ∀ k, A.Level (τ k) (r k) (X k) := by
  choose τ m r X x using fun k : ℕ => l (c - δ + k * δ)
  exact ⟨τ, r, X, fun i => ⟨(m i).1, by linarith [(m i).2]⟩, x⟩

end Stage

theorem Models.nearly {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {m t S}
    {η c e : ℝ} {q : Motives.Onto Z Z'} {A} (h : Models T m t η S q A) (k : Marked m) (p : 0 < c) (l : η ≤ c * e) (ξ) :
    Nearly (onBand Z ξ) e fun z => Flag.d2 (A.Y (q z)) (T.avg m t z) ≤ c :=
  .of_integral ((A.bddFlags_Y.comp q.measurePreserving.measurable).d2 (by fun_prop)).integrable (.of_forall (by simp)) p ((h.near ξ).trans l)

end GaussianFoundations.SlidingFunctions.Cells
