import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.EquationBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.HyperplaneEquation
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.LowLevelEquations
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

namespace Large

open Scale

variable (V bad) in
structure IsLarge (c : ℕ) {Q : Classes K ι} {N h : ℕ} (X : Setting T.toSites G Q (Res B N) (2 ^ h)) : Prop where
  mem_sub : ∀ k, k ∈ Q.sub ↔ T.gal k ∈ V.sub
  le : h ≤ N
  holds : 2 * log (2 ^ h : ℕ) ≤ N * B.unit
  ρ_eq : X.ρ = V.matrix N
  gauge_eq : X.gauge = fineGauge V c h
  bad_eq : X.bad = bad

theorem eventually_isLarge (hV : IsWeightZero V σ bad) : ∀ᶠ c in atTop, ∃ (Q : Classes K ι) (b : ℕ) (b' : ℝ), ∀ h : ℕ,
    ∃ (N : ℕ) (X : Setting T.toSites G Q (Res B N) (2 ^ h)), IsLarge V bad c X ∧ X.far = b * log (h + 2) + b' := by
  obtain ⟨Q, e, C, C', mem, setting⟩ := V.exists_setting
  obtain ⟨k, two, curves⟩ := T.exists_curves
  obtain ⟨d, discr⟩ := hV.discr
  have unit := B.unit_pos
  obtain ⟨a, a1, ha⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const unit).eventually_ge_atTop (2 * log 2))).exists
  filter_upwards [eventually_ge_atTop (a + e)] with c large
  obtain ⟨L, one, hk, hι, hb⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (k * (1 + |d| * (c + 1)))).and
    ((eventually_ge_atTop (Nat.card ι ^ 2 * (2 * (a * B.unit)))).and (bad.eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ))))).exists
  refine ⟨Q, C, C * log L + C', fun h => ?_⟩
  obtain ⟨𝒞, -, sub, bounded⟩ := curves (V.level (c * (h + 1))) (2 ^ h) (.inr hV.conductor)
  have h0 := h.cast_nonneg (α := ℝ)
  have small : ∀ p ∈ bad, (p : ℝ) ≤ L * (h + 2) := fun p m => by nlinarith [hb p m]
  have holds : 2 * log (2 ^ h : ℕ) ≤ (a * h : ℕ) * B.unit := by push_cast; rw [log_pow]; nlinarith
  have precision : log (1 + (2 ^ h : ℝ≥0)) ≤ h + 1 := by
    have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    grw [log_le_iff_le_exp (by positivity), exp_add, ← exp_one_pow, ← two, ← two]
    push_cast; linarith [one_le_pow₀ (M₀ := ℝ) (n := h) one_le_two]
  have level : logRootDiscr (V.level (c * (h + 1))).Fixed ≤ |d| * ((c + 1) * (h + 2)) :=
    (discr _).trans (mul_le_mul (le_abs_self d) (by push_cast; linarith [c.cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg d))
  obtain ⟨X, hρ, gauge, hbad, far, -⟩ := setting (a * h) (2 ^ h) (V.antitone (show a * h + e ≤ c * (h + 1) by nlinarith)) (by simp)
    (bounded (L * (h + 2)) (by grw [← hk, mul_assoc k]; gcongr; linarith) fun p m => small p (hV.ramified _ m))
    (by grw [log_card_reg, holds, ← hι, mul_assoc]; gcongr; push_cast; linarith [show 0 ≤ a * B.unit by positivity])
    bad (sub.trans (Finset.union_subset hV.tower_bad (hV.ramified _))) small _ le_rfl
  exact ⟨_, X, ⟨mem, Nat.le_mul_of_pos_left h a1, holds, hρ, gauge, hbad⟩, by rw [far, log_mul (by positivity) (by positivity)]; ring⟩

section

variable {n N : ℕ} (le : n ≤ N) (M : ℕ)

variable (B ι) in
def lowDigits : Reg ι (Res B N) M →+ Reg ι (Res B n) M := .prodMap (lowLevel B le).toAddMonoidHom.mapMatrix (.id _)

theorem lowDigits_surjective : Function.Surjective (lowDigits B ι le M) := fun z => by
  choose a eq using fun j l => Ideal.Quotient.mk_surjective (z.1 j l)
  exact ⟨(.of fun j l => Ideal.Quotient.mk _ (a j l), z.2), Prod.ext (Matrix.ext eq) rfl⟩

theorem equation_matrix (weight : V.β = 0) (h : ℕ) (g : Pt K) : equation σ le (2 ^ h) (V.matrix N g) =
    fun m => traceForm V n g.sheet (lowDigits B ι le _ m).1 - reading V σ n g.sheet (cube ι h (lowDigits B ι le _ m).2) := by
  funext m
  rw [equation, mismatch, traceForm_apply, reading, cube, Matrix.mul_smul, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, lifts, lift, entry, Rep.matrix, weight, reduced, lowDigits, lowLevel]

theorem equation_spec (weight : V.β = 0) (h : ℕ) {g : Pt K} (mem : T.gal g.sheet ∈ V.sub) :
    IsUniform (equation σ le (2 ^ h) (V.matrix N g)) ∧ logRange (equation σ le (2 ^ h) (V.matrix N g)) = log (Nat.card (Res B n)) ∧
      (equation σ le (2 ^ h) (V.matrix N g)).FactorsThrough (lowDigits B ι le _) := by
  have onto := traceForm_surjective (n := n) mem
  obtain ⟨κ, uniform, range, eq⟩ : ∃ κ : Reg ι (Res B n) (2 ^ h) → Res B n, IsUniform κ ∧ logRange κ = log (Nat.card (Res B n)) ∧
      equation σ le (2 ^ h) (V.matrix N g) = fun m => κ (lowDigits B ι le _ m) :=
    ⟨fun z => traceForm V n g.sheet z.1 - reading V σ n g.sheet (cube ι h z.2),
      isUniform_equation onto fun r => reading V σ n g.sheet (cube ι h r),
      logRange_equation onto fun r => reading V σ n g.sheet (cube ι h r), equation_matrix le weight h g⟩
  rw [eq]
  exact ⟨uniform.comp (isUniform_addMonoidHom _) (lowDigits_surjective le _), (logRange_comp (lowDigits_surjective le _)).trans range,
    fun _ _ => congrArg κ⟩

theorem norm_coneAdd_le [NeZero M] {P : Points} (Z : P.Point (Reg ι (Res B N) M)) : ‖Z ∔ P.info (lowDigits B ι le M)‖ ≤
    ‖Z ∔ P.infoMod (tails ι M false (power B N 0))‖ + √(log (Nat.card (Matrix ι ι (Res B n)))) := by
  have tails : tails ι M false (power B N 0) = (AddMonoidHom.snd _ _).ker := by
    ext m; simp [Lattice.tails, tail, entry, power_eq, AddSubgroup.mem_prod, ← Matrix.ext_iff]
  have d := P.dist_info_sq_of_factorsThrough (isUniform_addMonoidHom (.snd _ _)) (isUniform_addMonoidHom (lowDigits B ι le M))
    fun _ _ e => (Prod.ext_iff.1 e).2
  rw [logRange_of_surjective (lowDigits_surjective le M), log_card_prod, logRange_of_surjective (Z := AddMonoidHom.snd _ _) Prod.snd_surjective,
    add_sub_cancel_right] at d
  rw [tails, ← P.info_eq_infoMod_ker, ← d, sqrt_sq dist_nonneg, EuclideanCone.norm_def, EuclideanCone.norm_def]
  grw [dist_triangle_left _ _ (Z ∔ P.info (AddMonoidHom.snd _ _)), dist_coneAdd_coneAdd_le, dist_self]
  linarith

end

variable {I : Type} {S : Scale I} {n h N : I → ℕ} {u l e : I → ℝ} {c : ℕ} {Q : Classes K ι}
  {X : ∀ i, Setting T.toSites G Q (Res B (N i)) (2 ^ h i)} (hV : IsWeightZero V σ bad) (large : ∀ i, IsLarge V bad c (X i))
  (far : S.Small fun i => (X i).far)

include far in
theorem close_move (le : ∀ i, n i ≤ N i) {g : I → Pt K} (tame : Tame Q S g) :
    S.Close (fun i m => equation σ (le i) (2 ^ h i) ((X i).ρ 1) ((X i).move false (g i) 1 m))
      fun i => equation σ (le i) (2 ^ h i) ((X i).ρ (g i)) :=
  .trans (close_of_eq fun i m => by rw [Setting.move, inv_one, (X i).map_one]) (close_equation_act σ le (tame.mild far))

include hV large far

theorem admits : Admits S X (fun i => digitSet B σ (N i) (2 ^ h i) (radii σ (2 ^ h i)))
    fun kind i => power B (N i) (cutAt (N i) (2 ^ h i) (radii σ (2 ^ h i)) kind) := by
  refine ⟨far, IsShape.isDigitSet σ ⟨small_of_nonpos (by simp), small_of_nonpos fun i => by simpa using (large i).holds⟩, ?_⟩
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i⟩⟩
  · exact fun J S' p _ _ _ _ _ _ _ _ => maps_of_mem fun j => (IsEmpty.false (p j)).elim
  exact hV.traces.choose_spec.tracesMap (fun k => ((large i).mem_sub k).1) (fun i => (large i).ρ_eq) (fun i => (large i).bad_eq.ge)
    (small_of_nonpos (by simp)) (fun _ => small_of_nonpos (by simp)) (by simp)

set_option maxHeartbeats 800000 in
theorem exists_test [mod : S.Moderate fun i => Matrix ι ι (Res B (n i))] [res : S.Moderate fun i => Res B (n i)] (le : ∀ i, n i ≤ N i)
    (he : S.Small e) (above : S.Small fun i => u i - l i) {f : I → ℝ} (hf : S.Small f) :
    ∃ Y : ∀ i, G.points.Point (Reg ι (Res B (N i)) (2 ^ h i)), (∀ i, HtLE (Y i).filt (exp (l i - f i))) ∧
      (S.Small fun i => ‖Y i‖ ^ 2 - log (Nat.card (Matrix ι ι (Res B (n i))))) ∧
      ∀ {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)},
        (∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C i)) →
        S.Small fun i => log (Nat.card (Matrix ι ι (Res B (n i)))) - ⟪Y i, upper G (C i).apart (Fintype.card (ι × ι))
          fun w => equation σ (le i) (2 ^ h i) (V.matrix (N i) ((C i).rep w))⟫ := by
  have a := admits hV large far
  obtain ⟨Z₀, b₀⟩ := a.exists_isBox (x := fun i => .central (l i)) (y := fun i => .central (u i)) false above
  obtain ⟨Z, near, low⟩ := a.exists_low b₀ (hf.max ((he.add far).add (S.small_const (log 3))))
  have b := b₀.near (Z' := Z) (by simpa only [dist_comm] using near)
  have tight := a.tight b
  simp only [cutAt, sum_radii, cond_false, sub_self, zero_div, Nat.floor_zero, Nat.min_zero] at tight
  have norm : S.Small fun i => ‖Z i ∔ G.points.info (lowDigits B ι (le i) _)‖ ^ 2 - log (Nat.card (Matrix ι ι (Res B (n i)))) :=
    (tight.small.add ((tight.mul_sqrt mod.bounded).const_mul 2)).mono fun i => by
      linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_coneAdd_le (le i) _ (Z i)) 2,
        sq_sqrt (log_natCast_nonneg (Nat.card (Matrix ι ι (Res B (n i)))))]
  refine ⟨fun i => Z i ∔ G.points.info (lowDigits B ι (le i) _),
    fun i => ((low i).coneAdd (Lattice.htLE_info (lowDigits B ι (le i) (2 ^ h i)))).mono (by rw [add_zero]; exact exp_le_exp.2 (sub_le_sub_left (le_max_left ..) _)),
    norm, fun {W} _ C probe => ?_⟩
  let g i (w : W i) : Pt K := ⟨((C i).rep w).u + u i - l i, ((C i).rep w).sheet⟩
  have tame : Tame Q (S.comap Sigma.fst) fun j : Σ i, W i => g j.1 j.2 :=
    ⟨fun j => ((large j.1).mem_sub _).2 ((probe j.1).mem j.2), (he.comap _).mono fun j => (probe j.1).near j.2⟩
  have one : MildMat S fun i => (X i).ρ 1 := tame_one.mild far
  refine (small_inner_upper (κ := fun i g => equation σ (le i) (2 ^ h i) ((X i).ρ g)) (C := C) (g := g) a b (Fintype.card (ι × ι)) tame
    (fun i w => by ext <;> simp [g]) (fun i => by rw [(large i).bad_eq, (large i).gauge_eq]; exact (probe i).fits)
    (fun i => (probe i).nonneg) (fun i => (probe i).le_total) (fun i => (low i).mono ?_) (fun i g mem => ?_)
    (fun i => isUniform_addMonoidHom (lowDigits B ι (le i) _)) res.bounded ((norm.bounded.add mod.bounded).mono (by simp))
    (isAlmostHom_equation σ le one) (maps_equation σ le one) ?_).mono fun i => ?_
  · have card : 1 + 2 * log (Nat.card (Reg ι (Res B (N i)) (2 ^ h i))) ≤ exp ((X i).far + log 3) := by
      rw [exp_add, exp_log three_pos]; linarith [(X i).card_le, (X i).two_le, add_one_le_exp (X i).far]
    grw [le_div_iff₀ (by positivity), card, ← exp_add, ← le_log_iff_exp_le (probe i).pos, ← le_max_right, Pt.central_u]
    linarith [abs_le.1 (probe i).total]
  · rw [(large i).ρ_eq]; exact equation_spec _ hV.weight _ (((large i).mem_sub _).1 mem)
  · exact close_move (X := fun j : Σ i, W i => X j.1) (far.comap Sigma.fst) (fun j => le j.1) tame
  · simp only [(probe i).areForms.card, (large i).ρ_eq, equation_matrix _ hV.weight, g, le_rfl]

end Large

end FontaineMazurTheory.Local.Infinity.NoPoles
