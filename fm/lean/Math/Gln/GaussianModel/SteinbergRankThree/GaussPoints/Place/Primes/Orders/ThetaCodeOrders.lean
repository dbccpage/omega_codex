import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.ProportionalOrders

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Sheaf Lin.Sub Maass Maass.Remote Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {p : ℕ} {ι κ : Type} [Finite ι] [Finite κ]
  {v v' : L.Place} {a b s s' t : ℝ} {M : Matched v v'}

variable (Θ p) in
def couple (t : ℝ) : L.Sub (Unit ⊕ Unit) := (Θ.A (t + Real.log p)).prod (Θ.A t)

variable (Θ p v) in
structure LiouvilleQuantiles where
  zero (t : ℝ) : rkAt v 0 (.fst + .snd) (couple Θ p t) = rk (Θ.A 0)
  level : ℝ
  lt : rk (Θ.A 0) < level
  q : ℤ → ℝ
  pos (j : ℤ) : 0 < q j
  growth : ∃ C : ℝ, ∀ j, q j ≤ C * ((1 + j ^ 2) * p ^ j)
  below {j : ℤ} {a : ℝ} : a < q j → rkAt v a (.fst + .snd) (couple Θ p (j * Real.log p)) < level
  above {j : ℤ} {a : ℝ} : q j < a → level ≤ rkAt v a (.fst + .snd) (couple Θ p (j * Real.log p))

variable (v) in
def IsGeneral (f : Mat ι κ) (X : L.Sub ι) : Prop := rkAt v 0 f X = rk ((val v X).map f) ∧ Tendsto (rkAt v · f X) atTop (𝓝 (rk (X.map f)))

theorem ae_isGeneral (f : Mat ι κ) {A} (m : Θ.field A) : ∀ᵐ v : L.Place, ∀ s, IsGeneral v f (Fr Θ s A) := by
  have closed (v : L.Place) : IsClosed {A | IsGeneral v f A} := (isClosed_eq (by fun_prop) (by fun_prop)).and <|
    (LipschitzWith.uniformEquicontinuous _ _ fun a => .mk_one (abs_rkAt_sub_le v a f)).equicontinuous.isClosed_setOfPred_tendsto (by fun_prop)
  have one (A) : ∀ᵐ v : L.Place, IsGeneral v f A := by
    obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto A
    filter_upwards [ae_all_iff.2 fun n => (ae_rkAt_zero f (B n)).and (Places.ae_tendsto_tail ((sheaf (B n)).map f))] with v h
    exact (closed v).mem_of_tendsto t (.of_forall fun n => ⟨(h n).1, by simpa [rkAt_eq _ _ _ (b n), sheafCorank, b n] using (h n).2.const_sub (Nat.card κ : ℝ)⟩)
  exact (ae_all_iff.2 fun q : ℚ => one (Fr Θ q A)).mono fun v h s => Rat.denseRange_cast.induction_on s
    ((closed v).preimage ((Θ.cover.act.continuous m).comp Flow.line.continuous_real)) h

variable (Θ) in
theorem ae_liouvilleQuantiles (l : 1 < p) : ∀ᵐ v, OnOrbit Θ p v → Nonempty (LiouvilleQuantiles Θ p v) := by
  replace l : (1 : ℝ) < p := mod_cast l
  obtain ⟨c, pc, e⟩ := Reduction.Valuation.exists_excess_theta_shift_eq_const Θ.cover.toAbove (Real.log_pos l); obtain ⟨H, h⟩ := Θ.ht_le
  have b (t) : Bdl (couple Θ p t) := Bdl.prod (h _).1 (h _).1
  let F (j : ℤ) := (sheaf (couple Θ p (j * Real.log p))).map (.fst + .snd)
  have size (j : ℤ) : height (F j) ≤ (H * p + H) * p ^ j := by
    rw [height_map_sheaf _ (b _)]
    grw [sub_le_self _ (ht_nonneg (Bdl.inf (b _) (Bdl.comap (Class.bot _)))), couple, ht_prod (h _).1 (h _).1, (h _).2, (h _).2]
    rw [Real.exp_add, ← Real.log_zpow, Real.exp_log (by positivity), Real.exp_log (by positivity)]; linarith
  filter_upwards [ae_locLen_le (fun _ => by positivity) size, ae_isGeneral (.fst + .snd) (Θ.field.prod (Θ.mem (Real.log p)) (Θ.mem 0)),
    ae_all_iff.2 fun j => ae_mul_tail_le (F j)] with v ⟨C, up⟩ gen markov orbit
  have rank (t) : rk (Θ.A t) = rk (Θ.A 0) := by rw [← (Fr Θ t).rk_eq (Θ.mem 0), Fr_theta, zero_add]
  have zero (t) : rkAt v 0 (.fst + .snd) (couple Θ p t) = rk (Θ.A 0) := by
    have x := orbit.period (Θ.mem t); have y := (gen t).1
    rw [Fr_theta] at x; rw [(Fr Θ t).map_prod (Θ.mem _) (Θ.mem _), Fr_theta, Fr_theta, zero_add, add_comm _ t] at y
    exact y.trans (by simpa [← Lin.Sub.sup_eq_map, x] using rank t)
  let S (j : ℤ) := {a | rk (Θ.A 0) + c / 2 ≤ rkAt v a (.fst + .snd) (couple Θ p (j * Real.log p))}
  have mem (j : ℤ) : (|C| + 1) * 2 / c * ((1 + j ^ 2) * p ^ j) ∈ S j := by
    have w : (0 : ℝ) < (1 + j ^ 2) * p ^ j := by positivity
    have := lt_of_mul_lt_mul_left (((markov j ((|C| + 1) * 2 / c * ((1 + j ^ 2) * p ^ j)) (by positivity)).trans (up j)).trans_lt
      (show _ < _ * (c / 2) by field_simp; linarith [le_abs_self C])) (by positivity)
    have k : sheafCorank (F j) = 1 - rk (Θ.A 0) - c := by
      rw [sheafCorank, Hom.map_map, sat_sheaf (b _), couple, ← Lin.Sub.sup_eq_map, ← e (j * Real.log p), exc, rank (j * _)]; simp
    change _ ≤ rkAt ..; rw [rkAt_eq _ _ _ (b _), Nat.card_unique, Nat.cast_one]; linarith
  have low (j : ℤ) : ∃ a > 0, a ∈ lowerBounds (S j) :=
    (((tendsto_rkAt_right ..).eventually_lt_const ((zero (j * Real.log p)).trans_lt (lt_add_of_pos_right _ (half_pos pc)))).and self_mem_nhdsWithin).exists.imp
      fun a h => ⟨h.2, fun b m => ((monotone_rkAt ..).reflect_lt (h.1.trans_le m)).le⟩
  have bdd (j) : BddBelow (S j) := (low j).imp fun _ => And.right
  exact ⟨zero, _, lt_add_of_pos_right _ (half_pos pc), fun j => sInf (S j), fun j => (low j).elim fun a h => h.1.trans_le (le_csInf ⟨_, mem j⟩ h.2),
    ⟨_, fun j => csInf_le (bdd j) (mem j)⟩, fun h => not_le.1 (notMem_of_lt_csInf h (bdd _) :),
    fun h => (exists_lt_of_csInf_lt ⟨_, mem _⟩ h).elim fun _ k => le_trans k.1 (monotone_rkAt _ _ _ k.2.le)⟩

variable (Θ) in
def Matched.Shifts (M : Matched v v') (s s' : ℝ) : Prop := ∀ t, M.F (Θ.A t) ∧ M.σ (Θ.A t) = Θ.A (t + s) ∧ M.σ' (Θ.A t) = Θ.A (t + s')

omit [HasCopies L] in
theorem Matched.Shifts.symm (h : M.Shifts Θ s s') : M.symm.Shifts Θ s' s := fun t => ⟨(h t).1, (h t).2.symm⟩

omit [HasCopies L] in
theorem Matched.Shifts.crosses (h : M.Shifts Θ s s') (x : 0 ≤ a) (y : 0 ≤ b) {t'} (e : t - s + s' = t')
    (l : rkAt v a (.fst + .snd) (couple Θ p t) < rkAt v' b (.fst + .snd) (couple Θ p t')) : M.Crosses a b := by
  obtain ⟨H, ht⟩ := Θ.ht_le
  have bdl (t) : Bdl (couple Θ p t) := Bdl.prod (ht _).1 (ht _).1
  have i : M.σ (couple Θ p (t - s)) = couple Θ p t := by rw [couple, M.σ.map_prod (h _).1 (h _).1, (h _).2.1, (h _).2.1, add_right_comm, sub_add_cancel]; rfl
  have j : M.σ' (couple Θ p (t - s)) = couple Θ p t' := by rw [couple, M.σ'.map_prod (h _).1 (h _).1, (h _).2.2, (h _).2.2, add_right_comm, e]; rfl
  exact .of_lt (X := couple Θ p (t - s)) (f := .fst + .snd) x y (M.F.prod (h _).1 (h _).1) (i ▸ bdl _) (j ▸ bdl _) (by rwa [i, j])

omit [HasCopies L] in
theorem Matched.crosses_of_small (h : ∀ δ > 0, ∃ q ∈ Set.Ioo 0 δ, ∀ a b, 0 ≤ a → a < q → t * q < b → M.Crosses a b) (z : 0 < t) (x : 0 ≤ a) (l : t * a < b) :
    M.Crosses a b := by
  obtain ⟨ε, k, (e : 0 < ε)⟩ := (((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (Continuous.tendsto'
    (f := fun ε => (1 + ε) * t * ((1 + ε) * a + ε)) (by fun_prop) 0 (t * a) (by simp))).eventually_lt_const l).and self_mem_nhdsWithin).exists
  obtain ⟨q, ⟨y, u⟩, h⟩ := h ε e
  refine ((h (q / (1 + ε)) ((1 + ε) * (t * q)) (by positivity) (div_lt_self y (by linarith))
    (lt_mul_left (by positivity) (by linarith))).scale (by positivity) x).mono x le_rfl (le_trans ?_ k.le)
  field_simp; linarith

namespace LiouvilleQuantiles
variable (Q : LiouvilleQuantiles Θ p v) (l : 1 < p)

omit [HasCopies L] in
include l in
theorem exists_lt (e : 0 < b) : ∃ j, Q.q j < b := by
  replace l : (1 : ℝ) < p := mod_cast l
  obtain ⟨C, h⟩ := Q.growth
  obtain ⟨n, k⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt 0 l).add (tendsto_pow_const_div_const_pow_of_one_lt 2 l)).const_mul C).eventually_lt_const
    (u := b) (by simpa)).exists
  exact ⟨-n, (h _).trans_lt (lt_of_eq_of_lt (by simp [div_eq_mul_inv, add_mul]) k)⟩

omit [HasCopies L] in
theorem crosses {M : Matched v v} (h : M.Shifts Θ s s') {i j : ℤ} (e : i * Real.log p - s + s' = j * Real.log p) (x : 0 ≤ a) (lo : a < Q.q i) (hi : Q.q j < b) :
    M.Crosses a b := h.crosses x ((Q.pos j).trans hi).le e ((Q.below lo).trans_le (Q.above hi))

include Q l

omit [HasCopies L] in
theorem exists_crosses (Q' : LiouvilleQuantiles Θ p v') (h : M.Shifts Θ s s') (e : 0 < b) : ∃ a > 0, M.Crosses a b := by
  obtain ⟨j, k⟩ := Q'.exists_lt l e
  exact (((tendsto_rkAt_right ..).eventually_lt_const ((Q.zero (j * Real.log p - s' + s)).trans_lt (Q'.lt.trans_le (Q'.above k)))).and
    self_mem_nhdsWithin).exists.imp fun a m => ⟨m.2, h.crosses (le_of_lt m.2) e.le (by ring) m.1⟩

theorem isGeneral (Q' : LiouvilleQuantiles Θ p v') (h : M.Shifts Θ s s') {f : Mat ι κ} {X} (m : M.F X) (g : IsGeneral v' f (M.σ' X)) : IsGeneral v f (M.σ X) := by
  constructor
  · refine (rk_val_le_rkAt ..).antisymm' ?_
    rw [M.rk_map f m, ← g.1]
    exact ge_of_tendsto (tendsto_rkAt_right ..) (eventually_nhdsWithin_of_forall fun b e =>
      (Q.exists_crosses l Q' h e).elim fun a k => (monotone_rkAt _ _ _ k.1.le).trans (k.2.le f m))
  obtain ⟨a, x, k⟩ := Q'.exists_crosses l Q h.symm one_pos
  have e (j : PartialFieldEmb M.F L) : rk ((j X).map f) = rk (X.map f) := by rw [← j.map_map f m, j.rk_eq (M.F.map m)]
  refine tendsto_order.2 ⟨fun c u => ?_, fun c u => .of_forall fun _ => (rkAt_le_rk ..).trans_lt u⟩
  obtain ⟨b, y, z⟩ := ((g.2.eventually_const_lt (u := c) (by rwa [e] at u ⊢)).and (eventually_ge_atTop 0)).exists
  exact (eventually_ge_atTop _).mono fun _ w => y.trans_le (((k.scale x z).le f m).trans (monotone_rkAt _ _ _ w))

theorem q_succ {M : Matched v v} (h : M.Shifts Θ 0 (Real.log p)) (j) : Q.q (j + 1) = p * Q.q j := by
  have le (i j) : Q.q i * Q.q (j + 1) ≤ Q.q j * Q.q (i + 1) := by
    refine le_of_tendsto (x := 𝓝[<] 1) (f := fun t => t ^ 4 * (Q.q i * Q.q (j + 1)))
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun t ⟨x, y⟩ => ?_)
    have lo (i) := mul_lt_of_lt_one_left (Q.pos i) y; have hi (i) := (lt_div_iff₀' x).2 (lo i); have z (i) := (mul_pos x (Q.pos i)).le
    have := (Q.crosses h (by simp [add_mul]) (z _) (lo i) (hi (i + 1))).mul_le (Q.crosses h.symm (by simp [add_mul]) (z _) (lo (j + 1)) (hi j))
    field_simp at this; rw [Set.mem_ofPred_eq]; linarith
  obtain ⟨t, z, step⟩ : ∃ t > 0, ∀ j, Q.q (j + 1) = t * Q.q j :=
    ⟨_, div_pos (Q.pos (0 + 1)) (Q.pos 0), fun j => by have := Q.pos 0; field_simp; linarith [le 0 j, le j 0]⟩
  have all (j : ℤ) : Q.q j = t ^ j * Q.q 0 := by
    induction j with
    | zero => simp
    | succ n ih => rw [step, ih, zpow_add_one₀ z.ne']; ring
    | pred n ih => rw [← mul_right_inj' z.ne', ← step, sub_add_cancel, ih, zpow_sub_one₀ z.ne']; field_simp
  obtain ⟨C, g⟩ := Q.growth
  rw [step, show t = p from eq_of_div_eq_one (eq_one_of_growth (C := C / Q.q 0) (by positivity) fun j => ?_)]
  rw [div_zpow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (Q.pos 0)]; linarith [all j, g j]

theorem multiplies {M : Matched v v} (h : M.Shifts Θ 0 (Real.log p)) (f : Mat ι κ) {X} (m : M.F X) (x : 0 ≤ a) :
    rkAt v (p * a) f (M.σ' X) = rkAt v a f (M.σ X) := by
  have z : (0 : ℝ) < p := by positivity
  apply le_antisymm <;> refine ge_of_tendsto (tendsto_rkAt_right ..) (eventually_nhdsWithin_of_forall fun b (e : _ < b) => ?_)
  · refine (M.symm.crosses_of_small (fun δ d => ?_) (inv_pos.2 z) (by positivity) (by simpa [z.ne'])).le f m
    obtain ⟨j, k⟩ := Q.exists_lt l d
    exact ⟨_, ⟨Q.pos j, k⟩, fun a b x lo hi => Q.crosses (j := j - 1) h.symm (by simp [sub_mul]) x lo
      (by rwa [← sub_add_cancel j 1, Q.q_succ l h, inv_mul_cancel_left₀ z.ne'] at hi)⟩
  · refine (M.crosses_of_small (fun δ d => ?_) z x e).le f m
    obtain ⟨j, k⟩ := Q.exists_lt l d
    exact ⟨_, ⟨Q.pos j, k⟩, fun a b x lo hi => Q.crosses (j := j + 1) h (by simp [add_mul]) x lo (by rwa [Q.q_succ l h])⟩

omit [HasCopies L] in
theorem exists_between {F : SubField L} (le : Θ.field ≤ F) {ε : ℝ} (x : 0 ≤ a) (y : a < b) (e : 0 < ε) :
    ∃ (μ : Type) (_ : Finite μ) (g : Mat μ Unit) (Y : _), F Y ∧ rkAt v a g Y ≤ ε ∧ 1 - ε ≤ rkAt v b g Y := by
  let M : Matched v v := ⟨F, .refl _, .refl _, fun _ _ _ => rfl⟩
  have h : M.Shifts Θ 0 0 := fun t => ⟨le (Θ.mem t), by simp [M]⟩
  obtain ⟨_, _, ⟨μ, _, Y, g, m, (k : Bdl Y), -, rfl, rfl⟩, (s : _ ≤ tail ((sheaf Y).map g) v a), (t : tail ((sheaf Y).map g) v b ≤ _)⟩ :=
    (M.crosses_of_small (b := b) (fun δ d => (Q.exists_lt l d).elim fun j k =>
      ⟨_, ⟨Q.pos j, k⟩, fun a b x lo hi => Q.crosses (j := j) h (by simp) x lo (by simpa using hi)⟩) one_pos x (by simpa)).2.2 ε e
  refine ⟨μ, ‹_›, g, Y, m, ?_, ?_⟩ <;> rw [rkAt_eq _ _ _ k, Nat.card_unique, Nat.cast_one] <;> linarith

end LiouvilleQuantiles

theorem ae_forall_isGeneral (l : 1 < p) (one : OneOrbit Θ p) : ∀ᵐ v, OnOrbit Θ p v →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A}, Θ.field A → IsGeneral v f A := by
  by_cases many : ∃ᵐ v, OnOrbit Θ p v; swap
  · exact (not_frequently.1 many).mono fun v h k => (h k).elim
  filter_upwards [ae_liouvilleQuantiles Θ l] with v Q orbit ι κ _ _ f A m
  obtain ⟨v', orbit', g, Q'⟩ := (many.and_eventually ((ae_isGeneral f m).and (ae_liouvilleQuantiles Θ l))).exists
  obtain ⟨s, same⟩ := one orbit orbit'
  exact (Q orbit).some.isGeneral (M := ⟨Θ.field, .refl _, Fr Θ s, fun f _ m => (same.rk_map f m).symm⟩) (s := 0) (s' := s) l (Q' orbit').some
    (fun t => ⟨Θ.mem t, by simp⟩) m (g s)

end SteinbergRankThree.Gauss.Primes
