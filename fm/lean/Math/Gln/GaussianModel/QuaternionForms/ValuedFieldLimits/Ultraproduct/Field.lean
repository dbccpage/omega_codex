import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.TightFamilyRing
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.TightLimits

noncomputable section
namespace QuaternionForms.Limit
open GaussianFoundations.Laurent Set Function Filter Topology Fam

variable {ι : Type} {U : Ultrafilter ι} {E : ι → Type} [∀ i, VField (E i)] {s r : ℝ} {a b : Fam U E}

variable (U E) in
def Hull : Type := (preField U E).Completion

namespace Hull

instance : OpField (Hull U E) := (preField U E).instOpFieldCompletion
def of : Fam U E →+* Hull U E := (preField U E).of
theorem rank_of (a : Fam U E) : ‖of a‖ = a.rank := (preField U E).rank_of a
theorem of_smul (g : 𝔖) (a : Fam U E) : of (g • a) = g • of a := (preField U E).of_smul g a
theorem dense : DenseRange (of : Fam U E → Hull U E) := (preField U E).denseRange_of

attribute [irreducible] of Hull

theorem rk_le_dist (s : ℝ) (a b : Fam U E) : rk s (a - b) ≤ dist (of a) (of b) := by rw [dist_eq_norm, ← map_sub, rank_of]; exact rk_le_rank ..

def val (x : Hull U E) : EReal := ⨆ (s : ℝ) (_ : ∃ a, of a = x ∧ rk s a ≤ 0), s

theorem le_val_of_rk (h : rk s a ≤ 0) : s ≤ val (of a) := le_iSup₂_of_le s ⟨a, rfl, h⟩ le_rfl

theorem rk_of_lt (h : s < val (of a)) : rk s a ≤ 0 := by
  simp only [val, lt_iSup_iff, EReal.coe_lt_coe_iff] at h
  obtain ⟨r, ⟨b, e, h⟩, l⟩ := h
  grw [a.rk_mono l.le, a.rk_le_sub b, rk_le_dist, h, e]; simp

theorem le_val {e : EReal} (h : ∀ r : ℝ, r < e → rk r a ≤ 0) : e ≤ val (of a) := EReal.ge_of_forall_gt_iff_ge.1 fun r p => le_val_of_rk (h r p)

theorem le_val_of_tendsto {t : ι → ℝ} (l : Tendsto t U (𝓝 s)) (h : ∀ i, t i ≤ v (a i)) : s ≤ val (of a) :=
  le_val fun _ p => rk_le ((l.eventually_const_lt (mod_cast p)).mono fun i p => (rks_eq_zero_of_le (h i) p).le)

theorem le_val_of_v (h : ∀ i, s ≤ v (a i)) : s ≤ val (of a) := le_val_of_tendsto tendsto_const_nhds h

theorem exists_le_val (s : ℝ) (a : Fam U E) : ∃ x, s ≤ val x ∧ dist (of a) x ≤ rk s a := by
  obtain ⟨b, h⟩ := a.choice s (fun i => exists_le_v_rank s (a i))
    (fun g i x e h => ⟨by simp [h], by simp [h], by rw [← h.2.2, ← rank_smul g (a i - x), smul_sub, e]⟩) fun _ _ h => h.1
  refine ⟨of b, le_val_of_v fun i => (h i).1, ?_⟩
  rw [dist_eq_norm, ← map_sub, rank_of]
  exact ciSup_le fun r => le_of_tendsto_of_tendsto' (tendsto_rk _ r) (a.tendsto_rk s) fun i => (rks_le_rank ..).trans (h i).2.2.le

theorem exists_unit {a : ∀ i, E i} (w : ∀ i, Within s r (a i)) (l : Lies univ a) :
    ∃ (b : Fam U E) (u : (Hull U E)ˣ), b.get = a ∧ u = of b ∧ s ≤ val u.1 ∧ (-r : ℝ) ≤ val (u⁻¹).1 :=
  let u : (Fam U E)ˣ := ⟨.mk a (.of_v (fun i => (w i).le) l), .mk _ (.of_v (fun i => (w i).inv) (Family.lies_of l (by simp +contextual))),
    Fam.ext fun i => Ring.mul_inverse_cancel _ (w i).unit, Fam.ext fun i => Ring.inverse_mul_cancel _ (w i).unit⟩
  ⟨u, u.map of.toMonoidHom, rfl, rfl, le_val_of_v fun i => (w i).le, le_val_of_v (a := (u⁻¹).1) fun i => (w i).inv⟩

variable [GaussianFoundations.Unbounded (U : Filter ι)]

theorem split (a : Fam U E) (s : ℝ) : ∃ g g' : (Hull U E)ˣ, 0 ≤ val g.1 ∧ 0 ≤ val (g⁻¹).1 ∧ 0 ≤ val g'.1 ∧ 0 ≤ val (g'⁻¹).1 ∧
    ∃ e ∈ (Fam.const U E).map of, e * e = e ∧ ∃ a' a'' b, g * of a * g' = a' + a'' ∧ e * a' * e = a' ∧ (1 - e) * a'' * (1 - e) = a'' ∧
      a' * b = e ∧ (-s : ℝ) ≤ val b ∧ s ≤ val a'' ∧ a'' ∈ closure {c | s < val c} := by
  let R := ⨅ t : Ioi s, rk t a
  obtain ⟨ε, -, t, slow⟩ := GaussianFoundations.exists_slow_pos (l := U.1) (p := fun ε i => R - ε < rks (s + ε) (a i)) fun ε p =>
    (a.tendsto_rk _).eventually_const_lt ((sub_lt_self R p).trans_le
      (ciInf_le (f := fun t : Ioi s => rk t a) ⟨0, forall_mem_range.2 fun _ => rk_nonneg ..⟩ ⟨s + ε, by simpa⟩))
  have ts : Tendsto (s + ε ·) U (𝓝 s) := by simpa using t.const_add s
  obtain ⟨x, l, h⟩ := Family.choice a.tight.lies (P := fun i (x : E i × E i × E i) => Within 0 0 x.1 ∧ Within 0 0 x.2.1 ∧
      ∃ c, x.1 * a i * x.2.1 = c ∧ Splits (s + ε i) c x.2.2 ∧ c * x.2.2 ∈ consts _ ∧ x.2.2 * c = c * x.2.2)
    (fun i => by
      obtain ⟨g, g', e, w, w', m, -, h⟩ := exists_smith {s + ε i} (a i)
      obtain ⟨b, h, p, q⟩ := h _ (Finset.mem_singleton_self _)
      exact ⟨(g, g', b), w, w', _, rfl, h, p ▸ m _, q.trans p.symm⟩)
    fun g i x e ⟨w, w', c, p, h, m, q⟩ =>
      ⟨w.smul g, w'.smul g, g • c, by simp [← p, e], h.smul g, by simpa using CField.smul_const g m, by simpa using congrArg (g • ·) q⟩
  obtain ⟨g, u, eg, eu, u₁, u₂⟩ := exists_unit (U := U) (fun i => (h i).1) (Family.lies_of l fun _ _ => congrArg Prod.fst)
  obtain ⟨g', u', eg', eu', u₃, u₄⟩ := exists_unit (U := U) (fun i => (h i).2.1) (Family.lies_of l fun _ _ e => congrArg (·.2.1) e)
  obtain ⟨c, ec⟩ : ∃ c, c = g * a * g' := ⟨_, rfl⟩
  have law r i : rks r (c i) = rks r (a i) := by simp [ec, eg, eg', (h i).1.rks_mul_left, (h i).2.1.rks_mul_right]
  obtain ⟨b, k⟩ : ∃ b : Fam U E, ∀ i, Splits (s + ε i) (c i) (b i) ∧ c i * b i ∈ consts _ ∧ b i * c i = c i * b i := by
    simp only [exists_eq_left'] at h
    refine ⟨.mk (fun i => (x i).2.2) (.of_eventually ((ts.neg.eventually_const_le (sub_one_lt _)).mono fun i => le_v_of_le (h i).2.2.1.inv)
      (Family.lies_of l fun _ _ e => congrArg (·.2.2) e)), fun i => by simpa [ec, eg, eg'] using (h i).2.2⟩
  have q : of b * of c * of b = of b := by simpa using congrArg of (show b * c * b = b from Fam.ext fun i => (k i).1.quasi)
  have o : of b * of c = of c * of b := by simpa using congrArg of (show b * c = c * b from Fam.ext fun i => (k i).2.2)
  obtain ⟨e, ee⟩ : ∃ e, of c * of b = e := ⟨_, rfl⟩
  have idem : e * e = e := by rw [← ee, mul_assoc, ← mul_assoc (of b), q]
  have comm : of c * e = e * of c := by rw [← ee, mul_assoc, o]
  refine ⟨u, u', u₁, by simpa using u₂, u₃, by simpa using u₄, e, ⟨c * b, fun i => (k i).2.1, by simpa⟩, idem, e * of c, of (c - c * b * c), of b,
    ?_, by simp [← mul_assoc, idem]; simp [mul_assoc, comm]; simp [← mul_assoc, idem], ?_, by rw [mul_assoc, ee, idem],
    le_val_of_tendsto ts.neg fun i => (k i).1.inv, le_val_of_tendsto ts fun i => (k i).1.rest, Metric.mem_closure_iff.2 fun δ p => ?_⟩
  · rw [map_sub, map_mul, map_mul, ee]; simp [ec, eu, eu']
  · rw [map_sub, map_mul, map_mul, ee]; linear_combination (norm := noncomm_ring) idem * of c * (2 - e) - (1 - e) * comm
  obtain ⟨⟨r, sr⟩, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right R p)
  obtain ⟨y, vy, d⟩ := exists_le_val r (c - c * b * c)
  refine ⟨y, lt_of_lt_of_le (mod_cast sr) vy, d.trans_lt (lt_of_le_of_lt (b := rk r a - (R - 0)) ?_ (by linarith))⟩
  refine le_of_tendsto_of_tendsto (tendsto_rk _ r) ((a.tendsto_rk r).sub (t.const_sub R)) ?_
  filter_upwards [slow, ts.eventually_le_const sr] with i slow le
  refine ((k i).1.rks_rest r).trans_le ?_
  rw [max_eq_left le, law, law]; linarith

theorem exists_of_tendsto {a : ℕ → Fam U E} {x} (t : Tendsto (fun n => of (a n)) atTop (𝓝 x)) :
    ∃ b : Fam U E, of b = x ∧ ∀ i, ∃ n, a n i = b i := by
  have u n := (tendsto_const_nhds (x := of (a n))).dist t
  obtain ⟨m, k, h⟩ := exists_diag (a := fun n => (a n).get) (fun n => (a n).tight) fun s ε p => by
    filter_upwards [Metric.tendsto_nhds.1 t ε p] with n d
    filter_upwards [(u n).eventually_lt_const d] with m d
    simpa using ((a n - a m).tendsto_rk s).eventually_lt_const ((rk_le_dist s (a n) (a m)).trans_lt d)
  refine ⟨.mk _ k, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) t, fun i => ⟨m i, by simp⟩⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 t)
  rw [dist_eq_norm, ← map_sub, rank_of]
  refine ciSup_le fun s => le_of_forall_pos_le_add fun ε p => ge_of_tendsto ((u n).add_const ε) ((h s ε p).mono fun j h => ?_)
  have l := rk_add_le (a n - a j) (a j - .mk _ k) s
  rw [sub_add_sub_cancel] at l
  exact l.trans (add_le_add (rk_le_dist s (a n) (a j)) (rk_le (by simpa using h)))

theorem surjective : Surjective (of : Fam U E → Hull U E) := fun x => by
  obtain ⟨y, m, t⟩ := mem_closure_iff_seq_limit.1 (dense x)
  choose a e using m
  exact (exists_of_tendsto (a := a) (by simpa only [e])).imp fun _ => And.left

instance cField : CField (Hull U E) where
  const := (Fam.const U E).map of
  isClosed_const := IsSeqClosed.isClosed fun y x m t => by
    choose a m e using m
    obtain ⟨b, e, h⟩ := exists_of_tendsto (a := a) (x := x) (by simpa only [e])
    exact ⟨b, fun i => (h i).choose_spec ▸ m _ i, e⟩
  smul_const g := by rintro _ ⟨a, m, rfl⟩; exact ⟨g • a, fun i => CField.smul_const g (m i), of_smul g a⟩
  regular_const := by
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨b, h⟩ := a.choice 0 (fun i => CField.regular_const (m i))
      (fun g _ _ e h => ⟨CField.smul_const g h.1, by simpa [e] using congrArg (g • ·) h.2⟩) fun _ _ h => v_const_nonneg h.1
    exact ⟨of b, ⟨b, fun i => (h i).1, rfl⟩, by simpa using congrArg of (show a * b * a = a from Fam.ext fun i => (h i).2)⟩
  fraction_const := let ⟨a, m, h⟩ := Fam.exists_fraction (U := U) (E := E); ⟨of a, ⟨a, m, rfl⟩, by rwa [rank_of]⟩
  swaps_const g T x c f := by
    choose a e using fun n => surjective (x n)
    obtain ⟨θ, m, u, l, h⟩ := Fam.swaps g T a c f
    exact ⟨of θ, ⟨θ, m, rfl⟩, u.map of, l.of fun g e => by rw [← of_smul, e], fun n => by simpa [of_smul, e] using congrArg of (h n)⟩

instance field : VField (Hull U E) where
  v := val
  isValuation := {
    zero := top_unique (map_zero (of (U := U) (E := E)) ▸ le_val fun _ _ => rk_le (by simp))
    const := by
      rintro _ ⟨a, m, rfl⟩ n
      refine le_antisymm (not_lt.1 fun p => n (norm_le_zero_iff.1 ?_)) (le_val_of_v (s := 0) fun i => v_const_nonneg (m i))
      rw [rank_of, tendsto_nhds_unique (tendsto_rank_const m) ((a.tendsto_rk 0).congr fun i => rks_const (m i) le_rfl)]
      exact rk_of_lt p
    add := surjective.forall₂.2 fun a b => map_add of a b ▸ le_val fun r p =>
      (rk_add_le ..).trans (add_nonpos (rk_of_lt (lt_min_iff.1 p).1) (rk_of_lt (lt_min_iff.1 p).2))
    mul := surjective.forall₂.2 fun a b => EReal.add_le_of_forall_lt fun x p y q => by
      obtain ⟨s, l, p⟩ := EReal.exists_between_coe_real p; obtain ⟨r, k, q⟩ := EReal.exists_between_coe_real q
      exact (add_le_add l.le k.le).trans (map_mul of a b ▸ le_val_of_rk ((rk_mul_le a b s r).trans (add_nonpos (rk_of_lt p) (rk_of_lt q))))
    dense := surjective.forall.2 fun a => Metric.mem_closure_iff.2 fun ε p =>
      let ⟨s, h⟩ := a.exists_rk_le (half_pos p); let ⟨x, l, d⟩ := exists_le_val s a; ⟨x, (EReal.bot_lt_coe s).trans_le l, by linarith⟩
    split := surjective.forall.2 split
    small {ε} p := by
      obtain ⟨a, l, w⟩ := Family.choice_on countable_empty (fun i => exists_within (E i) (s := ε / 3) (s' := ε / 2) (by linarith))
        fun g _ _ _ w => w.smul g
      obtain ⟨-, u, -, -, h, k⟩ := exists_unit (U := U) w l
      exact ⟨u, lt_of_lt_of_le (EReal.coe_pos.2 (by linarith)) h, lt_of_lt_of_le (EReal.coe_lt_coe (by linarith)) k⟩ }

theorem lawTo (a : Fam U E) : LawTo U a.get (of a) where
  lt {s r} h := by
    obtain ⟨x, p, d⟩ := exists_of_rks_lt h
    obtain ⟨b, rfl⟩ := surjective x
    rw [← dist_eq_norm] at d
    exact (a.tendsto_rk s).eventually_lt_const (by linarith [a.rk_le_sub b s, rk_le_dist s a b, rk_of_lt p])
  gt {s t r} p h := by
    obtain ⟨x, l, d⟩ := exists_le_val t a
    rw [dist_eq_norm] at d
    exact (a.tendsto_rk t).eventually_const_lt (h.trans_le ((rks_le ((EReal.coe_lt_coe p).trans_le l) _).trans d))

open Classical in
def lim : Lim U E (Hull U E) where
  toFun a := if t : Tight U a then of (.mk a t) else 0
  map_one := (dite_eq_left .one).trans (map_one of)
  map_add h k := by simp only [h, k, h.add k, dite_true, ← map_add]; rfl
  map_mul h k := by simp only [h, k, h.mul k, dite_true, ← map_mul]; rfl
  map_smul g a := by simp only [Tight.smul_iff]; split_ifs with t; exacts [of_smul g (.mk a t), (smul_zero g).symm]
  lawTo t := by simpa [t] using lawTo (.mk _ t)
  junk t := dite_eq_right t

theorem lim_get (a : Fam U E) : lim a.get = of a := dite_eq_left a.tight

variable (U E) in
def ultraproduct : Ultraproduct U E where
  carrier := Hull U E
  lim := lim
  onto := surjective.forall.2 fun a => ⟨a.get, a.tight, lim_get a⟩
  mem_consts := ⟨fun ⟨a, m, e⟩ => ⟨fun i => .mk _ (m i), Family.lies_of a.tight.lies fun _ _ e => Const.ext e, (lim_get a).trans e⟩,
    fun ⟨c, l, e⟩ => ⟨.mk _ (.ofConst c l), fun i => (c i).mem, (lim_get _).symm.trans e⟩⟩

end Hull
end QuaternionForms.Limit
