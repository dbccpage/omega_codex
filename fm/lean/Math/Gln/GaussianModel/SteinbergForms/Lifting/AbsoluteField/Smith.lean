import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {R : Type} [Ring R] {s t : ℝ} {S : Set Site}

theorem mem_range {N : Lin} {f : N.Map Unit Unit} {y} : y ∈ f.range ↔ ∃ x, f x = y := by simp

variable (K) in
def IntegralOperators : Type := Absolute.integers (⊤ : SubField K)

namespace IntegralOperators

instance instRing : Ring (IntegralOperators K) := inferInstanceAs (Ring (Absolute.integers _))

def toBoundedOperator : IntegralOperators K →+* Bop K := (Absolute.integers _).subtype
def val : IntegralOperators K →+* K.Map Unit Unit := Bop.val.comp toBoundedOperator
def mk (a : K.Map Unit Unit) (h : a.act (ball 0) ≤ ball 0) : IntegralOperators K := ⟨.mk a ⟨0, h⟩, h, trivial⟩
def lattice (a : IntegralOperators K) : K.Mod Unit := (val a).act (ball 0)

variable {a b e f : IntegralOperators K}

@[simp] theorem val_mk (a : K.Map Unit Unit) (h) : val (mk a h) = a := rfl
@[ext] theorem ext (h : val a = val b) : a = b := Subtype.ext (Bop.ext h)
theorem lattice_le (a : IntegralOperators K) : a.lattice ≤ ball 0 := a.2.1
theorem lattice_mul (a b : IntegralOperators K) : (a * b).lattice = (val a).act b.lattice := Bop.lattice_mul ..

theorem dvd_iff : b ∣ a ↔ a.lattice ≤ b.lattice :=
  ⟨fun ⟨c, e⟩ => e ▸ (lattice_mul ..).trans_le (act_mono _ c.lattice_le), fun h => let ⟨c, i, e⟩ := exists_comp_of_act_le h; ⟨mk c i, ext e.symm⟩⟩

variable (K) in
def power (t : ℝ) : IntegralOperators K := mk (scalarMap |t|) (by rw [act_scalarMap]; exact twist_le _ (abs_nonneg t))

theorem on_power (S t) : On S (val (power K t)).graph := Bop.on_power S |t|
theorem commute (o : On S (val a).graph) (p : On Sᶜ (val b).graph) : Commute a b := Subtype.ext (Bop.On.commute o p disjoint_compl_right)
theorem commute_power (t) (a : IntegralOperators K) : Commute (power K t) a := commute (on_power ∅ t) (by simp)
theorem lattice_power_mul (p : 0 ≤ t) (a : IntegralOperators K) : (power K t * a).lattice = twist t a.lattice := by simp [lattice_mul, power, abs_of_nonneg p]
theorem lattice_power (p : 0 ≤ t) : (power K t).lattice = ball t := by simp [lattice, power, abs_of_nonneg p]

theorem lattice_power_pow (p : 0 ≤ t) (n : ℕ) : (power K t ^ n).lattice = ball (n * t) := by
  induction n with
  | zero => simp [lattice]
  | succ n h => rw [pow_succ', lattice_power_mul p, h]; simp [add_mul, add_comm]

theorem mul_eq_right (i : e * e = e) : e * a = a ↔ (val a).range ≤ (val e).range := by
  refine ⟨fun h _ m => ?_, fun h => ext (Lin.Map.ext fun x => ?_)⟩
  · obtain ⟨x, rfl⟩ := mem_range.1 m; exact mem_range.2 ⟨_, congr(val $h x)⟩
  obtain ⟨y, q⟩ := mem_range.1 (h (mem_range.2 ⟨x, rfl⟩))
  change val e (val a x) = _; rw [← q]; exact congr(val $i y)

theorem exists_proj (X : K.Sub Unit) : ∃ e : IntegralOperators K, e * e = e ∧ (val e).range = X := by
  obtain ⟨e, m, f, k⟩ := exists_proj_act (ball 0) X
  exact ⟨mk e (k.trans_le inf_le_left), ext (Lin.Map.ext fun x => f _ (m x)), by simpa using congr(span $k)⟩

theorem exists_proj_off (c : S.Countable) {X : K.Sub Unit} (o : On Sᶜ X) : ∃ e : IntegralOperators K, On Sᶜ (val e).graph ∧ e * e = e ∧ (val e).range = X := by
  obtain ⟨a, i, rfl⟩ := exists_proj X
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off c o (val a).graph
  exact ⟨mk ((perm g).onMap (val a)) (Divisible.perm a.lattice_le g), by simpa using! o, Subtype.ext ((smul_mul' g a.1 a.1).symm.trans congr(g • toBoundedOperator $i)),
    by simpa using! e⟩

theorem fixes (i : e * e = e) {x} (m : x ∈ sub (val e).range) : sub.onMap (val e) x = x := by
  have : sub (val e).range = (sub.onMap (val e)).range := by simp
  obtain ⟨y, rfl⟩ := mem_range.1 (this ▸ m)
  simpa using congr(sub.onMap $(show (val e).comp (val e) = val e from congrArg val i) y)

theorem lattice_proj (i : e * e = e) : e.lattice = lat (val e).range :=
  le_antisymm (le_inf (span_le_iff.1 (Bop.span_lattice _).le) e.lattice_le) fun x m => (mem_act _).2 ⟨x, m.2, fixes i m.1⟩

theorem exists_factor (i : e * e = e) (j : f * f = f) (l : rk (val e).range ≤ rk (val f).range) : ∃ u v, e = u * f * v := by
  obtain ⟨E, -, -, s, r⟩ := (IsRich.out (k := K)).exists_between (N' := ⊥) trivial trivial bot_le (by simp) l
  obtain ⟨R, g, h, -⟩ := exists_integral_iso r
  obtain ⟨p, m, -, k⟩ := exists_proj_act (ball 0) R
  have act (q : GaussianFoundations.Mat _ Unit) : ((Lin.Map.ofMat q).comp p).act (ball 0) = (lat R).map q := by rw [act_comp, k, act_ofMat, inf_comm]; rfl
  obtain ⟨a, n, rfl⟩ := exists_proj E
  obtain ⟨c, ci, ce⟩ := exists_comp_of_act_le (a := val a) (b := (Lin.Map.ofMat .fst).comp p)
    (by rw [act, ← lat_map (by rw [g.source, h.source]), g.source]; exact (lattice_proj n).le)
  obtain ⟨d, di, de⟩ := exists_comp_of_act_le (a := val e) (b := (Lin.Map.ofMat .snd).comp p)
    (by rw [act, ← lat_map (by rw [g.target, h.target]), g.target]; exact (lattice_proj i).le)
  have int (q : GaussianFoundations.Mat _ Unit) {c : K.Map Unit _} (h : c.act (ball 0) ≤ ball 0) : (((Lin.Map.ofMat q).comp p).comp c).act (ball 0) ≤ ball 0 := by
    grw [act_comp, h, act, lat_map_le]; exact inf_le_right
  refine ⟨mk _ (int .snd ci), mk _ (int .fst di), ?_⟩
  have le : (val (mk _ (int .fst di))).range ≤ (val a).range := fun _ h => let ⟨_, e⟩ := mem_range.1 h; g.source.le ⟨_, m _, e⟩
  rw [mul_assoc, (mul_eq_right j).2 (le.trans s)]
  refine ext (Lin.Map.ext fun x => ?_)
  have inj {y z} (u : y ∈ R) (v : z ∈ R) (e : Mat.fst.app y = Mat.fst.app z) : Mat.snd.app y = Mat.snd.app z := sub_eq_zero.1 <|
    Lin.Sub.mem_bot.1 (g.slack.le (Lin.Sub.mem_comap.2 (by convert sub_mem u v; ext (k | k) <;> simp; simpa [eq_sub_iff_add_eq] using (congrFun e k).symm)))
  exact congr($de x).symm.trans (inj (m _) (m _) (congr($ce _).trans congr(val $((mul_eq_right n).2 le) x)).symm)

end IntegralOperators

structure IsRank (r : R → ℝ) : Prop where
  zero : r 0 = 0
  left (x y) : r (x * y) ≤ r x
  right (x y) : r (x * y) ≤ r y
  add (x y) : r (x + y) ≤ r x + r y
  frobenius (x y z) : r (x * y) + r (y * z) ≤ r y + r (x * (y * z))

theorem isRank_rk : IsRank fun a : IntegralOperators K => rk (IntegralOperators.val a).range :=
  ⟨Bop.rank_zero, fun _ _ => Bop.rank_mul_le_left .., fun _ _ => Bop.rank_mul_le_right .., fun _ _ => Bop.rank_add_le ..,
    fun _ _ _ => Bop.rank_mul_add_rank_mul_le ..⟩

theorem eq_mul_of_add {g : ℝ → ℝ} (pos : ∀ x, 0 ≤ g x) (add : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g y = g x + g (y - x)) {x} (p : 0 ≤ x) (l : x ≤ 1) :
    g x = x * g 1 := by
  have low x (p : 0 ≤ x) (l : x ≤ 1) : x * g 1 ≤ g x := by
    refine le_of_tendsto (((tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).mul_const _) ((eventually_gt_atTop 0).mono fun n q => ?_)
    have le {k : ℕ} (l : k ≤ n) : (k / n : ℝ) ≤ 1 := div_le_one_of_le₀ (by simpa) (by simp)
    have mul (k) (l : k ≤ n) : g (k / n) = k * g (1 / n) := by
      induction k with
      | zero => simpa using add 0 0
      | succ k h => rw [add (k / n) _ (by positivity) (by gcongr; simp) (le l), h (by omega), ← sub_div]; simp [add_mul]
    have one := mul n le_rfl
    rw [div_self (by positivity)] at one
    rw [add (⌊x * n⌋₊ / n) x (by positivity) (div_le_of_le_mul₀ (by simp) p (Nat.floor_le (by positivity))) l,
      mul _ (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) l)), one]
    exact le_add_of_le_of_nonneg (le_of_eq (by simp; field_simp)) (pos _)
  linarith [low x p l, low (1 - x) (by linarith) (by linarith), add x 1 p l le_rfl]

namespace IsRank

section
variable {r r' : R → ℝ} (h : IsRank r)
include h

theorem nonneg (x) : 0 ≤ r x := by simpa [h.zero] using h.left x 0
theorem mono {x y} : x ∣ y → r y ≤ r x := fun ⟨_, e⟩ => e ▸ h.left ..

theorem split {e a} (i : e * e = e) : a ∣ e * a → r a = r (e * a) + r ((1 - e) * a) := fun ⟨c, k⟩ => by
  have u := h.frobenius (1 - e) a c
  rw [← k, show (1 - e) * (e * a) = 0 by simp [sub_mul, ← mul_assoc, i], h.zero] at u
  exact le_antisymm (by simpa [sub_mul] using h.add (e * a) ((1 - e) * a)) (by linarith)

theorem add_mul (k : IsRank r') (p : 0 ≤ t) : IsRank fun x => r x + t * r' x :=
  ⟨by simp [h.zero, k.zero], fun x y => by grw [h.left, k.left], fun x y => by grw [h.right, k.right], fun x y => by nlinarith [h.add x y, k.add x y],
    fun x y z => by nlinarith [h.frobenius x y z, k.frobenius x y z]⟩

end

open IntegralOperators
variable {r r' : IntegralOperators K → ℝ} (h : IsRank r)
include h

theorem power_mul (t) {e : IntegralOperators K} (i : e * e = e) : r (power K t * e) = rk (val e).range * r (power K t) := by
  have le {e f : IntegralOperators K} (i : e * e = e) (j : f * f = f) (l : rk (val e).range ≤ rk (val f).range) : r (power K t * e) ≤ r (power K t * f) := by
    obtain ⟨u, v, rfl⟩ := exists_factor i j l
    rw [← mul_assoc, (commute_power ..).left_comm]; exact (h.left ..).trans (h.right ..)
  have ex (X : K.Sub Unit) x (p : 0 ≤ x) (l : x ≤ rk X) : ∃ e : IntegralOperators K, e * e = e ∧ (val e).range ≤ X ∧ rk (val e).range = x := by
    obtain ⟨Y, -, -, k⟩ := (IsRich.out (k := K)).exists_between (N' := ⊥) trivial trivial bot_le (by simpa) l
    exact (exists_proj Y).imp fun _ ⟨i, e⟩ => ⟨i, e ▸ k⟩
  choose! E idem _ size using ex ⊤
  have eq {e : IntegralOperators K} (i : e * e = e) : r (power K t * E (rk (val e).range)) = r (power K t * e) :=
    have j := idem _ (rk_nonneg (val e).range) (rk_mono le_top); have s := size _ (rk_nonneg (val e).range) (rk_mono le_top)
    (le j i s.le).antisymm (le i j s.ge)
  have one := @eq 1 (by simp)
  rw [show rk (val (1 : IntegralOperators K)).range = 1 from Bop.rank_one, mul_one] at one
  rw [← eq i, ← one]
  refine eq_mul_of_add (g := fun x => r (power K t * E x)) (fun _ => h.nonneg _) (fun x y p l m => ?_) (rk_nonneg _) (rk_le_one _)
  obtain ⟨f, j, -, rfl⟩ := ex ⊤ y (p.trans l) (by simpa)
  obtain ⟨e, i, s, rfl⟩ := ex _ x p l
  replace s := (mul_eq_right j).2 s
  have s' x : f * (e * x) = e * x := by rw [← mul_assoc, s]
  have i' x : e * (e * x) = e * x := by rw [← mul_assoc, i]
  have a : rk (val e).range = rk (val (e * f)).range := le_antisymm (by simpa only [mul_assoc, s, i] using isRank_rk.left (e * f) e) (isRank_rk.left ..)
  rw [eq j, a, sub_eq_of_eq_add' (isRank_rk.split i ⟨_, (s' f).symm⟩), eq (by simp [mul_assoc, s', i']), eq (by simp [sub_mul, mul_sub, mul_assoc, s', i', j]),
    h.split i ⟨e * f, by rw [mul_assoc, s', (commute_power ..).left_comm]⟩]
  simp only [(commute_power t _).left_comm]

theorem le_of_power (k : IsRank r') (p : 0 ≤ t) {n : ℕ} (z : r (power K (n * t)) = 0) (l : ∀ i < n, r (power K (i * t)) ≤ r' (power K ((i + 1 : ℕ) * t))) (a) :
    r a ≤ r' a := by
  suffices ∀ i ≤ n, ∀ a : IntegralOperators K, a.lattice ≤ ball (i * t) → r a ≤ r' a from this 0 (by simp) a (by simpa using a.lattice_le)
  intro i m
  induction m using Nat.decreasingInduction with
  | self => exact fun a m => (h.mono (dvd_iff.2 (by rwa [lattice_power (by positivity)]))).trans (z.trans_le (k.nonneg a))
  | of_succ i m ih =>
    intro a low
    obtain ⟨X, st⟩ := exists_isStage ((i + 1 : ℕ) * t) a.lattice
    obtain ⟨e, j, rfl⟩ := exists_proj X
    have act s : (val e).act (ball s) = twist s (lat (val e).range) := by rw [act_ball, ← lattice_proj j]; rfl
    have d : a ∣ e * a := dvd_iff.2 <| by
      rw [lattice_mul]; refine (act_mono _ st.high).trans ?_
      rw [act_sup, act]; exact sup_le (act_le_iff.2 fun x m => (mem_preact _).2 (by rw [fixes j m.2]; exact m.1)) st.low
    rw [h.split j d, k.split j d]
    refine add_le_add ?_ (ih _ ?_)
    · calc _ ≤ r (power K (i * t) * e) := h.mono (dvd_iff.2 (by rw [lattice_power_mul (by positivity), lattice_proj j, ← act, lattice_mul]; gcongr))
        _ ≤ r' (power K ((i + 1 : ℕ) * t) * e) := by rw [h.power_mul _ j, k.power_mul _ j]; exact mul_le_mul_of_nonneg_left (l i m) (rk_nonneg _)
        _ ≤ _ := k.mono (dvd_iff.2 ?_)
      rw [lattice_power_mul (by positivity), lattice_proj j, lattice_mul]
      exact fun x m => (mem_act _).2 ⟨x, st.low m, fixes j ((twist_lat ..).le m).1⟩
    rw [lattice_mul]; refine (act_mono _ st.high).trans ?_
    rw [act_sup, act_ball]
    refine sup_le (act_le_iff.2 fun x m => (mem_preact _).2 (by simp [fixes j m.2])) ?_
    simpa [lattice] using (twist ((i + 1 : ℕ) * t)).mono (1 - e).lattice_le

end IsRank
end SteinbergForms.Lifting.Field
