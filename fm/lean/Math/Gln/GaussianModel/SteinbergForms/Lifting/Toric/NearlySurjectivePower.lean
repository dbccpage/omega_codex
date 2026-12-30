import Gln.GaussianModel.SteinbergForms.Lifting.Toric.ApproximateVanishing

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme Filter Topology
open scoped NNRat

variable {n W q : ℕ} {Y : Scheme n} {C : LenCat ℚ} {N : Y.forms.Mod C} {S : Fin 2 → Finset (Fin n)} {t : ℚ≥0} {e : Exp n}

variable (S) in
def all : Exp n := fun k i => if i ∈ S k then 1 else 0

theorem Good.le_all (h : Good S e) (l : e.deg ≤ fun _ => t) : e ≤ t • all S := fun k i => by
  by_cases m : i ∈ S k
  exacts [by simpa [all, m] using (le_deg e k i).trans (l k), by simp [h k i m]]

variable (W N S t) in
def Onto (u : Weight) (c : ℝ) : Prop := ∀ b, weight b ≤ W →
  len (N.obj (weight b + u + (t • all S).deg)) - rank (N.act (weight b + u) (weight b + u + (t • all S).deg) (Y.mono (t • all S))) ≤ c

theorem Onto.flat {u c} (h : Onto W N S t u c) (ne : ∀ k, (S k).Nonempty) (le : u + (t • all S).deg ≤ 1)
    (near : ∀ b, weight b ≤ W → ∀ w ∈ Set.Icc u 1, |len (N.obj (weight b + w)) - len (N.obj (weight b + 1))| ≤ c) :
    Flat N W S u (fun _ => t) (6 * c) := fun b v e l g small => by
  choose o ho using ne
  obtain ⟨m, eq⟩ := exists_add_of_le (Good.le_all (e := pure v (o 0) (o 1) + e) (t := t)
    ((((good_coord (ho 0)).smul _).add ((good_coord (ho 1)).smul _)).add g) (by simpa))
  have d : (t • all S).deg = v + e.deg + m.deg := by simp [eq]
  have f := rank_comp_comp_le (N.act (weight b + u) _ (Y.mono (pure v (o 0) (o 1)))) (N.act (weight b + u + v) _ (Y.mono e))
    (N.act (weight b + u + v + e.deg) (weight b + u + (t • all S).deg) (Y.mono m))
  rw [act_act N (Y.mono_sec e) (Y.mono_sec m) rfl (by rw [d]; abel), ← Y.mono_add,
    act_act N (Y.mono_sec _) (Y.mono_sec _) (by rw [deg_pure]) (by rw [d, deg_add]; abel), ← Y.mono_add, show m + e + _ = t • all S by rw [eq]; abel] at f
  have k {x} (p : x ≤ (t • all S).deg) := abs_le.1 (near b l (u + x) ⟨le_self_add, by grw [p, le]⟩)
  have x := k (d.ge.trans' (le_add_right le_self_add)); have y := k (d.ge.trans' le_self_add); have z := k le_rfl
  simp only [← add_assoc] at x y z
  rw [isoError_eq]; linarith [h b l, x.2, y.2, z.1]

theorem mem_window {b} : b ∈ Nets.window (Fin 2) W ↔ weight b ≤ W := by simp [Pi.le_def]

variable (S) in
def start (t : ℚ≥0) : Weight := 1 - ((2 * t) • all S).deg

theorem eventually_small (d) {u : Weight} (p : ∀ k, 0 < u k) : ∀ᶠ t : ℚ≥0 in 𝓝[>] 0, t • d ≤ u :=
  eventually_all.2 fun k => nhdsWithin_le_nhds ((Continuous.tendsto' (f := (· * d k)) (by fun_prop) 0 0 (zero_mul _)).eventually_le_const (p k))

theorem tendsto_start : Tendsto (start S) (𝓝[>] 0) (𝓝 1) :=
  (Continuous.tendsto' (continuous_pi fun _ => by simp [start]; fun_prop) _ _ (by simp [start])).mono_left nhdsWithin_le_nhds

variable (q) [NeZero n] [NeZero q]

theorem exists_top (ne : ∀ k, (S k).Nonempty) : ∃ W, ∀ κ r, ∀ η > 0, ∃ θ > 0, ∀ᶠ t in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0,
    ∀ ⦃Y : Scheme n⦄ {C : LenCat ℚ} {N : Y.forms.Mod C} {χ s}, Regular (W + (n + 1)) N χ → Stratum N q κ S ε → χ (total n) ≤ s →
      Onto W N S t (start S t) (θ * s) → |χ (r * β n q)| ≤ η * s := by
  obtain ⟨W, K, U, d, unit, cont, near⟩ := exists_near q ne
  refine ⟨W, fun κ r η pos => ?_⟩
  obtain ⟨r, rfl⟩ := (((ch n).val_isUnit (signed 1)).mul unit).dvd (a := r)
  obtain ⟨θ, θ₀, lt⟩ := exists_pos_mul_lt pos (bound (r * β n q) * K * 6 + 2)
  have close x : ∀ᶠ w in 𝓝 1, bound (x * ch n (signed w) - x * ch n (signed 1)) ≤ θ :=
    eventually_bound (fun χ => ((continuous_character₃ χ x).comp continuous_signed).tendsto 1) θ₀
  refine ⟨θ, θ₀, ?_⟩
  filter_upwards [tendsto_start (S := S) (close (U 0 * (r * β n q))), ((tendsto_start (S := S)).Icc tendsto_const_nhds).eventually
    (eventually_smallSets_forall.2 ((Nets.window (Fin 2) W).eventually_all.2 fun b _ => close (ch n (signed (weight b))))),
    eventually_all.2 fun k => ((tendsto_start (S := S)).apply_nhds k).eventually_const_lt one_pos,
    eventually_small ((2 : ℚ≥0) • (all S).deg) (u := 1) fun _ => one_pos, self_mem_nhdsWithin] with t (a : bound _ ≤ θ) b u₀ le (t₀ : 0 < t)
  have sum : start S t + (t • all S).deg + (t • all S).deg = 1 := by
    rw [add_assoc, ← deg_add, ← add_smul, ← two_mul, start, tsub_add_cancel_of_le]; rwa [deg_smul, mul_comm, mul_smul]
  filter_upwards [nhdsWithin_le_nhds (eventually_bound (r := fun ε => ch n (signed (start S t)) * (r * β n q) * U ((κ + 1) * ε))
    (fun χ => ((cont χ _).tendsto 0).comp (Continuous.tendsto' (by fun_prop) 0 _ (mul_zero _))) θ₀),
    eventually_small ((κ + 1 : ℚ≥0) • d) (u := start S t ⊓ fun _ => t) fun k => lt_min (u₀ k) t₀, self_mem_nhdsWithin]
    with ε (c : bound _ ≤ θ) small ε₀ Y C N χ s reg st size onto
  have tiny {x} (h : bound x ≤ θ) : |χ x| ≤ θ * s := (reg.abs_le x).trans (mul_le_mul h size reg.nonneg θ₀.le)
  have len {b w} (p : weight b ≤ W) (q : w ≤ 1) := reg.len (a := weight b + w) (by push_cast; exact add_le_add p (le_add_left q))
  have k := near reg.mono st (onto.flat ne (le_self_add.trans sum.le) fun x l w m => by
    simpa only [len l m.2, len l le_rfl, map_add, AddChar.map_add_eq_mul, map_sub] using tiny (b w m x (mem_window.2 l))) ε₀
    (by rwa [mul_comm, mul_smul]) tsub_le_self r
  have a := tiny a; have c := tiny c; have := mul_le_mul_of_nonneg_right lt.le (reg.nonneg.trans size)
  rw [map_sub, mul_comm _ (ch n _), mul_comm _ (ch n _)] at a; rw [map_sub, mul_right_comm _ _ (U _), mul_right_comm _ _ (U _)] at c
  simp only [← mul_assoc (G := Chow n), abs_le] at a c k ⊢; constructor <;> linarith [a.1, a.2, c.1, c.2, k.1, k.2]

end SteinbergForms.Lifting.Toric
