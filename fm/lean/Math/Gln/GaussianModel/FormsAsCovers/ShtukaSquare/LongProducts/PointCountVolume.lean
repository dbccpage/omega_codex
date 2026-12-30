import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.RefinementLimit
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.DimensionCount

noncomputable section

namespace FormsAsCovers.Blur.Long.Cube
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Maass.Cycles Filter Topology Ruled Padded
open Grand.Volume (Exact Monos)

variable {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I}
  [Unbounded (𝒰 : Filter I)] {d e : ℕ} {𝓢 : Counting k 𝒰} {𝓜 : Monos E 𝓢.counter} (Q : Cube 𝓜 d) {X Y : ℕ → Fam k 𝒰} {t : ℝ}

instance : Q.padded.Grows := ⟨fun s X Y x y => by
  obtain ⟨A, a, p⟩ := Q.exists_le_pow x
  obtain ⟨B, b, q⟩ := Q.exists_le_pow y
  refine ⟨w d (Q.ruled.cls (A * B * Q.ruled.W)), d, fun j o => ?_⟩
  obtain ⟨Λ, l, e⟩ := ((eventually_ge_atTop 0).and (hullOver_eq s (x.mul (y.pow j)))).exists
  have c := (a.mul b).mul .W
  rw [← e, mul_comm (w ..), ← w_smul_pos (by positivity)]
  refine ((Q.pads_spec s).congr (Y := Q.pairs.lift X * Q.pairs.lift Y ^ j) ?_ l).trans_le <| (HullFunction.HullLe₂.le (.level (fine_le_of ((p.and q).mono fun m h =>
    (h.1.mul (h.2.pow j)).trans (.of_eq (by simp [mul_pow, pow_right_comm]))))) l).trans <| ((a.mul (b.pow j)).long_le l).trans <|
      w_mono le_rfl ((Nef.cls _).smul j.cast_nonneg) ((Below.of_covers (c.pow j) (.of_dvd ?_)).trans (.pow_le c j))
  · filter_upwards [Q.pairs.val_lift x.over, Q.pairs.val_lift y.over, Q.pairs.val_lift (x.mul (y.pow j)).over] with n a b c
    simp [a, b, c]
  · rw [mul_pow, mul_pow]; exact mul_dvd_mul (mul_dvd_mul_right (dvd_pow_self _ (by omega)) _) (dvd_pow_self _ (by omega))⟩

abbrev Bdd (X : ℕ → Fam k 𝒰) : Prop := Q.padded.Bounded (Q.pairs.val X)

def D (X : ℕ → Fam k 𝒰) : Q.padded.Dims := Q.padded.dims (Q.pairs.val X)

variable {Q} {ξ η : Q.ruled.TameFormalSums} {L : Multiset Q.ruled.TameFormalSums}

theorem bdd_mul (x : Q.Bdd X) (y : Q.Bdd Y) : Q.Bdd (X * Y) := x.mul y

theorem bdd_ray {Z} (z : Q.ruled.Tame Z) (t) : Q.Bdd (ray Z t) :=
  Q.bounded_of_dvd (P := 1) (fun _ => .rfl) (z.pow ⌈t⌉₊) ((ray_dvd Z (Nat.le_ceil t)).trans (pi_dvd fun m => by simp [ray_nat, pow_right_comm]))

theorem bdd_line (ξ : Q.ruled.TameFormalSums) : Q.Bdd (line ξ) := Finset.prod_induction _ Q.Bdd (fun _ _ => bdd_mul) .one fun X _ => bdd_ray X.2 _
theorem D_mul (x : Q.Bdd X) (y : Q.Bdd Y) : Q.D X + Q.D Y = Q.D (X * Y) := dims_mul x y
theorem dim_eq (e) (x : Q.Bdd X) : ∀ᶠ Λ in atTop, Q.ruled.long e X Λ = Q.padded.count.dim e (Q.D X) := by
  filter_upwards [hullOver_eq e x, eventually_ge_atTop 0] with Λ h l
  rwa [count_dim, D, dim_dims x, ← Q.long_lift X l]

theorem exists_D (Z : Q.padded.Dims) : ∃ X, Q.Bdd X ∧ Q.D X = Z := by
  obtain ⟨X, x, rfl⟩ := Z.exists_eq
  have e := Q.pairs.val_lift x.over
  have y : Q.Bdd (Q.pairs.lift X) := Evens.Incl.bounded ⟨e.mono fun _ e _ _ _ _ _ _ => by rw [e]⟩ (Q.pairs.systems _) x
  refine ⟨_, y, ?_⟩
  rw [D, dims_of x, dims_of y]
  exact (same _).eq.2 fun s M m => dimOver_congr (e.mono fun n => congrArg (· * M n)) (x.mul m)

theorem D_le (h : (Q.ruled.long e).HullLe₂ X Y) (x : Q.Bdd X) (y : Q.Bdd Y) : Q.padded.count.IsCoveredInDimension e (Q.D X) (Q.D Y) := fun M => by
  obtain ⟨M, m, rfl⟩ := exists_D M
  obtain ⟨Λ, l, a, b⟩ := ((eventually_ge_atTop 0).and ((dim_eq e (bdd_mul x m)).and (dim_eq e (bdd_mul y m)))).exists
  rw [D_mul x m, D_mul y m, ← a, ← b]; exact h M l

theorem D_add (x : Nef ξ) (y : Nef η) : Q.D (line (ξ + η)) = Q.D (line ξ) + Q.D (line η) :=
  have b := bdd_mul (bdd_line ξ) (bdd_line η)
  D_mul (bdd_line ξ) (bdd_line η) ▸ dims_eq (bdd_line _) b (fun _ => D_le (line_add_le ξ η).level (bdd_line _) b) fun _ => D_le (le_line_add x y).level b (bdd_line _)

open Classical in
def rays (ξ : Q.ruled.TameFormalSums) : ℚ≥0 →+ Q.padded.Dims := if x : Nef ξ then
  ⟨⟨fun t => Q.D (line ((t : ℝ) • ξ)), by simp [D]⟩, fun s t => by simpa [add_smul] using D_add (x.smul s.cast_nonneg) (x.smul t.cast_nonneg)⟩ else 0

theorem rays_apply (x : Nef ξ) (t : ℚ≥0) : rays ξ t = Q.D (line ((t : ℝ) • ξ)) := by simp [rays, x]

theorem rays_add (x : Nef ξ) (y : Nef η) : rays (ξ + η) = rays ξ + rays η := by
  ext t; simp [rays_apply, x, y, x.add y, D_add (x.smul t.cast_nonneg) (y.smul t.cast_nonneg)]

theorem rays_mono (b : Below e ξ η) (x : Nef ξ) (y : Nef η) (t) : Q.padded.count.IsCoveredInDimension e (rays ξ t) (rays η t) := by
  rw [rays_apply x, rays_apply y]
  exact D_le ((b.smul t.cast_nonneg).le (x.smul t.cast_nonneg) (y.smul t.cast_nonneg)) (bdd_line _) (bdd_line _)

theorem rays_small (x : Nef ξ) : Q.padded.count.Small e (rays ξ) := fun M ε p => by
  obtain ⟨M, m, rfl⟩ := exists_D M
  obtain ⟨v, h⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and ((dim_eq e m).and (dim_eq e (bdd_mul (bdd_line ξ) m))))
  have ⟨v0, lo, hi⟩ := h v le_rfl
  obtain ⟨j, j0, near⟩ := ((eventually_gt_atTop 0).and (((small_line ξ tendsto_inv_atTop_nhds_zero_nat).tendsto e M v0).eventually_le_const (lt_add_of_pos_right _ p))).exists
  obtain ⟨Λ, l, eq⟩ := ((eventually_ge_atTop v).and (dim_eq e (bdd_mul (bdd_line ((j : ℝ)⁻¹ • ξ)) m))).exists
  refine ⟨(j : ℚ≥0)⁻¹, by positivity, ?_⟩
  have dvd : line ((j : ℝ)⁻¹ • ξ) ∣ line ξ := by
    rw [line_eq Finsupp.support_smul]; exact Finset.prod_dvd_prod_of_dvd _ _ fun X _ => ray_dvd _ (mul_le_of_le_one_left (x.1 X) j.cast_inv_le_one)
  have := hullOver_sub (𝓕 := Q.padded) e (Q.incl_of_dvd (mul_dvd_mul_right dvd M)) (Q.pairs.systems _) (Q.pairs.systems _) v0 l
  simp only [padded, Q.long_lift _ v0, Q.long_lift _ (v0.trans l)] at this
  rw [add_comm, rays_apply x, D_mul (bdd_line _) m]
  push_cast; linarith [(h Λ l).2.2]

theorem count_newton (o : e < d) (p : 0 ≤ t) (A B) (h : Q.padded.count.IsCoveredInDimension (e + 1) A B) :
    t * Q.padded.count.dim e A ≤ Q.padded.count.dim (e + 1) (B + Q.D (ray (Q.F e) t)) - Q.padded.count.dim (e + 1) B := by
  obtain ⟨X, x, rfl⟩ := exists_D A
  obtain ⟨Y, y, rfl⟩ := exists_D B
  have f := bdd_ray (Q := Q) (.F e) t
  refine ge_of_tendsto (by simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (Q.padded.count.dim (e + 1) (Q.D Y))).const_add _) ((eventually_ge_atTop 1).mono fun j j0 => ?_)
  have g : Q.Bdd (ray (Q.F e) t ^ j) := by simpa only [Bdd, map_pow] using f.pow j
  obtain ⟨c, c0, e₀⟩ := ((eventually_ge_atTop 0).and (dim_eq e x)).exists
  obtain ⟨Λ, l, e₁, e₂, e₃, e₄⟩ := ((eventually_ge_atTop (j * t * c)).and <| (dim_eq (e + 1) y).and <| (dim_eq (e + 1) (bdd_mul y f)).and <|
    (dim_eq (e + 1) (bdd_mul x g)).and (dim_eq (e + 1) (bdd_mul y g))).exists
  have z : 0 ≤ Λ := l.trans' (by positivity)
  have lo := (newton (R := Q.ruled) (t := j * t) o X le_rfl c0 (by positivity)).trans <| (HullFunction.mono _ _ (by positivity) (by simpa using l)).trans <|
    HullFunction.dvd _ (mul_dvd_mul_left X (show _ ∣ ray (Q.F e) t ^ j from pi_dvd fun m => by
      rw [Pi.pow_apply, ray, ray, ← pow_mul]; exact pow_dvd_pow _ (Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil]; linarith)))) z
  have hi := HullFunction.Concave.anti (h := Q.ruled.long (e + 1)) (Q.ruled.concave_ray e t).level Y z le_rfl one_pos j0
  replace h := h (Q.D (ray (Q.F e) t ^ j))
  rw [D_mul x g, D_mul y g, ← e₃, ← e₄] at h
  rw [D_mul y f, ← e₀, ← e₁, ← e₂]
  simp only [zero_mul, add_zero, pow_one, Nat.cast_one, div_one, HullFunction.zero] at hi lo
  grw [← hi, ← add_div, le_div_iff₀ (by positivity)]
  linarith

def points (e : ℕ) (L : Multiset Q.ruled.TameFormalSums) : ℝ := Q.padded.count.whole.cuts (L.map rays) e 0

theorem points_nonneg (e) (L : Multiset Q.ruled.TameFormalSums) : 0 ≤ points e L := Count.Cycle.nonneg ..

theorem points_mono (b : Below e ξ η) (x : Nef ξ) (y : Nef η) (L) : points e (ξ ::ₘ L) ≤ points e (η ::ₘ L) := by
  simpa [points] using Count.Cycle.cut_mono _ (rays_mono b x y) 0

theorem w_le_points (x : Nef ξ) : w d ξ ≤ points d (.replicate d ξ) / d.factorial := by
  refine w_le_of_bounds (f := fun e ξ => points e (.replicate e ξ) / e.factorial) ⟨fun _ => ?_, fun _ => div_nonneg (points_nonneg ..) (by positivity), ?_⟩ le_rfl x
  · obtain ⟨Λ, l, e⟩ := ((eventually_ge_atTop Q.vol).and (dim_eq (Q := Q) (X := 1) 0 .one)).exists
    simpa [points, D] using ((le_long_zero (R := Q.ruled) 1 Q.vol_pos.le le_rfl).trans (HullFunction.mono _ _ Q.vol_pos.le l)).trans e.le
  intro e ξ η δ o x y p b
  have r := (Q.ruled.nef_ruling e).smul p
  have : points (e + 1) (.replicate (e + 1) η) + (e + 1) * (δ * points e (.replicate e η)) ≤ points (e + 1) (.replicate (e + 1) ξ) := by
    simp only [points, Multiset.map_replicate]
    grw [Count.Cycle.mul_le_cut (R := rays (δ • Q.ruled.ruling e)) (s := e + 1) (s' := e) _ p fun u => by
      rw [rays_apply r, smul_smul, line_cls (.F e)]; exact count_newton o (by positivity), Count.Cycle.cuts_add, ← rays_add y r]
    exact (Count.Cycle.cuts_le (β := rays ξ) _ (fun α m => Multiset.eq_of_mem_replicate m ▸ rays_mono b (y.add r) x) 0).trans (by rw [Multiset.card_replicate])
  grw [← this, Nat.factorial_succ]
  push_cast; field_simp; rfl

theorem dim_line (a : Ample ξ) : Q.padded.count.dim d (Q.D (line ξ)) = w d ξ := by
  obtain ⟨Λ, l, e⟩ := ((eventually_ge_atTop (w d ξ)).and (dim_eq d (bdd_line ξ))).exists
  rw [← e, long_top, a.fine ((w_nonneg ..).trans l), min_eq_left l]

theorem w_eq_points (a : Ample ξ) : w d ξ = points d (.replicate d ξ) / d.factorial := (w_le_points a.1).antisymm <| by
  simpa [← dim_line a, rays_apply a.1, points, div_eq_mul_inv] using Q.padded.count.whole.points_le (rays ξ) d d 1

theorem sharp (a : Ample ξ) : Q.padded.count.whole.Sharp d d (rays ξ) := fun u => by
  rw [mul_div_left_comm, ← Multiset.map_replicate, ← points, ← w_eq_points a, Count.whole_apply, rays_apply a.1]
  refine ge_of_tendsto (x := 𝓝[>] (u : ℝ)) ((continuous_pow d).mul_const _).continuousWithinAt (eventually_mem_nhdsWithin.mono fun t (o : _ < t) => ?_)
  have p := u.cast_nonneg.trans_lt o
  rw [← w_smul_pos p, ← dim_line (a.smul p)]
  simpa only [add_zero] using D_le ((Below.of_le (e := d) (smul_le_smul_of_nonneg_right o.le a.1.1)).le (a.1.smul u.cast_nonneg) (a.smul p).1) (bdd_line _) (bdd_line _) 0

theorem points_add (x : Nef ξ) (y : Nef η) (n : ∀ α ∈ L, Nef α) (e : L.card + 1 = d) : points d ((ξ + η) ::ₘ L) = points d (ξ ::ₘ L) + points d (η ::ₘ L) := by
  have g : Nef L.sum := ⟨Multiset.sum_nonneg fun α m => (n α m).1⟩
  have key {ξ η} (x : Nef ξ) (y : Nef η) : points d ((L.sum + Q.ruled.rulings + ξ + η) ::ₘ L) = points d ((L.sum + Q.ruled.rulings + ξ) ::ₘ L) + points d (η ::ₘ L) := by
    have a : Ample (L.sum + Q.ruled.rulings + ξ + η) := by convert ((g.add x).add y).ample one_pos using 1; module
    have c := rays_small (e := d) a.1
    have s := Count.Cycle.Sharp.cuts (l := 1) (L := L.map rays) (by simpa only [Multiset.card_map, add_comm 1, e] using sharp a) c <| Multiset.forall_mem_map_iff.2 fun α m =>
      ⟨_, .trans (congrArg _ (by module)) (rays_add (n α m) ((((Nef.mk (sub_nonneg.2 (Multiset.single_le_sum (fun α m => (n α m).1) α m))).add Q.ruled.nef_rulings).add x).add y))⟩
    simp only [points, Multiset.map_cons, rays_add ((g.add Q.ruled.nef_rulings).add x) y] at s c ⊢
    simpa using s.cut_add c
  have b := key .zero x
  have c := key .zero (x.add y)
  simp only [add_zero, ← add_assoc] at b c
  linarith [key x y]

end FormsAsCovers.Blur.Long.Cube
