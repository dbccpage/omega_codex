import Gln.GaussianModel.RankTwo.Planes.Matrices.LocalAction
import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
variable {τ : Scale} {Q : Width τ} {ι ι' ι'' ι''' : τ → Type} {κ κ' κ'' κ''' : Type} [Finite κ] [Finite κ'] [Finite κ''] [Finite κ''']
  [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] [∀ i, Fintype (ι''' i)] {L : Lin} {x y : τ → Qbar} {a : ∀ i, Matrix (ι' i) (ι i) Qbar}

namespace Acts
variable [Ranked L] {R : (τ → Qbar) → Prop} [RingClosed R] (𝒜 : Acts Q R L) (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'') (D : Space Q ι''' κ''')

theorem rk_le_of_factor {p q c} (h : Entries R a) (hp : Entries R p) (hq : Entries R q)
    (e : ∀ᶠ i in τ.𝒰, (p i : Matrix (ι''' i) (ι' i) Qbar) * a i * (q i : Matrix (ι i) (ι'' i) Qbar) = c i) : rk (𝒜.op C D c).range ≤ rk (𝒜.op A B a).range := by
  rw [← 𝒜.op_congr C D ((hp.mul h B.poly).mul hq A.poly) e, ← 𝒜.op_comp C A D (hp.mul h B.poly) hq, ← 𝒜.op_comp A B D hp h]
  simp only [Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

theorem rk_submatrix_le (h : Entries R a) (f : ∀ i, ι''' i → ι' i) (g : ∀ i, ι'' i → ι i) :
    rk (𝒜.op C D fun i => (a i).submatrix (f i) (g i)).range ≤ rk (𝒜.op A B a).range := by
  classical
  exact 𝒜.rk_le_of_factor A B C D h (Entries.one.submatrix f fun _ => id) (Entries.one.submatrix (fun _ => id) g) (.of_forall fun _ => by ext; simp [mul_apply, one_apply])

theorem rk_eq_sum {α : Type} [Fintype α] [DecidableEq α] (f : ∀ i, ι i → α) (E : ∀ k, Space Q (fun i => {j // f i j = k}) κ') {a} (h : Entries R a)
    (z : ∀ i u v, f i u ≠ f i v → a i u v = 0) : rk (𝒜.op A A a).range = ∑ k, rk (𝒜.op (E k) (E k) fun i => (a i).submatrix (↑) (↑)).range := by
  let P := Space.pi (ι := fun k i => {j // f i j = k}) E
  let g i (u : Σ k, {j // f i j = k}) := u.2.1
  refine ((𝒜.rk_submatrix_le A A P P h g g).antisymm (𝒜.rk_submatrix_le P P A A (h.submatrix g g) (fun _ j => ⟨_, j, rfl⟩) fun _ j => ⟨_, j, rfl⟩)).symm.trans ?_
  rw [← rk_pi, ← Lin.Map.image_pi, show Lin.Sub.pi (fun _ => ⊤) = ⊤ by ext; simp]
  refine congrArg (fun f : L.Map _ _ => rk f.range) ?_
  ext x ⟨k, j⟩
  rw [𝒜.op_to_pi P E (h.submatrix g g), Lin.Map.tuple_apply]; dsimp only
  rw [𝒜.op_from_pi (E k) E ((h.submatrix g g).submatrix ..), Lin.Map.cotuple_apply]
  dsimp only
  refine (Fintype.sum_eq_single k fun l n => ?_).trans (by rw [Lin.Map.pi_apply]; rfl)
  rw [← 𝒜.op_congr (E l) (E k) .zero]
  · simp
  exact .of_forall fun i => Matrix.ext fun u v => (z i u.1 v.1 (by rw [u.2, v.2]; exact n.symm)).symm

end Acts

variable {K : Type} [Field K] [NumberField K] {e : K →+* Qbar} {𝔭 : HeightOneSpectrum (𝓞 K)} {θ r t : ℝ} {n : τ → ℕ}

variable (𝔭) in
def leaves (t : ℝ) (y : K) : ℝ := 1 + Real.log (max (Spot.abs (some 𝔭) y) (Real.exp (-t))) / t

theorem leaves_le (p : 0 < t) {y : K} (z : 0 ≤ r) : leaves 𝔭 t y ≤ r ↔ Spot.abs (some 𝔭) y ≤ Real.exp ((r - 1) * t) := by
  rw [leaves, ← le_sub_iff_add_le', div_le_iff₀ p, Real.log_le_iff_le_exp (by positivity), max_le_iff, and_iff_left (Real.exp_le_exp.2 (by nlinarith))]

theorem le_leaves (p : 0 < t) {y : K} : r ≤ leaves 𝔭 t y ↔ Real.exp ((r - 1) * t) ≤ Spot.abs (some 𝔭) y ∨ r ≤ 0 := by
  rw [leaves, ← sub_le_iff_le_add', le_div_iff₀ p, Real.le_log_iff_exp_le (by positivity), le_max_iff, Real.exp_le_exp]
  exact or_congr_right ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩

theorem LocalSize.pow (y : K) (h : (Width.N τ).Ratio n t) : LocalSize e {𝔭} (t * Real.log (Spot.abs (some 𝔭) y)) fun i => e y ^ n i := fun c l =>
  ((h.mul_const _).eventually_le_const l).mono fun i l => ⟨y ^ n i, by simp, fun _ m => Real.le_exp_of_log_le <| by
    rw [Finset.mem_singleton.1 m]
    rwa [div_mul_eq_mul_div, div_le_iff₀ (mod_cast τ.N_pos i), ← Real.log_pow, Spot.abs, ← map_pow] at l⟩

namespace Frame
variable [World L] {W : AllFields τ L} (F : Frame W Q) {V D : L.Div}

theorem deg_scalar (h : W.Size D x) (h' : W.Size (-D) y) (inv : ∀ i, y i * x i = 1) (E : L.Div) :
    deg (Sum.elim (fun _ => 0) fun _ => E) (F.act fun i => x i • 1).graph = ddeg (0 ⊓ (E - D)) := by
  have mor {D x} (h : W.Size D x) (E) := (Lin.Map.Mor.one (ι := Unit) fun _ => le_refl 0).prod ((F.mor (.block Q) (.block Q) (.scalar h)).add_const E)
  have m := mor h (E - D)
  have m' := mor h' E
  simp only [Acts.op_block, Pi.zero_apply, zero_add, add_sub_cancel, neg_add_eq_sub] at m m'
  have n : Neutral (Lin.Sub.ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) := by in_class
  have one : (F.act fun i => y i • 1) * F.act (fun i => x i • 1) = 1 := by
    rw [← F.act_mul (.scalar h'.adm) (.scalar h.adm)]; simp only [smul_mul_smul_comm, inv, mul_one, one_smul, F.act_one]
  convert m.deg_image m' n.1 (fun v _ => by simp [← Lin.Map.mul_apply, one, funext_iff]) using 1
  · congr 1; ext v
    refine ⟨fun m => Lin.Map.mem_image.2 ⟨fun _ => v (.inl ()), by simp, ?_⟩, fun m => ?_⟩
    · simpa [Lin.Map.mem_graph, funext_iff] using m
    · obtain ⟨v, k, rfl⟩ := Lin.Map.mem_image.1 m
      simpa [Lin.Map.mem_graph] using congrArg (F.act fun i => x i • 1) (sub_eq_zero.1 (by simpa using k))
  · rw [deg, n.2, Degrees.vol_diagonal, sub_zero]; rfl

variable [Reductions L]

theorem rk_mod_scalar (p : 0 ≤ V) (h : W.Size D x) (h' : W.Size (-D) y) (inv : ∀ i, y i * x i = 1) (l : ∀ z, V.1 z ≠ 0 → D.1 z ≤ 0) :
    ddeg V * rk ((F.mod V).act fun i => x i • 1).range = ddeg ((V + D ⊓ 0) ⊔ 0) := by
  have g := F.red_graph (V := V) (.block Q) (.block Q) (.scalar (h.mono_on (Set.subset_univ _) l))
  have snd (f : (Red V).Map Unit Unit) : f.range = f.graph.map .snd := by ext; rw [Lin.Sub.mem_map_snd]; simp
  have a := F.deg_scalar h h' inv (-V)
  have b := F.deg_scalar h h' inv 0
  simp only [Acts.op_block] at g
  rw [deg, Sum.elim_lam_const_lam_const, Degrees.vol_zero] at b
  rw [snd, ← g, mul_rk_map_red p, Reduction.lenAt_snd p, show (V + D ⊓ 0) ⊔ 0 = 0 ⊓ (0 - D) - 0 ⊓ (-V - D) from Subtype.ext (funext fun z => by
    change max (V.1 z + min (D.1 z) 0) 0 = min 0 (0 - D.1 z) - min 0 (-V.1 z - D.1 z); have := l z; grind), map_sub]
  rw [deg] at a; linarith

private theorem rk_mod_pow (p : 0 ≤ V) {d : ℕ} (z : d ≠ 0) (h : (Width.N τ).Ratio n t) (l : ∀ z, V.1 z ≠ 0 → t * (W.size d).1 z ≤ 0) :
    ddeg V * rk ((F.mod V).act fun i => (d : Qbar) ^ n i • 1).range = ddeg ((V + (t • W.size d) ⊓ 0) ⊔ 0) :=
  F.rk_mod_scalar (y := fun i => (d : Qbar)⁻¹ ^ n i) p (.pow _ h) (by rw [← smul_neg t (W.size d), ← Rat.cast_natCast, ← W.size_rat_inv]; exact .pow _ h) (by simp [z]) l

theorem rk_mod_prime_pow (z : 0 ≤ V) (f : W.infty ⊓ V = 0) (p : Nat.Primes) (h : (Width.N τ).Ratio n t) :
    ddeg V * rk ((F.mod V).act fun i => ((p : ℕ) : Qbar) ^ n i • 1).range = ddeg V - ddeg (V ⊓ (t * Real.log p) • W.splitting.div p) := by
  have pos : 0 ≤ t * Real.log p := mul_nonneg (ge_of_tendsto' h fun _ => by positivity) (Real.log_natCast_nonneg _)
  have key w : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ V.1 w ∧ (a = 0 ∨ V.1 w = 0) ∧ t * Real.log p * (W.splitting.div p).1 w = b ∧ t * (W.size (p : ℕ)).1 w = a - b :=
    ⟨_, _, mul_nonneg pos (W.infty_nonneg w), mul_nonneg pos (W.splitting.div_nonneg p w), z w,
      (min_eq_iff.1 (congrArg (·.1 w) f)).imp (mul_eq_zero_of_right _ ·.1) (·.1), rfl, by rw [W.size_prime, ← mul_sub, mul_assoc]; rfl⟩
  rw [rk_mod_pow F z p.2.ne_zero h fun w _ => by obtain ⟨a, b, k⟩ := key w; clear key; grind, ← map_sub]
  refine congrArg _ (Subtype.ext (funext fun w => ?_))
  obtain ⟨a, b, _, _, _, _, h, k⟩ := key w
  change max (V.1 w + min (t * (W.size _).1 w) 0) 0 = V.1 w - min (V.1 w) (t * Real.log p * (W.splitting.div p).1 w)
  rw [h, k]; clear key h k; grind

variable (A : Space Q ι κ) [∀ i, DecidableEq (ι i)]

theorem rk_mod_smul (h : W.Integral V x) : rk ((F.mod V).op A A fun i => x i • 1).range = rk ((F.mod V).act fun i => x i • 1).range * rk (F.sub A) := by
  have o : (RedOn V ∅).HasMap ((F.mod V).act fun i => x i • 1) := by
    rw [← Acts.op_block, Class.HasMap, ← F.red_graph _ _ (.scalar h), Acts.op_block]; exact On.redOn (F.on_scalar h.adm)
  rw [← rk_tens_red (o.image (Class.top _)) (On.mono (F.on_sub A) (by simp)), F.red_sub, ← rk_reindex (Equiv.punitProd κ) (Lin.Sub.tens ..)]
  have smul {ι'} [∀ i, Fintype (ι' i)] (B : Space Q ι' κ) {a} := (F.mod V).op_smul B A h (a := a)
  congr 1; ext v
  simp only [Lin.Map.mem_image, Lin.Sub.mem_reindex, Lin.Sub.mem_tens, Lin.Sub.mem_top, true_and, Equiv.punitProd_apply, forall_const]
  refine ⟨fun ⟨w, k⟩ => k ▸ ⟨fun k => ⟨_, funext fun _ => (smul A .one w k).symm⟩, Acts.op_mem _ A A (.scalar h) w⟩, fun ⟨k, m⟩ => ?_⟩
  choose w k using k
  have s : (F.mod V).Stable ((F.mod V).act fun i => x i • 1).graph := F.stable_mod <| by
    rw [← Acts.op_block, ← F.red_graph _ _ (.scalar h), Acts.op_block]; exact On.redOn (On.mono (F.on_scalar h.adm) (by simp))
  have c := (F.mod V).op_mem_right A A .one s (x := fun p => Sum.elim (w p.1) (fun _ => v p.1) p.2) (by simpa [Lin.Map.mem_graph] using k)
  refine ⟨(w · ()), funext fun j => ?_⟩
  simp [Lin.Map.mem_graph, (Acts.mem_sub _ A).1 m] at c
  exact (smul A .one ..).trans (congrFun (c j) ())

variable (u : Under e {𝔭} θ W V) (full : ∀ z, V.1 z ≠ 0 → V.1 z = θ * ((W.wide e).div (some 𝔭)).1 z)
include full

private theorem exists_scalar (z : 0 ≤ r) (l : r ≤ 1) : ∃ x y, LocalSize e {𝔭} ((r - 1) * θ) x ∧ LocalSize e {𝔭} (-((r - 1) * θ)) y ∧ (∀ i, x i * y i = 1) ∧
    rk ((F.loc u).op A A fun i => x i • 1).range = r * rk (F.sub A) := by
  obtain ⟨d, n, small⟩ := Siegel.exists_denom (.single (some 𝔭) 1)
  have neg : Real.log (Spot.abs (some 𝔭) (d : K)) < 0 := Real.log_neg (Logs.abs_pos _ (by simpa)) ((small 𝔭).trans_lt (by simp))
  have low : (r - 1) * θ ≤ 0 := by nlinarith [u.depth_pos]
  obtain ⟨t, pos, eq⟩ : ∃ t ≥ 0, t * Real.log (Spot.abs (some 𝔭) (d : K)) = (r - 1) * θ := ⟨_, div_nonneg_of_nonpos low neg.le, div_mul_cancel₀ _ neg.ne⟩
  have h := (Width.N τ).ratio_floor pos
  have a := LocalSize.pow (e := e) (𝔭 := 𝔭) d h
  have b := LocalSize.pow (e := e) (𝔭 := 𝔭) (d : K)⁻¹ h
  rw [eq, map_natCast] at a
  rw [show Spot.abs (some 𝔭) (d : K)⁻¹ = (Spot.abs (some 𝔭) (d : K))⁻¹ from map_inv₀ (HeightOneSpectrum.adicAbv K 𝔭) _, Real.log_inv, mul_neg, eq] at b
  have size w (k : V.1 w ≠ 0) : t * (W.size d).1 w = (r - 1) * V.1 w := by
    rw [← map_natCast e, W.size_eq, AllFields.divisor_apply (right_ne_zero_of_mul (full w k ▸ k)), Logs.logs_apply, ← mul_assoc, eq, full w k, mul_assoc]
  have le w (k : V.1 w ≠ 0) := (size w k).trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) (u.nonneg w))
  have adm := Adm.pow d (.of_ratio h)
  refine ⟨_, _, a, b, by simp [n], ?_⟩
  rw [F.loc_op u A A (.scalar (a.mono low)) (.scalar adm), F.rk_mod_smul A (u.integral adm (a.mono low))]
  refine congrArg (· * _) (mul_left_cancel₀ u.pos.ne' ?_)
  rw [rk_mod_pow F u.nonneg n h le, mul_comm, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (Subtype.ext (funext fun w => ?_))
  change max (V.1 w + min (t * (W.size _).1 w) 0) 0 = r * V.1 w
  by_cases k : V.1 w = 0
  · simp [k]
  rw [min_eq_left (le w k), size w k, sub_one_mul, add_sub_cancel, max_eq_left (mul_nonneg z (u.nonneg w))]

variable {d : ∀ i, ι i → K}

omit full [∀ i, Fintype (ι i)] in
private theorem sized (h : ∀ i j, Spot.abs (some 𝔭) (d i j) ≤ Real.exp (t * τ.N i)) : Entries (LocalSize e {𝔭} t) fun i => diagonal fun j => e (d i j) :=
  .diagonal_of (fun _ => e) (fun i y => Spot.abs (some 𝔭) y ≤ Real.exp (t * τ.N i)) (.of_forall h) fun _ h => .of_le (by simpa using h)

variable (int : ∀ i j, Spot.abs (some 𝔭) (d i j) ≤ 1)
include int

private theorem piece (z : 0 ≤ r) (l : r ≤ 1) : let ρ := rk ((F.loc u).op A A fun i => diagonal fun j => e (d i j)).range
    ((∀ i j, leaves 𝔭 (θ * τ.N i) (d i j) ≤ r) → ρ ≤ r * rk (F.sub A)) ∧ ((∀ i j, r ≤ leaves 𝔭 (θ * τ.N i) (d i j)) → r * rk (F.sub A) ≤ ρ) := by
  obtain ⟨x, y, a, b, inv, eq⟩ := exists_scalar F A u full z l
  have pos i : 0 < θ * τ.N i := mul_pos u.depth_pos (mod_cast τ.N_pos i)
  simp only [leaves_le (pos _) z, le_leaves (pos _), ← mul_assoc]
  refine ⟨fun h => eq ▸ ?_, fun h => ?_⟩
  · exact Acts.rk_le_of_factor _ A A A A (.scalar (a.mono (by nlinarith [u.depth_pos]))) .one
      (.smul_of b (sized (e := e) h) fun _ _ h k => by simpa using h.mul k) (.of_forall fun i => by rw [one_mul, smul_mul_smul_comm, inv]; simp)
  obtain rfl | z := z.eq_or_lt
  · simpa using rk_nonneg _
  simp only [z.not_ge, or_false] at h
  have n i j : d i j ≠ 0 := fun k => by simpa [k] using (Real.exp_pos _).trans_le (h i j)
  have s := sized (e := e) (𝔭 := 𝔭) (d := fun i j => (d i j)⁻¹) (t := -((r - 1) * θ)) fun i j => by
    rw [Spot.abs, map_inv₀, neg_mul, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (h i j)
  exact eq ▸ Acts.rk_le_of_factor _ A A A A (sized (by simpa using int)) .one (.smul_of a s fun _ _ h k => by simpa using h.mul k) (by simp [n])

theorem tendsto_diagonal : Tendsto (fun i => (∑ j, leaves 𝔭 (θ * τ.N i) (d i j)) / Q i) τ.𝒰
    (𝓝 (rk ((F.loc u).op A A fun i => diagonal fun j => e (d i j)).range)) := by
  have pos i : 0 < θ * τ.N i := mul_pos u.depth_pos (mod_cast τ.N_pos i)
  have one i j : leaves 𝔭 (θ * τ.N i) (d i j) ≤ 1 := (leaves_le (pos i) zero_le_one).2 (by simpa using int i j)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨m, z, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (rk (F.sub A))).eventually_lt_const p)).exists
  have level i j : ∃ k : Fin (m + 1), k / m ≤ leaves 𝔭 (θ * τ.N i) (d i j) ∧ leaves 𝔭 (θ * τ.N i) (d i j) ≤ (k + 1) / m :=
    ⟨⟨⌊leaves 𝔭 (θ * τ.N i) (d i j) * m⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) (one i j)))⟩,
      (div_le_iff₀ (by positivity)).2 (Nat.floor_le (mul_nonneg ((le_leaves (pos i)).2 (.inr le_rfl)) (by simp))), (le_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _).le⟩
  choose f low high using level
  let E k := A.comap (fun i => ((↑) : {j // f i j = k} → _)) (.of_forall fun _ => Subtype.val_injective)
  have lim (g : Fin (m + 1) → ℝ) : Tendsto (fun i => (∑ j, g (f i j)) / Q i) τ.𝒰 (𝓝 (∑ k, g k * rk (F.sub (E k)))) :=
    (tendsto_finsetSum _ fun k _ => (F.ratio_sub (E k)).const_mul (g k)).congr fun i => by
      rw [← Fintype.sum_fiberwise' (f i) g, Finset.sum_div]; simp [mul_comm, mul_div_assoc]
  have all := tendsto_nhds_unique (lim fun _ => 1) (by simpa using F.ratio_sub A)
  have gap : ∑ k : Fin (m + 1), (k + 1) / m * rk (F.sub (E k)) = ∑ k : Fin (m + 1), k / m * rk (F.sub (E k)) + rk (F.sub A) / m := by
    rw [← all, Finset.sum_div, ← Finset.sum_add_distrib]; congr! 1; ring
  have sum := (F.loc u).rk_eq_sum A f E (sized (d := d) (by simpa using int)) fun i u v n => diagonal_apply_ne _ (ne_of_apply_ne _ n)
  simp only [submatrix_diagonal _ _ Subtype.val_injective] at sum
  have each k {r} := piece F (E k) u full (r := r) (d := fun i j => d i j.1) fun _ _ => int ..
  have a := sum.ge.trans' (Finset.sum_le_sum fun k _ => (each k (r := k / m) (by positivity) (div_le_one_of_le₀ (mod_cast k.is_le) (by simp))).2
    fun i j => by simpa only [j.2] using low i j)
  have b := sum.le.trans (Finset.sum_le_sum fun k _ => ((each k (r := min ((k + 1) / m) 1) (by positivity) (by simp)).1
    fun i j => le_min (by simpa only [j.2] using high i j) (one ..)).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (rk_nonneg _)))
  filter_upwards [(lim fun k => k / m).eventually_const_lt (sub_lt_self _ (sub_pos.2 small)),
    (lim fun k => (k + 1) / m).eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 small))] with i a' b'
  grw [low] at a'
  replace b' := b'.trans_le' (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => high i j) (by simp))
  exact abs_lt.2 ⟨by linarith, by linarith⟩

include A u in
theorem tendsto_smith (B : Space Q ι' κ') (C : Space Q ι'' κ'') {a : ∀ i, Matrix (ι'' i) (ι' i) Qbar} {p : ∀ i, Matrix (ι'' i) (ι i) Qbar}
    {q : ∀ i, Matrix (ι i) (ι' i) Qbar} {p' : ∀ i, Matrix (ι i) (ι'' i) Qbar} {q' : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a)
    (hp : Entries (LocalSize e {𝔭} 0) p) (hq : Entries (LocalSize e {𝔭} 0) q) (hp' : Entries (LocalSize e {𝔭} 0) p') (hq' : Entries (LocalSize e {𝔭} 0) q')
    (k : ∀ᶠ i in τ.𝒰, p i * (diagonal fun j => e (d i j)) * q i = a i) (k' : ∀ᶠ i in τ.𝒰, p' i * a i * q' i = diagonal fun j => e (d i j)) :
    Tendsto (fun i => (∑ j, leaves 𝔭 (θ * τ.N i) (d i j)) / Q i) τ.𝒰 (𝓝 (rk ((F.mod V).op B C a).range)) := by
  have hd := sized (e := e) (𝔭 := 𝔭) (d := d) (t := 0) (by simpa using int)
  have ha := ((hp.mul hd A.poly).mul hq A.poly).congr k
  rw [← F.loc_op u B C ha h, (Acts.rk_le_of_factor _ A A B C hd hp hq k).antisymm (Acts.rk_le_of_factor _ B C A A ha hp' hq' k')]
  exact F.tendsto_diagonal A u full int

end Frame
end RankTwoForms.Planes
