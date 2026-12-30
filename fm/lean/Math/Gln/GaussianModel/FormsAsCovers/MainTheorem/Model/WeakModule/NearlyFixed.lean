import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Restriction

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix

local notation "I" => ℕ × ℕ × ℕ

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {P K F L ι : Type} [Divisors P] [OpField K] [OpField F] [OpField L] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {G : Degrees H} {θ η ω : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem exists_gcd (x y : K) : ∃ z, z ∣ x ∧ z ∣ y ∧ ‖z‖ ≤ ‖x‖ + ‖y‖ := by
  obtain ⟨W, e⟩ := Mx.exists_eq_img ((Mx.fg_img (diagonal fun _ : Unit => x)).sup (Mx.fg_img (diagonal fun _ => y)))
  have dvd {z} (l : Mx.img (diagonal fun _ : Unit => z) ≤ Mx.img W) : W () () ∣ z := let ⟨C, k⟩ := Mx.img_le_img.1 l; ⟨C () (), by simpa [mul_apply] using congrFun₂ k () ()⟩
  have := Rk.sup_le_add (Mx.img (diagonal fun _ : Unit => x)) (Mx.img (diagonal fun _ => y)) ⊥
  rw [e, show W = diagonal fun _ => W () () by ext; simp, Mx.Rk_img, Mx.Rk_img, Mx.Rk_img] at this
  exact ⟨_, dvd (le_sup_left.trans e.le), dvd (le_sup_right.trans e.le), (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by simpa [ENNReal.ofReal_add] using this)⟩

theorem exists_gcd_sum (x : ι → K) (s : Finset ι) : ∃ z, (∀ i ∈ s, z ∣ x i) ∧ ‖z‖ ≤ ∑ i ∈ s, ‖x i‖ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih =>
    obtain ⟨y, k, l⟩ := ih; obtain ⟨z, p, q, r⟩ := exists_gcd (x i) y
    exact ⟨z, (Finset.forall_mem_cons ..).2 ⟨p, (q.trans <| k · ·)⟩, by rw [Finset.sum_cons]; linarith⟩

theorem exists_unit_near {D s} (c : IsConvex D) (m : s ∈ Y.all.sec D) : ∃ t ∈ Y.all.sec D, IsUnit t ∧ ‖Y.fn t - Y.fn s‖ ≤ 1 - ‖Y.fn s‖ := by
  obtain ⟨z, n, x, l, u⟩ := exists_completion c m
  refine ⟨_, add_mem m (by simpa using Y.all.mul n (Y.const_mem_sec x)), u, ?_⟩
  grw [map_add, add_sub_cancel_left, _root_.map_mul, Laurent.rank_mul_le_right, fn_const, OpHom.rank_map]; linarith

theorem exists_units {D σ} (c : IsConvex D) (m : σ ∈ terms Y D) : ∃ t ∈ terms Y D, (∀ q, IsUnit (t q)) ∧ ‖Y.seq t - Y.seq σ‖ ≤ 1 - ‖Y.seq σ‖ := by
  choose t n u l using fun q => exists_unit_near c (m q)
  exact ⟨t, n, u, (congrArg _ (map_sub mk₃ ..).symm).trans_le (le_of_tendsto_of_tendsto' (tendsto_mk₃ _) ((tendsto_mk₃ _).const_sub 1) l)⟩

theorem exists_ratio {p : Y.Fn → Prop} (h : ∀ᶠ x in Y.nearby (0 + 0), p x) : ∃ V ∈ Y.nearby 0, ∃ W ∈ Y.nearby 0, ∃ T ∈ 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ y ∈ W, ∀ r, ‖y * r - 1‖ ∈ T → p (x * r) := by
  have zero : IsConvex (0 : P → ℝ) := zero_mem (convex P).Convex
  have key (l : Filter (Y.Fn × Y.Fn × Y.Fn)) (x : Tendsto (·.1) l (Y.nearby 0)) (y : Tendsto (·.2.1) l (Y.nearby 0)) (z : Tendsto (fun t => ‖t.2.1 * t.2.2 - 1‖) l (𝓝 0)) :
      ∀ᶠ t in l, p (t.1 * t.2.2) := (nearby_mul zero zero x (nearby_inv y z)).eventually h
  obtain ⟨⟨V, W, T⟩, ⟨v, w, t⟩, k⟩ := (((basis_sets _).comap _).inf (((basis_sets _).comap _).inf ((basis_sets _).comap _))).eventually_iff.1
    (key _ (tendsto_inf_left tendsto_comap) (tendsto_inf_right (tendsto_inf_left tendsto_comap)) (tendsto_inf_right (tendsto_inf_right tendsto_comap)))
  exact ⟨V, v, W, w, T, t, fun x i y j r l => @k (x, y, r) ⟨i, j, l⟩⟩

set_option maxHeartbeats 600000 in
theorem eventually_ore (big : X.IsBig H) (p : 0 < θ) (z : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Y.wideSec (ε • H.1), ∀ y ∈ Y.wideSec (ε • H.1), IsUnit y →
    ∃ u ∈ terms Y (θ • H.1), ∃ v ∈ terms Y (θ • H.1), 1 - η ≤ ‖Y.seq u‖ ∧ ‖Y.seq u * x - Y.seq v * y‖ ≤ η := by
  have zero : IsConvex (0 : P → ℝ) := zero_mem (convex P).Convex
  obtain ⟨V, v, W, w, T, t, k⟩ := exists_ratio (nearby_cleared (Y := Y) (Divisors.add_mem zero zero) (big.smul p).convex (big.smul p).pos z)
  filter_upwards [eventually_mem_nearby zero H.2 v, eventually_mem_nearby zero H.2 w, self_mem_nhdsWithin] with ε v w pos x m y n unit
  rw [zero_add] at v w; rw [mem_wideSec (big.smul pos).convex] at m n
  obtain ⟨⟨x, rfl, tx⟩, ⟨y, rfl, ty⟩, r, right, left⟩ := And.intro m (And.intro n (isUnit_iff_exists.1 unit))
  obtain ⟨r, rfl⟩ := mk₃_surjective r
  obtain ⟨s, e⟩ := Eventually.choice (l := tripleUltrafilter.1) (r := fun q (s : Y.all.sec (θ • H.1) × Y.all.sec (θ • H.1)) => 1 - η ≤ ‖Y.fn s.1‖ ∧ ‖Y.fn s.1 * (x q * r q) - Y.fn s.2‖ ≤ η) <| by
    filter_upwards [tx v, ty w, (mk₃_eq_iff (a := y * r) (b := 1)).1 (by simpa using right) t] with q v w t
    obtain ⟨_, ⟨σ, m, rfl⟩, _, y, large, small, h⟩ := (k (x q) v (y q) w (r q) t).fresh (Set.countable_singleton _) Set.countable_empty
    obtain ⟨_, ⟨β, n, rfl⟩, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h _ rfl)
    replace e : Y.fn σ * (x q * r q) - Y.fn β = y * w := sub_eq_of_eq_add' e.symm
    exact ⟨(⟨σ, m⟩, ⟨β, by simpa using n⟩), large, (congrArg norm e).trans_le ((Laurent.rank_mul_le_left ..).trans small)⟩
  refine ⟨fun q => (s q).1, fun q => (s q).1.2, fun q => (s q).2, fun q => (s q).2.2, ge_of_tendsto (tendsto_mk₃ fun q => Y.fn (s q).1) (e.mono fun _ => And.left), ?_⟩
  have : ‖Y.seq (fun q => (s q).1) * (mk₃ x * mk₃ r) - Y.seq fun q => (s q).2‖ ≤ η := by
    simpa only [map_sub, _root_.map_mul] using! le_of_tendsto (tendsto_mk₃ ((fun q => Y.fn (s q).1) * (x * r) - fun q => Y.fn (s q).2)) (e.mono fun _ => And.right)
  simpa only [sub_mul, mul_assoc, left, mul_one] using (Laurent.rank_mul_le_left _ (mk₃ y)).trans this

variable (Y) in
def termwise : Y.Ring →+* Y.flat.Fn := Y.flat.fn.comp (spread (Conversion.toFlat Y))

theorem termwise_mem {D s} (m : s ∈ Y.all.sec D) : termwise Y s ∈ Y.wideSec D := fn_mem_wideSec (spread_mem (Conversion.toFlat Y) (fun _ => rfl) m)

theorem eventually_fixed (big : X.IsBig H) (p : 0 < θ) (z : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ⦃ι : Type⦄ ⦃s : ι → Y.Ring⦄, NearlyFixed H ε s →
    ∃ u ∈ terms Y (θ • H.1), ∃ v ∈ terms Y (θ • H.1), (∀ q, IsUnit (u q)) ∧ ∃ y, ‖y‖ < η ∧ ∀ i, y ∣ Y.seq u * termwise Y (s i) - Y.seq v * Y.steady (s i) := by
  filter_upwards [eventually_ore (Y := Y) big p (show 0 < η / 8 by positivity), Ioo_mem_nhdsGT (show 0 < η / 8 by positivity)] with ε ore lt ι s ⟨τ₀, m, large, y₀, small, k⟩
  obtain ⟨τ, m, unit, near⟩ := exists_unit_near (big.smul lt.1).convex m
  obtain ⟨y, y₁, y₂, le⟩ := exists_gcd y₀ (Y.fn τ - Y.fn τ₀)
  obtain ⟨u₀, n, v, o, big', err⟩ := ore _ (termwise_mem m) _ (steady_mem m) (unit.map _)
  obtain ⟨u, n, units, close⟩ := exists_units (big.smul p).convex n
  let φ := (eachTerm (eachTerm (Conversion.toFlat Y))).hom; let ψ : Y.Fn →+* Y.flat.Fn := mk₃.comp (Pi.constRingHom ..)
  obtain ⟨w, dvd, sum⟩ := exists_gcd_sum ![Y.seq u - Y.seq u₀, Y.seq u₀ * termwise Y τ - Y.seq v * Y.steady τ, Y.seq u * φ y, Y.seq v * ψ y] .univ
  refine ⟨u, n, v, o, units, w, ?_, fun i => ?_⟩
  · simp only [Fin.sum_univ_four, Matrix.cons_val] at sum
    linarith [lt.2, Laurent.rank_mul_le_right (Y.seq u) (φ y), Laurent.rank_mul_le_right (Y.seq v) (ψ y), φ.rank_map y, norm_hom ψ y]
  obtain ⟨f, k⟩ := k i
  obtain ⟨t, e⟩ := dvd_add (y₁.trans k) (y₂.mul_right (Y.embed f))
  replace e : Y.fn (s i) = Y.fn τ * Y.embed f - y * t := by rw [← e]; noncomm_ring
  have x s : termwise Y s = φ (Y.fn s) := fn_spread ..
  have x' s : Y.steady s = ψ (Y.fn s) := rfl
  have same : φ (Y.embed f) = ψ (Y.embed f) := (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))
  refine (dvd_add (dvd_sub (dvd_add ((dvd 0 (by simp)).mul_right (termwise Y τ * ψ (Y.embed f))) ((dvd 1 (by simp)).mul_right (ψ (Y.embed f)))) ((dvd 2 (by simp)).mul_right (φ t)))
    ((dvd 3 (by simp)).mul_right (ψ t))).trans (dvd_of_eq ?_)
  simp only [Matrix.cons_val, x, x', e, map_sub, _root_.map_mul, same]; noncomm_ring

theorem exists_den_finset (big : X.IsBig H) {w : ι → Y.flat.Fn} (m : ∀ i, w i ∈ Y.wideSec ↑(b - a)) (S : Finset ι) (p : 0 < θ) {c} (e : c = b + θ • 𝐡) :
    ∃ σ ∈ terms Y ↑(c - b), IsUnit (Y.seq σ) ∧ ∀ i ∈ S, ∃ γ ∈ terms Y ↑(c - a), Y.seq σ * w i = Y.seq γ := by
  induction S using Finset.cons_induction generalizing θ c with
  | empty => obtain ⟨σ, x, -, -, u, -⟩ := Rows.exists_left (Y := Y) (a := a) big (zero_mem _) p e; exact ⟨σ, x, u, by simp⟩
  | cons i S _ ih =>
    obtain ⟨σ, x, u, old⟩ := ih (half_pos p) rfl
    obtain ⟨τ, y, γ, z, v, new⟩ := Rows.exists_left (c := c) big (Y.wide.mul_mem_sub (m i) (Free.seq_mem x (by rw [add_sub_cancel_left]; exact (big.smul (half_pos p)).convex)))
      (half_pos p) (e.trans (by module))
    refine ⟨_, exact_mul x y, ?_⟩; simp only [_root_.map_mul, mul_assoc, Finset.forall_mem_cons]
    exact ⟨v.mul u, ⟨γ, z, new⟩, fun i n => let ⟨_, z, q⟩ := old i n; ⟨_, exact_mul z y, by rw [q, _root_.map_mul]⟩⟩

set_option maxHeartbeats 600000 in
theorem Action.eventually_steady {j : Y.C →ₒ F} (A : Action G j) (big : X.IsBig H) {V : Rows _ G A.n Y.wide.sec} {ψ : F →+* L}
    (seq : ∀ {a b : Deg H} {s}, s ∈ Weak.terms Y ↑(b - a) → V.act a b (Y.seq s) = limitMatrix fun q => (A.R.act a b (s q)).map ψ) (ga : G a) (cv : IsConvex (b - a).1) (pos : 0 < ω) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄, NearlyFixed H ε s → (∀ i, s i ∈ Y.all.sec ↑(b - a)) → ∀ C : ι → Matrix (Fin (A.n a)) (Fin (A.n a)) _,
      Mx.rk (∑ i, V.act a b (termwise Y (s i)) ⬝ C i) ≤ Mx.rk (∑ i, V.act a b (Y.steady (s i)) ⬝ C i) + ω := by
  have g : G b := add_sub_cancel a b ▸ G.add ga cv
  obtain ⟨θ, ⟨-, thin⟩, (p : 0 < θ)⟩ := ((A.upper g (half_pos pos)).and self_mem_nhdsWithin).exists
  obtain ⟨η, z, share⟩ := A.exists_shared big ga (G.up g p) (half_pos pos)
  filter_upwards [eventually_fixed (Y := Y) big (half_pos p) z] with ε k ι _ s fixed m C
  obtain ⟨u, mu, v, mv, units, y, small, dvd⟩ := k fixed
  have wide {a b : Deg H} {t} (c : IsConvex (b - a).1) (m : t ∈ Weak.terms Y ↑(b - a)) : Y.seq t ∈ Y.wide.sec ↑(b - a) := Free.seq_mem m c
  have up {θ : ℝ} (p : 0 < θ) : IsConvex (b + θ • 𝐡 - b).1 := by rw [add_sub_cancel_left]; exact (big.smul p).convex
  replace mu : u ∈ Weak.terms Y _ := fun q => mem_step (u := (θ / 2) • 𝐡) (mu q) b
  replace mv : v ∈ Weak.terms Y _ := fun q => mem_step (u := (θ / 2) • 𝐡) (mv q) b
  obtain ⟨σ₀, n, unit, den⟩ := exists_den_finset (c := b + θ • 𝐡) big (fun i => Y.wide.mul_mem_sub (termwise_mem (m i)) (wide (up (half_pos p)) mu)) .univ (half_pos p) (by module)
  obtain ⟨σ, n, each, same⟩ := exists_units ((by module : (θ / 2) • 𝐡 = b + θ • 𝐡 - (b + (θ / 2) • 𝐡)) ▸ (big.smul (half_pos p)).convex) n
  rw [isUnit_iff_rank.1 unit, sub_self] at same
  choose γ mγ eq using fun i => eq_of_norm_sub_le_zero same ▸ den i (by simp)
  obtain ⟨E, mE, val⟩ : ∃ E : ι → I → Y.Ring, (∀ i, E i ∈ Weak.terms Y ↑(b + θ • 𝐡 - a)) ∧ ∀ i, Y.seq (E i) = Y.seq σ * (Y.seq u * termwise Y (s i) - Y.seq v * Y.steady (s i)) :=
    ⟨fun i => γ i - σ * (v * fun _ => s i), fun i => sub_mem (mγ i) (exact_mul (exact_mul (show (fun _ => s i) ∈ Weak.terms Y ↑(b - a) from fun _ => m i) mv) n),
      fun i => by rw [mul_sub, eq, map_sub, _root_.map_mul, _root_.map_mul]; rfl⟩
  have error : Mx.rk (∑ i, V.act a (b + θ • 𝐡) (Y.seq (E i)) ⬝ C i) ≤ ω / 2 := by
    simp only [seq (mE _)]
    refine le_trans (le_of_eq (congrArg Mx.rk (Matrix.ext fun _ _ => ?_))) ((Mx.rk_mul_le_left (limitMatrix fun q => (Matrix.of fun k (l : ι × _) => A.R.act a (b + θ • 𝐡) (E l.1 q) k l.2).map ψ)
      (.of fun l : ι × _ => C l.1 l.2)).trans (le_of_tendsto (tendsto_limitMatrix _) ?_))
    · simp only [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]; rfl
    obtain ⟨x, e⟩ := mk₃_surjective (Y.seq σ * y)
    have this i : ∃ w : I → Y.Fn, Tendsto (fun q => ‖Y.fn (E i q) - x q * w q‖) tripleUltrafilter (𝓝 0) := (dvd i).elim <| mk₃_surjective.forall.2 fun w k =>
      ⟨w, (mk₃_eq_iff (a := (Y.fn <| E i ·)) (b := x * w)).1 ((val i).trans (by rw [k, _root_.map_mul, e, mul_assoc]))⟩
    choose w lim using this
    filter_upwards [((tendsto_mk₃ x).add (tendsto_finsetSum .univ fun i _ => lim i)).eventually_le_const (u := η) (by simpa [e] using (Laurent.rank_mul_le_right ..).trans_lt small)] with q l
    obtain ⟨t, all, sum⟩ := exists_gcd_sum (fun i => Y.fn (E i q) - x q * w i q) .univ
    obtain ⟨r, r₁, r₂, le⟩ := exists_gcd (x q) t
    rw [rk_map]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos pos).le ((Rk.mono_left ((Mx.img_eq_span _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun ⟨i, k⟩ => ?_)))).trans (share r (by linarith)))
    exact Submodule.mem_iSup_of_mem ⟨E i q, mE i q, by simpa using dvd_add (r₂.trans (all i (by simp))) (r₁.mul_right (w i q))⟩ (Mx.col_mem (A.R.act a _ (E i q)) k)
  have w := wide (up p) (exact_mul mu n); have w' := wide (up p) (exact_mul mv n)
  have f := rk_frobenius (V.act b (b + θ • 𝐡) (Y.seq (σ * u))) (V.act b b 1) (∑ i, V.act a b (termwise Y (s i)) ⬝ C i)
  have ker : Mx.rk (V.act b b 1) ≤ Mx.rk (V.act b (b + θ • 𝐡) (Y.seq (σ * u))) + ω / 2 := by
    rw [← _root_.map_one Y.seq, seq (s := 1) fun _ => Y.all.one_mem_sub b, seq (exact_mul mu n)]
    exact le_of_tendsto_of_tendsto' (tendsto_limitMatrix _) ((tendsto_limitMatrix _).add_const _) fun q => by
      rw [rk_map, rk_map]; exact thin _ (add_sub_cancel_left b (θ • 𝐡) ▸ exact_mul mu n q) ((each q).mul (units q))
  have split i : V.act b (b + θ • 𝐡) (Y.seq (σ * u)) * V.act a b (termwise Y (s i)) = V.act b _ (Y.seq (σ * v)) * V.act a b (Y.steady (s i)) + V.act a _ (Y.seq (E i)) := by
    rw [V.mul g (termwise_mem (m i)) w, V.mul g (steady_mem (m i)) w', ← V.add (Y.wide.mul_mem_sub (steady_mem (m i)) w')
      (wide (isConvex_add cv p.le (add_sub_right_comm ..)) (mE i)), val, _root_.map_mul, _root_.map_mul]; exact congrArg _ (by noncomm_ring)
  rw [V.mul_one w] at f
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, V.one_mul (termwise_mem (m _)), split, Matrix.add_mul, Finset.sum_add_distrib] at f
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum] at f
  grw [Mx.rk_add_le, Mx.rk_mul_le_right] at f; linarith

end FormsAsCovers.Summit.Weak
