import Gln.GaussianModel.RankTwo.GenericSurface.Bases.LayersAreBases

noncomputable section
namespace RankTwoForms.Heights.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Yomdin Bases Real Filter Topology
open Descent.Counting (Profile area profile_min area_min)

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} {N B D D' Y : Ω.Sub Unit} {X M V W : Sys Ω}
  {ν ν' μ Λ e e' b u K T ρ ε ζ : ℝ} {t : Set (Sys Ω)}

structure Almost (k : SubField Ω) (ν e : ℝ) (N B D : Ω.Sub Unit) : Prop where
  nonneg : 0 ≤ ν
  source : k N
  mem : k D
  le : D ≤ N
  cost : exc N D + ν * exc D B ≤ rawHull k ν N B + e

theorem almost (m : IsMinimiser k ν N B D) : Almost k ν 0 N B D := ⟨m.1, m.2, m.3, m.4, by simp [m.eq]⟩

theorem excess_sup_right_eq_sub (l : D ≤ N) (B) : exc N (B ⊔ D) = exc N B - exc D B := by
  simp only [exc, sup_comm B, ← sup_assoc, sup_of_le_left l]; ring

theorem excess_eq_rank_sub (l : D ≤ N) : exc N D = rk N - rk D := by rw [exc, sup_of_le_left l]

namespace Almost
variable (a : Almost k ν e N B D)
include a

theorem mono (l : e ≤ e') : Almost k ν e' N B D := { a with cost := by linarith [a.cost] }

theorem cost_excess_add_mul_excess_le (y : k Y) : exc N D + ν * exc D B ≤ exc N Y + ν * exc Y B + e := by grw [a.cost, rawHull_le a.1 y]

theorem error_nonneg : 0 ≤ e := by linarith [a.cost_excess_add_mul_excess_le a.mem]

theorem compare (b : Almost k ν' e' N B D') : (ν' - ν) * (exc D' B - exc D B) ≤ e + e' := by linarith [a.cost_excess_add_mul_excess_le b.mem, b.cost_excess_add_mul_excess_le a.mem]

theorem restrict (y : k Y) (lo : D ≤ Y) (hi : Y ≤ N) : Almost k ν e Y B D :=
  ⟨a.1, y, a.mem, lo, by linarith [a.cost, rawHull_le_add_excess (k := k) a.1 N Y B, excess_eq_rank_sub lo, excess_eq_rank_sub hi, excess_eq_rank_sub a.le]⟩

theorem sup (b : Almost k ν' e' N B D') (l : ν ≤ ν') : Almost k ν (e + e') N B (D ⊔ D') := by
  have := a.1
  refine ⟨a.1, a.2, Class.sup _ a.mem b.mem, sup_le a.le b.le, ?_⟩
  have s : exc (D ⊔ D') B + exc (D ⊓ D') B ≤ exc D B + exc D' B := by
    have := rk_sup_add_inf (D ⊔ B) (D' ⊔ B)
    rw [← sup_sup_distrib_right] at this
    simp only [exc]
    linarith [rk_mono (show D ⊓ D' ⊔ B ≤ (D ⊔ B) ⊓ (D' ⊔ B) by order)]
  linear_combination a.cost + b.cost_excess_add_mul_excess_le (k.inf a.mem b.mem) + ν * s + excess_eq_rank_sub (sup_le a.le b.le) + excess_eq_rank_sub (inf_le_of_left_le (b := D') a.le) - excess_eq_rank_sub a.le
    - excess_eq_rank_sub b.le - rk_sup_add_inf D D' + mul_le_mul_of_nonneg_left (show exc (D ⊓ D') B ≤ exc D' B by gcongr; simp) (sub_nonneg.2 l)

theorem shrink [Complete Ω] (z : 0 ≤ μ) (l : μ ≤ ν) : Almost k ν e N B (minimiser k μ D B) ∧ (ν - μ) * (exc D B - exc (minimiser k μ D B) B) ≤ e := by
  have m := isMinimiser a.mem z B
  have le := m.le.trans a.le
  have := m.corank_le; have := excess_eq_rank_sub le; have := excess_eq_rank_sub m.le; have := excess_eq_rank_sub a.le
  exact ⟨⟨a.1, a.2, m.mem, le, by nlinarith [a.cost, show exc (minimiser k μ D B) B ≤ exc D B by grw [m.le]]⟩, by linarith [a.cost_excess_add_mul_excess_le m.mem]⟩

theorem split (z : 0 ≤ Λ) : rawHull k Λ N B ≤ rawHull k Λ D B + rawHull k Λ N (B ⊔ D) + e := by
  obtain l | l := le_total Λ ν
  · linarith [unnormalisedHull_le_quot_add (k := k) z N B D, price_rawHull_le_add_sub_mul_excess (A := B) a.mem z l, rawHull_le_add_excess (k := k) a.1 N D B, a.cost]
  · linarith [unnormalisedHull_le_quot_add (k := k) a.1 N B D, unnormalisedHull_mono (k := k) a.1 l (le_refl N) (le_refl (B ⊔ D)), rawHull_le_add_excess (k := k) z N D B, a.cost]

theorem ent_le (p : 0 < μ) (full : ∀ Λ ∈ Set.Icc 0 μ, rawHull k Λ D B = Λ * exc D B) :
    exc N B * ent k (sys N B) ≤ exc D B * ent k (sys D B) + exc N (B ⊔ D) * ent k (sys N (B ⊔ D)) + e / μ := by
  have r {N : Ω.Sub Unit} (n : k N) (B) : k (sys N B).source := by simpa
  have := area_le [(exc D B, (sys D B).hull k), (exc N (B ⊔ D), (sys N (B ⊔ D)).hull k), (e / μ, jump (max 1 μ)), (-exc N B, (sys N B).hull k)]
    (fun u o => ?_) (by simp [profile, r, a.mem, a.source, profile_jump])
  · simp only [List.map, List.sum_cons, List.sum_nil, area_jump (le_max_left ..)] at this
    simp only [ent, Bases.mean]
    linarith [excess_sup_right_eq_sub a.le B]
  have z := zero_le_one.trans o
  have e {N : Ω.Sub Unit} (n : k N) (B) : exc N B * (sys N B).hull k u = rawHull k u N B := by simpa using Sys.rank_mul_hull (r n B) z
  simp only [List.map, List.sum_cons, List.sum_nil, neg_mul, e a.mem, e a.source, jump, max_le_iff, o, true_and]
  split_ifs with l
  · have := a.error_nonneg
    grw [← le_max_right, div_mul_cancel₀ _ p.ne']
    linarith [a.split z]
  · linarith [unnormalisedHull_le_quot_add (k := k) z N B D, full u ⟨z, by linarith⟩]

end Almost

theorem ent_le_log (x : k X.source) (o : 1 ≤ μ) (l : ∀ Λ ≥ 0, X.hull k Λ ≤ μ) : ent k X ≤ log μ := by
  have := area_le [(1, min μ), (-1, X.hull k)] (fun u z => by simp [l u (by linarith), Sys.hull_le x (by linarith : 0 ≤ u)])
    (by simp [profile x, profile_min (zero_le_one.trans o)])
  simp only [List.map, List.sum_cons, List.sum_nil, area_min o] at this
  simp only [ent, Bases.mean]
  linarith

theorem hull_gap (n : k N) (d : k D) (l : D ≤ N) (m : M.Over k F) (o : 1 ≤ Λ) (p : 0 < ζ) :
    ζ * (exc N B * ((sys N B * M).hull k Λ - ζ * Λ) - exc D B * (sys D B * M).hull k Λ - exc N (B ⊔ D) * (sys N (B ⊔ D) * M).hull k Λ) ≤
      (1 + ζ) * Λ * (exc N B * ent k (sys N B * M) - exc D B * ent k (sys D B * M) - exc N (B ⊔ D) * ent k (sys N (B ⊔ D) * M)) := by
  have r {N : Ω.Sub Unit} (n : k N) (B) : k (sys N B * M).source := Sys.source_mem_mul (by simpa) m.1
  have z := one_pos.trans_le o
  have hi : Λ ≤ (1 + ζ) * Λ := by nlinarith
  generalize hg : exc N B * ((sys N B * M).hull k Λ - ζ * Λ) - exc D B * (sys D B * M).hull k Λ - exc N (B ⊔ D) * (sys N (B ⊔ D) * M).hull k Λ = g
  have := area_le [(exc N B, (sys N B * M).hull k), (-exc D B, (sys D B * M).hull k), (-exc N (B ⊔ D), (sys N (B ⊔ D) * M).hull k), (-g / Λ, jump Λ),
    (g / ((1 + ζ) * Λ), jump ((1 + ζ) * Λ))] (fun u o => ?_) (by simp [profile, r, n, d, profile_jump z.le, profile_jump (z.le.trans hi)])
  · simp only [List.map, List.sum_cons, List.sum_nil, area_jump o, area_jump (o.trans hi)] at this
    simp only [ent, Bases.mean]
    linear_combination (1 + ζ) * Λ * (this - excess_sup_right_eq_sub l B) + div_mul_cancel₀ g (z.trans_le hi).ne' - (1 + ζ) * div_mul_cancel₀ g z.ne'
  have s := Sys.hull_mul_add_quot d n m (zero_le_one.trans o) l B
  simp only [List.map, List.sum_cons, List.sum_nil, jump, mul_ite, div_mul_cancel₀ _ z.ne', div_mul_cancel₀ _ (z.trans_le hi).ne']
  split_ifs with x y <;> try linarith
  have lip {Y : Sys Ω} (s : k Y.source) : Y.hull k u ≤ Y.hull k Λ + ζ * Λ := by
    grw [Sys.hull_mono (by linarith) (not_le.1 y).le, Sys.hull_mul_le z.le (by linarith)]
    linear_combination ζ * Sys.hull_le s z.le
  linear_combination mul_le_mul_of_nonneg_left (lip (r d B)) (exc_nonneg D B) + mul_le_mul_of_nonneg_left (lip (r n (B ⊔ D))) (exc_nonneg N (B ⊔ D)) +
    mul_le_mul_of_nonneg_left (Sys.hull_mono (k := k) (X := sys N B * M) z.le x) (exc_nonneg N B) + ζ * Λ * excess_sup_right_eq_sub l B - hg

def excess (h : Fin 2 → Height k F) (M : Sys Ω) (u K : ℝ) (X : Sys Ω) : ℝ := ent k (X * M) - ent k X + (deg h X 0 + deg h X 1) / u + K

structure Gauge (A : Spanning h C) (M : Sys Ω) (u K ζ : ℝ) : Prop where
  alg : A.Alg M
  pos : 0 < u
  nonneg {X : Sys Ω} : A.Alg X → 0 ≤ excess h M u K X
  small {X : Sys Ω} {t : Set _} : M ∈ t → A.Absorbs X (fun _ => u) (ent k X - 2 * log u + ζ ^ 2) t → excess h M u K X ≤ 4 * ζ ^ 2

variable {A : Spanning h C}

theorem alg_piece (x : A.Alg (sys N B)) (d : k D) (d' : k D') (p : 0 < exc D (B ⊔ D')) : A.Alg (sys D (B ⊔ D')) :=
  Spanning.alg_sys.2 ⟨d, Class.sup _ (Spanning.alg_sys.1 x).2.1 (Class.le_adjoin _ _ d'), p⟩

theorem alg_sub (x : A.Alg (sys N B)) (d : k D) (p : 0 < exc D B) : A.Alg (sys D B) := Spanning.alg_sys.2 ⟨d, (Spanning.alg_sys.1 x).2.1, p⟩

theorem deg_pieces (x : A.Alg (sys N B)) (d : k D) (l : D ≤ N) (i) :
    exc D B * deg h (sys D B) i + exc N (B ⊔ D) * deg h (sys N (B ⊔ D)) i ≤ exc N B * deg h (sys N B) i := by
  have ⟨n, b, p⟩ := Sys.over_sys.1 x.1
  have t {N B : Ω.Sub Unit} (a : 0 < exc N B → A.Alg (sys N B)) :
      Tendsto (fun Λ : ℕ => exc N B * (h i).tilt (sys N B) Λ) atTop (𝓝 (exc N B * deg h (sys N B) i)) := by
    obtain z | p := (exc_nonneg N B).eq_or_lt
    · simp [← z]
    exact (tendsto_atTop_ciSup (fun a b l => Height.tilt_mono _ _ a.cast_nonneg (by simpa)) ((a p).rat.bdd i)).const_mul _
  refine le_of_tendsto' ((t (alg_sub x d)).add (t (alg_piece x n d))) fun Λ => ?_
  grw [← x.rat.tilt_le i Λ.cast_nonneg]
  simpa only [Sys.rank_sys] using (IsSuperadditive.tilt (h i) Λ.cast_nonneg).add_le d n b l

theorem Gauge.step (g : Gauge A M u K ζ) (x : A.Alg (sys N B)) (a : Almost k ν (ζ ^ 2 * ρ * μ) N B D) (p : 0 < μ)
    (full : ∀ Λ ∈ Set.Icc 0 μ, rawHull k Λ D B = Λ * exc D B) (z0 : 0 < ζ) (z1 : ζ ≤ 1) (r : exc N B ≤ ρ)
    (q : exc N B * excess h M u K (sys N B) ≤ b * (ζ ^ 2 * ρ)) :
    exc D B * excess h M u K (sys D B) ≤ (b + 1) * (ζ ^ 2 * ρ) ∧ exc N (B ⊔ D) * excess h M u K (sys N (B ⊔ D)) ≤ (b + 1) * (ζ ^ 2 * ρ) ∧
      ∀ Λ ≥ 1, exc N B * (sys N B * M).hull k Λ ≤
        exc D B * (sys D B * M).hull k Λ + exc N (B ⊔ D) * (sys N (B ⊔ D) * M).hull k Λ + (2 * b + 3) * (ζ * ρ * Λ) := by
  have z {N B : Ω.Sub Unit} (a : 0 < exc N B → A.Alg (sys N B)) : 0 ≤ exc N B * excess h M u K (sys N B) := by
    obtain z | p := (exc_nonneg N B).eq_or_lt
    exacts [by simp [← z], mul_nonneg p.le (g.nonneg (a p))]
  have z₁ := z (alg_sub x a.mem)
  have z₂ := z (alg_piece x a.source a.mem)
  have s := (isSuperadditive_mean (F := F) .id g.alg.1.1).add_le a.mem a.source (Sys.over_sys.1 x.1).2.1 a.le
  have gap {Λ} (o : 1 ≤ Λ) := hull_gap (B := B) a.source a.mem a.le g.alg.1 o z0
  generalize hG : exc N B * ent k (sys N B * M) - exc D B * ent k (sys D B * M) - exc N (B ⊔ D) * ent k (sys N (B ⊔ D) * M) = G at gap
  have G0 : 0 ≤ G := by
    simp only [Sys.rank_mul, Sys.rank_sys, ent] at s hG
    exact nonneg_of_mul_nonneg_left (by linear_combination s + M.rank * (hG - excess_sup_right_eq_sub a.le B)) g.alg.1.pos
  have u0 := g.pos
  have sum : G + exc D B * excess h M u K (sys D B) + exc N (B ⊔ D) * excess h M u K (sys N (B ⊔ D)) ≤ (b + 1) * (ζ ^ 2 * ρ) := by
    unfold excess at q ⊢
    linear_combination q - hG + a.ent_le p full + (deg_pieces x a.mem a.le 0 + deg_pieces x a.mem a.le 1) / u + K * excess_sup_right_eq_sub a.le B +
      mul_div_cancel_right₀ (ζ ^ 2 * ρ) p.ne'
  refine ⟨by linarith, by linarith, fun Λ o => le_of_mul_le_mul_left ?_ z0⟩
  have : 0 < Λ := by linarith
  linear_combination gap o + Λ * G * z1 + 2 * Λ * (sum + z₁ + z₂) + ζ ^ 2 * Λ * r

variable [Complete Ω]

theorem gauge (f : Bases.Fine h V (fun _ => T) b ρ ε) (v : A.Alg V) (w : A.Alg W) (lo : b ≤ u) (hi : u ≤ T) (e : 17 * ε ≤ ζ ^ 2)
    (d : ∀ i, u + deg h V i + deg h W i ≤ (1 + ζ ^ 2) * T) : Gauge A (V * W) u (2 * log u - 2 * log T + 17 * ε - 2) ζ := by
  have u0 := f.b0.trans_le lo
  have T0 := u0.trans_le hi
  refine ⟨v.mul w, u0, fun x => ?_, fun m a => ?_⟩
  · have y := f.ent_le (u := fun _ => u) A.rich x.rat (fun _ => lo) fun _ => hi
    rw [Fin.sum_univ_two, log_div T0.ne' u0.ne'] at y
    rw [excess, ← mul_assoc]
    linear_combination y + ent_le_mul A.rich (x.mul v).1.1 w.1
  · rw [excess]
    linear_combination a.3 _ m (v.mul w) (fun _ => (1 + ζ ^ 2) * T) (fun i => by linarith [d i, v.rat.deg_mul w.rat i]) + e +
      2 * Spanning.log_grow (sq_nonneg ζ) T0 + (div_le_one u0).2 (a.2 0) + (div_le_one u0).2 (a.2 1)

variable (A) in
theorem exists_gauge {θ d : ℝ} (f : t.Finite) (u0 : 0 < u) (z0 : 0 < ζ) (z1 : ζ ≤ 1) (t0 : 0 < θ) (t1 : θ ≤ 1) (du : (1 + 3 * θ) * u = d) :
    ∃ M K, Gauge A M u K ζ ∧ ∀ X, A.Alg X → excess h M u K X ≤ θ ^ 2 → A.Absorbs X (fun _ => d) (ent k X - 2 * log d + 10 * θ) t := by
  have ud : u ≤ d := by nlinarith
  have d0 := u0.trans_le ud
  have ld := du ▸ Spanning.log_grow (ε := 3 * θ) (by positivity) u0
  obtain ⟨W, aw, mult⟩ := A.exists_multiple f
  obtain ⟨T, dT, wT, nT⟩ : ∃ T, d ≤ T ∧ (∀ i, 2 * u + deg h W i ≤ ζ ^ 2 * T) ∧ ∀ N ∈ t, ∀ i, d + deg h N i ≤ T := ((eventually_ge_atTop d).and
    ((eventually_all.2 fun _ => (tendsto_id.const_mul_atTop (by positivity)).eventually_ge_atTop _).and
      (f.eventually_all.2 fun _ _ => eventually_all.2 fun _ => eventually_ge_atTop _))).exists
  have T0 := d0.trans_le dT
  obtain ⟨V, ρ, -, -, av, fine, dv⟩ := A.exists_fine (ε := ζ ^ 2 / 17) (fun _ => T0) (half_pos u0) (by positivity) (by nlinarith) one_pos
  generalize V 0 * V 1 = V at *
  refine ⟨_, _, gauge (u := u) (ζ := ζ) fine av aw (by linarith) (by linarith) (by linarith) fun i => by linarith [dv i, wT i], fun X a Q => ?_⟩
  let E := ent k (X * (V * W)) - ent k X + (2 * log u - 2 * log T + ζ ^ 2)
  let x (i) := deg h X i / u
  replace Q : E + (x 0 + x 1) - 2 ≤ θ ^ 2 := by unfold excess at Q; linear_combination Q
  have y (v : Fin 2 → ℝ) (b : ∀ i, 1 / 2 ≤ v i ∧ v i ≤ 1 + θ) : 2 ≤ E + (log (v 0) + log (v 1)) + (x 0 / v 0 + x 1 / v 1) := by
    have := one_half_pos.trans_le (b 0).1; have := one_half_pos.trans_le (b 1).1
    have y := fine.ent_le (u := fun i => u * v i) A.rich a.rat (fun i => by linear_combination u * (b i).1)
      fun i => by linear_combination u * (b i).2 + dT + du + 2 * u * t0.le
    simp (disch := positivity) only [Fin.sum_univ_two, log_mul, log_div] at y
    simp only [E, x, ← mul_assoc]
    linear_combination y + ent_le_mul A.rich (a.mul av).1.1 aw.1
  have p1 : 0 < 1 + θ := by positivity
  have dp (i) : deg h X i ≤ d := by
    have : x i - x i / (1 + θ) ≤ θ + θ ^ 2 := by
      have := y (fun j => if j = i then 1 + θ else 1) fun j => by split_ifs <;> constructor <;> linarith
      fin_cases i <;> simp at this ⊢ <;> linarith [log_le_sub_one_of_pos p1]
    rw [← du, ← div_le_iff₀ u0]
    refine le_of_mul_le_mul_left (?_ : θ * x i ≤ _) t0
    linear_combination (1 + θ) * this + mul_div_cancel₀ (x i) p1.ne' + θ ^ 2 * t1
  have ep : E ≤ 4 * θ := by
    have := y (fun _ => (1 + θ)⁻¹) fun _ => ⟨by grw [t1]; norm_num, by grw [← t0]; simp⟩
    have b : (1 + θ)⁻¹ ≤ 1 - θ + θ ^ 2 := by rw [inv_le_iff_one_le_mul₀ p1]; linarith [pow_pos t0 3]
    simp only [div_inv_eq_mul] at this
    refine le_of_mul_le_mul_left ?_ t0
    linear_combination this + (1 + θ) * Q + 2 * (log_le_sub_one_of_pos (inv_pos.2 p1) + b) + θ ^ 2 * t1
  refine ⟨a, dp, fun N m n e le => ?_⟩
  have back := fine.ent_add_le A.rich (a.mul n).rat (fun i => by linarith [deg_nonneg h N i]) (nT N m) fun i => by grw [a.rat.deg_mul n.rat, dp]
  have el (i) := log_le_log (add_pos_of_pos_of_nonneg d0 (deg_nonneg h N i)) (le i)
  grw [mul_right_comm, mult N m n _ (a.mul av).1, mul_assoc] at back
  simp only [Fin.sum_univ_two, E] at back ep
  linarith [el 0, el 1]

end RankTwoForms.Heights.Sections
