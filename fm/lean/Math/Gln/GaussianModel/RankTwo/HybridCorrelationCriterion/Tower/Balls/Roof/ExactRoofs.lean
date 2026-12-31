import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.BallRescaling
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.SiuInequality

namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology NS Finset
variable {A : Multi} {n : ℕ} [NeZero n] {u : ℕ → ℕ} {s : Finset (Fin n)} {ξ : NS (A.scaled u n)} {Z : Sys (MultiSurfaceFunctions n A.k)} {r : ℝ}

theorem along (x : ξ.Nef) (o : ∀ j ∉ s, ∀ i, degree (j, i) ξ = 0) : Along (s ×ˢ univ) ξ := ⟨x, fun i m => o i.1 (by simpa using m) i.2⟩

theorem cls_floor (top : Tendsto u (hyperfilter ℕ) atTop) (z : A.Fixed Z) (p : 0 ≤ r) : ((A.scaled u n).Rational fun i => Z ^ ⌊r * u i⌋₊) ∧
    (cls (A.scaled u n) fun i => Z ^ ⌊r * u i⌋₊) = r • NS.mk (A.line u Z) := by
  have o (v : ℕ → ℕ) : (A.scaled u n).Over fun i => Z ^ v i := z.over.pows v
  have incl {v w : ℕ → ℕ} (l : ∀ᶠ i in hyperfilter ℕ, (v i : ℝ) ≤ w i) : (A.scaled u n).Incl (fun i => Z ^ v i) fun i => Z ^ w i := fun ε e => by
    filter_upwards [l, Varieties.incl_mul (o v) (o (w - v)) ε e] with i l h
    simpa [← pow_add, Nat.cast_le.1 l] using h
  have pow {v : ℕ → ℕ} (x : (A.scaled u n).Rational fun i => Z ^ v i) (m : ℕ) : ((A.scaled u n).Rational fun i => Z ^ (v i * m)) ∧
      (cls (A.scaled u n) fun i => Z ^ (v i * m)) = (m : ℝ) • cls (A.scaled u n) fun i => Z ^ v i := by
    simp only [pow_mul]; exact ⟨x.pow m, NS.cls_pow x m⟩
  have y := pow (rational_line z u)
  have fl (i) := Nat.floor_le (a := r * u i) (by positivity)
  have x := (incl (v := fun i => ⌊r * u i⌋₊) (.of_forall fun i => by push_cast; grw [fl, ← Nat.le_ceil, mul_comm])).rational (o _) (y ⌈r⌉₊).1
  have t := (tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop
  refine ⟨x, le_antisymm (ge_of_tendsto (((tendsto_nat_ceil_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).smul_const _) ?_) ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with m m0
    rw [Function.comp, div_eq_inv_mul, mul_smul, le_inv_smul_iff_of_pos (by positivity), ← (pow x m).2, line, ← cls, ← (y _).2]
    exact mk_mono ((incl (.of_forall fun i => by push_cast; grw [fl, ← Nat.le_ceil]; linarith)).cls_le (o _) (y _).1)
  refine le_of_tendsto_of_tendsto (t.smul_const _) (by simpa only [add_zero, one_smul] using
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).smul_const (cls (A.scaled u n) fun i => Z ^ ⌊r * u i⌋₊)) ?_
  filter_upwards [eventually_gt_atTop 0] with m m0
  rw [Function.comp, div_eq_inv_mul, mul_smul, inv_smul_le_iff_of_pos (by positivity), smul_smul,
    show m * (1 + (m : ℝ)⁻¹) = (m + 1 : ℕ) by push_cast; field_simp, ← (pow x _).2, line, ← cls, ← (y _).2]
  refine mk_mono ((incl ?_).cls_le (o _) (pow x _).1)
  obtain rfl | q := p.eq_or_lt
  · simp
  filter_upwards [((tendsto_natCast_atTop_atTop.comp top).const_mul_atTop q).eventually_ge_atTop (m + 1 : ℝ)] with i (l : _ ≤ r * u i)
  push_cast
  grw [Nat.floor_le (a := r * m) (by positivity), ← (Nat.sub_one_lt_floor (r * u i)).le]; linarith

theorem mem_closure_floor (top : Tendsto u (hyperfilter ℕ) atTop) (x : Steady ξ) :
    ξ ∈ closure (.range fun p : {p : Sys (MultiSurfaceFunctions n A.k) × ℝ // A.Fixed p.1 ∧ 0 ≤ p.2} => cls (A.scaled u n) fun i => p.1.1 ^ ⌊p.1.2 * u i⌋₊) :=
  closure_mono (by rintro _ ⟨Z, z, r, p, rfl⟩; exact ⟨⟨(Z, r), z, p⟩, (cls_floor top z p).2⟩) x

variable (pos : ∀ i, 0 < u i)
include pos

theorem frequently_mem_roof_of_steady (top : Tendsto u (hyperfilter ℕ) atTop) (x : Steady ξ) (o : ∀ j ∉ s, ∀ i, degree (j, i) ξ = 0) (z : A.Fixed Z)
    (o' : ∀ j ∉ s, ∀ i, degree (j, i) (NS.mk (A.line u Z)) = 0)
    (big : 2 * #s * Cyc.deg (A.scaled u n) (ξ ^ (2 * #s - 1) * NS.mk (A.line u Z) * ∏ j ∈ sᶜ, A.pt u j) < Cyc.deg (A.scaled u n) (ξ ^ (2 * #s) * ∏ j ∈ sᶜ, A.pt u j)) :
    ∃ᶠ k in 𝒮, letI 𝓖 := A.scaled (u * k) n; ∃ X R, (𝓖.Rational X ∧ cls 𝓖 X = up k ξ) ∧
      (𝓖.Rational R ∧ 𝓖.Incl (fun i => (Z ^ u i) ^ k i) R ∧ 𝓖.Incl X R ∧ cls 𝓖 R = up k ξ) ∧ (∀ i, A.Fixed (X i)) ∧
      Tendsto (fun i => (u i * k i : ℝ)⁻¹ • NS.mk (A.line u (X i))) (hyperfilter ℕ) (𝓝 ξ) := by
  have c : (s ×ˢ univ : Finset (_ × Fin 2))ᶜ = sᶜ ×ˢ univ := by ext; simp
  obtain ⟨_, b, h, -, t⟩ := exists_precedes (along (nef_cls _) o') (along x.nef o) (by simpa [c, prod_product, pt, mul_comm _ 2, mul_comm _ (2 : ℝ)] using big)
    (fun _ : Unit => rational_line z u) (fun p : {p : Sys (MultiSurfaceFunctions n A.k) × ℝ // A.Fixed p.1 ∧ 0 ≤ p.2} => (cls_floor top p.2.1 p.2.2).1) (subset_closure ⟨(), rfl⟩)
    fun δ p => mem_closure_floor top <| x.add pos <| .smul (le_of_lt p) <| by
      rw [c, sum_product]
      exact .sum pos fun j _ => by simpa [pullback_rulings pos] using steady_pullback pos top (j := j) ((A.S j).nef_rulings zero_le_one)
  have y m := cls_floor top (b m).2.1 (b m).2.2
  intro bad
  obtain ⟨k, roof, e, d⟩ := ((exists_exact_roof (fun _ => rational_line z u) (y · |>.1) t h).and_eventually
    ((cls_diag (y · |>.1) t).and (slowUnitSequences_diag (𝓕 := A.scaled u n) (bad.and slow_pos)))).exists
  simp only [y] at t
  obtain ⟨j, ⟨R, r⟩, e, ⟨bad, p⟩, t⟩ := (roof.and <| e.and <| d.and <| Varieties.Stable.tendsto_diag (𝓕 := A.scaled u n)
    (fun m => (((tendsto_nat_floor_mul_div_atTop (b m).2.2).comp (tendsto_natCast_atTop_atTop.comp top)).smul_const (NS.mk (A.line u (b m).1.1))).dist
      (tendsto_const_nhds (x := ξ))) (tendsto_iff_dist_tendsto_zero.1 t)).exists
  rw [Varieties.scale_scale _ pos p] at r e
  refine bad ⟨_, R, e, r, fun i => ((b _).2.1.pow _).pow _, (tendsto_iff_dist_tendsto_zero.2 t).congr fun i => ?_⟩
  have := NS.cls_pow (rational_line (b (j i)).2.1 u) (⌊(b (j i)).1.2 * u i⌋₊ * k (j i) i)
  simp only [Pi.pow_def, pow_right_comm _ (u _), pow_mul] at this
  have q := p i
  rw [line, line, ← cls, ← cls, this, smul_smul]; congr 1; simp only [Function.comp]; push_cast; field_simp

theorem frequently_box_roof_of_nef (x : ξ.Nef) (o : ∀ j ∉ s, ∀ i, degree (j, i) ξ = 0) (ne : s.Nonempty) : ∃ t : ℝ, ∃ᶠ k in 𝒮, letI 𝓖 := A.scaled (u * k) n
    ∃ X, IsIdeal 𝓖 X ∧ (cls 𝓖 fun i => (X i).whole) = t • ∑ i ∈ s ×ˢ univ, ruling 𝓖 i ∧ (cls 𝓖 fun i => (X i).sub) = up k ξ := by
  have a := along x o
  have c : #(s ×ˢ (univ : Finset (Fin 2))) ≠ 0 := by simpa using ne.ne_empty
  generalize s ×ˢ (univ : Finset (Fin 2)) = s at a c
  obtain ⟨t, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (#s * Cyc.deg _
    ((∑ i ∈ s, ruling (A.scaled u n) i).cyc ^ (#s - 1) * ξ.cyc * ∏ i ∈ sᶜ, (ruling (A.scaled u n) i).cyc)))).exists
  have b := (Along.rulings (A.scaled u n) s).smul p.le
  have m {ξ : NS (A.scaled u n)} (x : ξ.Nef) : ξ ∈ closure (.range fun X : {X // (A.scaled u n).Rational X} => cls _ X.1) := by
    refine closure_mono (Set.range_subset_iff.2 fun X => ?_) x
    obtain ⟨Y, y, e⟩ := (Varieties.Nef.cls (𝓕 := A.scaled u n) X).exists_cls
    exact ⟨⟨Y, y⟩, congrArg NS.mk e⟩
  obtain ⟨X, Y, h, f, g⟩ := exists_precedes a b (by
    simp only [NS.coe_smul, smul_pow, rulings_pow, smul_mul_assoc, map_smul, prod_mul_prod_compl, deg_prod_ruling, smul_eq_mul, mul_one]
    rw [← pow_sub_one_mul c t, mul_left_comm, mul_assoc _ t]
    exact mul_lt_mul_of_pos_left (l.trans_le (le_mul_of_one_le_right p.le (Nat.one_le_cast.2 (#s).factorial_pos))) (by positivity))
    Subtype.property Subtype.property (m x) fun δ p => m (b.nef.add ((Along.rulings _ _).smul (le_of_lt p)).nef)
  refine ⟨t, fun bad => ?_⟩
  obtain ⟨k, roof, e, d⟩ := ((exists_exact_roof (X · |>.2) (Y · |>.2) g h).and_eventually
    ((cls_diag (X · |>.2) f).and (slowUnitSequences_diag (𝓕 := A.scaled u n) (bad.and (slow_pos.and (rescale_ruling (A.scaled u n))))))).exists
  obtain ⟨j, ⟨R, r, i, -, w⟩, e, bad, p, q⟩ := (roof.and (e.and d)).exists
  have := exists_ideal i e.1 r
  rw [w, e.2, map_smul, map_sum, sum_congr rfl fun i _ => q i, Varieties.scale_scale _ pos p] at this
  exact bad this

end RankTwoForms.Hybrid.BallRoof
