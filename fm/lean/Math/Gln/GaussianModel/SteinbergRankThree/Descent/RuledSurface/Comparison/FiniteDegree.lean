import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Petridis
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProductCover
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HullsDetermineHeights
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses

namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)
variable {G : HaarGroup} {B : Base G} {T : Surf B.k} {X : Sys B.Ω} {ε L u Λ : ℝ} {a : Fin 2 → ℝ}

theorem bogomolov {η : ℝ} (x : B.V.Finite X) (n : 0 < η) (z : 0 < u) (l : 1 ≤ L) (e : 0 < ε) : ∀ᶠ p in B.V.pads η,
    L * (p.1 * X).hull B.V.const (p.2 * u) + (p.1 * X).hull B.V.const (p.2 * (u * L ^ 2)) ≤
      (L + 1) * p.2 * ((u + B.V.cls (p.1 * X) ⬝ B.V.cls (p.1 * X)) / 2 + ε) := by
  filter_upwards [B.v.tower.isSharp.bogomolov (isTame B) x n z l e, B.V.pad_over n] with p h ⟨_, k⟩
  have := cls_dot_nonneg (V := B.V) (p.1 * X) (p.1 * X)
  refine h.trans ?_
  gcongr
  exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (u - B.V.cls (p.1 * X) ⬝ B.V.cls (p.1 * X))]⟩

variable (B) in
theorem narrow_of_cls (e : 0 < ε) : ∃ C, ∀ {X w}, B.V.Finite X → 0 < w → ‖B.V.cls X‖ ≤ w → B.V.Narrow X (C * w) ε := by
  obtain ⟨θ, t0, t1, h⟩ := exists_covers B.V.polarised_const_rich e
  obtain ⟨C, c⟩ := B.V.pad_width
  obtain ⟨δ, d, small⟩ := Degree.exists_small (fun δ => 2 * ‖B.H‖ * δ + δ ^ 2) (b := θ ^ 3) (by simp [t0])
  refine ⟨C / δ, fun {X w} x p l => ?_⟩
  obtain ⟨η, n, rfl⟩ : ∃ η > 0, δ * η = w := ⟨w / δ, by positivity, by field⟩
  have := B.V.pads_neBot n
  have v : ∀ᶠ p in B.V.pads η, (B.V.cls p.1 + B.V.cls X) ⬝ (B.V.cls p.1 + B.V.cls X) ≤ η ^ 2 * (1 + θ ^ 3) := by
    refine (((continuous_id.hodgeDot continuous_id).tendsto _).comp ((B.v.tower.tendsto_pads n).add_const (B.V.cls X))).eventually_le_const ?_
    have a : B.H ⬝ B.V.cls X ≤ ‖B.H‖ * (δ * η) := by grw [le_abs_self (_ ⬝ _), abs_dot_le, l]
    have b : B.V.cls X ⬝ B.V.cls X ≤ δ * η * (δ * η) := by grw [le_abs_self (_ ⬝ _), abs_dot_le, l, l]
    simp [dot_comm (B.V.cls X) B.H]
    linear_combination 2 * η * a + b + η ^ 2 * small
  obtain ⟨p, v, ⟨w, k⟩, f, b⟩ := (v.and <| (c η n).and <| (B.V.full (δ := η ^ 2 * θ ^ 3) n (by positivity)).and <|
    bogomolov (u := η ^ 2) (L := θ⁻¹) (ε := η ^ 2 * θ ^ 3 / 2) x n (by positivity) ((one_le_inv₀ t0).2 (by linarith)) (by positivity)).exists
  have o := B.V.width_over w
  have t3 : p.2 * η ^ 2 * θ ^ 3 ≤ p.2 * η ^ 2 * θ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t0.le (by linarith) (by simp)) (by positivity)
  refine ⟨x.over, p.1, B.V.width_mono w (le_of_eq (by field)), h (v := p.2 * η ^ 2) o.top x.over.top (by positivity) (by linarith) ?_⟩
  grw [cls_mul (.of_width w) x, v, ← Sys.hull_le_mul (Λ := p.2 * η ^ 2) B.V.polarised_const_rich o.source x.over (by positivity), ← f] at b
  rw [show p.2 * η ^ 2 / θ ^ 2 = p.2 * (η ^ 2 * θ⁻¹ ^ 2) by field]
  linear_combination (norm := (apply le_of_eq; field)) b + t3 + 2 * p.2 * η ^ 2 * θ * t0.le

theorem _root_.RankTwoForms.Surf.Fixed.tilt_le_cls {X} (x : T.Fixed X) (i) (l : 0 ≤ Λ) : (T.V.height i).tilt X Λ ≤ (T.cls X).1 i := by
  have : T.V.family.lim (fun _ => (T.V.height i).tilt X (Λ * 1) / 1) ≤ _ := x.over.tilt_le_of_nat (Varieties.Rational.tilt_le x i) l
  simpa [x.cls_fst]

namespace Link
variable (σ : Link B T)

theorem hull_le (x : B.V.Finite X) (p : ∀ i, 0 < a i) : T.V.hull (σ.sys X) a (4 * (a 0 * a 1)) ≤
    a 0 * a 1 + 3 / 2 * (∑ i, a i * (σ.N i ⬝ B.V.cls X) + B.V.cls X ⬝ B.V.cls X / 2) := by
  have z := mul_pos (p 0) (p 1)
  obtain ⟨P, q, c, one, t⟩ := σ.pad p x.over (Q := fun n P =>
    2 * (P.1.hull B.V.const (a 0 * a 1 * P.2) / P.2) + (P.1 * X).hull B.V.const (4 * (a 0 * a 1) * P.2) / P.2 ≤
      3 / 2 * ((2 * (a 0 * a 1) + (B.V.cls P.1 + B.V.cls X) ⬝ (B.V.cls P.1 + B.V.cls X)) / 2 + 1 / (n + 1))) fun n =>
    eventually_iff_forall_finite_eventually_pads.2 fun Y y η w => by
      filter_upwards [bogomolov (y.mul x) w (mul_pos two_pos z) one_le_two (Nat.one_div_pos_of_nat (n := n)),
        eventually_iff_forall_finite_eventually_pads.1 (eventually_finite_and_pos B) Y y η w, B.V.pad_over w] with P b ⟨f, _⟩ ⟨_, k⟩
      grw [← mul_assoc P.1, cls_mul f x, ← Sys.hull_le_mul (Λ := P.2 * (2 * (a 0 * a 1))) B.V.polarised_const_rich f.over.source x.over (by positivity)] at b
      rw [show a 0 * a 1 * (2 * P.2) = P.2 * (2 * (a 0 * a 1)) by ring, show 4 * (a 0 * a 1) * (2 * P.2) = P.2 * (2 * (a 0 * a 1) * 2 ^ 2) by ring]
      linear_combination (norm := (apply le_of_eq; field)) b / (2 * P.2)
  have := le_of_tendsto_of_tendsto' ((one.const_mul 2).add (t _ (by positivity)))
    ((((((continuous_id.hodgeDot continuous_id).tendsto _).comp (c.add_const (B.V.cls X))).const_add _).div_const 2).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop) |>.const_mul _) q
  simp [σ.N_dot, dot_comm (B.V.cls X) (σ.N _)] at this ⊢
  linarith

theorem fixed_top {A} (x : B.V.Finite (sys ⊤ A)) : T.Fixed (sys ⊤ (σ.emb A)) := by
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x.over
  have e : σ.sys (sys ⊤ A) = sys ⊤ (σ.emb A) := by simp [σ.sys_sys n a]
  have o := e ▸ σ.over x.over
  have r : 0 < 1 - rk (σ.emb A) := by simpa [excess_of_ge₂] using o.pos
  replace o : T.V.family.Over fun _ => sys ⊤ (σ.emb A) := .of_forall fun _ => o
  generalize c : B.V.cls (sys ⊤ A) = ξ
  refine (o.rational (a := fun i => 3 / 2 * (σ.N (1 - i) ⬝ ξ)) fun i Λ => o.tilt_le Λ.cast_nonneg (.of_forall fun _ => ?_)).1
  obtain ⟨s, s0, l⟩ : ∃ s > (0 : ℝ), Λ ≤ s := ⟨Λ + 1, by positivity, by simp⟩
  change (T.V.height i).tilt _ (_ * 1) ≤ _ * 1
  grw [mul_one, mul_one, Height.tilt_mono _ _ Λ.cast_nonneg l, Height.tilt_sys _ (Class.top _) (σ.field a)]
  simp only [PHom.map_top, top_inf_eq, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, div_le_iff₀' r]
  refine le_trans (le_ciInf fun D => ?_) (le_of_tendsto_of_tendsto (T.tendsto_hull i (σ.field a) s0 (x' := 3 * s) (by positivity))
    (g := fun b => (1 - rk (σ.emb A)) * (3 / 2 * (σ.N (1 - i) ⬝ ξ + (s * (σ.N i ⬝ ξ) + ξ ⬝ ξ / 2) / b)))
    (.const_mul _ <| .const_mul _ <| by simpa using (tendsto_id.const_div_atTop _).const_add (σ.N (1 - i) ⬝ ξ)) ?_)
  · grw [tiltHt_le s0.le D.2, dist_eq_excess_add_excess]; linarith [mul_nonneg s0.le (exc_nonneg D.1 ((T.V.height i).emb (σ.emb A)))]
  filter_upwards [eventually_gt_atTop 0] with b p
  have h := σ.hull_le x (a := Function.update (fun _ => b) i s) fun j => by rw [Function.update_apply]; split <;> assumption
  have m : Function.update (fun _ : Fin 2 => b) i s 0 * Function.update (fun _ : Fin 2 => b) i s 1 = s * b ∧
    ∑ j, Function.update (fun _ => b) i s j * (σ.N j ⬝ ξ) = s * (σ.N i ⬝ ξ) + b * (σ.N (1 - i) ⬝ ξ) := by fin_cases i <;> simp [mul_comm, add_comm]
  rw [e, c, m.1, m.2, show 4 * (s * b) = (s + 3 * s) * b by ring] at h
  grw [h]; exact le_of_eq (by field)

theorem fixed (x : B.V.Finite X) : T.Fixed (σ.sys X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  have q : 0 < exc N (N ⊓ A) := by simpa [excess_eq_rank_sub_rank_inf₂] using p
  have y : B.V.Finite (sys N (N ⊓ A)) := x.of_covers (Sys.over_sys.2 ⟨n, Class.inf _ (B.V.le n) a, q⟩) fun M m Λ l => by
    rw [zero_mul, add_zero, Sys.hull_mul_congr n m.source l (inf_left_idem ..)]
  have := Surf.fixed_sys.1 <| σ.fixed_top (A := N ⊓ A) <| .of_adjoin (fun _ : Unit => y) (fun _ => inf_le_left)
    (Class.adjoin_self _ (fun _ : Unit => N ⊓ A) ()) (Class.top _) (q.trans_le (excess_mono₃ le_top le_rfl))
  rw [σ.sys_sys n a]
  exact Surf.fixed_sys.2 ⟨σ.const n, σ.field a, by rwa [σ.emb.exc_apply_apply (B.V.le n) a], by simpa [σ.emb.map_inf (B.V.le n) a] using this.2.2.2⟩

theorem narrow_of_hull (e : 0 < ε) : ∃ θ > (0 : ℝ), θ ≤ 1 / 2 ∧ ∃ C, ∀ {X : Sys B.Ω} {a}, X.Over B.V.const B.V.field → 0 < a →
    T.V.hull (σ.sys X) (fun _ => a) (a * a / θ ^ 2) < a * a * (1 + 5 * θ ^ 2) → B.V.Narrow X (C * a) ε := by
  obtain ⟨θ, t0, t1, h⟩ := exists_covers B.V.polarised_const_rich (half_pos e)
  obtain ⟨C, k⟩ := narrow_of_cls B (half_pos e)
  refine ⟨θ, t0, t1, C * (‖∑ i, σ.N i‖ + 1), fun {X a} x p l => ?_⟩
  obtain ⟨P, q, c, one, t⟩ := σ.pad (fun _ => p) x fun _ => eventually_finite_and_pos B
  obtain ⟨n, c, one, t⟩ := ((c.norm.eventually_le_const (u := (‖∑ i, σ.N i‖ + 1) * a)
    (by rw [← Finset.smul_sum, norm_smul_of_nonneg p.le]; linarith)).and <|
      (one.eventually_const_le (u := a * a * (1 - θ ^ 2)) (mul_lt_of_lt_one_right (by positivity) (by simp [t0]))).and <|
        (t _ (by positivity)).eventually_le_const l).exists
  obtain ⟨f, z⟩ := q n
  rw [le_div_iff₀ z] at one; rw [div_le_iff₀ z, div_mul_eq_mul_div] at t
  rw [mul_assoc, ← add_halves ε]
  exact (k f (by positivity) c).covers (h (v := a * a * (P n).2) f.over.top x.top (by positivity) (by linarith) (by linarith)) x

theorem narrow (e : 0 < ε) : ∃ C, ∀ {u} {X : ℕ → Sys B.Ω} {b}, (∀ᶠ n in hyperfilter ℕ, (X n).Over B.V.const B.V.field) →
    (T.V.family.scale u).Rational (σ.sys <| X ·) → 0 < b → (∀ i, (T.V.family.scale u).deg (σ.sys <| X ·) i ≤ b) →
      ∀ᶠ n in hyperfilter ℕ, B.V.Narrow (X n) (C * b * (T.V.family.scale u).unit n) ε := by
  obtain ⟨θ, t0, t1, C, h⟩ := σ.narrow_of_hull e
  refine ⟨C / θ ^ 6, fun {u X b} o x p d => ?_⟩
  obtain ⟨a, a0, rfl⟩ : ∃ a > 0, a * θ ^ 6 = b := ⟨b / θ ^ 6, by positivity, by field⟩
  obtain ⟨P, κ, t, k⟩ := Varieties.exists_isPad (a := fun _ => a) (fun _ : Unit => x.over) fun _ => a0
  have t2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have := (k ()).1.even_mul (σ := θ ^ 4) (Λ := (a * (1 + θ ^ 2)) ^ 2) (Λ' := a * a / θ ^ 2) t.unit_pos t.box.even x (by positivity)
    ((Finset.prod_le_prod₀ (g := fun _ => a * (1 + θ ^ 2)) (fun i _ => by have := Varieties.deg_nonneg (𝓕 := T.V.family.scale u) (σ.sys <| X ·) i; positivity)
      fun i _ => by grw [d]; exact le_of_eq (by field)).trans_eq (by simp))
    (by field_simp; grw [t2, t2]; norm_num)
  grw [(k ()).2 _ (by positivity), Varieties.hullIn_le (t.box.even.over.mul x.over) t.unit_pos (by positivity)] at this
  filter_upwards [o, (Varieties.tendsto_lim _ (Varieties.Volume.term_hull_mem x.over (fun _ => a0) (by positivity))).eventually_lt_const (u := a * a * (1 + 5 * θ ^ 2))
    (this.trans_lt (by field_simp; nlinarith [sq_pos_of_pos t0]))] with n o l
  have z := (T.V.family.scale u).unit_pos n
  refine (h o (mul_pos a0 z) ?_).mono (le_of_eq (by field)) le_rfl
  rw [Fintype.card_fin, div_lt_iff₀ (by positivity)] at l
  change T.V.hull .. < _ at l
  convert l using 1 <;> ring_nf

theorem fixed_iff (o : X.Over B.V.const B.V.field) : T.Fixed (σ.sys X) ↔ B.V.Finite X := by
  refine ⟨fun x => ⟨o, fun ε e => ?_⟩, σ.fixed⟩
  obtain ⟨C, h⟩ := σ.narrow e
  refine ⟨C * (‖T.cls (σ.sys X)‖ + 1), (eventually_gt_atTop 0).mono fun n p => ?_⟩
  replace h := @h 1 (fun _ => X ^ n) ((‖T.cls (σ.sys X)‖ + 1) * n) (.of_forall fun _ => o.pow n)
  rw [Varieties.scale_one, σ.sys_pow o] at h
  obtain ⟨_, -, h⟩ := (h (x.pow n) (by positivity) fun i => by
    rw [← (x.pow n).cls_fst, Surf.cls_pow x, mul_comm]
    exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans ((norm_le_pi_norm (T.cls (σ.sys X)).1 i).trans (norm_fst_le _))).trans (by simp)) n.cast_nonneg).exists
  simpa [mul_assoc] using h

end Link
end SteinbergRankThree.Descent.Compare
