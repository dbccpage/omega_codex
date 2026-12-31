import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FamilyMaps
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι α : Type} [Fintype ι] [Nonempty ι] {u : ℕ → ℕ} {V : Variety Ω ι} {X : Sys Ω} {a : ι → ℝ}

omit [Complete Ω] [Nonempty ι] in
theorem Line.rational (x : V.family.Rational fun _ => X) (u : ℕ → ℕ) :
    ((V.family.scale u).Rational fun n => X ^ u n) ∧ ∀ i, (V.family.scale u).deg (fun n => X ^ u n) i ≤ V.family.deg (fun _ => X) i :=
  have o : (V.family.scale u).Over fun n => X ^ u n := x.over.pows u
  o.rational fun i Λ => o.tilt_le Λ.cast_nonneg <| .of_forall fun n => by
    have := (x.pow (u n)).over.tilt_le_of_nat ((x.pow _).tilt_le i) ((V.family.scale u).mul_unit_nonneg_for_price Λ.cast_nonneg n)
    have z := deg_nonneg (𝓕 := V.family) (fun _ => X) i
    replace := (V.family.lim_const ((V.height i).tilt (X ^ u n) (_ * 1) / 1)).ge.trans this
    rw [mul_one, div_one, deg_pow x, mul_comm _ (Varieties.deg ..)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simp) z)

omit [Complete Ω] [Nonempty ι] in
theorem rational_line (x : V.family.Rational fun _ => X) (u : ℕ → ℕ) : (V.family.scale u).Rational fun i => X ^ u i := (Line.rational x u).1

namespace Line

noncomputable def volume (𝓕 : Varieties (fun _ : ℕ => Ω) ι) (a : ι → ℝ) (X : ℕ → Sys Ω) : ℝ := 𝓕.vol (𝓕.cls X + ∑ i, a i • 𝓕.ruling i)

theorem volume_slow {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {X} (x : 𝓕.Rational X) (a) : ∀ᶠ k in 𝓕.slow, volume (𝓕.scale k) a (fun n => X n ^ k n) = volume 𝓕 a X := by
  filter_upwards [up_cls x, eventually_all.2 𝓕.up_ruling, inter_up ((𝓕.cls X + ∑ i, a i • 𝓕.ruling i).toChow ^ Fintype.card ι)] with k e r h
  simp only [volume, Varieties.vol, ← h, map_pow, upChow_coe, map_add, map_sum, map_smul, e, r]

theorem exists_volume_le_iff (x : V.family.Rational fun _ => X) (a0 : 0 ≤ a) (v : ℝ) : ∃ G : ℕ → ℕ → Prop,
    ∀ u : ℕ → ℕ, (∀ n, 0 < u n) → (volume (V.family.scale u) a (X ^ u ·) ≤ v ↔ ∀ j, ∀ᶠ n in hyperfilter ℕ, G j (u n)) := by
  obtain ⟨P, h⟩ := exists_countable_conditions_vol_le_iff ι (∑ i, (V.family.deg (fun _ => X) i + a i)) v
  replace h {u B} (b : (V.family.scale u).Box B a) := h _ _ _ _ ((rational_line x u).mul b.even.rational) fun i => by
    grw [deg_mul (rational_line x u) b.even.rational, b.even.deg_eq, (rational x u).2]
    exact Finset.single_le_sum (fun i _ => add_nonneg (deg_nonneg _ i) (a0 i)) (Finset.mem_univ i)
  replace h {u B} (b : (V.family.scale u).Box B a) : volume (V.family.scale u) a (X ^ u ·) ≤ v ↔ ∀ j, ∀ᶠ n in hyperfilter ℕ, P j Ω V (1 * max (u n : ℝ) 1) (X ^ u n * B n) := by
    rw [volume, ← b.cls_eq, ← cls_mul (rational_line x u) b.even.rational]; exact h b
  refine ⟨fun j m => letI w := 1 * max (m : ℝ) 1; ∃ W, Height.IsBox V.height W (a · * w) (1 / (j + 1) * w) (1 / (j + 1)) ∧ ∀ l ∈ Finset.Iic j, P l Ω V w (X ^ m * ∏ i, W i),
    fun u _ => ⟨fun l j => ?_, fun g => ?_⟩⟩
  · obtain ⟨B, b⟩ := (V.family.scale u).exists_box a0
    filter_upwards [b (1 / (j + 1)) (by positivity), (eventually_all_finset (.Iic j)).2 fun j _ => (h b).1 l j] with n ⟨W, w, e⟩ p using ⟨W, w, e ▸ p⟩
  obtain ⟨k, g, t⟩ := ((slow_of_eventually (.of_forall g)).and slow_tendsto).exists
  obtain ⟨W, g⟩ := g.choice
  refine (h (B := fun n => ∏ i, W n i) fun ε e => ?_).2 fun j => ?_
  · filter_upwards [g, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const e] with n g l
    exact ⟨_, g.1.mono (mul_le_mul_of_nonneg_right l (by positivity)) l, rfl⟩
  · filter_upwards [g, t.eventually_ge_atTop j] with n g l using g.2 j (by simpa)

theorem volume_of_tendsto (x : V.family.Rational fun _ => X) (a0 : 0 ≤ a) (p : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) :
    volume (V.family.scale u) a (X ^ u ·) = volume V.family a fun _ => X := eq_of_forall_ge_iff fun v => by
  obtain ⟨G, h⟩ := exists_volume_le_iff x a0 v
  refine (h u p).trans ⟨fun g => ?_, fun l j => top.eventually (p := G j) ?_⟩
  · choose n l g using fun j => ((top.eventually_ge_atTop j).and ((eventually_all_finset (.Iic j)).2 fun j _ => g j)).exists
    obtain ⟨k, e, t⟩ := (((tendsto_comp_slow (fun j _ => p (n j)) (tendsto_atTop_mono l tendsto_id)).eventually (volume_slow x a)).and slow_tendsto).exists
    exact e.ge.trans ((h _ fun _ => p _).2 fun j => (t.eventually_ge_atTop j).mono fun i l => g _ _ (by simpa))
  · refine (eventually_of_slow (𝒰 := hyperfilter ℕ) (p := fun m _ => G j m) ?_).mono fun _ => eventually_const.1
    filter_upwards [volume_slow x a, slow_pos] with k e p using (h k p).1 (e.trans_le l) j

theorem volume_eq (x : V.family.Rational fun _ => X) (a0 : 0 ≤ a) (p : ∀ i, 0 < u i) : volume (V.family.scale u) a (X ^ u ·) = volume V.family a fun _ => X := by
  obtain ⟨k, e, q, t⟩ := ((volume_slow (rational_line x u) a).and (slow_pos.and slow_tendsto)).exists
  rw [← e, scale_scale _ p q, ← volume_of_tendsto (u := u * k) x a0 (fun n => mul_pos (p n) (q n)) (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (p n)) t)]
  simp only [Pi.mul_apply, pow_mul]

end Line

theorem inter_line {X : α → Sys Ω} (x : ∀ a, V.family.Rational fun _ => X a) (p : ∀ i, 0 < u i) (P : MvPolynomial (α ⊕ ι) ℝ) : letI 𝓕 := V.family; letI 𝓖 := 𝓕.scale u
    𝓖.inter (P.aeval (Sum.elim (fun a => (𝓖.cls fun i => X a ^ u i : 𝓖.Chow)) (𝓖.ruling ·))) = 𝓕.inter (P.aeval (Sum.elim (fun a => (𝓕.cls fun _ => X a : 𝓕.Chow)) (𝓕.ruling ·))) := by
  classical
  let 𝓕 := V.family; let 𝓖 := 𝓕.scale u
  let ξ := Sum.elim (fun a => 𝓖.cls fun i => X a ^ u i) 𝓖.ruling; let η := Sum.elim (fun a => 𝓕.cls fun _ => X a) 𝓕.ruling
  have sum {m} (s : Fin m → _) (t) : ∃ (Y : _) (a : ι → ℝ), (𝓕.Rational fun _ => Y) ∧ 0 ≤ a ∧
      ∑ j ∈ t, ξ (s j) = 𝓖.cls (Y ^ u ·) + ∑ i, a i • 𝓖.ruling i ∧ ∑ j ∈ t, η (s j) = 𝓕.cls (fun _ => Y) + ∑ i, a i • 𝓕.ruling i := by
    induction t using Finset.cons_induction with
    | empty => exact ⟨1, 0, .one, le_rfl, by simp [← Pi.one_def]⟩
    | cons j t _ ih =>
      obtain ⟨Y, a, y, z, e, f⟩ := ih
      simp only [Finset.sum_cons, e, f]
      obtain b | i := s j
      · exact ⟨X b * Y, a, (x b).mul y, z, by simp only [mul_pow, ← add_assoc]; exact congrArg (· + _) (cls_mul (rational_line (x b) u) (rational_line y u)).symm,
          (add_assoc ..).symm.trans (congrArg (· + _) (cls_mul (x b) y).symm)⟩
      · exact ⟨Y, Pi.single i 1 + a, y, add_nonneg (by simp) z, by simp [ξ, η, add_smul, Finset.sum_add_distrib, Pi.single_apply, add_left_comm]⟩
  suffices ∀ m (s : Fin m → _), 𝓖.inter (P.aeval (ξ · |>.toChow) * ∏ j, (ξ (s j)).toChow) = 𝓕.inter (P.aeval (η · |>.toChow) * ∏ j, (η (s j)).toChow) by
    have := this 0 Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    convert this using 4 <;> ext (_ | _) <;> rfl
  induction P using MvPolynomial.induction_on with intro m s
  | C c =>
    simp only [MvPolynomial.aeval_C, ← Algebra.smul_def, map_smul]; congr 1
    by_cases e : (Finset.univ : Finset (Fin m)).card = Fintype.card ι
    · rw [inter_prod_eq _ _ e, inter_prod_eq _ _ e]; congr! 2 with t
      obtain ⟨Y, a, y, z, e, f⟩ := sum s t
      rw [e, f]; exact Line.volume_eq y z p
    · rw [𝓖.isInter.other _ _ e, 𝓕.isInter.other _ _ e]
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | mul_X _ j h => simpa [Fin.prod_univ_succ, mul_assoc] using h _ (Fin.cons j s)

theorem deg_line (x : V.family.Rational fun _ => X) (p : ∀ i, 0 < u i) : (V.family.scale u).deg (fun i => X ^ u i) = V.family.deg fun _ => X := by
  classical
  ext i
  simpa [← degree_cls, x, rational_line, degree_apply] using inter_line (fun _ : Unit => x) p (.X (.inl ()) * ∏ j ∈ {i}ᶜ, .X (.inr j))

end RankTwoForms.Hybrid
