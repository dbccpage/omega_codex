import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : Change V V')
  {X : Sys Ω'} {B : ℕ → Sys Ω} {a : Fin 2 → ℝ} {Λ C ε : ℝ}

private theorem hull_mem (x : X.Over V'.const V'.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : V'.hull X a Λ ∈ Set.Icc 0 Λ := by
  obtain ⟨B, b⟩ := V'.family.exists_box fun i => (p i).le
  have o := b.even.over.mul (Variety.modest x).over
  rw [← V'.hullAt_family, (Variety.modest x).hullAt_eq b p l]
  exact ⟨hull_nonneg o l, price_hull_le_parameter₂ o l⟩

theorem exists_fits {α : Type} [Countable α] {X : α → Sys Ω'} (x : ∀ j, (X j).Over V'.const V'.field) (b : V.family.Box B 1) (p : ∀ i, 0 < a i) :
    ∃ T κ, V.family.IsPad T κ a ∧ V.family.Swallows T κ ∧ ∀ j, V'.family.Fits (e.family.sys B) (e.family.sys T * fun _ => X j) κ := by
  choose Z z C c h using fun q : α × ℕ => e.exists_hull_le (x q.1) (Nat.one_div_pos_of_nat (n := q.2))
  obtain ⟨T, κ, t, s, f⟩ := Varieties.exists_fits (fun q => Variety.modest (z q)) b p
  refine ⟨T, κ, t, s, fun j ε e0 => ?_⟩
  have t' := e.family.isPad t s
  have b' := e.family.box b
  have o {Y : Sys Ω'} (y : Y.Over V'.const V'.field) m := (t'.box.even.over.mul (Variety.modest y).over).mul (b'.even.over.pow m)
  obtain l | l := le_total 1 ε
  · exact .of_forall fun m => (hullIn_le (o (x j) m) t.unit_pos (by positivity)).trans ((div_le_self (sq_nonneg _) l).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
  obtain ⟨q, small⟩ := exists_nat_one_div_lt (show 0 < ε / 2 * ε by positivity)
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt (half_pos e0) (C (j, q) + 1)
  have c := c (j, q)
  refine (e.family.fits t.box.even.over (Variety.modest (z _)).over b.even.over t.unit_pos (f (j, q)) δ d0).mono fun m few => ?_
  have L0 : 0 ≤ m ^ 2 / ε := by positivity
  have om := t'.box.even.over.mul (b'.even.over.pow m)
  have oz := o (e.over_sys (z (j, q))) m
  have lim {Y} (y : V'.family.Over Y) := tendsto_hullIn y t.unit_pos L0
  have key := le_of_tendsto_of_tendsto ((lim (o (x j) m)).sub (lim om)) ((((lim oz).sub (lim om)).const_mul (C (j, q))).add_const (ε / 2 * m ^ 2)) <| om.mono fun n o => by
    have u := t.unit_pos n
    have := h (j, q) _ o.top _ (mul_nonneg L0 u.le)
    grw [small.le] at this
    simp only [Pi.mul_apply, mul_left_comm _ (e.family.sys T n), mul_assoc (e.family.sys T n), ← sub_div] at this ⊢
    exact (div_le_div_of_nonneg_right this u.le).trans_eq (by rw [add_div, mul_div_assoc]; congr 1; field_simp)
  have h₁ := (hullIn_mono oz t.unit_pos L0 (by gcongr; nlinarith)).trans few
  have h₂ := (t'.hullIn_box_pow b' m).symm.trans_le <| hullIn_mono om t.unit_pos (sq_nonneg (m : ℝ)) (le_div_self (sq_nonneg _) e0 l)
  have h₃ := hullIn_le_mul om (Variety.modest (e.over_sys (z (j, q)))).over t.unit_pos L0
  rw [mul_right_comm] at h₃
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c, mul_le_mul_of_nonneg_right d.le (sq_nonneg (m : ℝ))]

variable {J : Type*} {l : Filter J} {K : J → Lin} [∀ j, Tensor (K j)] [∀ j, Complete (K j)] {W : ∀ j, Variety (K j) (Fin 2)} (g : ∀ j, Change V (W j)) {Y : ∀ j, Sys (K j)}

theorem exists_common_pad (x : X.Over V'.const V'.field) (y : ∀ᶠ j in l, (Y j).Over (W j).const (W j).field ∧ (Y j).size ≤ C * (Y j).rank)
    (h : ∀ P : Sys Ω, P.Over V.const V.field → ∀ Λ, 0 ≤ Λ → ∀ ε > 0, ∀ᶠ j in l, ((g j).sys P * Y j).hull (W j).const Λ ≤ (e.sys P * X).hull V'.const Λ + ε)
    (p : ∀ i, 0 < a i) (z : 0 ≤ Λ) (e0 : 0 < ε) : ∃ P : Sys Ω, P.Over V.const V.field ∧ ∃ κ > 0, |(e.sys P * X).hull V'.const (Λ * κ) / κ - V'.hull X a Λ| < ε ∧
      ∀ᶠ j in l, |((g j).sys P * Y j).hull (W j).const (Λ * κ) / κ - (W j).hull (Y j) a Λ| < ε := by
  obtain ⟨B, b⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨T, κ, t, s, f⟩ := e.exists_fits (fun _ : Unit => x) b p
  have ot := t.box.even.over
  have ob := b.even.over
  have u := t.unit_pos
  have o := (e.family.over ot).mul (Variety.modest x).over
  have lim := tendsto_hullIn o u z
  rw [(e.family.isPad t s).hullIn_eq_hullAt (e.family.box b) (f ()) (Variety.modest x) z, V'.hullAt_family] at lim
  by_contra! bad
  obtain ⟨j, k⟩ := Eventually.choice <| (ot.and (ob.and (Metric.tendsto_nhds.1 lim ε e0))).mono fun n ⟨t, b, k⟩ => ((bad _ t _ (u n) k).and_eventually (y.and
    ((eventually_all_finset (Finset.Iic (n, n))).2 fun q _ => h _ (t.mul (b.pow q.1)) (q.1 ^ 2 / (1 / (q.2 + 1)) * κ n) (by have := u n; positivity) _ (u n)))).exists
  let 𝓖 : Varieties (fun n => K (j n)) (Fin 2) := { V.family with term n := W (j n) }
  let c : Changes V.family 𝓖 := { term n := g (j n) }
  have oy : 𝓖.Over fun n => Y (j n) := k.mono fun _ k => k.2.1.1
  have o' := (c.over ot).mul oy
  have fits : 𝓖.Fits (c.sys B) (c.sys T * fun n => Y (j n)) κ := fun ε e0 => by
    obtain ⟨q, small⟩ := exists_nat_one_div_lt (half_pos e0)
    filter_upwards [f () _ (Nat.one_div_pos_of_nat (n := q)),
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos e0)).eventually_ge_atTop 1] with m few (big : 1 ≤ ε / 2 * m ^ 2)
    have om := o'.mul ((c.over ob).pow m)
    have L0 : (0 : ℝ) ≤ m ^ 2 / (1 / (q + 1)) := by positivity
    refine (hullIn_mono om u (by positivity) (by gcongr; linarith)).trans ((le_of_tendsto_of_tendsto (tendsto_hullIn om u L0)
      ((tendsto_hullIn (o.mul ((e.family.over ob).pow m)) u L0).add_const 1) ?_).trans (by linarith [mul_le_mul_of_nonneg_right small.le (sq_nonneg (m : ℝ))]))
    filter_upwards [k, ot, ob, Nat.hyperfilter_le_atTop (eventually_ge_atTop (max m q))] with n k t b le
    have := k.2.2 (m, q) (by simpa using le)
    simp only [Change.sys, Sys.map_mul _ V.le t (b.pow m), Sys.map_pow _ V.le b, mul_right_comm _ (_ ^ m : Sys _)] at this
    rw [div_add_one (u n).ne']
    exact div_le_div_of_nonneg_right this (u n).le
  have t₁ := tendsto_hullIn o' u z
  rw [fits.hullIn_eq_hullAt (c.isPad t s) (c.box b) oy (k.mono fun _ k => k.2.1.2) z] at t₁
  have t₂ : Tendsto (fun n => (W (j n)).hull (Y (j n)) a Λ) 𝓖.𝒰 (𝓝 (𝓖.hullAt (fun n => Y (j n)) a Λ)) := by
    convert 𝓖.tendsto_lim (oy.mono fun n o => hull_mem o p z) using 2
    exact 𝓖.lim_congr (by simp [𝓖])
  obtain ⟨n, k, d⟩ := (k.and (Metric.tendsto_nhds.1 (t₁.sub t₂) ε e0)).exists
  rw [sub_self, dist_zero_right] at d
  exact k.1.not_gt d

theorem tendsto_hull (x : X.Over V'.const V'.field) (y : ∀ᶠ j in l, (Y j).Over (W j).const (W j).field ∧ (Y j).size ≤ C * (Y j).rank)
    (h : ∀ P : Sys Ω, P.Over V.const V.field → ∀ Λ, 0 ≤ Λ → Tendsto (fun j => ((g j).sys P * Y j).hull (W j).const Λ) l (𝓝 ((e.sys P * X).hull V'.const Λ)))
    (p : ∀ i, 0 < a i) (z : 0 ≤ Λ) : Tendsto (fun j => (W j).hull (Y j) a Λ) l (𝓝 (V'.hull X a Λ)) := Metric.tendsto_nhds.2 fun ε e0 => by
  have d : 0 < ε / 3 := by positivity
  obtain ⟨P, o, κ, u, a, b⟩ := e.exists_common_pad g x y (fun P o Λ z ε e => (h P o Λ z).eventually_le_const (by linarith)) p z d
  filter_upwards [b, Metric.tendsto_nhds.1 ((h P o _ (mul_nonneg z u.le)).div_const κ) _ d] with j b c
  simp only [Real.dist_eq, abs_lt] at a b c ⊢
  constructor <;> linarith

theorem hull_le_hull {Ω'' : Lin} [Tensor Ω''] [Complete Ω''] {W : Variety Ω'' (Fin 2)} {Y : Sys Ω''} (g : Change V W) (x : X.Over V'.const V'.field) (y : Y.Over W.const W.field)
    (h : ∀ P : Sys Ω, P.Over V.const V.field → ∀ Λ, 0 ≤ Λ → (g.sys P * Y).hull W.const Λ ≤ (e.sys P * X).hull V'.const Λ) (p : ∀ i, 0 < a i) (z : 0 ≤ Λ) :
    W.hull Y a Λ ≤ V'.hull X a Λ := le_of_forall_pos_le_add fun ε e0 => by
  obtain ⟨P, o, κ, u, a, b⟩ := e.exists_common_pad (l := pure ()) (fun _ => g) x (Y := fun _ => Y) ⟨y, (div_mul_cancel₀ _ y.pos.ne').ge⟩
    (fun P o Λ z ε e => le_add_of_le_of_nonneg (h P o Λ z) e.le) p z (half_pos e0)
  linarith [(abs_lt.1 a).2, (abs_lt.1 (eventually_pure.1 b)).1, div_le_div_of_nonneg_right (h P o _ (mul_nonneg z u.le)) u.le]

end RankTwoForms.Change
