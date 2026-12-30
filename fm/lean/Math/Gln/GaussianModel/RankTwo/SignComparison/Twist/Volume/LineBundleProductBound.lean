import Gln.GaussianModel.RankTwo.SignComparison.Twist.Volume.EvenSystemBound
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence
import Gln.GaussianModel.RankTwo.Descent.Pairing.VolumeLimit
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.TailEmbeddings
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.ShallowField

namespace RankTwoForms.Same.Twist.Volume
open GaussianFoundations Maass Points Descent Descent.Volumes Filter Topology
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : Galois.SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {X W W' : ℕ → Sys (Fun K)} {α θ : (S.surf.map f).SystemClass₂} {a d : Fin 2 → ℝ} {s : ℝ × ℝ} {U : Set Lattices.Lat} {δ ε Λ : ℝ}

structure Divides (θ : (S.surf.map f).SystemClass₂) (a : Fin 2 → ℝ) (δ : ℝ) (W W' : Sys (Fun K)) : Prop where
  fixed : (S.surf.map f).Fixed W
  fixed' : (S.surf.map f).Fixed W'
  even (i) : ((S.surf.map f).V.height i).Even (W * W') (a i) δ δ
  near : dist ((S.surf.map f).cls W) θ ≤ δ
  le (i) : (S.surf.map f).degrees W' i ≤ a i - θ.1 i + δ

noncomputable def area (α θ : (S.surf.map f).SystemClass₂) (d : Fin 2 → ℝ) : ℝ := Surf.dot ((d, 0) + (α + θ)) ((d, 0) + (α + θ)) / 2

section
variable (x : (family S f).Line X) (h : (S.surf.map f).Approaches X α) (p : ∀ i, 0 < d i) (l : ∀ i, 2 * a i ≤ d i) (Λ0 : 0 ≤ Λ)
include x h p l Λ0

theorem hullAt_le {δ : ℕ → ℝ} (t : Tendsto δ (hyperfilter ℕ) (𝓝 0)) (w : ∀ n, Divides θ a (δ n) (W n) (W' n)) : (family S f).hullAt (X * W) d Λ ≤ area α θ d := by
  have lim := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (w · |>.near) t)
  have fst (i) := tendsto_pi_nhds.1 lim.fst_nhds i
  have ⟨r, k⟩ := rational_of_degrees (d := θ.1) (w · |>.fixed) fun i _ l => (fst i).eventually_le_const l
  have ⟨r', k'⟩ := rational_of_degrees (d := fun i => a i - θ.1 i) (w · |>.fixed') fun i _ l =>
    (t.eventually_le_const (sub_pos.2 l)).mono fun n _ => by linarith [(w n).le i]
  have even : (family S f).Even (W * W') a := ⟨(r.mul r').over, fun i ε e => (t.eventually_le_const e).mono fun n l => by simpa using! ((w n).even i).mono l l⟩
  have c : (family S f).Converges W := ⟨r, .of_forall (w · |>.fixed), fun i => by
    have := Varieties.degree_cls even.rational i
    rw [Varieties.cls_mul r r', map_add, even.deg_eq, Varieties.degree_cls r, Varieties.degree_cls r'] at this
    rw [(k i).antisymm (by linarith [k' i])]
    exact (fst i).congr fun n => ((w n).fixed.cls_fst i).trans (div_one _).symm⟩
  have e : (S.surf.map f).proj ((family S f).cls W) = θ := Prod.ext (tendsto_nhds_unique (Surf.tendsto_fst_proj c) lim.fst_nhds) <| .symm <| sub_eq_zero.1 <|
    inner_self_eq_zero (𝕜 := ℝ) |>.1 <| tendsto_nhds_unique (tendsto_const_nhds.inner (lim.snd_nhds.sub_const _)) (Surf.tendsto_inner_proj c _)
  have z := x.rational.mul r
  obtain ⟨T, κ, pad, o⟩ := Varieties.exists_isPad (fun _ : Unit => z.over) p
  rw [← (o ()).2 Λ Λ0]
  refine (o ()).1.hullIn_le_of_hull pad.unit_pos (pad.box.even.over.mul z.over) (fun L L0 => (hull_mul_le_vol x pad.box p r r' even l L0).trans ?_) Λ0
  grw [Varieties.vol_eq_dot, Varieties.dot_apply, Surf.inter_le_dot_proj]
  rw [Varieties.cls_mul pad.box.even.rational z, Varieties.cls_mul x.rational r, map_add, map_add, h.proj, e,
    show (S.surf.map f).proj ((family S f).cls T) = (d, 0) from pad.box.cls_eq ▸ Prod.ext (funext fun i => by fin_cases i <;> simp) (by simp), area]

theorem exists_hull_le (e : 0 < ε) : ∃ δ > 0, ∀ W W', Divides θ a δ W W' → ∀ᶠ n in hyperfilter ℕ, (S.surf.map f).V.hull (X n * W) d Λ ≤ area α θ d + ε := by
  by_contra! no
  choose W W' w no using fun m : ℕ => no (1 / (m + 1)) (by positivity)
  obtain ⟨k, t, no⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall no))).exists
  have := ge_of_tendsto (RankTwoForms.Slopes.tendsto_hullAt _ (x.over.mul (.of_forall fun n => (w (k n)).fixed.isOver)) p Λ0) (no.mono fun _ => le_of_lt)
  linarith [hullAt_le x h p l Λ0 (tendsto_one_div_add_atTop_nhds_zero_nat.comp t) fun n => w (k n)]

end

variable (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include s0 u

theorem exists_even (e : 0 < ε) : ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late, ∀ X Y t, Q.Typed s X U a p δ → Q.Typed s Y Uᶜ a p δ → Member.total t ≤ δ →
    ∀ i, ((S.surf.map f).V.height i).Even (X * sysOver S f (S.prod t) * Y) (3 * ![s.1, s.2] i) ε ε := by
  refine exists_error Q fun a p l => not_forall_not.1 fun no => ?_
  simp only [not_forall] at no
  choose X Y t x y small i no using no
  replace x : IsTyped Q s a p X U := ⟨l, s0, u, x⟩
  replace y : IsTyped Q s a p Y Uᶜ := ⟨l, s0, u.compl, y⟩
  have m (i : Prop) : MeasurableSet ((· ∈ U) ⁻¹' {i}) := u.mem trivial
  have w (n) := fixed_prod S f (t n)
  have ⟨r, d⟩ := rational_members S f (d := 0) fun i _ l => (tendsto_small.eventually_le_const l).mono fun n => ((Member.degree_le_total _ i).trans (small n)).trans
  have o : Volumes.Sided Q a p (· ∈ U) (members S f t) 0 0 := fun θ _ => ⟨l, m, r, by simp, fun e => .of_forall fun n =>
    (Q.generic.exists_isLattice (over_iff_fnField.1 (w n).isOver)).imp fun _ h => ⟨h.1, fun _ => by
      simpa using rect_zero ((h.1.fibreRank.generates (w n).isOver.pos).mono e.le)⟩⟩
  have k := ((x.sided m {i | i} rfl).mul o).mul (y.sided m {i | i}ᶜ rfl)
  have even := k.rational.even_of_full (a := fun i => 3 * ![s.1, s.2] i) (by simpa [Fin.forall_fin_two]) (fun i => by
    have ⟨u, v⟩ := And.intro x.converges.rational y.converges.rational
    rw [← Varieties.degree_cls k.rational, Varieties.cls_mul (u.mul r) v, Varieties.cls_mul u r, map_add, map_add, Varieties.degree_cls r]
    linarith [x.degree_add y i, show _ ≤ (0 : ℝ) from d i]) (by
    have h := k.le_hull
    rwa [show mean Q _ _ = ∏ i, 3 * ![s.1, s.2] i from
      Eq.trans (congrArg _ (funext fun i => by by_cases h : i <;> simp [Set.indicator, h] <;> grind)) (mean_const _)] at h)
  exact (eventually_all.2 fun i => even.even i ε e).exists.elim fun n h => no n (by simpa using! h (i n))

theorem eventually_hull_le (x : (family S f).Line X) (h : (S.surf.map f).Approaches X α) (n : Q.IsNear s U θ) (l : ∀ i, 2 * (3 * ![s.1, s.2] i) ≤ d i)
    (Λ0 : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ z in Near.fine, ∃ W, Q.Typed s W U z.2.1 z.2.2 z.1 ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ t, Member.total t ≤ δ →
      ∀ᶠ n in hyperfilter ℕ, (S.surf.map f).V.hull (X n * (W * sysOver S f (S.prod t))) d Λ ≤ area α θ d + ε := by
  obtain ⟨δ, δ0, H⟩ := exists_hull_le (θ := θ) x h (fun i => (l i).trans_lt' (by fin_cases i <;> simp [s0])) l Λ0 e
  obtain ⟨η, η0, even⟩ := exists_even (Q := Q) s0 u δ0
  have := n.fine
  simp only [Near.fine, eventually_curry_iff] at this ⊢
  filter_upwards [this, n.eventually_dist_le s0 u (half_pos δ0), (n.compl s0 u).eventually_dist_le s0 u.compl δ0, Ioc_mem_nhdsGT η0] with e a b c o
  filter_upwards [a, b, c, even, eventually_ge_atTop 0] with A a b c even A0
  filter_upwards [a, b, c, even] with p ⟨W, W', w, w', _⟩ b c even
  refine ⟨W, w, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT η0, Ioc_mem_nhdsGT (div_pos δ0 four_pos)] with γ g g' t small
  refine H _ W' ⟨w.fixed.mul (fixed_prod S f t), w'.fixed, even _ _ _ (w.mono s0 A0 o.2) (w'.mono s0 A0 o.2) (small.trans g.2), ?_, fun i => ?_⟩
  · have k (i) : ((S.surf.map f).cls (sysOver S f (S.prod t))).1 i ≤ δ / 4 := (degrees_prod_le S f t i).trans (by grw [Member.degree_le_total, small, g'.2])
    grw [Surf.cls_mul w.fixed (fixed_prod S f t), dist_triangle _ ((S.surf.map f).cls W), b W w, dist_self_add_left, (Surf.nef_cls _).norm_le, k, k]; linarith
  · have := (le_abs_self _).trans ((dist_le_pi_dist _ _ i).trans ((le_max_left ..).trans (c W' w')))
    refine (sub_le_iff_le_add'.1 this).trans_eq ?_
    fin_cases i <;> simp

end RankTwoForms.Same.Twist.Volume
