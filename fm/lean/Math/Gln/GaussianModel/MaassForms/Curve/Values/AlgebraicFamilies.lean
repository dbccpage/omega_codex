import Gln.GaussianModel.MaassForms.Curve.Values.GeneralPointSets

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable [IsRich Ω] (v : C.Var) {l : Filter P} {A : P → Ω.Sub ι} {R : Set Site} {r h : ℝ}

theorem near_family (le : l ≤ far G P) (c : R.Countable) (a : ∀ᶠ y in l, On R (A y) ∧ rk (A y) = r) (p : 0 < ε) (m : T ∈ v.frames) (w : 1 ≤ T.width)
    (d : Disjoint T.sites R) (k : v.const S) (s : S ≤ (T.K 0).pow ι) (big : (T.width + 1) * (r - ε) ≤ rk S / T.unit)
    (f : ∃ᶠ β in thin G, ∀ᶠ y in l, T.jets (β.about y) S (A y) ≤ ε * β.mass) : ∃ V, v.field V ∧ ∀ᶠ y in l, dist (val v y V) (A y) ≤ 5 * ε := by
  obtain ⟨β, f, lo, hi⟩ := (f.and_eventually (thin_Ioo one_pos)).exists
  obtain ⟨R', c', o⟩ := exists_on S
  obtain ⟨E, c, div, e, free, i, n⟩ := exists_cancel_K m lo (hi.le.trans w) (β.about v.pt) (c.union c')
  replace o : On c.newᶜ S := by sites
  have u := T.unit_pos
  have K := v.field.pow (κ := ι) (v.field_K m β)
  have z := v.field.sup (v.const_le k) K
  have mem := Cancel.In.down (i.mono v.const_le) v.field.bot z
  have rank := rk_le_of_far s (zero_le_one.trans w) lo (rk_nonneg (c.down (S ⊔ (T.K (β.about v.pt)).pow ι))) <| .of_forall fun y => by
    rw [rk_value c free (by simpa) s o, β.mass_about, mul_div_cancel₀ _ (by positivity)]
    simpa [mark_bot] using (isVal v y).excess_mark_le_mark m (Class.bot _) k β
  replace rank : r - ε ≤ rk (c.down (S ⊔ (T.K (β.about v.pt)).pow ι)) := le_of_mul_le_mul_left (big.trans (by
    rw [div_le_iff₀' u, ← mul_assoc]; exact rank.trans (by gcongr; simp))) (by positivity)
  refine ⟨_, mem, ?_⟩
  filter_upwards [a, f, le (β.eventually_disjoint E),
    le (((becomeGeneric v).sup (.self (v.const_le k)) (.self K)).tendsto.eventually_le_const (mul_pos p c.pos))] with y ⟨x, eq⟩ f free near
  simp only [(isVal v y).1.eq k, (val v y).map_pow (v.field_K m β), (isVal v y).2 T m] at near
  have t := (c.excess_down_le (PPoint.on _ z (by sites [T.on_K (β.about v.pt)])) (by sites [T.on_K (β.about y)])).trans
    ((div_le_iff₀ c.pos).2 ((excess_le_dist₂ ..).trans near))
  grw [dist_eq_two_mul_excess, (val v y).rk_eq mem, down_le (isVal v y).1 i z, excess_triangle₄ _ (c.down (S ⊔ (T.K (β.about y)).pow ι)), t,
    excess_down_eq_div₂ c free.symm (by simpa) s o (by sites), β.mass_about, jets_le.1 f, mul_div_cancel_left₀ _ (by positivity)]
  linarith

theorem exists_limit [l.NeBot] (le : l ≤ far G P) (h : ∀ ε > 0, ∃ V, v.field V ∧ ∀ᶠ y in l, dist (val v y V) (A y) ≤ ε) :
    ∃ B, v.field B ∧ Tendsto (fun y => dist (val v y B) (A y)) l (𝓝 0) := by
  choose V m near using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨B, t, d⟩ := exists_tendsto_of_dist_le_add (X := V) z fun i j => le_of_tendsto ((tendsto_dist v (m i) (m j)).mono_left le) <|
    ((near i).and (near j)).mono fun _ h => (dist_triangle_right ..).trans (add_le_add h.1 h.2)
  have b := v.field.closed.of_tendsto t (.of_forall m)
  refine ⟨B, b, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨n, k⟩ := (z.eventually_lt_const (half_pos p)).exists
  filter_upwards [near n] with y h
  grw [Real.dist_0_eq_abs, abs_dist, dist_triangle_left _ _ (val v y (V n)), (val v y).dist_le (m n) b, d n]; linarith

theorem exists_of_family [l.NeBot] (le : l ≤ far G P) (c : R.Countable) (a : ∀ᶠ y in l, On R (A y) ∧ rk (A y) = r)
    (s : ∃ᶠ w in atTop, ∀ η > 0, ∃ T ∈ v.frames, ∃ S, T.width = w ∧ Disjoint T.sites R ∧ v.const S ∧ S ≤ (T.K 0).pow ι ∧
      w * r - h - η ≤ rk S / T.unit ∧ ∃ᶠ β in thin G, ∀ᶠ y in l, T.jets (β.about y) S (A y) ≤ η * β.mass) :
    ∃ B, v.Subbundle₃ B ∧ v.ht B ≤ h ∧ On R B ∧ Tendsto (fun y => dist (val v y B) (A y)) l (𝓝 0) := by
  obtain ⟨B, b, t⟩ := exists_limit v (A := A) le fun ε p => by
    have q : 0 < ε / 5 := by positivity
    obtain ⟨w, s, lo, hi⟩ := (s.and_eventually ((eventually_ge_atTop 1).and (eventually_ge_atTop ((r + h) / (ε / 5))))).exists
    obtain ⟨T, m, S, rfl, d, k, s, big, f⟩ := s _ q
    simpa [mul_div_cancel₀] using near_family v le c a q m lo d k s (by linarith [(div_le_iff₀ q).1 hi]) f
  have g : BecomeGeneric l (val v) := fun _ _ _ _ a b => (becomeGeneric v a b).mono_left le
  have n : NearValues l (val v) B A := ⟨b, t⟩
  have o : On R B := (on_iff c).2 fun p f => dist_eq_zero.1 <| tendsto_nhds_unique_of_eventuallyEq
    (g.tendsto_dist (Y := fun y => perm p (A y)) ⟨v.field.perm_mem p b, by simpa only [PPoint.map_perm _ p b, Emb.dist_eq]⟩ n) tendsto_const_nhds
      (a.mono fun y h => dist_eq_zero.2 (On.fixed h.1 f))
  obtain rfl : rk B = r := tendsto_nhds_unique_of_eventuallyEq n.tendsto_rk tendsto_const_nhds (a.mono fun _ => And.right)
  refine ⟨B, and_assoc.1 ⟨v.ht_le b (s.mono fun w s => le_of_forall_pos_le_add fun ε p => ?_), o, t⟩⟩
  obtain ⟨η, q, count⟩ := rk_le_of_follows v b w (half_pos p)
  obtain ⟨T, m, S, e, d, k, s, big, f⟩ := s _ (lt_min (half_pos p) (half_pos q))
  have dom : v.dom T B := ⟨b, On.compl o d⟩
  have := count T m e dom.2 S s <| f.mono fun β f y _ => ((isVal v y).excess_mark_le_mark m dom k β).trans <| excess_mark_pt_le_of_far_points v m dom k <|
    Frequently.filter_mono (Eventually.frequently (by
      filter_upwards [a, f, t.eventually_le_const (half_pos q)] with y a f t
      have := T.unit_pos; have := β.mass_nonneg
      grw [excess_mark_le (On.compl a.1 d) (PPoint.on _ b dom.2), jets_le.1 f, β.mass_about, excess_le_dist₂, dist_comm, t, min_le_right]; linarith)) le
  linarith [(div_le_iff₀' T.unit_pos).2 this, min_le_left (ε / 2) (η / 2)]

end Maass.Values
