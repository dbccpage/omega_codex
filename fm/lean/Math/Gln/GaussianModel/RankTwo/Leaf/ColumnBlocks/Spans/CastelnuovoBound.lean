import Gln.GaussianModel.RankTwo.MainComponent.Main

namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {κ : I → ℝ} {N V : Fam K P I}
  {S : I → Set Site} {E : I → K.Sub Unit} {Y : I → K.Mod Unit} {m : Level} {a b d n x y θ : ℝ}

theorem IsFrame.dim_le_of_determined (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (g : 𝓢.Has 𝒰 N Y 0 0) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u : ∀ Λ, 0 < m Λ → 𝓢.grids.swap.Determined 𝒰 N Y (m Λ) x ∧ m Λ + b - 0 ≤ y) : 𝓢.dim 𝒰 κ N Y m 0 ≤ x * y * 𝓢.share 𝒰 N Y m := by
  have n := h.flat
  obtain ⟨p, s, h⟩ := h
  obtain ⟨S, cS, o, l⟩ := N.exists_on Y
  refine (dim_le_of_latticeBound (S := S) n.scaled g.le (fun δ => (1 + δ) * ((1 + δ) ^ 3 * (y + δ)) * (x * 𝓢.share 𝒰 N Y m + δ)) fun δ q => ?_).trans_eq (by ring)
  set ε := δ ^ 2 / (3 + 2 * δ)
  obtain ⟨η, _, h₁, h₂, h₃⟩ := ((eventually_le_nhds q).and ((eventually_le_nhds (show 0 < ε by positivity)).and
    (eventually_le_nhds (show 0 < δ * ε by positivity)))).exists_gt
  obtain ⟨A, pA, hA, H⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (a / δ)).and <|
    (tendsto_atTop_add_const_left _ a tendsto_id).eventually (s.latticeBound_of_large_first_degree hm ‹0 < η›)).exists
  obtain ⟨X, v, h'⟩ := s.block h pA
  obtain ⟨V, T, cT, d, o', -, rfl⟩ := Fam.exists_fresh X cS
  rw [← o.familySample_mul (o'.mono d)] at h'
  have n' := s.flat h'
  have hb : ∀ᶠ C in 𝓢.grids.swap.filter, ∀ ω r c, 𝓢.plane (C.pt ω r c) = 𝓢.base ω := eventually_map.2 (𝓢.plane_pt.mono fun _ h ω r c => h ω c r)
  refine latticeBound_of_interpolating_cuts hb n.scaled v.toEven v.plain.swap o o' cS cT d l g.le pA (by positivity) q
    (rowLen_le_share hb n.toEven g.le hx (fun Λ z => ⟨_, le_rfl, (u Λ z).1⟩) (by linarith)) fun Z j z => ?_
  have g' := (g.of_le n.toEven j).mul_lat v.toEven o (o'.mono d) z
  refine (H h' ((o.mono le_sup_left).mul (o'.mono le_sup_right)) (fun i => (cS i).union (cT i)) (fun i => Class.inf _ (Lies.inl (z i)) (Lies.inr (o'.lies i))) g'.le
    (rowLen_le_share 𝓢.plane_pt n'.toEven g'.le hy (fun Λ z => ⟨_, (u Λ z).2, Rows.rows n'.toRect g' le_rfl z.le⟩) (lt_add_of_pos_right _ ‹0 < η›))).mono n'.scaled ?_ h₂
  have s := n.share_nonneg (𝒰 := 𝒰) (j.trans g.le) m
  have := n.fst_pos
  rw [← Pi.inf_def, v.share_mul o (o'.mono d) z (j.trans g.le), id]
  calc _ ≤ (1 + δ) * ((1 + δ) * (A * δ + A)) * ((y + δ) * (𝓢.share 𝒰 N Z m + ε)) := by
        gcongr (1 + ?_) * ((1 + ?_) * (?_ + _)) * ?_
        exacts [(div_le_iff₀ q).1 hA, by linarith [mul_nonneg q.le s, show 0 ≤ y * ε by positivity]]
    _ = _ := by ring

theorem Pencil.determined (h : 𝓢.Pencil 𝒰 N V E d) (e : 𝓢.Even N.familySample) (r : 𝓢.Rect 𝒰 (N * V).familySample a b) (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ)
    (s : 𝓢.Spans 𝒰 V Sᶜ E n) (l : Y ≤ (N.times E).lat) (y : 𝓢.Has 𝒰 (N * V) Y θ 0) (p : 0 ≤ θ) :
    𝓢.grids.swap.Determined 𝒰 (N.times E) Y θ (θ + d) := fun ε q => by
  have ⟨n0, rank⟩ := s.rank e o v
  have := r.fst_nonneg
  have hb : ∀ᶠ C in 𝓢.grids.swap.filter, ∀ ω r c, 𝓢.plane (C.pt ω r c) = 𝓢.base ω := eventually_map.2 (𝓢.plane_pt.mono fun _ h ω r c => h ω c r)
  filter_upwards [rank, h θ p (ε / 3) (by positivity), Column.determined r p (ε * n / 3) (by positivity),
    (r.share_eq_zero_iff y.le).1 y.points (ε * n / 3 / (θ + a + 1)) (by positivity)] with i rank h det small
  filter_upwards [h, det, eventually_samples hb θ, eventually_columns 𝓢.grids.swap (d := θ + a + 1) (by positivity) one_pos,
    𝓢.grids.swap.eventually_lies (Y i), 𝓢.grids.swap.eventually_on ((N * V).ker i), 𝓢.grids.swap.van_times o s.on i]
    with C h det law ⟨u, light, heavy⟩ off off' same c t mass
  have j := (l i).trans (Fam.lat_le_ball _ i)
  have B {X : _ → K.Mod Unit} (x : ∀ ω, X ω ≤ ball 0) (A u) : Bdd fun ω => len (X ω) (C.van A ω {c} u θ) := (WithinEach.of_ball x fun _ => C.ball_le_van).bdd
  have key (ω) : len (Y i ⊓ C.van ((N.times E).ker i) ω {c} t θ) (C.van ((N.times E).ker i) ω {c} univ θ) ≤
      len (Y i) (C.van ((N * V).ker i) ω {c} u θ) + len ((N * V).lat i ⊓ C.van ((N * V).ker i) ω {c} u θ) (C.van ((N * V).ker i) ω {c} univ θ) +
        len ((N.times E).lat i ⊓ C.van ((N * V).ker i) ω {c} univ θ ⊓ C.van (N.ker i) ω {c} t θ) (C.van (N.ker i) ω {c} univ θ) := by
    have k : Y i ≤ sub (E i) := (l i).trans (lat_le_sub_iff.2 inf_le_right)
    have e (t) {X} (x : X ≤ Y i) : X ⊓ C.van ((N.times E).ker i) ω {c} t θ = X ⊓ C.van (N.ker i) ω {c} t θ := by
      rw [← inf_of_le_left (x.trans k), inf_assoc, (same ..).2, inf_assoc]
    have w (A u) : ball 0 ≲ C.van A ω {c} u θ := C.within_van
    have := w (N.ker i) univ; have := w ((N * V).ker i) univ; have := w ((N * V).ker i) u
    have := (N * V).lat_le_ball i; have := (N.times E).lat_le_ball i
    rw [len_congr_right (e _ inf_le_left), e _ le_rfl]
    refine (len_mono_right _ (inf_le_right (a := C.van ((N * V).ker i) ω {c} u θ ⊓ C.van ((N * V).ker i) ω {c} univ θ))).trans ?_
    rw [len_inf_eq (Y i ⊓ C.van (N.ker i) ω {c} t θ) _ _ ?_, len_inf_eq (Y i ⊓ C.van (N.ker i) ω {c} t θ) _ _ ?_]
    rotate_left; within; within
    refine add_le_add_three (len_mono_left inf_le_left _) (len_mono_left ?_ _) (len_mono_left ?_ _)
    all_goals have h := l i; have k := y.le i; clear * - h k; order
  replace key := 𝓢.grids.swap.mean.mono key (B (fun _ => inf_le_of_left_le j) ..) <| ((B (fun _ => j) ..).add
    (B (fun _ => inf_le_of_left_le (Fam.lat_le_ball ..)) ..)).add (B (fun _ => inf_le_of_left_le (inf_le_of_left_le (Fam.lat_le_ball ..))) ..)
  replace h := h c t mass
  replace det := det c u (by linarith)
  have := C.pos; have := C.γ.pos; have := r.rank_pos i
  have few : C.γ.ε / C.μ * (𝓢.grids.swap.mean fun ω => len (Y i) (C.van ((N * V).ker i) ω {c} u θ)) ≤ ε * n / 3 * 𝓢.w ((N * V).familySample i).rank := calc
    _ ≤ C.γ.mass u * (ε * n / 3 / (θ + a + 1) * 𝓢.w ((N * V).familySample i).rank) := by
      refine (mul_le_mul_of_nonneg_left (law.mean_le off' off (y.le i) c u) (by positivity)).trans ?_
      grw [small]; apply le_of_eq; rw [Axis.mass]; field_simp
    _ ≤ _ := by grw [light]; apply le_of_eq; field_simp
  simp only [Grid.len, Weight.const_mul, Weight.map_add, rank_times s.pos o s.on] at h det key ⊢
  linear_combination C.γ.ε / C.μ * key + h + det + few - 2 * ε / 3 * rank

end RankTwoForms.Component.Surface
