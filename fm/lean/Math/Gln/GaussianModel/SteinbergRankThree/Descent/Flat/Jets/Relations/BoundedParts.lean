import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.ApproximateRelations
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.KernelApproximation
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Filter Topology

variable {G : HaarGroup}

namespace Surface.Var

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T T' : Frame Ω G P} {ψ χ γ : Profile G} {N B Z Q : Ω.Sub Unit} {φ : Ω.Map Unit Unit} {W : Sys Ω} {ε δ w p c : ℝ}

theorem range_of_near_mark (σ : PartialFieldEmb v.field Ω') {Z : Ω'.Sub Unit} (h : ∀ ε > 0, ∃ T ∈ v.frames, ∃ γ X, γ ≠ 0 ∧ S.Fits T γ ∧ On T.sitesᶜ Z ∧ v.field X ∧
    dist (σ X ⊔ σ (T.K v.pt γ)) ((σ (T.K v.pt γ) ⊔ Z) ⊓ σ T.space) ≤ ε * exc (σ T.space) (σ (T.K v.pt γ))) : σ.range Z := by
  refine σ.range.closed.of_dist fun ε p => ?_
  obtain ⟨T, m, γ, X, z, f, o, x, h⟩ := h _ (half_pos p)
  obtain ⟨R, r, oZ, oX⟩ := Sys.exists_sites Z (σ X)
  have k := v.field_K m γ; have s := v.const_le (v.const_space m)
  obtain ⟨c, i, d⟩ := v.rich.exists_cancel (v.field_le_overfield_const k) (v.const_space m) ((T.K_le ..).lt_of_not_ge fun n =>
    (mul_pos T.unit_pos (Divisor.area_pos.2 z)).ne' ((S.exc_K f _).symm.trans (excess_eq_zero₂.2 n))) T.countable (T.on_K ..) T.on_space r
  replace i := i.mono v.const_le
  obtain ⟨c', new, e⟩ : ∃ c' : Cancel T.sites (σ (T.K v.pt γ)) (σ T.space), c'.new = c.new ∧ c'.down (σ X) = σ (c.down X) :=
    ⟨c.transport σ.toPHom 1 i k s (fun x o => by simpa using Jets.on_emb σ x o) (by simp) rfl rfl, by simp,
      c.transport_down _ _ _ _ _ _ _ _ _ x⟩
  rw [← new] at d
  replace oZ := On.compl oZ d
  refine ⟨_, σ.range_self (i.down k x), ?_⟩
  have u := c'.off_new c'.on_bot
  have l := c'.dist_down_le (Class.sup _ (On.compl oX d) u) (Class.inf _ (Class.sup _ u oZ) (c'.off_new c'.on_top))
  have a := c'.down_sup_kernel (κ := Unit); have b := c'.down_inf_source (κ := Unit)
  rw [Lin.Sub.pow_unit] at a b
  have := c'.pos
  grw [h, b, sup_comm _ Z, a, a, e, c'.down_off (Set.compl_union .. ▸ On.inter o oZ), dist_comm, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 c'.le,
    mul_div_cancel_right₀ _ c'.pos.ne'] at l
  linarith

theorem exists_near_mark (m : T ∈ v.frames) (m' : T' ∈ v.frames) (e : S.Fits T ψ) (f : S.Fits T χ) (f' : S.Fits T' χ) (g : S.Fits T' γ)
    (small : tsupport γ.star ⊆ S.nhd) (i : InGraphs χ ψ γ) (z : ψ ≠ 0 ∧ χ ≠ 0 ∧ γ ≠ 0) (n : v.const N) (o : On T.sitesᶜ N) (b : v.dom T B)
    (x : v.Width ⊥ W w) (cover : Sys.Covers v.const δ W (sys N B)) (pos : 0 < exc N B) (q : v.const Q) (k : v.const φ.graph) (indep : Indep Z Q)
    (le : φ.image Q ≤ N ⊓ T.space) (eq : Z ⊓ Q = φ.preimage (v.jets T ψ B) ⊓ Q) (large : exc N B ≤ c * rk Q)
    (off : On T'.sitesᶜ φ.graph) (off' : ∀ j, On T'.sitesᶜ (![Z, N ⊓ T.space, v.jets T ψ B, Q] j)) (ε0 : 0 ≤ ε) (hp : S.bound * γ.peak = p)
    (lo : (2 - ε) * (T'.width + 2 * p) ^ 2 ≤ (T'.width - p) ^ 2 + T'.width ^ 2)
    (hi : χ.area * ((T.width + (T'.width + 2 * S.bound * χ.peak + w)) ^ 2 / (T'.width + 2 * p) ^ 2 + δ * (2 * ψ.area / γ.area)) ≤ (1 + ε) * ψ.area) :
    ∃ X, v.const X ∧ dist (X ⊔ T'.K v.pt γ) ((T'.K v.pt γ ⊔ Z) ⊓ T'.space) ≤ (2 * c + 1) * ε * exc T'.space (T'.K v.pt γ) := by
  have := Divisor.area_pos.2 z.1; have := Divisor.area_pos.2 z.2.2; have := T.unit_pos; have := T'.unit_pos; have := T'.width_pos
  have : 0 ≤ p := hp ▸ mul_nonneg S.bound_pos.le γ.peak_nonneg
  have : 0 < rk Q := (rk_nonneg Q).lt_of_ne' fun h => by rw [h] at large; linarith
  have M := Class.inf _ n (v.const_space m)
  have rank := v.excess_inf_space_jets₂ m e b n o
  rw [Lin.Sub.pow_unit] at rank
  have a := v.le_hull_star (ι := Empty) (L := nofun) (α := nofun) (φ := nofun) (w := T'.width) (p := p) nofun nofun m' (by simpa using T'.width_pos.le)
    (by simp) (by simpa) (hp ▸ g.wide) g z.2.2 nofun small nofun nofun
  simp only [Stars.jets, Fintype.prod_empty, mul_one, Sys.hull_eq_div, v.rank_pad g] at a
  rw [pad, Sys.raw_sys_eq_unnormalisedHull] at a
  have full : (1 - ε) * (T'.width + 2 * p) ^ 2 * T'.unit ≤ rawHull v.const ((T'.width + 2 * p) ^ 2 / γ.area) T'.space (T'.K v.pt γ) := by
    linear_combination (norm := (apply le_of_eq; field)) T'.unit * (a + lo)
  have l : 0 ≤ 2 * ((T'.width + 2 * p) ^ 2 / γ.area) := by positivity
  have few := v.hull_jets_le m m' e f f' i n o b l x cover pos g z.2.1
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad g, Sys.rank_sys, rank, pad,
    sys_mul T'.on_space (T'.on_K ..) (by exact off' 1) (by exact off' 2), Sys.raw_sys_eq_unnormalisedHull] at few
  have part := Descent.Relations.part_le (v.const_space m') T'.on_space (T'.on_K ..) (by exact off' 0) l
    (full.trans (unnormalisedHull_mono (by positivity) (by linarith only [l]) le_rfl le_rfl)) v.rich M q k (off' 1) (by exact off' 2) (off' 3) off indep le eq
  obtain ⟨X, x, fill⟩ := Descent.Relations.exists_fill (Z := Z) (v.const_space m') T'.on_space (T'.on_K ..) (off' 0) (by positivity) full (T'.K_le ..)
  have one : T.unit * ψ.area ≤ 1 := S.exc_K e v.pt ▸ (excess_le_rk₂ ..).trans (rk_le_one _)
  refine ⟨X, x, ?_⟩
  rw [S.exc_K g] at fill ⊢
  rw [rank] at part
  linear_combination (norm := (apply le_of_eq; field))
    γ.area / (T'.width + 2 * p) ^ 2 * (fill + (part + T'.unit * T.unit * exc N B * few) / rk Q) +
      γ.area * T'.unit / rk Q * (T.unit * exc N B * hi + 2 * ε * (exc N B * one + large))

end Surface.Var

namespace Descent.Base.Twist

variable {A : Base G} {F : A.Over} {𝓕 : Family F.V} (t : Twist F 𝓕) {T : Frame A.Ω G A.P} (m : T ∈ A.v.frames)
include m

theorem term_width (n) : (F.ground.frame (t.frame n T)).width = 𝓕.unit n * T.width :=
  ((F.ground.width_eq (t.mem n m)).trans (one_mul _)).trans (t.width_eq n m)

theorem term_sites (n) : (F.ground.frame (t.frame n T)).sites = T.sites := (F.ground.sites_eq (t.mem n m)).trans (t.sites_eq n m)

theorem term_fits {ψ} (f : A.S.Fits T ψ) (n) : F.S.Fits (F.ground.frame (t.frame n T)) (𝓕.unit n • ψ) :=
  ⟨F.v.subset (F.ground.mem (t.mem n m)), F.nhd_eq ▸ (Divisor.tsupport_smul_subset ..).trans f.small, by
    simpa [F.bound_eq, t.term_width m, (𝓕.unit_pos n).le, 𝓕.unit_pos n, mul_left_comm A.S.bound] using f.wide⟩

theorem thin_range_jets {N B : ℕ → F.Ω.Sub Unit} (b : ∀ n, F.v.const (N n) ∧ F.v.field (B n)) (o : ∀ n, On T.sitesᶜ (N n) ∧ On T.sitesᶜ (B n))
    (r : 𝓕.Rational fun n => sys (N n) (B n)) : ∀ᶠ ψ : Profile G in thin G, letI L n := F.ground.frame (t.frame n T)
    ∀ (Q Z : ℕ → F.Ω.Sub Unit) (φ : ℕ → F.Ω.Map Unit Unit) (c : ℝ), (∀ᶠ n in 𝓕.𝒰, F.v.const (Q n) ∧ F.v.const (φ n).graph ∧ F.v.field (Z n) ∧
      Indep (Z n) (Q n) ∧ (φ n).image (Q n) ≤ N n ⊓ (L n).space ∧ Z n ⊓ Q n = (φ n).preimage (F.v.jets (L n) (𝓕.unit n • ψ) (B n)) ⊓ Q n ∧
        exc (N n) (B n) ≤ c * rk (Q n)) → t.terms.range (ulim 𝓕.𝒰 Z) := by
  have b0 := A.S.bound_pos
  have star : ∀ᶠ ψ : Profile G in thin G, tsupport ψ.star ⊆ interior A.S.nhd :=
    Level.thin_bot.ge ((Level.tendsto_star ⊥).eventually (Level.thin_bot.le (thin_support (interior_mem_nhds.2 A.S.nhd_mem))))
  filter_upwards [thin_ne_zero, A.S.thin_fits (A.v.subset m), star, tendsto_peak_thin.eventually_lt_const (div_pos T.width_pos b0)]
    with ψ z f small peak Q Z φ c h
  refine t.lim.v.range_of_near_mark _ fun η p => ?_
  obtain ⟨ε, e, le⟩ := exists_pos_mul_lt p (2 * c + 1)
  have aψ := Divisor.area_pos.2 z
  obtain ⟨χ, i, small, peak, area⟩ := ψ.star.exists_outside (subset_interior_iff_mem_nhdsSet.1 small) (lt_min (sub_pos.2 peak) (half_pos (mul_pos e aψ)))
  grw [min_le_left, ψ.peak_star, add_sub_cancel, le_div_iff₀' b0] at peak
  grw [min_le_right, ψ.area_star] at area
  have aχ := aψ.trans_le (ψ.area_star ▸ Divisor.area_mono i.le)
  obtain ⟨γ, z, g, i, star⟩ := (thin_ne_zero.and ((A.S.thin_fits (A.v.subset m)).and (i.star.inGraphs.and star))).exists
  have aγ := Divisor.area_pos.2 z
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos (mul_pos e aψ)) (χ.area * (2 * ψ.area / γ.area))
  obtain ⟨C, narrow⟩ := r.exists_narrow d
  have lim (a : ℝ) : Tendsto (fun w => ((w + a) / (w + 2 * (A.S.bound * γ.peak))) ^ 2) atTop (𝓝 1) := by
    have l := tendsto_atTop_add_const_right atTop (2 * (A.S.bound * γ.peak)) tendsto_id
    refine Tendsto.congr' ((l.eventually_gt_atTop 0).mono fun w p => ?_) (by simpa using ((l.const_div_atTop (a - 2 * (A.S.bound * γ.peak))).const_add 1).pow 2)
    rw [id] at p; simp only [one_add_div p.ne', add_add_sub_cancel]
  obtain ⟨w, wide, lo, hi⟩ := ((eventually_ge_atTop T.width).and <|
    (((lim (-(A.S.bound * γ.peak))).add (lim 0)).eventually_const_le (u := 2 - ε) (by linarith)).and <|
    (((lim (T.width + 2 * A.S.bound * χ.peak + C)).add_const (δ * (2 * ψ.area / γ.area))).const_mul χ.area).eventually_le_const
      (u := (1 + ε) * ψ.area) (by linarith)).exists
  obtain ⟨R, -, cR, off⟩ := On.exists_countable_family fun n => on_univ (φ n).graph
  obtain ⟨R', -, cR', off'⟩ := On.exists_countable_family fun (j : ℕ × Fin 4) => letI L := F.ground.frame (t.frame j.1 T)
    on_univ (![Z j.1, N j.1 ⊓ L.space, F.v.jets L (𝓕.unit j.1 • ψ) (B j.1), Q j.1] j.2)
  obtain ⟨T', m', rfl, d⟩ := A.v.exists_frame_off (cR.union cR') (T.width_pos.trans_le wide)
  rw [Set.disjoint_union_right] at d
  replace g := g.of_width_le (A.v.subset m') wide
  have k : A.S.Fits T χ := ⟨f.mem, small, peak⟩
  obtain ⟨X, near⟩ := Eventually.choice (l := 𝓕.𝒰) (r := fun n X => letI L := F.ground.frame (t.frame n T'); letI K := L.K F.v.pt (𝓕.unit n • γ)
      dist (F.const X ⊔ K) ((K ⊔ Z n) ⊓ L.space) ≤ η * exc L.space K) <| by
    filter_upwards [h, narrow] with n ⟨q, graph, _, indep, sub, eq, large⟩ ⟨ov, W, x, cover⟩
    have u := 𝓕.unit_pos n; have := T'.width_pos; have := γ.peak_nonneg
    obtain ⟨_, x, h⟩ := F.v.exists_near_mark (p := 𝓕.unit n * (A.S.bound * γ.peak)) (F.ground.mem (t.mem n m)) (F.ground.mem (t.mem n m'))
      (t.term_fits m f n) (t.term_fits m k n) (t.term_fits m' (k.of_width_le g.mem wide) n) (t.term_fits m' g n)
      (by grw [Divisor.tsupport_star_eq, Set.inv_subset, Divisor.tsupport_smul_subset, ← Set.inv_subset, ← Divisor.tsupport_star_eq, star, F.nhd_eq, interior_subset])
      (InGraphs.smul (by simpa using i) _) (by simp only [← Divisor.area_pos, Divisor.area_smul]; refine ⟨?_, ?_, ?_⟩ <;> positivity)
      (b n).1 (t.term_sites m n ▸ (o n).1) ⟨(b n).2, t.term_sites m n ▸ (o n).2⟩ x cover (Sys.over_sys.1 ov).2.2 q graph indep sub eq large
      (t.term_sites m' n ▸ On.compl (off n) d.1) (fun j => t.term_sites m' n ▸ On.compl (off' (n, j)) d.2) e.le (by simp [F.bound_eq, u.le]; ring)
      (by rw [t.term_width m']; linear_combination (norm := (apply le_of_eq; field)) (𝓕.unit n * (T'.width + 2 * (A.S.bound * γ.peak))) ^ 2 * lo)
      (by
        simp only [t.term_width, m, m', F.bound_eq, Divisor.area_smul, Divisor.peak_smul, max_eq_left u.le]
        linear_combination (norm := (apply le_of_eq; field)) 𝓕.unit n ^ 2 * hi)
    obtain ⟨X, -, rfl⟩ := F.const_eq.le x
    exact ⟨X, h.trans (mul_le_mul_of_nonneg_right le.le (exc_nonneg ..))⟩
  refine ⟨_, t.lim.ground.mem m', γ, t.lim.const (ulim 𝓕.𝒰 X), z,
    ⟨t.lim.v.subset (t.lim.ground.mem m'), t.lim.nhd_eq ▸ g.small, by rw [t.lim.bound_eq, t.lim.ground.width_eq m']; exact g.wide.trans (one_mul _).ge⟩,
    t.lim.ground.sites_eq m' ▸ on_ultralimit (.of_forall fun n => On.compl (off' (n, 0)) d.2),
    t.lim.v.const_le (t.lim.const_eq.ge (t.lim.const.range_self _)), ?_⟩
  have space := t.terms_K 0 m'
  simp only [show ∀ u : ℝ, u • (0 : Profile G) = 0 from fun _ => by ext; simp, Frame.K_zero] at space
  rw [t.terms_const, t.terms_K _ m', space, ← ultralimit_sup, ← ultralimit_sup, ← ultralimit_inf]
  exact le_of_tendsto_of_tendsto (tendsto_dist_ultralimit ..) ((tendsto_exc_ultralimit ..).const_mul η) near

end Descent.Base.Twist
end SteinbergRankThree
