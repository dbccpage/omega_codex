import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ε : ℝ}

open Hodge.Fixed in
theorem Hodge.Polarised.exists_covers_maps (V : Polarised Ω) (e : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ σ : PartialFieldEmb V.field Ω,
    (∀ K : Ω.Sub Unit, V.const K → V.const (σ K)) → ∀ X, ∀ w > 0, V.Narrow X w δ →
      ∃ G, V.Width G (C * w) ∧ Sys.Covers V.const ε (G.map σ.toPPoint) (X.map σ.toPPoint) := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 26 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, c⟩ := V.pad_width
  refine ⟨θ ^ 4, by positivity, max C 1 / θ ^ 6, by positivity, fun σ into X w w0 ⟨x, Z, z, cov⟩ => ?_⟩
  obtain ⟨η, n, rfl⟩ : ∃ η > 0, η * θ ^ 6 = w := ⟨w / θ ^ 6, by positivity, by field_simp⟩
  have := V.pads_neBot n
  obtain ⟨_, b⟩ := (V.bound (σ := θ ^ 4) (Λ := η ^ 2 / θ ^ 2) 0 z n n (by positivity) (pow_le_one₀ t0.le t1) (by positivity)).exists
  obtain ⟨⟨G, κ⟩, b, f, g, k⟩ := (b.and ((V.full (δ := η ^ 2 * θ ^ 2) n (by positivity)).and (c η n))).exists
  dsimp only at b f g k
  refine ⟨G, V.width_mono g (by field_simp; exact le_max_left ..), fun M m Λ l => ?_⟩
  replace g := V.width_over g
  have t2 : θ ^ 2 ≤ θ := by nlinarith
  have t4 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one t0.le t1 (by simp)
  obtain ⟨v, v0, f, b⟩ : ∃ v > 0, v * (1 - θ ^ 2) ≤ G.hull V.const v ∧ (G * X).hull V.const (v / θ ^ 2) ≤ v * (1 + 5 * θ ^ 2) := by
    refine ⟨κ * η ^ 2, by positivity, by linarith, ?_⟩
    rw [pow_zero, mul_one] at b
    grw [(cov.mul_left g).hull_le (by positivity), mul_div_assoc, b]
    simp only [Nat.cast_zero, zero_mul, add_zero]; field_simp; linarith
  obtain ⟨s, c, -, h, k⟩ := exists_share (t := 1 + θ) (L := v / θ ^ 2) σ V.le into V.polarised_const_rich V.polarised_const_rich g x (by positivity) (by positivity)
  obtain ⟨h₁, h₂⟩ := h v v0.le
  replace k := k M 0 Λ m le_rfl l
  have d : (G * X).hull V.const (v / θ ^ 2) / (v / θ ^ 2) ≤ 6 * θ ^ 2 := by grw [b]; field_simp; linarith
  grw [d] at k h₂
  have c1 : c ≤ 12 * θ * v := le_of_mul_le_mul_left (by linarith) t0
  have s1 : 1 - 13 * θ ≤ s := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left t2 v0.le]) v0
  have x1 := ((x.map (F' := ⊤) σ V.le into (by simp)).mul m).hull_le l
  have g1 := ((g.map (F' := ⊤) σ V.le into (by simp)).mul m).hull_le l
  have g0 := Sys.hull_nonneg (X := G.map σ.toPPoint * M) (k := V.const) l
  replace te := mul_le_mul_of_nonneg_left te l
  obtain s0 | s0 := le_total s 0
  · linarith [mul_le_mul_of_nonneg_left (s1.trans s0) l]
  simp only [mul_zero, Sys.hull_zero, sub_zero] at k
  grw [← Sys.hull_mono l (le_mul_of_one_le_left l (le_add_of_nonneg_right t0.le)), ← mul_le_mul_of_nonneg_right s1 (Sys.hull_nonneg l), t2] at k
  linarith [mul_le_mul_of_nonneg_left x1 t0.le, mul_le_mul_of_nonneg_left g1 t0.le, mul_le_mul_of_nonneg_left t2 l]

namespace Surface.Var

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {X Y : Sys Ω} {K : Set G}

variable (v) in
def shifted (g : G) (X : Sys Ω) : Sys Ω := X.map (v.act g).toPPoint

section
variable (x : X.Over v.const v.field) (g : G)
include x

theorem over_shifted : (v.shifted g X).Over v.const v.field := x.map _ v.const_le (fun _ => (Map.act v g).const) fun _ => v.act.mem g

theorem shifted_mul (y : Y.Over v.const v.field) : v.shifted g (X * Y) = v.shifted g X * v.shifted g Y := Sys.map_mul _ v.const_le x y

theorem shifted_pow (m : ℕ) : v.shifted g (X ^ m) = v.shifted g X ^ m := Sys.map_pow _ v.const_le x m

theorem shifted_inv : v.shifted g (v.shifted g⁻¹ X) = X := by
  have ⟨n, a, _⟩ := x
  exact (Sys.map_sys _ (v.act.mem _ (v.const_le n)) (v.act.mem _ a)).trans
    (congr(sys $(v.act.apply_inv_apply g (v.const_le n)) $(v.act.apply_inv_apply g a)).trans X.sys_source)

theorem hull_shifted (Λ) : (v.shifted g X).hull v.const Λ = X.hull v.const Λ :=
  Sys.hull_map _ v.const_le (fun K => ⟨fun c => ⟨K, c, v.act_const g c⟩, fun ⟨_, c, e⟩ => e ▸ (Map.act v g).const c⟩) x Λ

theorem eventually_covers_shifted (e : 0 < ε) :
    ∀ᶠ g in 𝓝 1, Sys.Covers v.const ε (v.shifted g X) X ∧ Sys.Covers v.const ε X (v.shifted g X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  have near {B B'} (b : exc N B = exc N A) (b' : exc N B' = exc N A) (h : dist B B' ≤ ε * exc N A) :
      Sys.Covers v.const ε (sys N B') (sys N B) := fun M m Λ l => by
    have f := Sys.mul_le_add_inf (M := M) n m.source l B B'
    have o {B} (b : exc N B = exc N A) := ((Sys.over_sys (F := ⊤)).2 ⟨n, trivial, p.trans_eq b.symm⟩).mul m
    grw [inf_le_right, excess_le_dist₂, dist_comm B', (o b).raw_eq_rank_mul_hull, (o b').raw_eq_rank_mul_hull] at f
    · simp only [Sys.rank_mul, Sys.rank_sys, b, b'] at f
      exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (mul_nonneg l m.pos.le)]) (mul_pos p m.pos)
    all_goals exact m.pos.le
  filter_upwards [(((continuous_const (y := A)).dist (v.act.continuous a)).tendsto' 1 0
    (by simp [v.act.one_apply a])).eventually_le_const (mul_pos e p)] with g h
  have s : v.shifted g (sys N A) = sys N (v.act g A) := (Sys.map_sys _ (v.const_le n) a).trans congr(sys $(v.act_const g n) _)
  have r : exc N (v.act g A) = exc N A := by rw [← Sys.rank_sys, ← Sys.rank_sys, ← s]; exact Sys.rank_map _ v.const_le x
  exact s ▸ ⟨near rfl r h, near r rfl (dist_comm A _ ▸ h)⟩

end

theorem covers_shifted_pad (k : IsCompact K) : ∃ C ≥ 0, ∀ g ∈ K, ∀ T ψ, v.tower.Fits T ψ →
    ∀ ε > 0, ∃ Y, v.Width ⊥ Y (C * T.width) ∧ Sys.Covers v.const ε Y (v.shifted g (v.pad T ψ)) := by
  obtain ⟨C, n, h⟩ := v.exists_covers v.tower.small ((k.prod S.compact_nhd).image (f := fun p => p.1⁻¹ * p.2 * p.1) (by fun_prop))
  refine ⟨C, n, fun g i T ψ f => ?_⟩
  let τ := Scaling.inner g
  obtain ⟨T', m, w, u, e : ∀ ψ, v.shifted g (v.pad T ψ) = _⟩ := (Map.act v g).map_pad f.mem
  simp only [Scaling.inner_scale, one_mul, one_pow, mul_one] at w u
  rw [← w, e]
  refine h T' m _ (τ.app_zero ▸ τ.app_bijective.1.ne f.ne_zero) Level.bot_fixes ?_ ?_ ?_
  · exact (τ.tsupport_app ψ).le.trans (Set.image_subset_iff.2 fun u s => ⟨(g, u), ⟨i, f.fits.small s⟩, rfl⟩)
  · simpa [w] using f.fits.wide
  · rw [← e, shifted, Sys.rank_map _ v.const_le f.over, v.rank_pad f.fits, Scaling.area_app, u]; simp

variable [IsRich Ω] [v.Pointed]

theorem narrow_shifted_of_width (k : IsCompact K) :
    ∃ C, ∀ g ∈ K, ∀ X w, v.Width ⊥ X w → ∀ ε > 0, v.variety.Narrow (v.shifted g X) (C * w) ε := by
  obtain ⟨C, n, h⟩ := v.covers_shifted_pad k
  refine ⟨C, ?_⟩
  rintro g m _ w ⟨ι, _, L, α, x, le, rfl⟩ ε e
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Fintype.card ι)
  have o (i) := v.over_pad (x.mem i) (x.fits i) (x.ne_zero i)
  have (t : Finset ι) : v.variety.Narrow (∏ i ∈ t, v.shifted g (v.pad (L i) (α i))) (C * ∑ i ∈ t, (L i).width) (∑ _ ∈ t, δ) := by
    induction t using Finset.cons_induction with
    | empty => exact .one (by simp) le_rfl
    | cons i t _ ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, mul_add]
      exact .mul ⟨over_shifted (o i) g, h g m _ _ ⟨x.mem i, x.fits i, x.fixes i, x.ne_zero i⟩ δ d⟩ ih
  rw [shifted, Sys.map_prod _ v.const_le fun i _ => o i]
  refine (this _).mono (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => ?_).trans le) n) (by simpa using small.le)
  linarith [mul_nonneg S.bound_pos.le (α i).peak_nonneg]

theorem narrow_shifted (k : IsCompact K) (e : 0 < ε) :
    ∃ δ > 0, ∃ C, ∀ g ∈ K, ∀ X, ∀ w > 0, v.variety.Narrow X w δ → v.variety.Narrow (v.shifted g X) (C * w) ε := by
  obtain ⟨δ, d, C, -, h⟩ := v.variety.exists_covers_maps (half_pos e)
  obtain ⟨D, b⟩ := v.narrow_shifted_of_width k
  refine ⟨δ, d, D * C, fun g m X w p x => ?_⟩
  obtain ⟨Y, y, c⟩ := h (v.act g) (fun _ => (Map.act v g).const) X w p x
  exact ((b g m Y _ y _ (half_pos e)).covers c (over_shifted x.1 g)).mono (mul_assoc ..).ge (add_halves ε).le

theorem tendsto_shifted_pads (g : G) (η) : Tendsto (Prod.map (v.shifted g) id) (v.variety.pads η) (v.variety.pads η) := fun Q q =>
  v.tower.eventually_pads.2 fun T m w => by
    obtain ⟨T', m', w', -, e : ∀ ψ, v.shifted g (v.pad T ψ) = _⟩ := (Map.act v g).map_pad m
    have b : (⊥ : Level G).comap (Scaling.inner g).aut = ⊥ := SetLike.ext fun u => map_eq_one_iff _ (Scaling.inner g).aut.injective
    filter_upwards [(b ▸ (Scaling.inner g).tendsto_app ⊥).eventually (v.tower.eventually_pads.1 q T' m' (by simp [w', w]))] with α h
    simpa [e] using! h

theorem limsup_shifted (x : X.Over v.const v.field) (g : G) (η) (a b : ℝ → ℝ) :
    limsup (fun p => (p.1 * v.shifted g X).hull v.const (a p.2) / b p.2) (v.variety.pads η) =
      limsup (fun p => (p.1 * X).hull v.const (a p.2) / b p.2) (v.variety.pads η) := by
  have key {X c} (x : X.Over v.const v.field) (g : G) (h : ∀ᶠ p in v.variety.pads η, (p.1 * v.shifted g X).hull v.const (a p.2) / b p.2 ≤ c) :
      ∀ᶠ p in v.variety.pads η, (p.1 * X).hull v.const (a p.2) / b p.2 ≤ c := by
    have o : ∀ᶠ p in v.variety.pads η, p.1.Over v.const v.field :=
      v.tower.eventually_pads.2 fun _ m _ => (v.tower.thin_fits m).mono fun _ f => f.over
    filter_upwards [(tendsto_shifted_pads g η).eventually h, o] with p h o
    rwa [← hull_shifted (o.mul x) g, shifted_mul o g x]
  exact congrArg sInf (Set.ext fun c => ⟨key x g, fun h => key (over_shifted x g) g⁻¹ (by
    rwa [show v.shifted g⁻¹ (v.shifted g X) = X by simpa using shifted_inv x g⁻¹])⟩)

end Surface.Var
end SteinbergRankThree
