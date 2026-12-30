import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.LegChange
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.GroundFieldLattices

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {M : Samp ℋ.K ℋ.Q.P} {Z : Sys Ω} {O : Sys (Fun E)} {y : Fin 2 → ℝ} {ξ ε κ c d : ℝ} {u : MainLog}

theorem scale_ratio_le (h : ‖u‖ ≤ c) (i) : (ratio u).scale i ≤ c.exp := by
  fin_cases i <;> simp [ratio, Real.exp_pos, (MainLog.bounds h).2, (norm_nonneg u).trans h]

theorem isLattice_leg (z : Z.Over S.const ⊤) : (ℋ.sample u).IsLattice ℋ.Q.w ((Fun.map (ℋ.emb u)).sysMap ((fn S j).sysMap Z)) M ↔
    ℋ.Q.IsLattice ℋ.Q.w (sysOver S ((ℋ.emb 0).comp j) ((S.act (ratio u)).sysMap Z)) M := by
  rw [show (Fun.map (ℋ.emb u)).sysMap ((fn S j).sysMap Z) = _ from map_sysOver (f := j) _ Z]
  suffices ∀ f (_ : f = ((ℋ.emb 0).comp j).comp (Symmetry.act S (ratio u)).const),
    Sample.IsLattice (f := f) ⟨ℋ.Q.P, (ℋ.sample u).value, (ℋ.sample u).on_value, (ℋ.sample u).rk_value⟩ ℋ.Q.w (sysOver S f Z) M ↔ _ from this _ (ℋ.emb_comp u)
  rintro _ rfl
  exact ℋ.Q.generic.isLattice_twist (.act S (ratio u)) z

theorem exists_isLattice_leg {X} (h : ℋ.Q.IsLattice ℋ.Q.w X M) (p : 0 < ℋ.Q.w M.rank) (u) :
    ∃ X : Sys _, X.Over (Fun.const ℋ.K).range ⊤ ∧ (ℋ.sample u).IsLattice ℋ.Q.w X M := by
  obtain ⟨_, ⟨N, A, B, _, b, -, rfl⟩, i⟩ := h
  obtain ⟨_, t⟩ := exists_tracks (Q := ℋ.Q.toSample) (B := B) (A := A) (y := fun m => fnOver S ((ℋ.emb 0).comp j) (S.member m)) (· * (ratio u)⁻¹)
    (ℋ.generic_points u).type (by simpa only [inv_mul_cancel_right] using b)
  have l := (Sample.evaluates_sys (Q := ℋ.sample u) t N).isLattice.iso i
  exact ⟨_, Sys.over_sys.2 ⟨⟨N, trivial, rfl⟩, trivial, by simpa using p.trans_eq (l.mean_rank (ℋ.generic_points u))⟩, l⟩

variable [Complete E] [IsRich E] (F : ℋ.Fits 𝓢)
include F

theorem eventually_addsAll (c : ℝ) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ u D X, ‖u‖ ≤ c → Degrees S j (fun _ => δ) D → ℋ.IsLattice u D X → IsAlg 𝓢 X →
    AddsAll 𝓢 (fun _ => ε) ε X := by
  obtain ⟨η, p, raise⟩ := (eventually_raises S (half_pos e)).exists_gt
  filter_upwards [covers_small S (Fun ℋ.K) (div_pos p c.exp_pos) (half_pos e)] with δ h u D X leg d x alg
  obtain ⟨⟨φ, k⟩, ψ, k'⟩ := And.intro (exists_change S ((ℋ.emb u).comp j)) (S.surf.along (f := j) (ℋ.emb u) rfl)
  obtain ⟨W, w, cover⟩ := h _ φ _ (ψ.over_sys d.over) fun i Λ l => (ψ.tilt_sys i d.over l).trans_le (d.tilt i Λ l)
  rw [show φ.sys W = sysOver S ((ℋ.emb u).comp j) W from congrArg₂ sys (k _) (k _), ← map_sysOver, surface_const,
    show ψ.sys D = (Fun.map (ℋ.emb u)).sysMap D by rw [Change.sys, k']; rfl] at cover
  obtain ⟨N, n, -⟩ := ℋ.exists_holds u (over_sysMap w.alg.over) Set.countable_empty
  have o := n.lattice.of_mem ℋ.w_mem; have g := ℋ.generic_points u
  have adds := (raise _ (mul_div_cancel₀ η c.exp_ne_zero ▸ w.act _ (scale_ratio_le leg))).addsAll F.fits (F.w_eq ▸ (isLattice_leg w.alg.over).1 o) (n.isAlg F)
  refine ⟨alg, fun k t => ((adds.mono fun _ => half_le_self e.le).adds k t).imp fun _ h ξ T κ a => ⟨alg.mul a.isAlg, a.pos, fun {Z Y Λ} m z y l => ?_⟩⟩
  replace h := (h a).hull m z y l
  obtain ⟨A, -, -, ev⟩ := a.isAlg.exists_evaluates F.fits
  have r := a.isAlg.mean_mul Y; have t := (ev.of_le ae_left).isLattice.mul y; have pos := mul_pos a.isAlg.pos z.pos; have q := mul_nonneg l a.pos.le
  rw [y.mean_rank F.fits.generic, rank_sysOver] at r
  rw [(n.isAlg F).mean_mul, mul_assoc _ _ Z.rank, ← r] at h; rw [alg.mean_mul, mul_assoc _ _ Z.rank, ← r]; rw [← r] at pos
  rw [F.w_eq] at h t pos ⊢
  obtain ⟨B, b, t⟩ := exists_isLattice_leg t pos u
  have key {D X} (x : (ℋ.sample u).IsLattice ℋ.Q.w D X) (p : 0 < ℋ.Q.w X.rank) :
      (X * T * Y).hull ℋ.Q.w (Λ * κ) = (D * B).hull (Fun.const ℋ.K).range (Λ * κ) * (ℋ.Q.w X.rank * ℋ.Q.w (T * Y).rank) := by
    rw [mul_assoc, (x.mul t).hull_eq g (by simpa [← x.mean_rank g, p] using b.pos), Sys.rank_mul, x.mean_rank g, t.mean_rank g, mul_comm]
  have n0 := F.w_eq ▸ (n.isAlg F).pos; have x0 := F.w_eq ▸ alg.pos
  rw [key o n0, ← mul_assoc _ κ, mul_le_mul_iff_left₀ (mul_pos n0 pos)] at h
  rw [key (x.of_mem ℋ.w_mem) x0, ← mul_assoc _ κ, mul_le_mul_iff_left₀ (mul_pos x0 pos)]
  exact (cover B b _ q).trans ((add_le_add h le_rfl).trans_eq (by ring))

theorem eventually_mem_under (c : ℝ) {𝒳} (h : 𝒳 ∈ under 𝓢 0) : ∀ᶠ δ in 𝓝[>] 0, ∀ u D N, ‖u‖ ≤ c → Degrees S j (fun _ => δ) D → ℋ.Holds u D N → N.toSample₂ ∈ 𝒳 := by
  have : Tendsto id ((𝓝[>] 0).bind fun δ => 𝓟 {X | ∃ u D N, ‖u‖ ≤ c ∧ Degrees S j (fun _ => δ) D ∧ ℋ.Holds u D N ∧ N.toSample₂ = X}) (under 𝓢 0) :=
    tendsto_of_addsAll fun ε e => eventually_bind.2 <| (eventually_addsAll F c e).mono fun _ h _ ⟨u, D, N, l, d, n, e⟩ => by
      simpa [← e] using h u D _ l d n.lattice (n.isAlg F)
  filter_upwards [mem_bind'.1 (mem_map.1 (this h))] with _ h u D N l d n using h ⟨u, D, N, l, d, n, rfl⟩

theorem absorbs_of_hulls {t} (m : ℋ.IsLattice u O M) (a : IsAlg 𝓢 M) (p : 0 < κ) (leg : ‖u‖ ≤ c) (d0 : 0 < d) (le : ∀ i, 2 * (c.exp * d) ≤ y i)
    (h : ∀ Z ∈ t, Z.Over S.const ⊤ → ∀ Λ ≥ 0, (O * (fn S j).sysMap ((S.act (ratio u)⁻¹).sysMap Z)).hull (surface S j).const (Λ * κ) / κ ≤
      S.hull ((S.act (ratio u)⁻¹).sysMap Z) (fun _ => d) Λ + ξ * Λ) : Absorbs 𝓢 y ξ t M (κ / u.1.exp) := by
  refine ⟨a, by positivity, fun {Z Y Λ} mem z x l => ?_⟩
  have o := (S.over_act (m := (ratio u)⁻¹)).2 z; have g := ℋ.generic_points u; have r := a.pos; have := z.pos
  rw [F.w_eq] at x r ⊢; rw [m.mean_rank ℋ.w_mem] at r ⊢
  obtain ⟨X, k⟩ := ℋ.exists_reduces u (over_sysMap o)
  have scale := hull_act_le (ratio u)⁻¹ z (fun i => mul_pos ((ratio u).pos i) d0) l
  grw [show (ratio u)⁻¹.scale 0 * (ratio u)⁻¹.scale 1 = u.1.exp⁻¹ by simp [ratio, Real.exp_pos], show S.hull Z _ Λ ≤ S.hull Z y Λ from
    hull_mono_degree (V := S.variety) z (fun i => ⟨by have := (ratio u).pos i; positivity, by grw [scale_ratio_le leg, le]⟩) l] at scale
  simp only [Member.inv_scale, inv_mul_cancel_left₀ ((ratio u).pos _).ne'] at scale
  grw [((m.of_mem ℋ.w_mem).mul ((isLattice_leg o).2 (by simpa using x))).hull_eq_rawHull g, ← map_mul,
    ← ((m.mul k.isLattice).of_mem ℋ.w_mem).hull_eq_rawHull g, (m.mul k.isLattice).hull_le ℋ.w_mem (by simp; positivity),
    show Λ * (κ / u.1.exp) = u.1.exp⁻¹ * Λ * κ by ring, (div_le_iff₀ p).1 (h Z mem z _ (by positivity)), scale]
  · exact le_of_eq (by simp; ring)
  all_goals exact Sys.rank_nonneg _

omit F [Complete E] [IsRich E] in
theorem degree_blocks_le_two_mul {δ r w : ℝ} (d : 0 < δ) (p : 1 ≤ r) (q : 0 < w) : ∀ i, Member.degree (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊) i ≤ 2 * w := by
  have l : ⌊w / δ⌋₊ * δ ≤ w := (le_div_iff₀ d).1 (Nat.floor_le (by positivity))
  have l' : ⌊w / δ⌋₊ * δ / r ≤ w := (div_le_self (by positivity) p).trans l
  rw [Exact.degree_blocks d (by positivity)]; simp; constructor <;> linarith

theorem stages_under (c : ℝ) {𝒳} (h : 𝒳 ∈ under 𝓢 0) : ∀ᶠ x in stages S, ∀ u M, ‖u‖ ≤ c → ℋ.Holds u ((fn S j).sysMap (x.base S)) M → M.toSample₂ ∈ 𝒳 := by
  obtain ⟨⟨η, h, (p : 0 < η)⟩, φ, k⟩ := And.intro ((eventually_mem_under F c h).and self_mem_nhdsWithin).exists (exists_change S j)
  have s := Cuts.small (ε := η / 3)
  refine eventually_stages.2 <| s.mono fun w w0 => .of_forall fun _ _ _ => s.mono fun z z0 => s.mono fun δ d => (eventually_ge_atTop 1).mono fun r r1 =>
    .of_forall fun _ O κ b u M l => h u _ M l ?_
  rw [Stage.base, map_mul, sysMap_prod, ← show φ.sys O = (fn S j).sysMap O from congrArg₂ sys (k _) (k _)]
  refine (Degrees.mul (a := fun _ => z) ⟨φ.over_sys b.over, fun i Λ l => (φ.tilt_sys i b.over l).trans_le (b.tilt i Λ l)⟩
    ((Degrees.prod _).mono (degree_blocks_le_two_mul d.1 r1 w0.1))).mono fun _ => by linarith [w0.2, z0.2]

theorem stages_absorbs (p : ∀ i, 0 < y i) (e : 0 < ξ) (t : ℝ → ℝ → Finset (Sys Ω)) {u : ℝ → ℝ → MainLog} (leg : ∀ δ r, ‖u δ r‖ ≤ c) : ∀ᶠ x in stages S,
    ∀ M, ℋ.Holds (u x.δ x.r) ((fn S j).sysMap (x.base S)) M → Absorbs 𝓢 y ξ (t x.δ x.r) M.toSample₂ (x.κ / (u x.δ x.r).1.exp) := by
  classical
  obtain ⟨d, ⟨d0, d1⟩, le⟩ := ((Cuts.small (half_pos e)).and (eventually_all.2 fun i => small (fun d => 2 * (c.exp * d)) (y i) (by simpa using p i))).exists
  obtain ⟨⟨η, q, raise⟩, φ, k⟩ := And.intro (eventually_raises S (half_pos d0)).exists_gt (exists_change S j)
  refine eventually_stages.2 <| (Cuts.small (half_pos q)).mono fun w w0 => (Cuts.small (half_pos e)).mono fun ε e _ _ => (Cuts.small (half_pos d0)).mono fun z z0 =>
    eventually_mem_nhdsWithin.mono fun δ δ0 => (eventually_ge_atTop 1).mono fun r r1 => ?_
  filter_upwards [eventually_ge_atTop ((t δ r).image (S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊) * (S.act (ratio (u δ r))⁻¹).sysMap ·))] with _ sub O κ b M m
  refine absorbs_of_hulls F m.lattice (m.isAlg F) b.pos (leg δ r) d0 (fun i => (le i).le) fun Z mem o Λ l => ?_
  replace o := (S.over_act (m := (ratio (u δ r))⁻¹)).2 o
  have h := b.upper (sub (Finset.mem_image_of_mem _ mem)) ((S.over_prod _).mul o) (fun _ => z0.2) l
  grw [(raise _ ((IsSmallDegreeAlgebraic.prod (degree_blocks_le_two_mul δ0 r1 w0.1)).mono (by linarith [w0.2]))).hull (y' := fun _ => d) o (by simpa) l, ← mul_assoc] at h
  rw [← map_mul, ← show φ.sys _ = (fn S j).sysMap _ from congrArg₂ sys (k _) (k _), φ.hull_sys (X := Stage.base S ⟨w, ε, δ, r, κ, O⟩ * _) ((b.over.mul (S.over_prod _)).mul o) (mul_nonneg l b.pos.le)]
  exact h.trans (by simp only [GenericSurface.variety_hull]; nlinarith [e.2])

omit F in
theorem bases_absorbs {𝓛 : Legs S j} {𝓢 : Surface 𝓛.K 𝓛.Q.toSample.P} (F : 𝓛.Fits 𝓢) (c : ℝ) (e : 0 < ξ) : ∀ᶠ z in 𝓝[>] 0, ∀ t : Finset _,
    ∀ W : Sys Ω, W.Over S.const ⊤ → ∀ᶠ p in bases S j z, ∀ u M t', ‖u‖ ≤ c → 𝓛.IsLattice u p.1 M → IsAlg 𝓢 M →
      (∀ X ∈ t', ∃ Z ∈ t, Z.Over S.const ⊤ ∧ (S.act (ratio u)).sysMap W * Z = X) → Absorbs 𝓢 (fun _ => ξ) ξ t' M (p.2 / u.1.exp) := by
  classical
  obtain ⟨⟨δ, d0, drop⟩, φ, k⟩ := And.intro (Bases.hull_mul_le_hull (surface S j) (half_pos e)) (exists_change S j)
  filter_upwards [Cuts.small (ε := ξ / 6), Cuts.small (ε := δ * (ξ / 2 / c.exp))] with z ⟨z0, z1⟩ ⟨_, z2⟩ t W w
  obtain ⟨T, net⟩ := ((eventually_all_finset t).2 fun Z _ => eventually_imp_distrib_left.2 fun o => eventually_net (X := Z) 𝓛 o z0 c).exists
  filter_upwards [eventually_isUpperBaseAt (T.image ((fn S j).sysMap W * ·))] with ⟨O, κ⟩ b u M t' leg m a sub
  refine absorbs_of_hulls F (d := ξ / 2 / c.exp) m a b.pos leg (by positivity) (fun _ => le_of_eq (by field_simp)) fun _ mem _ Λ l => ?_
  obtain ⟨Z, i, o, rfl⟩ := sub _ mem
  obtain ⟨⟨X, mem, x, h₁, h₂⟩, d, ⟨d0, d1⟩, D, small, h⟩ := And.intro (net Z i o u leg) b.upper
  replace o := (S.over_act (m := (ratio u)⁻¹)).2 o
  have v := over_sysMap (j := j) w; have p : 0 < κ := b.pos
  replace h := h _ (Finset.mem_image_of_mem _ mem) (v.mul x) z (by simpa) Λ l
  replace h₁ := div_le_div_of_nonneg_right (h₁.mul_left v O b.over.top (Λ * κ) (by positivity)) p.le
  grw [drop (a := fun _ => ξ / 2 / c.exp) (v.mul x) small.over (fun _ => ⟨z0, z2⟩) (fun i Λ l => (small.tilt i Λ l).trans (d1.le.trans z2)) l,
    hull_le_cover (h₂.mul_left v) (v.mul (over_sysMap o)) (v.mul x) (fun _ => by positivity) l, ← map_mul,
    ← show φ.sys (W * _) = (fn S j).sysMap _ from congrArg₂ sys (k _) (k _), φ.hull_eq (w.mul o) (fun _ => by positivity) l] at h
  rw [add_div, ← mul_assoc z, mul_div_cancel_right₀ _ p.ne', mul_comm _ O, mul_comm _ O] at h₁
  rw [map_mul (S.act _).sysMap, S.act_act_sys, mul_inv_cancel, S.act_one_sys, map_mul]
  simp only [GenericSurface.variety_hull] at h ⊢
  nlinarith

end RankTwoForms.Heights.ExactFrameFilter
