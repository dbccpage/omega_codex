import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullBlocks
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Width.CastelnuovoFrames

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights Heights.Complete Heights.ExactFrameFilter

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {W W' : Sys Ω} {s : Leg} {a b Λ ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {X T : Frame K Q.P} {Z Z' : Sys (Fun K)}

theorem exists_takes {w} (g : Q.IsGeneric w) (z : Z.Over (var S (legEmb S f s)).const (var S (legEmb S f s)).field) :
    ∃ Z', Takes S (legEmb S f s) f (.ofLegs 1 s) Z Z' := by
  have g' := g.twist (.act S (.ofLegs 1 s)); have := g.isMean
  obtain ⟨Y, y, -⟩ := g'.exists_evaluates ((over_iff_fnField ..).1 z)
  obtain ⟨N, A, B, _, b, -, rfl⟩ := id y
  obtain ⟨A', t⟩ := exists_tracks (Q := Q) (B := B) (A := A) (y := fun m => fnOver S (legEmb S f s) (S.member m)) (Symmetry.act S (.ofLegs 1 s)).member g.type b
  have y' := (Sample.evaluates_sys (Q := Q) t N).isLattice
  have r := (y'.mean_rank g).symm.trans (y.isLattice.mean_rank g')
  refine ⟨sys (Fun.const K N) A', z, (over_iff_fnField ..).2 (Sys.over_sys.2 ⟨⟨N, trivial, rfl⟩, mem_adjoin t, by simpa using z.pos.trans_eq r.symm⟩), fun {X Λ} x l => ?_⟩
  obtain ⟨M, m, -⟩ := g'.exists_isLattice (over_sysOver S _ x)
  have p := mul_pos x.pos z.pos
  have e := ((((g.isLattice_twist _ x).1 m).mul y').hull_eq g (by rw [Sys.rank_mul, r]; simpa) l).symm.trans ((m.mul y.isLattice).hull_eq g' (by simpa) l)
  rw [Sys.rank_mul, r] at e
  simpa [Surf.const_eq, x.pos.ne', z.pos.ne'] using e

variable (𝓢) in
structure Shows (W : Sys Ω) (X : Frame K Q.P) : Prop where
  valid : X.Valid
  ground : W.Over S.const ⊤
  lattice : ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), Q.IsLattice v (sysOver S f W) X.toSample₂

theorem Shows.smul (x : Shows 𝓢 W X) (t : Shows 𝓢 W' T) (d : Disjoint X.sites T.sites) : Shows 𝓢 (W * W') (X.toSpace • T) :=
  ⟨t.valid.smul x.valid.1 d, x.ground.mul t.ground, fun v m => by
    rw [sysOver_mul]; exact Space.toSample_mul x.valid.1 t.valid.1 d ▸ (x.lattice v m).mul (t.lattice v m)⟩

theorem Shows.computes (x : Shows 𝓢 W X) (F : 𝓢.Fits Q) (z : Takes S (legEmb S f s) f (.ofLegs 1 s) Z Z') (s0 : (0 : ℝ) < s) (a0 : 0 < a) (b0 : 0 < b) (l : 0 ≤ Λ)
    (h : |(sysOver S f W * Z').hull (var S f).const (s * Λ * X.κ) / X.κ - (var S f).hull Z' ![b, a] (s * Λ)| ≤ s * ε) : Computes Q 𝓢 s ![b, a / s] Z Λ ε X := by
  intro v m Y y
  have g : Q.IsGeneric v := by obtain rfl | rfl := m; exacts [F.generic, F.gauss]
  have := g.isMean; have := x.valid.κ_pos; have := x.ground.pos; have := z.fst.pos
  have r : X.rank = W.rank := by rw [← x.valid.mean_rank v, (x.lattice v m).mean_rank g, rank_sysOver]
  have o := (S.over_act (m := (Member.ofLegs 1 s)⁻¹)).2 x.ground
  have k := z.hull o (show 0 ≤ s * Λ * X.κ by positivity)
  have e := z.hull_eq (a := ![b, a / s]) (by simp [a0, b0, s0]) l
  rw [show (fun i => (Member.ofLegs 1 s).scale i * ![b, a / s] i) = ![b, a] by ext i; fin_cases i <;> simp [s0, mul_div_cancel₀, s0.ne'],
    show (Member.ofLegs 1 s).scale 0 * (Member.ofLegs 1 s).scale 1 = s by simp [s0]] at e
  rw [show (S.act (.ofLegs 1 s)).sysMap ((S.act (.ofLegs 1 s)⁻¹).sysMap W) = W by simp] at k
  rw [(((g.isLattice_twist (.act S (.ofLegs 1 s)) o).2 (by simpa using x.lattice v m)).mul y).hull_eq (g.twist _) (by simp; positivity) (by positivity),
    show Λ * (s * X.κ) = s * Λ * X.κ by ring, ← (S.surf.map (legEmb S f s)).const_eq, ← k]
  rw [e, ← div_le_iff₀' s0, ← abs_of_pos s0, ← abs_div, abs_of_pos s0] at h
  convert h using 2
  simp [r]; field_simp

end

variable {E : Lin} [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P} (F : ℋ.Fits 𝓢)
include F

omit [GaussianFoundations.Complete E] [IsRich E] in
theorem isLattice_zero {M v} (h : ℋ.IsLattice 0 ((fn S j).sysMap W) M) (m : v ∈ ({𝓢.w, 𝓢.g} : Set _)) : ℋ.Q.IsLattice v (sysOver S ((ℋ.emb 0).comp j) W) M := by
  obtain ⟨_, ⟨N, A, B, b, e, rfl⟩, i⟩ := h
  have zero : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Fin.forall_fin_two, ← Prod.zero_eq_mk]
  refine ⟨_, ⟨ℋ.emb 0 N, Fun.map (ℋ.emb 0) A, B, b.hasLim, ?_, ?_, rfl⟩, i⟩
  · obtain rfl | rfl := m
    · simpa only [Sample.Values, zero, mul_one, F.w_eq] using b.points
    · simpa only [Sample.Values, zero, mul_one, F.g_eq] using b.gauss
  · exact Eq.trans (by simp) ((congrArg (Fun.map (ℋ.emb 0)).sysMap e).trans (map_sysOver (f := j) _ W))

theorem frequently_shows (a0 : 0 < a) (b0 : 0 < b) (e : 0 < ε) {ι : Type*} (t : Finset ι) {Z : ι → Sys (Fun ℋ.K)} {Λ : ι → ℝ} :
    letI f := (ℋ.emb 0).comp j
    (∀ i ∈ t, (Z i).Over (var S f).const (var S f).field ∧ 0 ≤ Λ i) → ∀ᶠ ζ in 𝓝[>] 0, ∀ U : Set Site, U.Countable → ∃ᶠ X in copies (seeded ℋ a b),
      Disjoint U X.sites ∧ ∃ W, Shows 𝓢 W X ∧ ∀ i ∈ t, Near (var S f) ![b, a] ζ ε (Z i) (Λ i) (sysOver S f W) X.κ := fun h => by
  filter_upwards [frequently_near a0 b0 e t h] with ζ h U c no
  obtain ⟨x, h, v, no⟩ := (h.and_eventually ((Heights.eventually_valid (S := S)).and (eventually_comap.1 (eventually_map.1 (eventually_copies.1 no))))).exists
  obtain ⟨M, s, -⟩ := F.exists_isSeed v 0 Set.countable_empty
  have alg := (s.toHolds.isAlg F).mul (isAlg_plain 𝓢 (Descent.blocksOf (x.δ, x.r) b a))
  obtain ⟨N, n, d, -, eq⟩ := Space.exists_off alg.rank alg.pos c
  refine no ⟨x, M, v, s⟩ rfl ⟨N, x.κ⟩ (Prod.ext eq rfl) ⟨n, v.κ⟩ ⟨d, _, ⟨⟨n, v.κ⟩, v.over_base.mul (S.over_prod _), fun w m => ?_⟩, h⟩
  rw [sysOver_mul]
  exact eq ▸ (isLattice_zero F s.lattice m).mul (ℋ.Q.isLattice_plain w _)

theorem frequently_computes (t : Finset (Sys (Fun ℋ.K) × ℝ)) (s0 : (0 : ℝ) < s) (a0 : 0 < a) (b0 : 0 < b) (e : 0 < ε) :
    letI V := var S (legEmb S ((ℋ.emb 0).comp j) s)
    (∀ p ∈ t, p.1.Over V.const V.field ∧ 0 ≤ p.2) → ∃ᶠ y in tamePairs F.frames a b, ∀ p ∈ t,
      Computes ℋ.Q.toSample 𝓢 s ![b, a / s] p.1 p.2 ε y.1 ∧ Computes ℋ.Q.toSample 𝓢 s ![b, a / s] p.1 p.2 ε (y.1.toSpace • y.2) := fun h no => by
  choose! Z z using fun p m => exists_takes F.fits.generic (h p m).1
  have l (p m) := mul_nonneg s0.le (h p m).2
  have e' := half_pos (mul_pos s0 e)
  obtain ⟨ζ, ⟨no, k⟩, ζ0⟩ := (((eventually_tamePairs.1 no).and (frequently_shows F a0 b0 e' t fun p m => ⟨(z p m).snd, l p m⟩)).and self_mem_nhdsWithin).exists
  obtain ⟨X, ⟨-, W, x, near⟩, no⟩ := ((k ∅ Set.countable_empty).and_eventually (seeded_le_tame F a0 b0 no)).exists
  obtain ⟨_, k⟩ := (frequently_shows F ζ0 ζ0 e' t fun p m => ⟨((over_iff_fnField ..).2 (over_sysOver S _ x.ground)).mul (z p m).snd, l p m⟩).exists
  obtain ⟨T, ⟨d, W', y, near'⟩, no⟩ := ((k _ x.valid.countable).and_eventually (copies_mono (seeded_le_frames_filter F ζ0 ζ0) no)).exists
  refine no d fun p m => ⟨x.computes F.fits (z p m) s0 a0 b0 (h p m).2 ((near p m).hull.trans (by linarith)),
    (x.smul y d).computes F.fits (z p m) s0 a0 b0 (h p m).2 ?_⟩
  have u := (near' p m).hull
  rw [show ![ζ, ζ] = fun _ => ζ by ext i; fin_cases i <;> rfl] at u
  rw [mul_comm W, sysOver_mul, mul_assoc]
  exact (abs_sub_le ..).trans ((add_le_add u (near p m).later).trans (add_halves _).le)

theorem _root_.RankTwoForms.Same.Twist.scales : Scales ℋ.Q.toSample F.frames := fun _ _ _ _ t s a b e h =>
  frequently_computes F t s a b e fun p m => ⟨(h p m).1.over.exists.choose_spec, (h p m).2⟩

end RankTwoForms.Same.Twist.Scale
