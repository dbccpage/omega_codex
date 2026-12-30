import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.RoundNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.FactorData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.InnerWalls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main
open Grand.Limit (Divisors majorant)
open Fibres (sharp polars)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Given}

structure AreInnerWalls (C : Choices G) (s : ℝ) (K Ω : ℕ → C.T.P × ℝ → ℝ) (F : C.T.P → ℝ) (σ : ℝ) : Prop where
  flat : Cvx F ∧ 0 ≤ F
  lean (i : ℕ) : Robustness.Degrees.IsLean (Ω i) 0 σ
  wall (i : ℕ) : (convex _).Dominates (Ω i) (K i)
  le (i : ℕ) : K i ≤ (2 : ℝ) • F ∘ Prod.fst + Ω i
  inner {A : C.T.counted.Atlas} {R : Far.ModelWithoutLines C.o C.𝓖 A.model (fun (g : Unit → FormsAsCovers.Cover.Model.Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det)} :
    Summit.Total.IsInnerBase C.target.square.full R.toFooted → letI L := R.toFooted.line; L.IsInner (F ∘ Prod.fst) ∧ ∀ i, L.IsInner (Ω i) ∧ L.IsInner (Ω i - K i)
  middle (𝒞 : Cone C.T.P) : (∀ u ∈ [fun p => C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0), -C.bandData.B s, C.fast, C.slow, (C.T.ballBase C.target.square.full).size], u ∈ 𝒞.1) →
    F ∈ 𝒞.1 ∧ ∀ i, (Ω i ⟨·, 0⟩) ∈ 𝒞.1

variable (G) in
set_option maxHeartbeats 3200000 in
theorem eventually_slopedWallSystem : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] (Θ : Robustness.Polytopes.Thetas G.n) {s : ℚ} (b : ConcaveBand C s) (u), ∀ x ∈ Choices.signs,
    letI π := C.place u; letI 𝒦 (i : ℕ) := (strict (C.bandData.B s - (i : ℝ) • C.fast) (Real.exp s))⁺; ∃ Ω F σ, AreInnerWalls C s 𝒦 Ω F σ ∧
    ∀ (R : Generic.PullbackFormula (C.bandData.B s ∘ C.place 0)⁺ (fun p => C.pr (π p)) (Fibres.weightOf C.N (x • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s)) {β : Type} [Finite β] {ξ : β → Tests.Poly C.Top} {A : β → _},
    (∀ k, ∀ u ∈ (ξ k).vars, u ∈ Deg (A k)) → ∀ N > 0, ∀ K, ∀ r > (0 : ℝ), ∃ a > 0, ∃ S : ℕ, ∀ᶠ j in atTop, ∃ (D : C.T.P → ℝ) (l : _), Cvx D ∧ ∀ (B : (convex _).Convex) {Z : ℕ → C.T.P → ℝ},
    (∀ n, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Z n)) → ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∃ Λ : Ribs C.top W, B.1 ∘ Prod.map π (id : ℝ → ℝ) ∈ Deg Λ.H' ∧
      (Λ.τ = (Real.exp s)⁻¹ • lineTest (Robustness.Good.dim C.top) ((C.bandData.ζ x s).pull π) (C.bandData.B s ∘ π) (Real.exp s) Λ.H' ∧ (Λ.F 1).1 = F ∘ π ∧
        ∀ i, (Λ.Ω i).1 = (S : ℝ) • Ω i ∘ Prod.map π id ∧ (Λ.w i).K.1 = 𝒦 i ∘ Prod.map π id) ∧
      (∀ i n, ∀ c ≥ (0 : ℝ), ∃ Φ : Deg H, ((∃ u, Sinks C u ∧ Φ.1 = u ∘ C.place 0) ∧ Cvx (Φ.1 - Z n ∘ C.place 0) ∧ 0 ≤ Φ.1) ∧
        (b.Opens C.top (C.place 0) z Φ ∧ b.Suits C.top (C.place 0) z W Φ) ∧ Cvx (Φ - c • (Λ.F 0 + Λ.k.mid (Λ.Ω i) + Λ.D i + z)).1) ∧
      ∀ k (q : ℚ), 0 < q → letI ξ' := (ξ k).rename ((q : ℝ) • ·); ∃ t, IsRooted (X := C.top) R ξ' z W t ∧
        (∀ ⦃Y : C.top.Over⦄ ⦃D : Generic.Scale ℕ (Y.all.rich H)⦄ ⦃h Ψ β N l o⦄, D.IsOn z W h Ψ β N → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → 0 ≤ Ψ.1 → Twists D z o R.1 ξ' l →
          IsTestCompatible D z W o t (sharp fun p => C.pr (π p)) (fun i => β * (i + 1)) l) ∧
        ∀ ⦃U : Deg H⦄, U.1 = r • Θ.Q (fun p => (C.pr p).chain) j ∘ π + (q : ℝ) • (A k).1 →
          (Λ.turn ξ').IsSlopedWallSystem N z t (sharp fun p => C.pr (π p)) U ((· ∘ π) '' {u | u ∘ Prod.fst ∈ Deg B ∧ Cvx u ∧ 0 ≤ u}) K a (S * σ) S ∧ (Λ.turn ξ').Rounds U K S (D ∘ π) l := by
  filter_upwards [eventually_steady G, eventually_major G, eventually_low G] with C factor ⟨m, major⟩ low _ Θ s b u x sign
  have lift := Summit.Near.Top.lifting C u; have family := lift.family C.family
  obtain ⟨⟨f⟩, some, fading⟩ := And.intro lift.hom (fading_top C u)
  obtain ⟨⟨v, band⟩, T, ⟨eζ, er⟩, w, c, M, ⟨cR, R0, c0⟩, first, eZ, ι, ι0, steady⟩ := factor major Θ s f x sign ⟨family.chains.2, family.chains.3⟩ fading some
  obtain ⟨⟨e, sloped⟩, y, sized⟩ := And.intro (Robustness.ExactTestTheory.eventually_sloped cR).exists major.le
  let 𝔅 := C.T.ballBase C.target.square.full
  have second : Cvx ((|v| * |y|) • 𝔅.size) ∧ (C.bandData.B s)⁺ ≤ (|v| * |y|) • 𝔅.size := ⟨𝔅.convex.const_mul (by positivity), fun p =>
    (max_le (neg_le_abs _ |>.trans_eq' (neg_neg _)) (abs_nonneg _)).trans ((band p).trans ((mul_le_mul (le_abs_self v) ((sized p).trans
      (mul_le_mul_of_nonneg_right (le_abs_self y) (𝔅.nonneg p))) (major.nonneg p) (abs_nonneg v)).trans (mul_assoc ..).ge))⟩
  have r0 := T.pos; have e0 := sloped.1
  have concave (i : ℕ) : Cvx (-(C.bandData.B s - (i : ℝ) • C.fast)) := (T.nef.2.1.add (T.nef.2.2.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring
  have less (i : ℕ) : letI V := strict (C.bandData.B s - (i : ℝ) • C.fast) T.r
      ribbonData e T.r (C.bandData.B s) C.fast (rounds C w s c) i - V⁺ = rounds C w s c + (-V + -V) + (e + 2 * T.r) • fun x => |x.2| := by rw [ribbonData, ← (roof_add_posPart _).2]; abel
  have fast := sinks_place (major.sinks (mem_basics (u := C.fast) basic_z (leg_le major.unit))) u
  have supportCondition : C.bandData.B s ∘ C.place u = C.bandData.B s ∘ C.place 0 := funext fun _ => C.bandData.base s (C.T.det_twin _ u 0)
  rw [← er, ← eζ, ← supportCondition, ← fast]
  refine ⟨ribbonData e T.r (C.bandData.B s) C.fast (rounds C w s c), fun p => rounds C w s c (p, 0) + ((|v| * |y|) • 𝔅.size) p, _, ⟨⟨(convex_mid cR).add second.1, fun p =>
    add_nonneg (R0 _) ((posPart_nonneg _).trans (second.2 p))⟩, isLean_rib_of_isSloped sloped r0.le, fun i => (isConvex_roof_and_dominates (convex_strict (concave i) _)).2.mono
      ((cR.add (convex_ends.const_mul (c := e + 2 * T.r) (by positivity))).congr fun _ => by dsimp [ribbonData]; ring), fun i p => ?_, fun k => ?_, fun 𝒞 base => ?_⟩,
    fun R β _ ξ A vars N N0 K r pos => ?_⟩
  · have : strict (C.bandData.B s - (i : ℝ) • C.fast) T.r p ≤ _ := (sub_le_self _ (le_max_right ..)).trans ((sub_le_self _ (mul_nonneg i.cast_nonneg (T.nonneg _))).trans ((le_posPart _).trans (second.2 p.1)))
    have eq := congrFun (less i) p; have x := R0 p; have z := R0 (p.1, 0)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, Function.comp_apply, smul_eq_mul] at this eq x z ⊢
    linarith only [this, eq, x, z, show 0 ≤ (e + 2 * T.r) * |p.2| by positivity]
  · obtain ⟨round, tips, deep⟩ := Robustness.Good.innerWalls_of_isInnerBase w s k
    simp only [core_eq, ← er] at deep
    replace tips := tips.out.smul (t := e + 2 * T.r) (by positivity)
    exact ⟨(round c c0).2.out.add ((k.size_eq ▸ k.size).line.smul (t := |v| * |y|) (by positivity)), fun i =>
      ⟨((round c c0).1.out.add ((deep i).2.out.add (deep i).1)).add tips, less i ▸ ((round c c0).1.out.add ((deep i).1.out.add (deep i).1)).add tips⟩⟩
  · simp only [List.forall_mem_cons] at base
    have round : (rounds C w s c ⟨·, 0⟩) ∈ 𝒞.1 := 𝒞.congr (add_mem (𝒞.smul (c := 3) base.1) (add_mem base.2.2.1 base.2.2.2.1)) (funext fun p => (rounds_mid s p).symm)
    exact ⟨add_mem round (𝒞.smul (c := |v| * |y|) base.2.2.2.2.1), fun i => 𝒞.congr (add_mem round (𝒞.convexMajorant_mem (u := C.bandData.B s - (i : ℝ) • C.fast)
      (𝒞.congr (add_mem base.2.1 (𝒞.smul (c := i) base.2.2.1)) (by module)))) (funext fun _ => by dsimp [ribbonData, convexMajorant, strict]; simp only [mul_zero, max_self, abs_zero, sub_zero, add_zero])⟩
  obtain ⟨a, a0, S, heavy, keel⟩ := T.exists_slopedWallSystem (J := fun j => j.casesOn M fun _ => (|v| * |y|) • 𝔅.size) R ι0 cR sloped steady (Nat.rec first fun _ _ => second) vars N N0 K pos
  refine ⟨a, a0, S, (keel.and (T.eventually_rounds (J := fun j => j.casesOn M fun _ => (|v| * |y|) • 𝔅.size) ι0 heavy cR e0 steady (Nat.rec first fun _ _ => second) vars K pos)).mono
    fun j ⟨keel, B', D, l, cD, long⟩ => ⟨D, l, cD, fun B Z base => ?_⟩⟩
  let 𝒞 := (basics (C.pr · |>.det) m).pull (π := C.place u) fun _ => f.isPull.convex
  have roofs (i : ℕ) := 𝒞.convexMajorant_mem (u := (C.bandData.B s - (i : ℝ) • C.fast) ∘ C.place u) (𝒞.congr (add_mem T.base.2.1 (𝒞.smul (c := i) T.base.2.2)) (funext fun _ => by dsimp; ring))
  choose U mU eU using fun i => add_mem (𝒞.smul (c := S + 1) (add_mem T.base.1 (roofs i))) (add_mem (𝒞.convexMajorant_mem (u := C.bandData.B s ∘ C.place u) T.base.2.1) T.base.2.2)
  have mem (n) := mem_basics (base n).basic (major.le_of (base n))
  have like (k) (q : {q : ℚ // 0 < q}) : Stretches (ξ k) (A k) ((ξ k).rename ((q : ℝ) • ·)) ⟨(q : ℝ) • (A k).1, Divisors.smul_mem (Rat.cast_pos.2 q.2).le (A k).2⟩ := ⟨q, Rat.cast_pos.2 q.2, rfl, rfl⟩
  have inside := supportCondition ▸ T.base.2.1
  filter_upwards [keel B B', eventually_countable_forall.2 fun i : ℕ × ℕ => b.eventually_suits major (Summit.Near.Top.lifting C 0) (fading_top C 0).2 low (add_mem (mU i.1) (mem i.2))
      (inside.imp fun _ k => ⟨k.1, (sinks_place (major.sinks k.1) u).symm.trans k.2⟩),
    eventually_all.2 fun k => eventually_countable_forall.2 fun q => (T.eventually_finite R ((like k q).vars (vars k))).and
      ((eventually_root C.top R T.units (ξ := (ξ k).rename ((q : ℝ) • ·))).and (T.eventually_hasScaleTestAfterTwist R (ξ := (ξ k).rename ((q : ℝ) • ·))))] with H keel suits each big large z W ez eW
  obtain ⟨Λ, ring, test, eqs, keel⟩ := keel big large ez eW
  refine ⟨Λ, ring.1, ⟨test, (eqs 1).2.2.2, fun i => (eqs i).imp_right And.left⟩, fun i n t t0 => (suits (i, n) large (ez.trans fast) (supportCondition ▸ eW) (t + 1)).imp fun Φ ⟨sinks, above, Φ0, suits⟩ => ?_, fun k q q0 => ?_⟩
  swap
  · have cU := f.isPull.convex (mU i).2.1; have cZ := f.isPull.convex (mem n).2.1
    rw [← sinks_place (major.sinks (add_mem (mU i) (mem n))) u] at above; rw [← sinks_place (major.sinks (mem n)) u]
    refine ⟨⟨sinks, ((above.add cU).add ((cU.add cZ).const_mul t0)).congr fun _ => by dsimp; ring, Φ0⟩, suits, ((above.add cU).add ((cZ.const_mul (c := t + 1) (by positivity)).add
      ((f.isPull.convex first.1).const_mul (c := t * S) (by positivity)))).congr fun p => ?_⟩
    change _ = Φ.1 p - t * ((Λ.F 0).1 p + (Λ.Ω i).1 (p, 0) + (Λ.D i).1 p + z.1 p)
    rw [(eqs 0).2.2.2, (eqs i).1, (eqs i).2.2.1, ez]; dsimp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Pi.add_apply]
    rw [show U i (C.place u p) = _ from congrFun (eU i) p, eZ]; dsimp [ribbonData, convexMajorant, strict, Prod.map]; simp only [mul_zero, max_self, abs_zero, sub_zero]; ring
  obtain ⟨all, root, tested⟩ := each k ⟨q, q0⟩
  obtain ⟨t, _, finite⟩ := all large ez eW C.top.self
  exact ⟨t, ⟨⟨_, finite⟩, fun Y => (all large ez eW Y).imp fun _ => .imp fun _ k => ⟨k, root finite ((T.sees large ez).2 Y) (k.sums _)⟩⟩, tested large ez finite, 
    fun _ e => ⟨keel k q q0 finite e, long Λ ring.2 test (fun i => (eqs i).imp_right (.imp_right And.right)) k q q0 e⟩⟩

end FormsAsCovers.Summit.Prime.Strong
