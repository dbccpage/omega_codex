import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.AssembledTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.PieceDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FarTestBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.PowerTransitivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.Groups

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices
open GaussianFoundations.Laurent (lin Op)

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Variety in
noncomputable def _root_.FormsAsCovers.Summit.Prime.Yoneda.ClosureSquareData.constEmb {L : Lin} [World L] [Arith L] {K E : Type} [OpField K] [OpField E] {i : Op (Far.Const L) →ₒ E} (home : Prime.Yoneda.ClosureSquareData i)
    (j : K →ₒ E) : GaussianFoundations.Emb (lin K) home.k.lin :=
  letI φ := (emb _ (Op home.Ω)).comp (Prime.Yoneda.Bunch.incl.comp (j.comp (ofOp K)))
  (φ.toSitedFieldEmbedding.codRestrict home.k fun _ _ X => Prime.Yoneda.range_le (N := home.k) φ (fun _ => (home.mem _).2 ⟨_, rfl⟩) (φ.toSitedFieldEmbedding.range_self X)).toEmb

variable {G : Given}

theorem Choices.Frame.full_nonneg {C : Choices G} {Q H} (F : C.Frame Q H) (full : F.frame.IsFull) (n i) : 0 ≤ (F.frame.dir i n).1 := by
  obtain ⟨⟨R, -, p, e⟩, ⟨_, -, edge⟩, a, b, c⟩ := And.intro F.round (And.intro F.edge_le (F.pos n))
  cases i
  exacts [(full.nonneg n).1, (full.nonneg n).2.1, (F.fast n).ge.trans' fun _ => mul_nonneg (by positivity) (div_nonneg (le_max_right ..) (by positivity)), (full.nonneg n).2.2,
    (e n).ge.trans' fun q => add_nonneg (add_nonneg (p _) (mul_nonneg b.le (C.classes.near.nonneg _))) (mul_nonneg b.le ((edge _).1.2 q)),
    (F.rest n).ge.trans' (add_nonneg (add_nonneg (F.pad.nonneg _).1 (smul_nonneg a.le (F.pad.nonneg _).2)) (smul_nonneg c.le F.frame.big.2))]

set_option maxHeartbeats 1600000 in
theorem Choices.Frame.IsServed.suffice {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H} {A : C.FilterPositions} {a 𝓛} {Φ : A.FarTestFamily a 𝓛} {π size letters q₂ q' cost η θ γ c β ψ} {M : Products.Lat.Margins}
    (h : F.IsServed a π size letters M.q q₂ q' (|A.y₁| + 1) M.C M.ε M.η cost η) (tied : C.IsTied) (full : F.frame.IsFull) (mesh : M.q' = q' * q₂ * M.q) (late : π.Late M size)
    (read : ∀ {E : Products.Lat.Stage F.frame} (𝒬 : Prime.Term.Query E), 𝒬.M = M → 𝒬.q₂ = q₂ → (F.densities a).Read c C.recurrence 𝒬 (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ))
    (nums : π.Suits c M (cost * 4) late.ζ) (pos : 0 ≤ cost) (fine : 0 < η ∧ 4 * (cost * 4) * η ≤ π.α / 384) (small : 24 * π.rows * π.α ≤ β * π.k * π.lift)
    (decides : ∀ rows shared, ∃ D, Prime.Yoneda.Decides C.surface.F (lin (Op (Far.Const C.L))) (Fin letters) rows shared π.rows late.c θ γ late.ζ D)
    (sum : Prime.Term.Decomposes C.tower.towerLevels C.recurrence (lin (Op (Far.Const C.L))) (Fin letters) _ (cost * 4) π.α η θ γ (π.ε M.C (cost * 4) M.ε) (2 * π.price c M.C + 3 * π.extra c M.C) ψ) :
    Products.Generic.Suffice M q₂ F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) β ψ := by
  intro E ν ν' p L R r g s t given
  obtain ⟨_, f, κ, h⟩ := h
  obtain ⟨S⟩ := Prime.nonempty_settled (E := E) (Model.isFinal _) (fun n => ⟨F.c n, (F.pos n).2.2, by
    rw [Products.Lat.Frame.deg, Submodule.coe_sum]
    refine le_trans ?_ (Finset.single_le_sum (a := .rest) (fun i _ => by simpa using F.full_nonneg full n i) (Finset.mem_univ _))
    simpa [Products.Lat.Frame.dir, F.rest] using add_nonneg (F.pad.nonneg (F.L n)).1 (smul_nonneg (F.pos n).1.le (F.pad.nonneg (F.L n)).2)⟩) (Prime.Term.groundConsts f) κ
  let := S.field
  obtain ⟨i, ⟨home⟩, same⟩ := Prime.Term.exists_commonClosureSquare f F S
  let 𝒬 : Prime.Term.Query S.stage := ⟨⟨full, S.taut⟩, ν, ν', p.copy ((S.copy.pow ν').pow ν), L, s, t, M, q₂⟩
  have hard : GaussianFoundations.Emb (lin (Op (Far.Const C.L))) home.k.lin := home.constEmb i
  obtain ⟨place, serves⟩ := h S home 𝒬 θ γ late same ⟨rfl, rfl, rfl, mesh, rfl, rfl⟩ _ hard decides
  obtain ⟨k, w, χ, mean, obeys⟩ := Prime.Term.Stand.obeys (serves := serves) (read 𝒬 rfl rfl) nums pos fine small
    (fun w j ⟨_, _, _, e⟩ => w.fixedBy_above home.hosts e (tied.1.exhausts.le_square j)) hard sum
  refine ⟨_, S.copy.trans 𝒬.ready.copy, k, w, χ, mean, fun j l => ?_⟩
  rw [p.copy_twice, (r j).copy_twice]; exact obeys ((r j).copy ((S.copy.pow ν').pow ν)) (g j) (given j l)

set_option maxHeartbeats 1600000 in
variable (G) in
theorem pieces : ∃ Θ : Choices G → Robustness.Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, letI Θ := Θ C
    ∀ [C.HasGrids], C.IsTied → C.total.NearlyContainsPolytopes → ∀ A : C.FilterPositions, ∀ᶠ r : ℝ in atTop, ∀ β > 0, ∀ᶠ j in atTop, ∃ n₁ R₁, IsPolytope R₁ ∧ R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant ∧
    ∀ (first : ∀ a, A.First a) (r₁ : ℕ), ∃ᶠ q in atTop, ∀ B : ℝ, ∀ K ≥ 1, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ j₂ in atTop, ∃ n R, IsPolytope R ∧ R ∘ C.total.val n ∈ Set.Icc 0 majorant ∧
      ∀ a 𝓛 (Φ : A.FarTestFamily a 𝓛), Φ.first = first a → ∃ p, ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
      ∀ F : C.Frame ![C.polytope Θ r j₂ + R ∘ C.total.val n, C.polytope Θ r j + R₁ ∘ C.total.val n₁] H, F.Has p →
        F.frame.r₁ = r₁ → F.frame.IsFull → (∀ ψ, F.frame.Bounds (Products.Lat.grid q 1 0 1) (F.τ₁ Φ ψ) B) →
        Products.IsAffineTestFamily F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) → Products.Lat.HasPieces F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) β q K ε := by
  have few (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ r in 𝓝[>] 0, a * r ≤ b := nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p)
  refine (exists_assembled_tests G).imp fun Θ => .imp_right (·.mono fun C h _ tied inscribes A => ?_)
  have wide (σ) := (eventually_gt_atTop (Products.Generic.side C.dim σ 0 + σ)).and (eventually_gt_atTop C.dim)
  obtain ⟨c, c0, read⟩ := C.exists_read A
  obtain ⟨U, -, r₀, pos, exceeds⟩ := Fibres.Polytope.true_exceeds C.T C.atlases.one (Θ C)
  filter_upwards [h tied inscribes A, eventually_ge_atTop r₀] with r h large β β0
  replace exceeds : ∀ᶠ j in atTop, ∀ {n R}, IsPolytope R → C.Exceeds (C.polytope (Θ C) r j + R ∘ C.total.val n) := exceeds.mono fun j h _ _ p =>
    ⟨U, exceeds_add (exceeds_larger h.1 ((one_le_div pos).2 large) (by rw [smul_smul, div_mul_cancel₀ _ pos.ne'])) (C.total.isConvex p)⟩
  filter_upwards [h β β0 (1024 * (C.dim + 1) * c), exceeds] with j ⟨n₁, R₁, poly₁, mem, h⟩ ex₁
  refine ⟨n₁, R₁, poly₁, mem, fun first r₁ => ((h first r₁).and_eventually (wide (r₁ + 5))).mono fun q ⟨⟨π, drift, small, ⟨t, mesh⟩, h⟩, side, room⟩ _ K one => ?_⟩
  obtain ⟨k0, Λ0, α⟩ := π.pos
  have K0 := zero_le_one.trans one; have q0 := Nat.zero_lt_of_lt side; have α0 := α.1
  obtain ⟨cost, big, h, suits⟩ := ((eventually_ge_atTop 1).and ((h K one).and ((tendsto_id.atTop_mul_const four_pos).eventually (π.eventually_suits c0 K0 drift.ge)))).exists
  have C0 : 0 ≤ cost := zero_le_one.trans big
  obtain ⟨η, (η0 : 0 < η), ⟨letters, h⟩, tiny, fine⟩ := (eventually_mem_nhdsWithin.and (h.and ((few (6 * (cost * 4)) α0).and (few (4 * (cost * 4)) (b := π.α / 384) (by positivity))))).exists
  obtain ⟨γ, γ0, consts⟩ := Prime.Term.exists_constants C.L (lin (Op (Far.Const C.L))) (Fin letters) (θ := η / (4 * (cost * 4) + 1)) (by positivity)
  have mem {ε} := π.ε_mem (e := ε) K0 (mul_nonneg C0 zero_le_four)
  have lim : Tendsto (π.ε K (cost * 4)) (𝓝[>] 0) (𝓝[>] 0) := (nhdsGT_basis 0).tendsto_right_iff.2 fun b p =>
    mem_of_superset (Ioo_mem_nhdsGT (mul_pos p k0)) fun _ i => ⟨(mem i.1).1, (mem i.1).2.trans_lt ((div_lt_iff₀ k0).2 i.2)⟩
  filter_upwards [self_mem_nhdsWithin, h, suits, lim.eventually (Prime.exists_decomposition (lin (Op (Far.Const C.L))) (Fin letters) (C := cost * 4) (θ := η / (4 * (cost * 4) + 1)) α (by linarith only [big]) η0 γ0
    (mul_div_cancel₀ _ (by positivity)).le tiny C.frob C.recurrence C.tower.towerLevels C.tower.nested (|A.y₁| + 1))] with ε (ε0 : 0 < ε) h ⟨δ, δε, suits⟩ sum
  obtain ⟨size, damps⟩ := exists_nat_ge (ε * (2 * π.rows : ℝ)⁻¹)⁻¹
  filter_upwards [h size, exceeds] with j₂ ⟨n, R, poly, mem, h⟩ ex
  refine ⟨n, R, poly, mem, fun a 𝓛 Φ e => (h a 𝓛 Φ e).imp fun p h => ?_⟩
  filter_upwards [h, read (Q := ![_, _]) (Fin.forall_fin_two.2 ⟨ex poly, ex₁ poly₁⟩) Φ] with H h read large F has e full _ _
  subst e
  refine ((h large F has rfl full).and_eventually (wide (F.frame.r₁ + F.frame.r₂ + 5))).mono fun q₂ ⟨⟨q', q'0, h⟩, side, wide⟩ => ⟨side, δ, δε.1, fun margin p => ?_⟩
  obtain ⟨⟨ζ, ζ0, _, depth, low, decides⟩, η', η'0, h, mem, suits⟩ := And.intro (consts π.rows (by positivity) δ δε.1 margin p) (eventually_mem_nhdsWithin.and (h.and suits)).exists
  refine ⟨(4 * Prime.Yoneda.size 1 depth + 13) * π.rows - 1, q', q'0, η', η'0, fun l slope ψ => ?_⟩
  refine Frame.IsServed.suffice (M := ⟨q, K, ε, δ, margin, _, _, η', l⟩) (c := c) (γ := γ) (θ := η / (4 * (cost * 4) + 1)) h tied full rfl
    ⟨ζ, depth, t, ⟨ζ0, q0⟩, ⟨one, δε, mem⟩, slope, (mul_comm ..).trans mesh.symm, ⟨by have := Nat.zero_lt_of_lt wide; positivity, dvd_mul_left ..⟩,
      (Nat.sub_one_add_one (by positivity)).symm, fun a le => ⟨(low a le).1,
      (low a le).2.1.trans (mul_le_mul_of_nonneg_right δε.2 (le_trans (by positivity) le)),
      (inv_le_of_inv_le₀ (by positivity) (damps.trans (le_add_of_nonneg_right zero_le_two))).trans (mul_le_mul_of_nonneg_left le ε0.le)⟩⟩
    (fun 𝒬 x y => read F 𝒬 (by rw [x]; exact room) (mul_pos q'0 q0) (by rw [x, y]; exact mul_right_comm ..) (y ▸ wide)) (suits ?_) C0 ⟨η0, fine⟩ small (decides _)
    (sum _ (by have := π.bound_pos c0.le K0; unfold Prime.Term.TestConstants.price Prime.Term.TestConstants.extra; positivity) ψ)
  linarith only [ζ0, (low 1 (inv_le_one_of_one_le₀ (mod_cast (by positivity : 0 < 2 * π.rows)))).2.1]

end FormsAsCovers.Summit.Main
