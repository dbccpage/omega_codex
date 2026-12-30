import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.ModulusFixedPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DataFromHypotheses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι}

omit [NeZero d] in
theorem multiple_bot {Y : X.Over} {M Q : Y.Mod H} {w} (m : IsMultiple w M Q) : IsMultiple (Y := Y) w (Products.GradedSubmodules.quot (⊥ : Products.GradedSubmodules M)) Q := by
  intro α β _ _ a b s
  let e (c) : M.obj c ≃ₗ[Y.Cᵐᵒᵖ] (Products.GradedSubmodules.quot (⊥ : Products.GradedSubmodules M)).obj c := (Submodule.quotEquivOfEqBot _ rfl).symm
  exact (m a b s).trans (congrArg _ (Yoneda.len_congr (.piCongrRight (e <| a ·)) (.piCongrRight (e <| b ·)) fun v => funext fun j => by
    simp only [Model.block, LinearEquiv.piCongrRight_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]; rfl))

omit [NeZero d] in
theorem convex_sum (n) {x : Dir → ℝ} (p : ∀ i, 0 ≤ x i) : Cv (∑ i, x i • F.dir i n).1 := by
  rw [Submodule.coe_sum]; exact (convex P).Convex.sum_mem fun i _ => Limit.Divisors.smul_mem (p i) (by simpa [F.deg_by] using! F.convex_deg (i.by 1) n)

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}

set_option maxHeartbeats 3200000 in
theorem Job.eventually_isSlim (J : Job h ν ν') (pos : J.g.Pos) (big : ∀ n, X.IsBig (F.deg 1 n))
    (f : A.model.Lower X pull) (𝔽 : CoverField 𝕃) [IsCover 𝔽] : ∀ᶠ K : ℝ in atTop, ∃ V, ∃ S ∈ F.𝒰, ∀ ε > 0, ∃ θ > 0, ∀ n ∈ S,
    ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared count apart inf} {κ : Type} [Fintype κ] {t γ D α b C}
      {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽} (T : J.Data z (rows := rows) (shared := shared) count apart inf κ t γ D α b n Φ),
      Φ.Fits F z count apart inf C n α (J.β n) J.L.f → ∀ {Ω : Type} [OpField Ω] {φ : Φ.U.F →ₒ Ω} {W : Yoneda.Plane Φ.Λ.exchange φ Φ.baseComparison₃.reserved}, W.HasPencils →
        T.bed.inner.IsSlim (K • F.deg 1 n) (Φ.baseComparison₃.deg (Φ.guest.s.exp⁻¹, Φ.guest.t.exp⁻¹)) V θ ε := by
  have : Nonempty Dir := ⟨.one⟩
  obtain ⟨⟨i, least⟩, m0, -, -, total⟩ := And.intro (Finite.exists_min J.g) J.pos
  have f0 : (0 : ℝ) ≤ J.L.f := by positivity
  have g0 := pos i; have s0 := FormsAsCovers.Near.Diagonal.scale_pos (L := 𝕃)
  choose! γ γ0 small using fun δ (p : (0 : ℝ) < δ) => exists_between (lt_min one_pos (show 0 < δ / 170 by positivity))
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun j => eventually_ge_atTop (J.g j + J.L.f + 1 : ℝ)] with K K0 large
  refine (Yoneda.exists_isSlim ((E.pow ν').pow ν) (μ := J.g i / 3) (Λ := 2 / J.ω.total J.site) (r := (γ · ^ 3 / 7 * FormsAsCovers.Near.Diagonal.scale 𝕃))
    ⟨by positivity, by grw [least .slow, J.legs.1]; norm_num⟩ K0 1 (by positivity) fun δ p => by have := γ0 δ p; positivity).imp fun V => .imp fun S => .imp_right fun all ε ε0 => ?_
  obtain ⟨θ, all, (θ0 : 0 < θ)⟩ := ((all _ (half_pos ε0)).and self_mem_nhdsWithin).exists
  refine ⟨θ * (J.g i / 3) / K, by positivity, ?_⟩
  intro n mem Γ _ _ _ _ _ z rows shared count apart inf κ _ t _ D α b C _ home Φ T s Ω _ φ W plane
  have pencils := Φ.base.hasPencils Φ.U Φ.Λ Φ.dom
  have leg (Y : X.Over) {k : ℕ} (p : 0 < k) : Generic.IsPencil Y (Φ.baseComparison₃.deg (k, 0)) ∧ Generic.IsPencil Y (Φ.baseComparison₃.deg (0, k)) :=
    ⟨by simpa [Yoneda.axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y 0 (Nat.cast_pos.2 p), by simpa [Yoneda.axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y 1 (Nat.cast_pos.2 p)⟩
  obtain ⟨U, eU⟩ : ∃ U, Φ.baseComparison₃.deg ((J.β n + 1 : ℕ), (α + 1 : ℕ)) = U := ⟨_, rfl⟩
  obtain ⟨⟨-, a₁, a₂⟩, -, b₁, b₂⟩ := And.intro (s.same (α + 1) (J.β n + 1)) (s.same 1 0)
  rw [show Φ.baseComparison₃.legs true _ = U from eU, show s.Λ _ = F.slow.deg n + (J.L.f : ℝ) • F.fast.deg n by
    rw [← s.slow, ← show _ = (J.L.f : ℝ) • F.fast.deg n from s.fast.trans (F.deg_by ..), ← map_smul, ← map_smul, ← map_add]; simp] at a₁ a₂
  rw [Nat.cast_one, Nat.cast_zero, (eq_inv_smul_iff₀ α.cast_add_one_ne_zero).2 s.slow] at b₁ b₂
  have inv : (α + 1 : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  generalize (α + 1 : ℝ)⁻¹ = r at inv b₁ b₂
  have key {u v : Deg H} (c : Cv u.1) (x y a b : ℝ) (p : ∀ j, 0 ≤ x + y * J.g j + min a 0 + min b 0)
      (e : v = u + (x • F.deg 1 n + y • F.deg J.g n + a • F.fast.deg n + b • F.slow.deg n)) : Cv v.1 := by
    have k := convex_sum (F := F) n (x := fun j => x + y * J.g j + (if j = .fast then a else 0) + if j = .slow then b else 0) fun j => (p j).trans (by gcongr <;> split <;> simp)
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Fintype.sum_ite_eq'] at k
    rw [e]; exact c.add (by simpa [Products.Lat.Frame.deg, Finset.smul_sum, mul_smul] using! k)
  have start : Prime.Ends.corner F J.g n (Φ.baseComparison₃.legs true) = F.deg J.g n - F.slow.deg n + Φ.baseComparison₃.legs true (1, 0) := by
    simp [Prime.Ends.corner, Products.Lat.Frame.deg, Products.Lat.Frame.dir, show (Finset.univ : Finset Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl, J.legs.1]; module
  rw [← mul_div_cancel₀ ε two_ne_zero]
  refine all n mem (Z := ⊥) (E := {0}) (p := J.β n + 1) (q := α + 1) ⟨T.V.w, T.V.pos, by rw [T.bed.eq]; exact T.V.isBed.2.1, by rw [T.bed.eq]; exact multiple_bot T.V.isBed.1, T.bed.R, T.bed.bed.few⟩
    (Nat.succ_pos _) (Nat.succ_pos _) (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) ((T.weight.trans_le T.mem.2).trans_eq (by ring))) m0)
    ⟨⟨(leg _ (Nat.succ_pos _)).1, (leg _ (Nat.succ_pos _)).2⟩, ⟨(leg _ (Nat.succ_pos _)).1, (leg _ (Nat.succ_pos _)).2⟩, fun j => ?_, big n, ?_⟩ pencils (by positivity) (by positivity)
    (fun δ p => Φ.guest.plumbs z count apart Φ.Λ (γ0 δ p) (lt_min_iff.1 (small δ p)) _)
    (fun a c => (pencils.ample T.bed.bed.tidy F.big _ (by rw [add_sub_assoc]; exact c.add T.high)).spells plane) (h.taut_pow ν ν' n) 
    (fun a b x r k => by specialize k 0 rfl; rw [add_zero, add_zero] at k; simpa using le_self_add.trans k) rfl T.bed.bed.cvx ?_
  · change _ * (_ * (((h.stage.pow ν').pow ν).unit n)) = _; push_cast; ring
  · simp only [← map_nsmul, Prod.smul_mk, smul_zero, nsmul_eq_mul (2 ^ j) (_ : ℝ), ← Nat.cast_mul, mul_zero]
    exact ⟨(leg _ (by positivity)).1.imp_right fun ⟨_, h⟩ => ⟨_, h⟩, (leg _ (by positivity)).2.imp_right fun ⟨_, h⟩ => ⟨_, h⟩⟩
  · rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, eU]
    exact key a₁ K 0 (-J.L.f) (-1) (fun j => by simp [f0]; linarith only [large j, show (0 : ℝ) ≤ J.g j by positivity]) (by module)
  rintro _ rfl
  rw [start, eU]
  exact ⟨key (u := _ + _) (Limit.Divisors.add_mem a₂ b₂) (-J.g i) 1 J.L.f r (fun j => by simpa [inv.1, f0] using least j) (by module),
    key (u := _ + _) (Limit.Divisors.add_mem a₁ b₁) K (-1) (-J.L.f) (-r) (fun j => by simp [inv.1, f0]; linarith only [large j, inv.2]) (by module)⟩

end FormsAsCovers.Summit.Prime.Term
