import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.TubeHulls
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.TubePointSequence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PolynomialOperators
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Lattices Leaf Leaf.Column RankTwoForms.Congruence.Rows
open RankTwoForms.Integers (Model DegreeLe)

section
variable {τ : Scale} {L K : Lin} [Tensor L] [Tensor K] {𝒜 : Acts (.N τ) Adm L} {ℬ : Acts (.N τ) Adm K} [𝒜.Faithful] [ℬ.Faithful] {x : Galois.Point L K}
  (h : ∀ {a}, Entries Adm a → x (𝒜.act a).graph = (ℬ.act a).graph)
include h

theorem point_oper {T} (o : IsOper Adm T) : x (𝒜.oper Unit Unit T).range = (ℬ.oper Unit Unit T).range ∧ x (𝒜.oper Unit Unit T).ker = (ℬ.oper Unit Unit T).ker := by
  have g : x (𝒜.oper Unit Unit T).graph = (ℬ.oper Unit Unit T).graph := by
    rw [Acts.oper, Acts.oper, 𝒜.op_eq_act _ (fun i u => u.cast (by simp)) (fun _ _ => Acts.monomials_emb ..) o.block,
      ℬ.op_eq_act _ (fun i u => u.cast (by simp)) (fun _ _ => Acts.monomials_emb ..) o.block]
    exact h ((o.block (Q := .N τ)).submatrix ..)
  have r : rk (𝒜.oper Unit Unit T).range = rk (ℬ.oper Unit Unit T).range :=
    tendsto_nhds_unique (Acts.Faithful.ratio_rank _ _ o.block) (Acts.Faithful.ratio_rank _ _ o.block)
  generalize 𝒜.oper Unit Unit T = a, ℬ.oper Unit Unit T = b at *
  have e {L : Lin} (a : L.Map Unit Unit) : a.graph.map .snd = a.range ∧ a.graph.comap .inl = a.ker := by
    rw [Lin.Map.ker, Lin.Map.preimage, Lin.Sub.relPreimage_bot, Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top]; exact ⟨rfl, rfl⟩
  exact ⟨(eq_of_le_of_rk_le (by simpa [g, e] using x.map_le (f := .snd) a.graph) (by simp [r])).symm,
    eq_of_le_of_rk_le (by simpa [g, e] using x.comap_le (f := .inl) a.graph) (by rw [x.rk_eq]; linarith [a.rk_ker_add_range, b.rk_ker_add_range])⟩

theorem point_polys (v) : x (𝒜.polys Unit v) = ℬ.polys Unit v := (point_oper h (.jet (.adm 0) _)).1

theorem point_kernel (c ε) : x (𝒜.kernel Unit 1 c ε) = ℬ.kernel Unit 1 c ε := by
  have top : 𝒜.polys Unit 1 = ⊤ := eq_of_le_of_rk_le le_top (by rw [𝒜.rk_polys] <;> simp)
  simpa [Acts.kernel, Acts.jet, ← point_polys h, top] using (point_oper h (.jet (.adm c) _)).2

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ F : Far W} {𝓜 : Model S Y Φ} {σ : F.I → Leg} (𝒱 : Visit 𝓜 F σ)

namespace Visit

abbrev K (i : F.I) : Lin := (𝓜.reduction (𝒱.x i)).K
abbrev T (i : F.I) : Setting (𝒱.K i) 𝓜.leaf := ⟨𝒱.sheets i, 𝒱.ρ i, 𝒱.inside i, 𝒱.radii i, 𝒱.passes.le i⟩

theorem prime : ∀ᶠ i in F.𝒰, (𝒱.T i).V.p = F.p i := 𝒱.x_eq.mono fun i e => (𝓜.reduction _).p_eq.trans (by rw [e])

abbrev leaves : Leaves F Y.toRules 𝓜.frame 𝓜.leaf where
  K := 𝒱.K
  T := 𝒱.T
  prime := 𝒱.prime
  linked := 𝒱.linked
  tendsto_κ := 𝒱.tendsto
  passes := 𝒱.passes
  world i := reductionPointAt 𝓜 (𝒱.x i)
  test := 𝒱.x_eq.mono fun i e _ p _ _ _ _ m X => ((𝓜.reduction _).test_compatible m X p).trans (by rw [e])
  sites := 𝓜.sites_frame.symm
  polys _ := point_polys (𝓜.reduction _).point_act
  kernel _ _ _ := point_kernel (𝓜.reduction _).point_act ..
  member i := nearMember 𝓜 (σ i)
  sites_member _ _ := 𝓜.sites_member _
  sized _ _ := ⟨one_half_pos, by simp [𝓜.r_member], sharp_nearMember 𝓜 _ _ _⟩
  honest := 𝒱.honest

abbrev tubes : Tubes F Y.toRules Pt :=
  { 𝒱.leaves with
    radii := 𝒱.radii
    𝒱 i := (𝒱.sheets i).point (𝒱.ρ i)
    value i z m := (𝒱.T i).V.tube (nearMember 𝓜 (σ i) m) z
    on_value i z m := 𝓜.sites_member _ ▸ (𝒱.T i).V.on_tube (nearMember 𝓜 (σ i) m) z }

theorem rule {O : F.I → Sys Ω} {A : F.I → _} {X : F.I → _} {r a b : F.I → ℝ} {n₁ n₂ : ℝ}
    (h : ∀ᶠ i in F.𝒰, 𝓜.Has (O i) (A i) (X i) ∧ (O i).rank = r i ∧ (O i).Over S.const ⊤ ∧ DegreeLe S (O i) 1 (a i) ∧ DegreeLe S (O i) 0 (b i) ∧
      (X i).Sharp 𝒱.H fun _ => b i)
    (ta : Tendsto (fun i => a i / (F.p i : ℕ)) F.𝒰 (𝓝 n₁)) (tb : Tendsto (fun i => b i / (F.p i : ℕ)) F.𝒰 (𝓝 0))
    (large : Tendsto (fun i => b i / √(F.p i : ℕ)) F.𝒰 atTop) : (𝒱.leaves.primes n₁ n₂).Rule X r fun i => (𝒱.T i).κ * b i := fun d lt H => by
  filter_upwards [Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((show Continuous fun η => (1 + η) * ((1 + η) * n₁) by fun_prop).tendsto' 0 n₁ (by simp) (gt_mem_nhds lt))]
    with η ⟨η0, η1⟩ (lt : _ < d)
  let C := max 0 (𝓜.slack η)
  filter_upwards [h, 𝒱.prime, 𝒱.deep, large.eventually_ge_atTop |H|, large.eventually_ge_atTop 1, (F.tendsto_real.const_mul_atTop η0).eventually_ge_atTop 24,
    (((ta.const_mul (1 + η)).add (tb.const_mul (C * (1 + 560 / η ^ 2)))).const_mul (1 + η)).eventually_lt_const (u := d) (by simpa using lt)]
    with i ⟨has, rank, o, da, db, sharp⟩ prime ⟨ρ0, deep⟩ big one p24 lt
  have p := prime_pos (F.p i)
  have κ0 : 0 < (𝒱.T i).κ := sub_pos.2 (𝒱.inside i)
  have b1 : 1 ≤ b i := (Real.one_le_sqrt.2 (mod_cast (F.p i).2.pos)).trans ((one_le_div (by positivity)).1 one)
  have le : |H| ≤ (𝒱.T i).κ * b i := big.trans (div_le_of_le_mul₀ (by positivity) (by positivity) (by unfold Setting.κ; nlinarith))
  rw [← rank]
  refine Place.powerRule (𝒱.sheets i) (𝒱.linked i) (𝒱.T i).le ρ0 o.pos (mean_r has (𝒱.T i).le) (a := (1 + η) * a i) (b := b i) (C := C) (fun k k0 => ?_) sharp η0 η1
    (by linarith [neg_abs_le H]) (by positivity) (le_max_left ..) (prime ▸ p24) (𝒱.inside i) ?_
  · obtain ⟨B, has⟩ := has_pow has k0
    refine ⟨1, fun _ _ => rfl, fun m m0 t t0 𝒰 u => ((𝓜.reduction _).algebraic (𝓜.copy 1 (fun _ _ => rfl) has) (o.pow k).pos (degreeLe_pow o da k0)
      (degreeLe_pow o db k0) η η0 m m0 t t0 𝒰 u).mono fun v h δ q => (h δ q).mono fun ε ⟨E, d, β, s, h⟩ => ⟨E, d, β, s.mono fun R s => ⟨?_, s.2⟩, by simpa using h⟩⟩
    exact { s.1 with le := s.1.le.trans (by dsimp only; grw [le_max_right 0 (𝓜.slack η), mul_left_comm]) }
  · have : ((𝒱.T i).κ * b i + H) / (𝒱.ρ i - (𝒱.sheets i).critical) ≤ 2 * b i := (div_le_iff₀ κ0).2 (by linarith [le_abs_self H])
    grw [this, show 2 * b i + b i + 1 ≤ 4 * b i by linarith, show (𝓜.reduction (𝒱.x i)).place.p = _ from prime]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left lt p)
    field_simp; ring

end Visit
end RankTwoForms.Congruence
