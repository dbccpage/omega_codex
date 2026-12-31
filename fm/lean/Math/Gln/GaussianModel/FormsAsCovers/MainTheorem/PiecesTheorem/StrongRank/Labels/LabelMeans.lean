import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DensityMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.StrongTestOfKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open Filter Topology
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand.Variety Powers Closed
open Products.Lat (Stage Mult Dir)
open Products.Steps (tick)
open Fibres.Finer.FibreRefinement (DensityRay Finally)
local notation "Cvx" => Grand.Limit.IsConvex

theorem Strong.HasRoundings.scaled {P : Type} [Grand.Limit.Divisors P] {d} [NeZero d] {X : Model P d} {Y : X.Over} {H} {V : Prime.Ends.Wide Y H} {Z J h z z' o α β 𝒯 χ η a} {c : ℝ}
    (k : HasRoundings (V := V) Z J h z z' o α β 𝒯 χ η (a * η)) (pos : 0 < c) : HasRoundings (V := V) Z J h z z' o α β (fun h => (c • ·) '' 𝒯 h) χ η (c * a * η) :=
  k.imp fun _ => .imp_right fun all _ _ m p ray whole _ _ top rows => (all ray whole top rows).mono fun i => .imp fun T => .imp_right fun close θ ⟨τ, mem, e⟩ => by
    have := mul_le_mul_of_nonneg_left (close (c⁻¹ • θ) (by rwa [smul_comm, ← e, inv_smul_smul₀ pos.ne'])) pos.le
    rwa [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm _ c⁻¹, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 pos), mul_inv_cancel_left₀ pos.ne',
      ← mul_assoc c] at this

namespace Prime.Term.Job
open Grand
variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {h : Ends.Ready E} {ν ν' : Mult ι}
  {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ₀ γ₀ : ℝ} {D steps b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i}
  {Φ : Floor H f home 𝔽} (T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ) {u v : Deg H} {𝒱 : Ultrafilter ℕ} {θ : ℕ → ℕ → Transport.Test H} {a : ℝ}
  (ω : DensityRay X 𝒱 (J.ω.step • J.𝔥 n) u v θ a) (k : ℕ)

variable (J) in
def worst (r : ℝ) : ℝ := J.K * ((J.level + 1 + J.K) * J.M.ε + 5 * r)

theorem le_K : J.M.C + 9 ≤ J.K := by have := J.margins.1; unfold Job.K cost; rw [add_assoc]; exact le_add_of_nonneg_left (by positivity)

variable (J) in
theorem convex_step {t : ℚ≥0} {U} (e : (J.ω.step / J.ω.q : ℚ≥0) = t) (k : Cvx ((F.deg (Dir.one.by t) n).1 - U)) : Cvx ((J.ω.step • J.𝔥 n).1 - U) := by
  rw [show J.ω.step • J.𝔥 n = F.deg (Dir.one.by t) n + J.ω.step • J.e n by simp only [J.step, F.deg_by, ← e]; push_cast; module, Submodule.coe_add, add_sub_right_comm]
  exact k.add ((convex P).Convex.nsmul_mem (J.tiny.2 n).1 _)

namespace Data

include T in
theorem isBase (three : 2 < d) (v) (pos : 0 ≤ v) : Ends.IsBase (d := d) (J.𝔥 n) (Φ.baseComparison₃.deg v) := by
  obtain ⟨k, k0, -, le⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_div_const (Nat.cast_pos.2 (NeZero.pos d))).eventually
    ((J.ample n).2.1.eventually (Φ.baseComparison₃.deg v)))).exists
  have d0 := NeZero.pos d
  refine ⟨Φ.baseComparison₃.isConvex pos, ⟨k, k0, ?_⟩, fun c => (Φ.base.hasLegs Φ.U Φ.Λ Φ.dom).exists_lt three c (J.ample n).2.1.nef (J.ample n).1 v⟩
  rw [show J.𝔥 n - (d / k : ℝ) • Φ.baseComparison₃.deg v = (d / k : ℝ) • ((k / d : ℝ) • J.𝔥 n - Φ.baseComparison₃.deg v) by match_scalars <;> field_simp]; exact Limit.IsConvex.const_mul le (by positivity)

include T in
theorem isChain (three : 2 < d) : Yoneda.IsChain (E.Y n) (J.ω.level d · • J.𝔥 n) := 
  Ends.isChain (J.ample n).2.1.nef (fun c => ((T.isBase three 1 zero_le_one).2.2 c).imp fun p => (Φ.baseComparison₃.nonneg zero_le_one p).trans_lt) _

theorem zeta_le : 8 * J.ζ ≤ J.M.ε * T.m' := J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 (J.margins.2.1.1.le.trans J.margins.2.1.2))

abbrev error (U : (home.tame z count apart).L.Sub Unit) : ℝ := J.K * (T.V.excess J.M.l U + J.K * (J.M.ε * T.m'))

theorem mass_pos : 0 < T.m' := T.mem.1.trans_lt' (div_pos J.pos.1 (mul_pos two_pos J.pos.2.2.2))

theorem error_le {r : ℝ} (large : 1 ≤ r * T.m') (U) : T.error U ≤ J.worst r * T.m' := by
  have := J.le_K; have := J.margins.1
  rw [worst, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  linarith only [T.V.excess_le J.slope ⊤ U, T.top, large, dist_eq_rk ⊤ U, rk_le_one (⊤ ⊔ U), rk_nonneg (⊤ ⊓ U)]

theorem Rounds.le_error {T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ} {dividingLine U g Q} (r : T.Rounds dividingLine U g Q) : 8 * J.ζ ≤ J.M.ε * T.m' ∧ J.M.ε * T.m' < T.error U ∧
    J.M.C * (g + J.M.C * J.M.ε) * T.m' ≤ T.error U ∧ ∀ U', dist U U' ≤ 8 * J.ζ → J.M.C * (T.V.excess J.M.l U' + (J.M.C * J.M.ε + 2 * J.M.δ) * T.m') < T.error U := by
  obtain ⟨one, ⟨δ0, δ⟩, -⟩ := J.margins
  have m0 := T.mass_pos; have K := J.le_K; have e0 := mul_pos (δ0.trans_le δ) m0
  have ζ := J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 (δ0.le.trans δ))
  replace δ := mul_le_mul_of_nonneg_right δ m0.le
  have gain := mul_le_mul_of_nonneg_right r.gain.1 m0.le
  have pos : 0 ≤ T.V.excess J.M.l U + (J.M.C + 7) * (J.M.ε * T.m') := by linarith only [gain, r.gain.2, ζ, δ]
  have key {x} (l : x ≤ T.V.excess J.M.l U + (J.M.C + 8) * (J.M.ε * T.m')) : J.M.C * x < T.error U :=
    (mul_le_mul_of_nonneg_left l (by positivity)).trans_lt (mul_lt_mul'' (by linarith only [K]) (by gcongr; linarith only [K]) (by positivity) (by linarith only [pos, e0]))
  exact ⟨ζ, (le_mul_of_one_le_left e0.le one).trans_lt (key (by linarith only [pos])), (mul_assoc ..).trans_le (key (by linarith only [r.gain.2, ζ, δ, e0])).le,
    fun U' near => key (by linarith only [T.V.excess_le J.slope U U', near, ζ, δ, e0])⟩

theorem Rounds.irr_le {T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ} {dividingLine U g Q} (r : T.Rounds dividingLine U g Q) : (T.V.tuple T.V.poles).irr U ≤ T.error U := by
  have := mul_nonneg (show 0 ≤ J.K by linarith only [J.le_K, J.margins.1]) J.pos.2.1.le
  unfold error; linarith only [r.irr, this, J.pos.2.1]

def Gives (Z : ∀ a, Submodule (E.Y n).flat.Cᵐᵒᵖ (T.V.L.wide.obj a)) (e y δ : ℝ) : Prop := 
  ∀ ⦃shows : Fin (d + 1) → (∀ a, Submodule (E.Y n).flat.Cᵐᵒᵖ (T.V.L.mod.obj a)) → Prop⦄ ⦃x : Fin (d + 1) → ℝ⦄, ∀ γ ≥ roundingConstCost d * e, (∀ r, shows r Z) →
  (∀ r : Fin (d + 1), Fibres.Finer.FibreRefinement.IsWorthy Φ.baseComparison₃ T.V.L (J.ω.step • J.𝔥 n) (k • J.𝔥 n + Ends.corner F J.g n (Φ.baseComparison₃.legs true)) u v (d + 2 + r.1) ω.test ω.ray (shows r) (x r) γ
    (a * Fibres.Finer.FibreRefinement.densityMeasureCostConstant d * γ)) →
  |∑ r, Generic.twistWeights d (d + 2) r * x r - y| ≤ (∑ r, |Generic.twistWeights d (d + 2) r|) * (a * Fibres.Finer.FibreRefinement.densityMeasureCostConstant d * γ + a * γ) + δ

variable {ω k} in
set_option maxHeartbeats 800000 in
theorem gives {𝒯 Z S Q} {η y δ : ℝ} (inside : ω.IsIn steps (J.β n) 𝒯) (kept : Summit.Strong.KeptOff (V := T.V.L.wide) Z S) (few : S.Countable)
    (mirrored : ∀ (r : Fin (d + 1)) (j : Site ↪ Site), (∀ t, j t ∉ S) → T.Mirrored u v 𝒯 a (k + (d + 2 + r.1) * J.ω.step) η Z j Q)
    (near : Finally 𝒱 fun m j _ _ => |T.V.w * θ m j (Products.Rough.shift (Ends.corner F J.g n (Φ.baseComparison₃.legs true) + k • J.𝔥 n) Q.obj.chi) - y| ≤ δ) : T.Gives ω k Z (T.m' * η) y δ := by
  intro shows x γ le mem worthy
  choose j off worth using fun r => worthy r (few.preimage Φ.baseComparison₃.free.injective)
  have out (r t) : (j r).trans Φ.baseComparison₃.free t ∉ S := off r ⟨t, rfl⟩
  refine inside.sum ω (Y := E.Y n) (J.ample n).2.2.nef (V := T.V.L.wide) (Z := Z) (J := fun r => (j r).trans Φ.baseComparison₃.free) (η := γ) (A := fun _ => ⊤)
    (U := fun r => ⟨Z, fun a b x _ => (kept.subs (out r)).2 a b x⟩) (fun _ _ => rfl) (fun _ => rfl) (fun r => ?_) (fun r => ?_) near
  · have := mirrored r _ (out r)
    rw [Mirrored, add_smul, mul_smul, ← add_assoc] at this
    exact this.imp fun _ => .imp_right fun all _ _ _ _ ray whole _ _ top rows => (all ray whole top rows).mono fun _ ⟨R, mirrors, close⟩ =>
      ⟨R.weaken le le_rfl, mirrors, fun θ m => (close θ m).trans (mul_le_mul_of_nonneg_left le ω.pos.le)⟩
  rw [add_comm (Ends.corner ..), add_comm (k • J.𝔥 n + _)]; exact worth r (kept.subs (out r)) (mem r)

def GivesAll (e y δ : ℝ) : Prop := T.Gives ω k (fun _ => ⊥) e y δ

def Pins {Ω : Type} [OpField Ω] {ψ : _ →ₒ Ω} (line : Yoneda.Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved) (U : (home.tame z count apart).L.Sub Unit) (e y δ : ℝ) : Prop :=
  ∃ (U' : _) (g : _) (Z : _) (G : T.twists.Pinned (V := h.all ν ν' n) (J.N n).1 line U' g Z), dist U U' ≤ 8 * J.ζ ∧ ∀ᶠ t in atTop, T.Gives ω k (G.shown (F.deg (J.site.far t) n)) e y δ

end Data

variable (J) in
def bulk (r : ℝ) : ℝ := J.M.C ^ 2 * (1 + J.M.ε) + 4 * max (J.worst r) J.M.ε

variable (J f 𝔽 z count apart inf κ θ₀ γ₀ D) in
set_option maxHeartbeats 1600000 in
theorem eventually_gives (three : 2 < d) (pos : J.g.Pos) {p : Deg H} {𝒯 U} {a s : ℝ} (norm : Summit.Strong.HasNorm X 𝒯 U ∅ p a) (a0 : 0 < a) (cv : Cvx p.1)
    (tall : Summit.Strong.DominatesPolarisation F p fun n => J.ω.step • J.𝔥 n + (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n)) (has : ∀ n, Cvx ((J.ω.step • J.𝔥 n).1 - U))
    (long : ∀ n, ∃ t : ℝ, Cvx (t • (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n) - p).1) {k} (fits : k + (2 * d + 2 + labelCount d) * J.ω.step ≤ J.ω.q) (s0 : 0 < s) (μ r : ℝ) (b : ℕ) :
    ∀ᶠ n in F.𝒰, ∀ {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝔽} {steps} (T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ) {u v θ 𝒱} {c δ : ℝ}
      (ω : DensityRay X 𝒱 (J.ω.step • J.𝔥 n) u v θ (c * a)) (y : (((h.stage.pow ν').pow ν).Y n).Cx H → ℝ), T.HasLegs u v → ω.IsIn steps (J.β n) (fun h => (c • ·) '' 𝒯 h) → 0 < c →
      1 ≤ r * T.m' → (∀ ⦃V⦄, Transport.IsThick V → Products.Rough.IsTame (F.deg 1 n) (min s (b + 1 : ℝ)⁻¹) (max μ b * ((h.stage.pow ν').pow ν).unit n) V →
        (∀ j ∈ Set.Icc 1 J.M.q, ∀ᶠ i in atTop, Tests.Mods.row V (F.deg ((J.site.row J.M j).far i) n) ≤ J.bulk r * J.m * J.site.unit n i) →
        Finally 𝒱 fun m j _ _ => |T.V.w * θ m j (Products.Rough.shift (Ends.corner F J.g n (Φ.baseComparison₃.legs true) + k • J.𝔥 n) V.obj.chi) - y V| ≤ δ) →
      (∀ V, Products.Rough.IsTame (F.deg 1 n) s (μ * ((h.stage.pow ν').pow ν).unit n) V →
        J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (fun _ => J.site.rel) (J.M.η * J.m) n V → T.GivesAll ω k (T.m' * J.M.ε) (y V) δ) ∧
      ∀ {dividingLine} U g V, T.Rounds dividingLine U g V → T.Pins ω k dividingLine.line U (T.error U) (y V) δ := by
  obtain ⟨⟨one, ⟨δ0, δ⟩, η0, η⟩, m0, -⟩ := And.intro J.margins J.pos
  have e0 := δ0.trans_le δ
  have mirrored (t : Fin (d + 1)) := J.eventually_mirrored f 𝔽 z count apart inf κ θ₀ γ₀ D three pos norm a0 cv tall has long (k := k + (d + 2 + t.1) * J.ω.step)
    (s := min s (b + 1 : ℝ)⁻¹) (by grw [t.is_le, ← fits]; exact le_of_eq (by ring)) (by positivity) e0 (max μ b) (max (J.worst r) J.M.ε)
  refine (eventually_all.2 mirrored).mp (((Set.finite_Icc 1 J.M.q).eventually_all.2 fun j o => J.stable.size j o.2).mono ?_)
  intro n size mirrored i home Φ steps T u v θ 𝒱 c _ ω y legs inside c0 mass near
  have m1 := T.mass_pos; have w0 := ((h.stage.pow ν').pow ν).pos n
  have : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  have chain := T.isChain three
  unfold bulk at near
  have weaker {V : (((h.stage.pow ν').pow ν).Y n).Cx H} {t m} (tame : Products.Rough.IsTame (F.deg 1 n) t (m * ((h.stage.pow ν').pow ν).unit n) V) (x : min s (b + 1 : ℝ)⁻¹ ≤ t)
      (y : m ≤ max μ b) : Products.Rough.IsTame (F.deg 1 n) (min s (b + 1 : ℝ)⁻¹) (max μ b * ((h.stage.pow ν').pow ν).unit n) V := fun θ o =>
    (tame θ o).trans (mul_le_mul (mul_le_mul_of_nonneg_right y w0.le) (Real.rpow_le_rpow_of_exponent_ge o.1 o.2 x) (Real.rpow_nonneg o.1.le _) (mul_nonneg (by positivity) w0.le))
  refine ⟨fun V tame rounds => ?_, fun {dividingLine} U g V rounds => ?_⟩
  · replace tame := weaker tame (min_le_left ..) (le_max_left ..)
    refine T.gives (S := ∅) inside (fun _ _ _ _ _ => bot_le) Set.countable_empty
      (fun t j _ => Strong.HasRoundings.scaled (pos := c0) <| (mirrored t T legs tame _ ⟨le_rfl, le_max_right ..⟩ (mul_le_mul_of_nonneg_right η m0.le)).1 rounds j) (near rounds.1 tame ?_)
    refine fun j o => (Prime.Term.rows_le (S := J.site) (M := J.M) (Z := fun _ => J.site.rel) rounds ((Set.finite_Icc ..).eventually_all.2 size) j o).mono fun i l =>
      l.trans (mul_le_mul_of_nonneg_right ?_ (J.site.unit_pos n i).le)
    grw [← le_max_right, η, add_mul, mul_assoc 4]; gcongr; nlinarith only [one, e0]
  obtain ⟨⟨-, low, gain, close⟩, ⟨_, s0, m, le, tame⟩, U', Z, dist, ⟨G⟩, same, model⟩ := And.intro rounds.le_error (And.intro rounds.tame rounds.model)
  replace tame := weaker tame (min_le_of_right_le (inv_le_of_inv_le₀ s0 ((le_of_max_le_left le).trans (by simp)))) (le_max_of_le_right (le_of_max_le_right le))
  have top := (div_le_iff₀ m1).2 (T.error_le mass U)
  replace gain : J.M.C * (g * J.m + J.M.C * J.M.ε * J.m) ≤ T.error U / T.m' * J.m := le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right ((le_div_iff₀ m1).2 gain) m0.le)
  replace low := (le_div_iff₀ m1).2 low.le
  refine ⟨U', _, _, G, dist, (eventually_all.2 fun t => (mirrored t T legs tame _ ⟨low, le_max_of_le_left top⟩ gain).2 G model same (δ.trans low)
    ((close U' dist).trans_eq (div_mul_cancel₀ _ m1.ne').symm)).mono fun t all => ?_⟩
  rw [← mul_div_cancel₀ (T.error U) m1.ne']
  exact T.gives inside (fun _ _ _ => G.keeps_shown) (G.few.1.union (G.few.1.image _)) (fun r j o => Strong.HasRoundings.scaled (all r j o) c0) <|
    near model.1 tame fun j o => (rounds.sizes j o).mono fun i l =>
    l.trans (mul_le_mul_of_nonneg_right (by grw [gain, top, ← le_max_left]; exact le_of_eq (by ring)) (J.site.unit_pos n i).le)

end Prime.Term.Job
end FormsAsCovers.Summit
