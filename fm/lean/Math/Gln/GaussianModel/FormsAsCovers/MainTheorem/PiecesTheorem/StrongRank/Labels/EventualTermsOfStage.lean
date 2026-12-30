import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ThickRoundingOfGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SmallTwistRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ApproximateSectionSystemsQuery
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.ThinnessRate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.RayToBall

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Filter Topology Transport Products
open Products.Rough (ex)
open Products.Rough.Remote (Agrees)
open Fibres.Finer (Mirrors)
open Prime.Ends (Wide Ready nearSectionMul)
open Products.Lat (Dir)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {E W : Lat.Stage F}

omit [NeZero d] in
theorem tiny_add {a b : ι → Deg H} (x : F.Tiny a) (y : F.Tiny b) : F.Tiny (a + b) := fun θ p => ((x _ (half_pos p)).and (y _ (half_pos p))).mono fun n k =>
  ⟨(k.1.1.add k.2.1).congr fun _ => by simp; ring, (k.1.2.add k.2.2).congr fun _ => by simp; ring⟩

theorem eventually_bounds (W : Lat.Stage F) : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ μ : ℝ in atTop, ∀ᶠ n in F.𝒰, ∃ G, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) G ∧ BoundsCokernels G (W.M n) := by
  obtain ⟨C, -, tame⟩ := Rough.exists_tame d le_rfl
  filter_upwards [W.eventually_isSlim 0 1] with κ slim
  obtain ⟨ω, slim⟩ := slim.exists
  filter_upwards [eventually_ge_atTop (C * ω)] with μ le
  filter_upwards [slim] with n slim
  have nef (g) : Cvx (F.deg g n).1 := nef_deg (Y := W.Y n) g n
  refine ⟨_, fun θ m => (tame (E := (W.sheaf n).twist _ (nef 0)) (h := F.deg 1 n) (g := 0) .zero (slim 1 le_rfl) (F.ample_of_rest one_pos _ n) (nef 1)
    (by rw [one_smul, sub_self]; exact .zero) (by rw [one_smul, sub_zero]; exact nef 1) θ m).trans (by have := m.1; have := W.pos n; grw [← le, mul_assoc C ω]), fun a b x p q => ?_⟩
  have := Robustness.Compare.coker_le_lossAt (((W.sheaf n).twist _ (nef 0)).twist 0 .zero) p q x
  change Rk ⊤ ((W.M n).act (a + 0 + F.deg 0 n) (b + 0 + F.deg 0 n) x).hom.range ≤ _ at this
  have zero (a : Deg H) : a + 0 + F.deg 0 n = a := by simp [Lat.Frame.deg]
  rwa [zero, zero] at this

def rowsOn {Y Y' : X.Over} {V : Wide Y H} (f : Y'.all.Map Y.wide H H) (Z : Generic.Part V) : GradedSubmodules (f.res V) := ⟨(Z.row <| f.deg ·), fun a b _ => Z.keeps (by
  rw [← map_sub]; exact f.alg_mem (b - a) _ (SetLike.coe_mem _))⟩

variable (h : Ready E) (ν ν' : Lat.Mult ι) (n : ι)

theorem act_stage {a b : Deg H} {x} (m : x ∈ (E.Y n).flat.all.deg H (b - a)) :
    (((h.stage.pow ν').pow ν).M n).act a b x = (((E.Y n).flatMap H).res ((toEvens _ H).res (h.all ν ν' n))).act a b x := by
  replace m := Tests.Filtration.exists_of m
  obtain ⟨s, m, rfl⟩ := m
  rw [((E.Y n).flatMap H).res_act _ m]; erw [(toEvens _ H).res_act (a := a) (b := b) (h.all ν ν' n) (Model.Over.fn_mem_wideSec m)]
  exact ModuleCat.hom_ext (LinearMap.ext fun v => funext₂ fun i j => (Rough.mul_spread (h.flat n) m (v i j)).trans
    (congrArg (Rough.limitNearSectionAct (h.flat n) a b · (v i j)) (Model.Over.fn_toEven ..)))

variable (F) in
def DominatesPolarisation (b : Deg H) (h : ι → Deg H) : Prop := ∀ ⦃q : ℝ → ℝ → Prop⦄, (∀ c > 0, ∀ᶠ N in atTop, q c N) → ∀ᶠ n in F.𝒰, ∃ c N, q c N ∧ Cvx (h n - c • (Tests.Space.polar H + N • b)).1

def Models (S : Products.Generic.Site W) {Q : (W.Y n).Cx H} (π : W.M n ⟶ Frame.rowsOf Q) (Z : ∀ a, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj a)) (p : Lat.Point) (e : Deg H) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ T : GradedSubmodules (W.M n), letI a := F.deg ((S.add p).far i) n; letI x := η * S.unit n i
    Agrees π a (T.1 a) x ∧ ex ⊤ (T.1 a) ≤ ex ⊤ (T.1 (a + e)) + x ∧ ex (Z (a + e)) (T.1 _) + ex (T.1 _) (Z (a + e)) ≤ x

end

set_option maxHeartbeats 3200000 in
theorem exists_stage (d : ℕ) [NeZero d] : ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ {P ι : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {E : Lat.Stage F} {h : Ready E}
    {ν ν'} (S : Products.Generic.Site ((h.stage.pow ν').pow ν)) {b : Deg H} {𝒯 U} {a κ ε : ℝ} (μ Λ : ℝ) (o p : Lat.Point) {e₀ e : ι → Deg H},
    letI u := F.deg (S.L.up 1); letI v := F.deg (Dir.slow.by 1); letI w := ((h.stage.pow ν').pow ν).unit
    HasNorm X 𝒯 U ∅ b a → 0 < a → Cvx b.1 → 0 < κ → 0 < ε → S.g.Pos → S.g .slow = 1 ∧ o .slow = 0 ∧ p .slow = 0 → F.Tiny e₀ ∧ F.Tiny e →
    (∀ n, (Cvx (e₀ n).1 ∧ 0 ≤ (e₀ n).1) ∧ Cvx (e n).1 ∧ 0 ≤ (e n).1) → DominatesPolarisation F b (fun n => F.deg p n + e n + (u n + v n)) → ∀ᶠ n in F.𝒰,
    ∀ (Z : Generic.Part ((toEvens _ H).res (h.all ν ν' n))) {Q} (π : _ ⟶ Frame.rowsOf Q) {c z z' : Deg H} {α β γ m : ℕ} {φ}, ∀ η ∈ Set.Icc ε Λ, Cvx ((F.deg p n + e n).1 - U) →
    (∃ t : ℝ, Cvx (t • (u n + v n) - b).1) → Fibres.Finer.FibreRefinement.IsLeg X z.1 → Fibres.Finer.FibreRefinement.IsLeg X z'.1 → (β + 1) • z = u n → (α + 1) • z' = v n → Cvx c.1 →
    (X.val m · φ) = (c + γ • z' - F.deg S.g n).1 → IsThick Q → Rough.IsTame (F.deg 1 n) κ (μ * w n) Q → (∀ j ∈ Finset.Icc 1 N, Models n S π Z.row (o + j • p) (e₀ n + j • e n) η) →
    ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t : ℕ × ℕ in atTop, ∀ {l} {x : ℝ≥0}, F.deg p n + e n + (2 ^ t.1 • u n + 2 ^ t.2 • v n) = l → x = (2 ^ t.1 * 2 ^ t.2 * w n)⁻¹ →
      ∃ T : Rounded (E.Y n) l (D * η) ω, letI V := onEvenSites (h.all ν ν' n); letI c := c + (F.deg o n + e₀ n)
        Mirrors (M := V) T x (Prime.Split.part (M := V) ⊤) (Prime.Split.part (M := V) (rowsOn _ Z)) c ∧
        ∀ τ ∈ 𝒯 l, |τ T.chi - x * τ (Rough.shift c Q.obj.chi)| ≤ a * (D * η) + 2 * ε := by
  obtain ⟨N, D₁, D₂, sides⟩ := exists_sides d
  refine ⟨N, (|D₁| ⊔ |D₂|) * 6, by positivity, ?_⟩
  intro P ι _ X H F E h ν ν' S b 𝒯 U a κ ε μ Λ o p e₀ e norm a0 nb κ0 ε0 pos slow tiny cv tall
  obtain ⟨κ', ⟨k0, kl⟩, own⟩ := (Eventually.and (Ioc_mem_nhdsGT κ0) (eventually_bounds ((h.stage.pow ν').pow ν))).exists
  obtain ⟨μ', μ0, μl, own⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop μ).and own)).exists
  obtain ⟨K, K0, dom⟩ := ((eventually_gt_atTop 0).and ([S.g, S.L.up 1, Dir.slow.by 1, o, p].finite_toSet.eventually_all.2 fun g _ =>
    eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ))).exists
  filter_upwards [own, tiny.1 K K0, tiny.2 K K0, tall fun r r0 => (eventually_ge_atTop 0).and <| ((eventually_all_finset (.Iic ⌈4 * Λ / ε + 1⌉₊)).2 fun i _ =>
    sides (η := i * ε) (K := 4 * K) norm F.big a0 nb r0 (by positivity) k0 μ0 (by positivity) ε0).mono fun _ => And.intro r0, (eventually_all_finset (.Icc 1 N)).2 fun j _ =>
    eventually_tiny (S := S.add (o + j • p)) (ν := e₀ + j • e) (δ := ε / 3) (pos.add _) (by simp [slow]) (tiny_add tiny.1 (tiny.2.nsmul j))
      (fun n => ⟨(cv n).1.1.add ((convex P).Convex.nsmul_mem (cv n).2.1 j), add_nonneg (cv n).1.2 (nsmul_nonneg (cv n).2.2 j)⟩) κ0 (by positivity) μ]
  rintro n ⟨G, own, overs⟩ t₀ t₁ ⟨r, L, ⟨L0, r0, sides⟩, rest⟩ rows Z Q π c z z' α β γ m φ η ⟨low, high⟩ has long x y eu ev start unit thick tame models
  have η0 := ε0.trans_le low; have w0 := ((h.stage.pow ν').pow ν).pos n
  obtain ⟨i, mem, i₁, i₂⟩ : ∃ i ∈ Finset.Iic ⌈4 * Λ / ε + 1⌉₊, 4 * η + ε ≤ i * ε ∧ i * ε ≤ 6 * η := ⟨⌈4 * η / ε + 1⌉₊, Finset.mem_Iic.2 (by gcongr),
    by grw [← Nat.le_ceil]; exact le_of_eq (by field_simp), by grw [Nat.ceil_lt_add_one (by positivity)]; linarith only [low, div_mul_cancel₀ (4 * η) ε0.ne']⟩
  have nef (g) : Cvx (F.deg g n).1 := nef_deg (Y := X.self) g n
  replace dom (g) (m : g ∈ [S.g, S.L.up 1, Dir.slow.by 1, o, p]) : Cvx (K • F.deg 1 n - F.deg g n).1 := (dom_deg (Y := X.self) (e := 1) (by simpa using dom g m) n).2
  have more {t : ℝ} (p : 0 ≤ t) : Cvx ((t * K) • F.deg 1 n).1 := (nef 1).const_mul (by positivity)
  have cast {a b : Deg H} (k : Cvx a.1) (e : a = b) : Cvx b.1 := e ▸ k
  have plus {a b : Deg H} (x : Cvx a.1) (y : Cvx b.1) : Cvx (a + b).1 := x.add y
  have back : Cvx (-(c + γ • z' - F.deg S.g n)).1 := (congrArg (Cvx <| -·) unit).mp (Grand.Limit.Divisors.unit_mem (neg_mem (X.unit m φ)))
  have first := plus start (plus (nef o) (cv n).1.1)
  have legs : AreLegs (E.Y n).flat (4 * K) (c + (F.deg o n + e₀ n)) (F.deg p n + e n + (F.deg (S.L.up 1) n + F.deg (Dir.slow.by 1) n)) (F.deg 1 n) (F.deg (S.L.up 1) n)
      (F.deg (Dir.slow.by 1) n) := by
    refine ⟨(isLeg_deg h.stage n _).1, (isLeg_deg h.stage n 1).2, nef 1, ?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨dom_of first (cast (plus (plus (plus (dom S.g (by simp)) back) (plus (y.nsmul γ).isConvex (dom o (by simp)))) (plus t₀.2 (more zero_le_one))) (by module)),
      dom_of (plus (plus (nef p) (cv n).2.1) (plus (nef _) (nef _))) (cast (plus (plus (dom p (by simp)) t₁.2) (plus (dom (S.L.up 1) (by simp)) (dom (Dir.slow.by 1) (by simp)))) (by module)),
      dom_of (nef _) (cast (plus (dom (S.L.up 1) (by simp)) (more zero_le_three)) (by module)),
      dom_of (nef _) (cast (plus (dom (Dir.slow.by 1) (by simp)) (more zero_le_three)) (by module)), nofun⟩
  have am : IsAmple (X.self.all.rich H) (F.deg p n + e n + (F.deg (S.L.up 1) n + F.deg (Dir.slow.by 1) n)) :=
    ⟨r, r0, cast (b := _ - r • Tests.Space.polar H) (plus (b := (r * L) • b) rest (nb.const_mul (by positivity))) (by module)⟩
  obtain ⟨k, -, top⟩ := (tendsto_natCast_atTop_atTop.eventually (am.eventually (c + (F.deg o n + e₀ n)))).exists
  rw [Nat.cast_smul_eq_nsmul] at top
  have : Rough.HasLengths (((E.pow ν').pow ν).sheaf n).M := ((E.pow ν').pow ν).hasLengths n
  have lengths : Rough.HasLengths (((h.stage.pow ν').pow ν).sheaf n).M := ((h.stage.pow ν').pow ν).hasLengths n
  have : ∀ g, Rough.Finite' (E.Y n).flat.C ((h.all ν ν' n).obj g) := lengths
  refine (sides i mem (Y := E.Y n) (V := h.all ν ν' n) (M := ((E.pow ν').pow ν).sheaf n) (h.lim ν ν' n) (E := ((h.stage.pow ν').pow ν).sheaf n)
    ⟨GrMod.homMk (fun _ => 𝟙 _) fun _ _ _ m => act_stage h ν ν' n m, GrMod.homMk (fun _ => 𝟙 _) fun _ _ _ m => (act_stage h ν ν' n m).symm, rfl, rfl⟩ Z
    (rowsOn ((E.Y n).constantSectionMap H) Z) (rowsOn ((E.Y n).flatMap H) Z)
    ⟨Z.row, fun a b s => ?_⟩ π rfl rfl (fun g => Submodule.map_id (Z.row g)) legs (eu ▸ x.nsmul _) (ev ▸ y.nsmul _) long (plus (nef p) (cv n).2.1) first top rest has w0 thick
    (fun θ m => (tame θ m).trans (mul_le_mul (by gcongr) (Real.rpow_le_rpow_of_exponent_ge m.1 m.2 kl) (Real.rpow_nonneg m.1.le _) (by positivity))) own overs fun j l => ?_).imp
      fun ω => .imp_right (.mono · fun t k l x p q => ?_)
  · change _ ≤ Submodule.comap ((((h.stage.pow ν').pow ν).M n).act a b s).hom _
    rw [← GrMod.act_decompose, act_stage h ν ν' n (SetLike.coe_mem _)]; exact (rowsOn ((E.Y n).flatMap H) Z).2 a b _
  · rw [← eu, ← ev]; have := ((h.stage.pow ν').pow ν).hasLengths n
    refine agrees_quadrant (Y := (E.Y n).flat) (M := (((h.stage.pow ν').pow ν).sheaf n).M)
      (δ := 4 * η + 2 * (ε / 3)) (γ := γ) (g := F.deg (S.g + (o + j • p)) n + (e₀ n + j • e n)) (((h.stage.pow ν').pow ν).isTame.regular n) x y
      (plus (b := j • (F.deg p n + e n)) first ((convex P).Convex.nsmul_mem (plus (nef p) (cv n).2.1) j)) ⟨α.succ_pos, β.succ_pos, w0⟩ (unit.trans (congrArg Subtype.val (by simp only [F.deg_add, ← Nat.cast_smul_eq_nsmul ℚ≥0 j p, F.deg_smul, NNRat.cast_natCast]; module)))
      (by linarith only [i₁, ε0]) ?_
    filter_upwards [rows j l, models j l] with t rows ⟨T, agrees, le, gap⟩
    rw [eu, ev, show F.deg (S.g + (o + j • p)) n + (e₀ n + j • e n) + 2 ^ t • (F.deg (S.L.up 1) n + F.deg (Dir.slow.by 1) n) = F.deg ((S.add (o + j • p)).far t) n + (e₀ n + j • e n) by
      have := deg_legs S (2 ^ t) n; push_cast at this; simp only [Products.Generic.Site.far, F.deg_add, Nat.cast_one, one_mul, this]; module]
    exact agrees_mono (agrees_gap (rows rfl tame (mul_pos η0 (S.unit_pos n t)).le agrees le) gap) (le_of_eq (by simp only [Products.Generic.Site.unit]; ring))
  obtain ⟨T, mirrors, close⟩ := k p q
  have le {D} (l : |D| ≤ |D₁| ⊔ |D₂|) : D * (i * ε) ≤ (|D₁| ⊔ |D₂|) * 6 * η := by rw [mul_assoc]; exact mul_le_mul ((le_abs_self D).trans l) i₂ (by positivity) (by positivity)
  exact ⟨T.weaken (le le_sup_left) le_rfl, mirrors, fun τ m => (close τ m).trans (by grw [le le_sup_right])⟩

end FormsAsCovers.Summit.Strong
