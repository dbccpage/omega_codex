import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.SecondFactor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Statement

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres Products.Lat Second
open Real (exp exp_pos)

variable {G : Given} {C : Choices G} [C.HasGrids] {H : (convex C.Top).Convex}

variable (C) in
def twice (a : Fin 2 → Choices.signs) (g R : Deg H) : Deg H → ℝ := lifted (nearTest C 0 (a 0) H) (lifted (nearTest C 1 (a 1) H) (cut (Near.volume C.top H) g R))

variable (C) in
abbrev plain (a : Fin 2 → Choices.signs) := C.bandData.plain fun s D => ((C.wings a).plan C.down C.bandData).test C.dim s (D ∘ C.place 0)

theorem IsReady.plain_twist (ready : IsReady C) (big : C.top.IsBig H) (a s) (g R : Deg H) : plain C a s H (twice C a g R) = plain C a s H (twice C a 0 R) := by
  have plan := suits (C.wings a) C.lifting_down
  have valid {pr : C.Top → Graph.Pair G.n} (fam : Infinity.True.IsFamily pr) {W ζ F σ} (e : Extends (N := C.N) pr W ζ F σ) := (e.exists_sum (isNode_special fam (Classical.arbitrary _))).1
  have near (i) := valid ((lifting C i).family C.family) (ready.classes i _ (a i).2)
  exact congrArg (exp (-s) * ·) (test_twist big _ (near 0) (near 1) (fun x m => valid (plan.each x m).1.2 ((plan.each x m).2 s)) (by have := G.rank; simp [FactorBandData.plan, Choices.dim]; omega) ..)

set_option maxHeartbeats 800000 in
theorem IsReady.exists_mean (ready : IsReady C) : ∃ Φ μ : ℝ → ℝ, ∃ c > 0, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧
    Tendsto (fun L => μ L - meanAt (fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) Φ L) atTop (𝓝 0) ∧ ∀ {R} s, IsCore (pairs C 0) (nearBand C) R (C.nearLine 0) (C.nearLine 1) → ∀ᶠ H in polars C.Top,
      1 < s → Avoids C.S (3 * C.η) s → C.top.IsBig H.1 → ∀ t ≥ (0 : ℝ), ∀ R' : Deg H, R'.1 = t • R → ∑ a, plain C a s H (twice C a 0 R') = t * c * μ s := by
  obtain ⟨x, ne, pos⟩ := exists_central G.form (Function.ne_iff.1 G.ne).choose_spec
  obtain ⟨Φ, μ, c, pc, h₁, h₂, h₃, h₄, h⟩ := exists_signal C.T C.target.square.square G.rank C.bandData.suits.tame (isCuspForm G) (good C) (isBell C) C.classes.cutoff C.classes.small.2
    (fun {p q} e => C.T.det_twin ⟨![p, q], e⟩ 0 1) C.target.square.independent (fun φ => ⟨(φ, 0), by simp⟩) ne pos
  refine ⟨Φ, μ, c, pc, h₁, h₂, h₃, h₄, fun {R} s core => eventually_imp_distrib_left.2 fun long => eventually_imp_distrib_left.2 fun avoids => ?_⟩
  obtain ⟨D, eq, strip⟩ : ∃ D, C.bandData.V s = D ⊔ 0 ∧ IsStrip C.pr C.S C.bandData.ψ (-s) D := ⟨_, C.classes.rim s⟩
  filter_upwards [h (i := 1) (j := 0) (k := 5) (k' := 3) (l := [4, 2]) (B := (C.bandData.B · ∘ C.place 0)) (ξ := fun i a s => (C.bandData.ζ a s).pull (C.place i)) (boxes C)
    C.atlases.above.over.vol (by decide) (fun a x b y => suits (C.wings ![⟨a, x⟩, ⟨b, y⟩]) C.lifting_down) long avoids (isStrip C) (strip.pull (lifting C 0).pulls)
    (fun _ => le_sup_left.trans (eq.ge.trans (C.bandData.suits.le s) _)) core ready.classes] with H h big t pt R' e
  refine .trans ?_ ((congrArg (exp (-s) * ·) (h C.top.self big t pt 0 R' e)).trans (by rw [Real.exp_neg]; field_simp))
  simp only [← Finset.sum_coe_sort Choices.signs, Finset.mul_sum]
  rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [plain, NestedBandPair.plain, eq]; rfl

variable (C) in
def gain : ℝ := 4 * Copy.share (scale C.dim) * (2 * (GradedComplexes.charge (scale C.dim)).eval 1)⁻¹ * weight C ^ 2

omit [C.HasGrids] in
theorem gain_pos : 0 < gain C := by have := Copy.share_pos (s := scale C.dim); have := GradedComplexes.charge_pos (s := scale C.dim) rfl; have := weight_pos C; unfold gain; positivity

omit [C.HasGrids] in
set_option maxHeartbeats 800000 in
theorem IsReady.exists_stages (ready : IsReady C) {u : ℝ} (p : 0 < u) (c : ℝ) (w : Point) : ∃ e ≤ C.dim, ∃ K s, ∀ a : Fin 2 → Choices.signs, ∀ᶠ H in polars C.Top,
    ∀ {Q} {F : C.Frame Q H} {𝒰 M δ h g R}, IsStandardFrame F 𝒰 M → (sizesOf F p).Fits c → (sizesOf F p).Layer c δ h g R →
      (∀ n, (h n).1 = lens C 1 (F.N' n) + F.frame.rest n ∧ 0 ≤ (R n).1 ∧ IsConvex (g n - R n).1) → ∃ E : Bool → Stage F.frame,
        (∀ σ, Products.First.IsCone (E σ) e K δ ∧ (∀ n, Model.Over.Kills ((E σ).M n) (R n)) ∧ Stage.Sub.size (⊤ : (E σ).Sub) w ≤ s) ∧ ∀ τ x n, ∃ g,
          Products.signal (second F (a 0)) (E true) τ x n - Products.signal (second F (a 0)) (E false) τ x n = gain C * F.N' n ^ 2 / (δ * (u * (scales F n).unit)) * τ n (twice C a g (R n)) := by
  obtain ⟨C₀, p₀, near⟩ := exists_near C.dim
  let k : ℚ≥0 := ∑ i, w i; let m := 2 * frank G.n - 2 + 3; let B := (exists_bound C).choose / u
  have pB : 0 ≤ B := div_nonneg (exists_bound C).choose_spec.1 p.le
  refine ⟨m, by simp only [m, Choices.dim]; omega, fun a => C₀ * B * (a * c + 2 * c) ^ m * (2 * c) ^ m * (4 * c) * c, C₀ * B * (k * (3 * c) + 2 * c) ^ m * (k * (3 * c) + 1 * c) ^ m * (4 * c) * (k * (3 * c)),
    fun a => (ready.hasNorm 1 (a 1)).mono fun H small Q F 𝒰 M δ h g R ours fits layer eq => ?_⟩
  have pc := one_pos.trans_le fits.large
  have e (n) : Deg ⟨h n, (layer.positive n).1.1⟩ = Deg H := deg_polarOf (Y := C.top.self) (h := h n) ((F.frame.ample n).imp fun r => .imp_right fun l =>
    show IsConvex ((h n).1 - r • H.1) by rw [(eq n).1, add_sub_assoc]; exact Divisors.add_mem (plus_lens C 1 (F.pos n).2.1.le).1 l)
  choose γ pos small using fun n => small (e n) _ (ours.large n) ((congrArg IsConvex (eq_sub_of_add_eq' (eq n).1.symm)).mp (plus_rest F n).1)
  choose Y E is using fun σ n => near C.top.self (e n) F.frame.big (layer.positive n).1.2 (pos n) (small n σ) (layer.positive n).2.1 (eq n).2.2 (eq n).2.1
  refine ⟨fun σ => fits.stage layer p₀ (is σ), fun σ => ⟨fits.isCone layer p₀ (is σ) pB (by simp), (is σ · |>.kills), (fits.size_stage layer p₀ (is σ) pB
    (fits.le_deg (k := k) fun i => Finset.single_le_sum (by simp) (Finset.mem_univ i)) fun _ => by positivity).trans (by have := layer.depth.1; gcongr; exact layer.depth.2)⟩,
    fun τ x n => ⟨g n + polar (e n) + polar (deg_along (F := F.frame) one_pos n) + F.frame.deg x n, ?_⟩⟩
  have outer (σ) : Products.Rough.shift (F.frame.deg x n) (Products.First.lifted (second F (a 0) true n) (E σ n).cx - Products.First.lifted (second F (a 0) false n) (E σ n).cx) =
      (2 * Copy.share (scale C.dim) * (weight C * F.N' n)) • lifted (nearTest C 0 (a 0) H) ((E σ n).hilbert <| · + F.frame.deg x n + polar (deg_along (F := F.frame) one_pos n)) :=
    funext fun _ => (euler_sub ..).trans (congrArg (_ * nearTest C 0 (a 0) H ·) (funext fun _ => congrArg ((E σ n).hilbert <| · + _) (add_assoc ..).symm))
  refine (congr(τ n $(outer true) / (δ * (u * (scales F n).unit)) - τ n $(outer false) / (δ * (u * (scales F n).unit)))).trans ?_
  generalize polar (deg_along (F := F.frame) one_pos n) = y
  rw [← sub_div, ← map_sub, ← smul_sub, ← map_sub, show ((E true n).hilbert <| · + F.frame.deg x n + y) - ((E false n).hilbert <| · + F.frame.deg x n + y) =
    (2 * (2 * (GradedComplexes.charge (scale C.dim)).eval 1)⁻¹ * (weight C * F.N' n)) • lifted (nearTest C 1 (a 1) H) (cut (Near.volume C.top H) (g n + polar (e n) + y + F.frame.deg x n) (R n)) from
      funext fun _ => (congrArg₂ (· - ·) ((is true n).hilbert _) ((is false n).hilbert _)).trans ((euler_sub ..).trans (congrArg (_ * nearTest C 1 (a 1) H ·) (funext fun _ => by
        simp only [LinearMap.funLeft_apply, coe_cut]; congr 2 <;> abel)))]
  simp only [map_smul, smul_eq_mul, twice, gain]; ring

end FormsAsCovers.Summit.Near.Top
