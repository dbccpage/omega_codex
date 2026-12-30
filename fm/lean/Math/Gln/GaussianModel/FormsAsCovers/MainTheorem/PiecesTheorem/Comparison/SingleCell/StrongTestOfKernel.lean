import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Measure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.KernelPreimage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Yoneda
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Fibres.Finer.FibreRefinement (TiedOnGerms IsEmbeddedBoundedField IsPencilRay DensityRay AllFit powerCellWindow densityMeasureCostConstant)
local notation "Cvx" => Grand.Limit.IsConvex

open FormsAsCovers.Labels _root_.FormsAsCovers.Summit.Prime.Inner.Folding.Term in
set_option maxHeartbeats 2000000 in
theorem eventually_valued (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, ∃ (W₀ : ℕ) (E : ℝ), ∀ [NeZero n] {B : Ground}
    {𝔽 P ι : Type} [OpField 𝔽] [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Generic.HasStandard (𝕏.self.all.axes H)] [Generic.HasStandard (𝕐.all.axes H)]
    [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽} {𝕋 : NearSectionPair H 𝕊} {A A' : B.Tame tripleUltrafilter} {N : Sites 𝕋 A} {M : 𝕐.Mod H} {flat : Model.Over.Flat fun _ => M} {o : Deg H} {k : Deg H → ℕ}
    {R : ∀ a : Deg H, Cvx a.1 → N.Row flat (a + o) (k a)} [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {Q : Inner 𝕐 H A} {g : ι → Deg H}
    {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + l.1.card • (𝔸 l.2).h} {p : Q.Poles N.splits} {f f₀} {Θ : Ray 𝕏.self H n} [Algebra ℚ (Op A.L)] [Algebra ℚ (Op A'.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {W} {l L ε : ℝ} (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) ((Sites.inner R).under (.root 𝕐)) f₀ Θ W)
    (π : (Sites.inner R).Map Q) (Ξ : Θ.Above 𝕐) {c : B.Cell tripleUltrafilter} {O : CellChoice f₀ c} (μ : O.StrongRankData K Θ.D C l L ε Θ.Φ) (ρ : (S.weak O).FiniteModuleReading (K + 2 * d + 2)) {φ : Op A'.L →ₒ Op A.L} {T z}
    {Ω : Type} [OpField Ω] {ψ : 𝔽 →ₒ Ω} {Γ : Yoneda.Plane 𝕊 ψ 𝕋.reserved} {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} {Φ emb y y' θ cost cost' a η}
    (ω : DensityRay 𝕏 Ξ.ray.D.𝒰 Ξ.ray.𝔹.h y y' θ a), TiedOnGerms (S.o + o) Γ N loc c Ξ.ray.D Ξ.ray.𝔹.h y y' θ cost cost' → (∀ i, ∃ u v : ℕ, ω.u i + ω.p i = u ∧ ω.u i = v) →
    IsPencilRay 𝕋 Ξ.ray y y' → IsEmbeddedBoundedField Γ N loc A' Φ emb → AllFit (S.o + o) 𝕋 → Cvx o.1 →
    l / CellChoice.unit d n K C * (∑ j, |Generic.twistWeights d (d + 2) j|) * (a * densityMeasureCostConstant d) ≤ 1 → Model.Over.IsTaut M → Model.Over.IsRegular M →
    (Sites.inner R).IsReady N.splits f Ξ.ray → (∀ x, f x ∈ B.consts) → W₀ ≤ W → S.π.app = π.app → (∀ x, A.ι (φ x) = A'.ι x) → F.IsOver π φ 1 → z ∈ Set.range φ → S.tuple.IsKernel T z →
    F.Cuts p T z → ε ∈ Set.Ioc 0 1 → 0 ≤ l → S.tuple.irr z.ker + S.tuple.irr ⊤ + ε < η → ∀ s : ℤˣ, ∃ x : Bool → Fin (d + 1) → ℝ,
      (∀ e, ω.Values emb R S.o (fun a v => v ∈ F.zeros p T π (cond e z 1) a) ((d + 2) * η) (x e)) ∧ (z = 0 → x true = 0) ∧
      |μ.τ s (ρ.mod (S.sub O (c.space (A.ι z))) (S.sub O ⊥)) - (s : ℤ) * l * ∑ r, Generic.twistWeights d (d + 2) r * (x false r - x true r)| ≤ E * η := by
  filter_upwards [eventually_strong_comparison d K wide C0, Generic.eventually_isLong (r := d) (d + 2)] with n tie long
  obtain ⟨W₀, j, C', tie⟩ := tie (powerCellWindow d n)
  refine ⟨W₀ + (powerCellWindow d n + (d + 1)), C' + CellChoice.unit d n K C * (4 * (d + 2)), ?_⟩
  intro _ B 𝔽 P ι _ _ 𝕏 𝕐 H _ _ _ _ 𝕊 𝕋 A A' N M flat o k R _ _ 𝔸 Q g F p f f₀ Θ _ _ _ W l L ε S π Ξ c O μ ρ φ T z Ω _ ψ Γ 𝓢 loc Φ emb y y' θ cost cost' a η ω germs whole ray field fits start
    tiny taut reg ready mem large same val one low kernel cuts small l0 lt s
  obtain ⟨Λ⟩ := nonempty_sheafLayout (U := ∅) ((Sites.inner R).twist S.cv) ((B.countable.mono Set.subset_union_left).union kernel.1) Set.countable_empty (Set.disjoint_empty _) Set.subset_union_left
  obtain ⟨δ, good⟩ := exists_descent (φ := φ.toRingHom) (ready.twist S.cv) Λ.J φ.injective fun m r c =>
    (act_within field.within R (m.twist S.cv) r c).imp fun _ e => A.ι.injective ((val _).trans e)
  have O' := (CellChoice.nonempty (c := c) mem).some
  have off : .range Λ.fresh ⊆ (N.site '' .range Λ.J)ᶜ := by
    rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
    replace e := (Λ.site s).symm.trans e
    by_cases m : t ∈ B.rows ∪ T
    exacts [(Λ.off _).1 (e.trans (Λ.exists_fresh.choose_spec.1 t m) ▸ m), TestsBoundedBy.even_ne_odd _ _ (Λ.w.injective (e.trans (Λ.exists_fresh.choose_spec.2 t m)))]
  have U0 := CellChoice.unit_pos (d := d) (N := n) (K := K) C0
  choose ν measure round value using fun m => TiedOnGerms.exists_measure (cell := fun _ => c) germs ω whole ray field fits start long taut reg R S.cv (ready.twist S.cv) (freshOf N.splits Λ) rfl
    (fun t m => Λ.exists_fresh.choose_spec.1 t (.inl m)) off (i := φ.toRingHom) val δ good (fun _ => O') (u := Summit.Strong.Defect.slots Θ.𝔹.h j m) (fun i => nef Θ i.1.1)
    (j₀ := (0, true, 0)) (zero_nsmul _) ε (div_nonneg l0 U0.le) tiny
  have entries : F.IsOver π φ z := fun i r c => by
    obtain ⟨⟨z, rfl⟩, x, e⟩ := And.intro low (one i r c)
    exact ⟨z * x, by rw [_root_.map_mul, e, one_smul, Matrix.smul_mul]; rfl⟩
  obtain ⟨m, first⟩ := tie S π Ξ ready (c := fun _ => c) (fun _ => O') (O₀ := fun _ => O) (fun _ => μ) (fun _ => ρ) (δ := δ) (ν := ν) (u := 0)
    (fun m _ G eq => round m G fun m => by rw [eq]; exact rep_plain ..) measure (le_self_add.trans large) same good kernel cuts one entries small l0 ⟨le_rfl, zero_le_one⟩ lt s
  clear tie round measure
  obtain ⟨k₀, k₁⟩ := kernel_const _ kernel
  have cut (e) : F.Cuts p T (cond e z 1) := Bool.rec ⟨cuts.out, .of_fixed smul_one, fun x _ _ => ⟨x, by simp⟩⟩ cuts e
  have i₁ := kernel.irr_nonneg' N.splits c; have i₀ := k₀.irr_nonneg' N.splits c; have ε0 := small.1
  rw [Tuple.ker_zero'] at i₀
  have η0 : 0 < η := by linarith only [lt, i₀, i₁, ε0]
  have pole : p.Mem Θ.Φ (rooted 𝕐 Θ.y) := let ⟨_, _, m, e⟩ := S.poles.1; (congrArg (p.Mem Θ.Φ) (Subtype.ext e)).mp m
  have keeps (e) := keeps_low (π := π) (Φ := Ξ.ray.pole) δ (cut e) pole
  have flaws (e t) (o : t ∈ Finset.Icc 1 (powerCellWindow d n)) := Term.koszul_low (S := S) (π := π) (δ := δ) (Ξ := Ξ) O same good kernel cuts one entries (η := η) (t := t)
    (by linarith only [lt, ε0]) (Finset.mem_Icc.1 o).1 (by have := (Finset.mem_Icc.1 o).2; omega) e
  obtain ⟨x, values, null, second⟩ := value m (Z := fun e => F.low p π δ (cond e z 1)) (zeros := fun e a v => v ∈ F.zeros p T π (cond e z 1) a) (η := (d + 2) * η) (low_mono δ) (by positivity)
    (fun e => ⟨keeps e, (keeps e).home good.inverts _ j m⟩) (fun e _ q _ => mem_low δ (cut e) S.site q) flaws
  have last {t t' v U δ₁ δ₂ s : ℝ} {w x : Fin (d + 1) → ℝ} (pos : 0 < U) (p : |t + (0 * t' + U * v)| ≤ δ₁) (q : |v - s * ∑ r, -(l / U) * w r * x r| ≤ δ₂) :
      |t - s * l * ∑ r, w r * x r| ≤ δ₁ + U * δ₂ := by
    simp only [mul_assoc, ← Finset.mul_sum] at q
    rw [show t - s * l * ∑ r, w r * x r = t + (0 * t' + U * v) - U * (v - s * (-(l / U) * ∑ r, w r * x r)) by field]
    grw [abs_sub, abs_mul, p, q, abs_of_pos pos]
  exact ⟨x, values, fun e => null fun _ _ => mem_zeros.2 (by rintro _ ⟨_, _, -, -, rfl⟩; simp [e]), (last U0 first (second s)).trans_eq (by ring)⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
