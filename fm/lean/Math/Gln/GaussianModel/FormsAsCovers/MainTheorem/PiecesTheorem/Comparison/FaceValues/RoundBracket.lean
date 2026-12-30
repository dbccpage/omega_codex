import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Measure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.StrongBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.SmallMultiple
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ConeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.TwistedFreeModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Yoneda
open Matrix (mulVec_mulVec mulVec_sub mulVec_zero ext_iff_mulVec zero_mulVec sub_mulVec one_mulVec)
open scoped Matrix
open Fibres.Finer.FibreRefinement (TiedOnGerms IsEmbeddedBoundedField IsPencilRay DensityRay AllFit powerCellWindow densityMeasureCostConstant)
local notation "Cvx" => Grand.Limit.IsConvex

theorem isFixed_ker {P K : Type} [OpField K] [Limit.Divisors P] {d} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝓡 : Subring K} {n : Deg H → ℕ} {S : Strong.Acts 𝓡 𝕐 n} {V}
    {J : Strong.Chart S 𝓡.subtype V} (full : J.IsFull) (φ : Fresh S) {X : Generic.Part V}
    (h : ∀ {a : Deg H} (q : Cvx a.1), ∃ (k : ℕ) (M : Matrix (Fin k) _ K), M.map φ.e = M ∧ ∀ v, v ∈ X.row a ↔ M *ᵥ J.ι q v = 0) : φ.IsFixed J X := fun {a} q _ T kill v m => by
  obtain ⟨_, M, same, iff⟩ := h q
  have fix : ((S a a 1).map 𝓡.subtype).map φ.e = (S a a 1).map 𝓡.subtype := congrArg (Matrix.map · 𝓡.subtype) (φ.fixes q q (𝕐.all.one_mem_sub _) (one_mem _))
  have range := full.range q
  generalize (S a a 1).map 𝓡.subtype = E at fix range
  obtain ⟨⟨N, inv⟩, x, (one : E *ᵥ x = J.ι q v)⟩ := And.intro (Mx.regular (M * E)) (range.le ⟨v, rfl⟩)
  have zero : T * E = T * E * N * (M * E) := ext_iff_mulVec.2 fun u => by
    obtain ⟨w, e⟩ := range.ge (show E *ᵥ (u - (N * (M * E)) *ᵥ u) ∈ _ from ⟨_, rfl⟩)
    have := kill w ((iff w).2 (by rw [e, mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc _ N, inv.1, sub_self]))
    simpa only [e, mulVec_sub, mulVec_mulVec, sub_eq_zero, Matrix.mul_assoc] using this
  replace zero := congrArg (Matrix.map · φ.e *ᵥ x) zero
  simpa only [Matrix.map_mul, same, fix, ← mulVec_mulVec, one, (iff v).1 m, mulVec_zero] using zero

open FormsAsCovers.Labels in
set_option maxHeartbeats 1600000 in
theorem eventually_bracket (d : ℕ) [NeZero d] : ∀ᶠ n : ℕ in atTop, ∃ (W₀ : ℕ) (E : ℝ), ∀ [NeZero n] {B : Ground} {𝔽 P : Type} [OpField 𝔽] [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over}
    {H : (convex P).Convex} [Generic.HasStandard (𝕐.all.axes H)] [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽} {𝕋 : NearSectionPair H 𝕊} {A A' : B.Tame tripleUltrafilter} {N : Sites 𝕋 A} {M : 𝕐.Mod H}
    {flat : Model.Over.Flat fun _ => M} {o : Deg H} {k : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row flat (a + o) (k a)}
    {f} {Θ : Ray 𝕐 H n} [Algebra ℚ (Op A.L)] [Algebra ℚ (Op A'.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : AdaptedToRay (Sites.inner R) N.splits f Θ) {c : B.Cell tripleUltrafilter} {O : CellChoice f c} (ρ : (S.weak O).FiniteModuleReading (Generic.reach d + 2 * d + 2))
    {φ : Op A'.L →ₒ Op A.L} {Λ : SheafLayout (B.rows ∪ ∅) ∅ ((Sites.inner R).twist S.cv)} (δ : Descent ((Sites.inner R).twist S.cv) Λ.J φ.toRingHom) {Ω : Type} [OpField Ω] {ψ : 𝔽 →ₒ Ω}
    {Γ : Yoneda.Plane 𝕊 ψ 𝕋.reserved} {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} {Φ emb y y' θ cost cost' a η} (ω : DensityRay 𝕏 Θ.D.𝒰 Θ.𝔹.h y y' θ a) {Q' : Inner 𝕐 H A}
    (π : (Sites.inner R).Map Q'), letI X := δ.part fun b => (Mx.lin (π.app (b + S.o))).ker
    TiedOnGerms (S.o + o) Γ N loc c Θ.D Θ.𝔹.h y y' θ cost cost' → (∀ i, ∃ u v : ℕ, ω.u i + ω.p i = u ∧ ω.u i = v) → IsPencilRay 𝕋 Θ y y' → IsEmbeddedBoundedField Γ N loc A' Φ emb → AllFit (S.o + o) 𝕋 →
    Cvx o.1 → Model.Over.IsTaut M → Model.Over.IsRegular M → (∀ x, A.ι (φ x) = A'.ι x) → (δ.base N.splits).IsGood Θ →
    (∀ b : Deg H, Cvx b.1 → ∀ i j, π.app b i j ∈ Set.range φ) → δ.ρ.Keeps Θ.pole X → 0 < η →
    (∀ t ∈ Finset.Icc 1 W₀, Generic.koszul Θ.𝔹 (Generic.Part.mod ⊤ X) (t • Θ.𝔹.h) ≤ .ofReal η) → ∃ x, ω.Values emb R S.o (fun b => (π.app b *ᵥ · = 0)) η x ∧
      |Θ.D.bracket (R := fun m => (O.𝕋 m).base.Cᵐᵒᵖ) 1 (ρ.mod (S.plain O (δ.base N.splits) ⊤) (S.plain O (δ.base N.splits) X)) - ∑ r, Generic.twistWeights d (d + 2) r * x r| ≤
        E * (1 + |a|) * η := by
  have wide : Generic.reach d ≤ Generic.reach d + 2 * d + 2 := by omega
  have C0 : (0 : ℝ) ≤ 2 * (3 * Generic.reach d ^ 2 + 1) := by positivity
  filter_upwards [eventually_strong d _ wide C0, Generic.eventually_isLong (r := d) (d + 2)] with n strong long
  obtain ⟨top, j, C', yields⟩ := exists_yields d (n + (n + (Generic.reach d + 2 * d + 2) + powerCellWindow d n))
  have U0 := CellChoice.unit_pos (d := d) (N := n) (K := Generic.reach d) C0
  generalize CellChoice.unit d n (Generic.reach d) (2 * (3 * Generic.reach d ^ 2 + 1)) = U at U0 strong
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = (∑ j, |Generic.twistWeights d (d + 2) j|) * densityMeasureCostConstant d / U := ⟨_, rfl⟩
  refine ⟨top + powerCellWindow d n + n, (8 * C' * U + 8 * (Generic.reach d + 2 * d + 2 : ℕ) ^ 2 * n + 4 * U) * (1 + |κ|), ?_⟩
  intro _ B 𝔽 P _ _ 𝕏 𝕐 H _ _ _ 𝕊 𝕋 A A' N M flat o k R f Θ _ _ _ S c O ρ φ Λ δ Ω _ ψ Γ 𝓢 loc Φ emb y y' θ cost cost' a η ω Q' π germs whole ray field fits start taut reg val good
    entries kx η0 flaws
  have supportCondition (m) : letI W := (Θ.β * (m + 1)) • Θ.W; 0 ≤ W.1 ∧ Transport.Dom (𝕐.all.rich H) ((Generic.reach d : ℝ)⁻¹ • Θ.D.h m) W :=
    ⟨nsmul_nonneg S.ready.suit.choose_spec.nonneg _, (Θ.D.small m).1 ((𝕐.all.cox H).form _) (by rw [Θ.on.kind]; rfl)⟩
  have rows {b : Deg H} (q : Cvx b.1) (v) : v ∈ (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker).row b ↔ π.app (b + S.o) *ᵥ φ ∘ δ.C.val q v = 0 :=
    δ.mem_part (Z := fun b => (Mx.lin (π.app (b + S.o))).ker) (fun {a b s} i v (l : π.app _ *ᵥ v = 0) => (mulVec_mulVec ..).trans <| (congrArg (· *ᵥ v)
      (π.comm (Joins.twist (a := a) (b := b) (s := (moveHom Λ.J <| s ·)) ⟨i.1, i.2, (Inner.move_mem Λ.J <| i.3 ·)⟩ S.cv))).trans (by simp only [← mulVec_mulVec, l, mulVec_zero])) q
  generalize δ.part (fun b => (Mx.lin (π.app (b + S.o))).ker) = X at kx flaws rows ⊢
  have off : .range Λ.fresh ⊆ (N.site '' .range Λ.J)ᶜ := by
    rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
    replace e := (Λ.site s).symm.trans e
    by_cases m : t ∈ B.rows ∪ ∅
    exacts [(Λ.off _).1 (e.trans (Λ.exists_fresh.choose_spec.1 t m) ▸ m), TestsBoundedBy.even_ne_odd _ _ (Λ.w.injective (e.trans (Λ.exists_fresh.choose_spec.2 t m)))]
  obtain ⟨ε, ε0, ε1, slim⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually ((eventually_le_nhds one_pos).and ((Finset.Icc 1 top).eventually_all.2 fun t _ =>
    ((continuous_mul_const (Rk ((⊤ : Generic.Part δ.C.module).row (t • Θ.𝔹.h)) (X.row _)).toReal).tendsto' 0 0 (zero_mul _)).eventually_le_const η0))).exists
  obtain ⟨l, el⟩ : ∃ l, l = ((1 + |κ|) * (1 + |a|))⁻¹ := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [el]; positivity
  obtain ⟨μ, eq⟩ := O.exists_roundMeter (D := Θ.D) (K := Generic.reach d) (l := l) (ε := ε) (Φ := Θ.Φ) (fun m => ⟨Θ.on.kind m, supportCondition m⟩) wide
    ⟨l0.le, el.trans_le (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by simp) (by simp)))⟩ ε0.le
  choose ν measure round value using fun m => TiedOnGerms.exists_measure (cell := fun _ => c) germs ω whole ray field fits start long taut reg R S.cv (S.ready.twist S.cv) (freshOf N.splits Λ) rfl
    (fun t m => Λ.exists_fresh.choose_spec.1 t (.inl m)) off (i := φ.toRingHom) val δ good (fun _ => O) (u := Summit.Strong.Defect.slots Θ.𝔹.h j m) (fun i => Term.nef Θ i.1.1)
    (j₀ := (0, true, 0)) (zero_nsmul _) ε (div_pos l0 U0).le (le_of_eq_of_le (b := l * (κ * a)) (by rw [eκ]; ring) (by
      rw [el, inv_mul_le_one₀ (by positivity)]; linarith only [abs_nonneg κ, abs_nonneg a, (le_abs_self _).trans_eq (abs_mul κ a)]))
  have ky : δ.ρ.Keeps Θ.pole ⊤ := by constructor <;> (repeat intro _) <;> trivial
  replace yields := yields δ.ρ (Φ := Θ.pole) (𝔹 := Θ.𝔹) (δ := η) (ε := ε) Θ.ample.1 Θ.central (Θ.zero 1) good.inverts good.good good.finite kx ky (fun _ => le_top) η0 ⟨ε0.le, ε1⟩ fun t i =>
    have k := flaws t (Finset.Icc_subset_Icc_right (by omega) i); ⟨k, k, slim t i⟩
  have keeps : ∀ x ∈ (A.ι.toRingHom.comp φ.toRingHom).range, (freshOf N.splits Λ).e x ∈ (A.ι.toRingHom.comp φ.toRingHom).range := by
    rintro _ ⟨x, rfl⟩; exact ⟨QuaternionForms.move Λ.fresh x, (congrArg A.ι (QuaternionForms.map_move Λ.fresh φ (_root_.map_smul φ) x)).trans (QuaternionForms.map_move Λ.fresh A.ι (_root_.map_smul A.ι) _)⟩
  have fixed {X : Generic.Part δ.C.module} (h : ∀ {b : Deg H} (q : Cvx b.1), ∃ (k : ℕ) (T : Matrix (Fin k) _ _), (∀ i j, Lies B.rows (φ (T i j))) ∧ ∀ v, v ∈ X.row b ↔ T *ᵥ δ.C.val q v = 0) :
      (freshOf N.splits Λ).IsFixed (((Sites.inner R).twist S.cv).farChart N.splits Λ.J) ((δ.base N.splits).up (((Sites.inner R).twist S.cv).farChart N.splits Λ.J) X) :=
    isFixed_ker (J := ((Sites.inner R).twist S.cv).farChart N.splits Λ.J) (Acts.Gives.full _) (freshOf N.splits Λ) fun q => let ⟨k, T, lies, iff⟩ := h q; ⟨k, T.map (A.ι.toRingHom.comp φ.toRingHom), Matrix.ext fun i j =>
      (move_eq (g := 1) Λ.fresh (A.ι.lies_iff.2 (lies i j)) fun t m => (Λ.exists_fresh.choose_spec.1 t (.inl m)).symm).trans (one_smul ..),
      mem_coneRows (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := X) (T := T) (((Sites.inner R).twist S.cv).farChart N.splits Λ.J) _ q iff⟩
  let G := S.whole (Λ := Λ) O (δ.base N.splits)
  replace strong := strong (w := powerCellWindow d n) (j := j) (C' := C') (S.ready.twist S.cv) (freshOf N.splits Λ) good (u := 0) (c := fun _ => c) (O := fun _ => O)
    (L' := l / U * Fibres.Finer.FibreRefinement.powerCellConstCost d n (a * densityMeasureCostConstant d) cost cost') (fun _ => μ) (fun _ => ρ) (π := fun _ => G.ρ) (fun _ => S.gives O Λ .bot (Term.isSub_all N.splits c) bot_le) (r := 1)
    (ν := ν) (fun _ => S.invariant O Λ .bot (Term.isSub_all N.splits c) bot_le) yields (·.shuts) (List.forall_mem_cons.2 ⟨kx.shuts, List.forall_mem_singleton.2 ky.shuts⟩) keeps
  replace strong := strong (fixed (X := X) fun {b} q => by
      obtain ⟨T, e⟩ : ∃ T : Matrix _ _ _, T.map φ = π.app (b + S.o) := by choose T e using entries (b + S.o) (q.add S.cv); exact ⟨T, Matrix.ext e⟩
      refine ⟨_, T, fun i j => (congrArg (Lies B.rows) (congrFun₂ e i j)).mpr (π.isLocal (a := b + S.o) i j (q.add S.cv)).2, fun v => ?_⟩
      rw [rows q, ← e, ← φ.injective.comp_left.eq_iff (a := T *ᵥ _)]; exact Eq.congr (funext (φ.toRingHom.map_mulVec _ _)).symm (by simp))
    (fixed (X := ⊤) fun _ => ⟨0, 0, nofun, fun _ => iff_of_true trivial (by simp)⟩) η0 ε0 l0.le one_pos ⟨le_rfl, zero_le_one⟩ (Bool.rec G.lim G.lim)
    (fun t i => flaws t (Finset.Icc_subset_Icc_right (by omega) i)) measure
  obtain ⟨m, first⟩ := strong (fun m _ G eq => round m G fun m => by rw [eq]; exact rep_plain ..) 1
  clear strong round measure
  have finite : Summit.Products.Rough.HasLengths δ.C.module := fun a => ⟨by have := good.finite a; rwa [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq] at this⟩
  have none (t) := Fibres.Finer.FibreRefinement.koszul_whole (𝔹 := Θ.𝔹) (by simpa only [pow_one] using Θ.zero 1) (Weak.isConvex_of_ample Θ.ample.1) (Term.nef Θ t) good.good
  obtain ⟨x, values, zero, second⟩ := value m (Z := (cond · ⊤ X)) (zeros := fun e b v => cond e True (π.app b *ᵥ v = 0)) (η := η) (fun _ => le_top) η0
    (Bool.rec ⟨kx, kx.home good.inverts _ j m⟩ ⟨ky, ky.home good.inverts _ j m⟩) (Bool.rec rows fun _ _ => iff_of_true trivial trivial) (Bool.rec (fun t o =>
      (Rays.koszul_between (X := ⊥) (fun _ _ _ => Rk.ne_top _ _) fun _ => bot_le).trans
        ((add_le_add (none t).le (flaws t (Finset.Icc_subset_Icc_right (by omega) o))).trans_eq (zero_add _))) fun t _ => (none t).trans_le zero_le)
  have last {t t' u v E : ℝ} {w x z : Fin (d + 1) → ℝ} (e : u = l * t) (p : |u + (1 : NNReal) * (0 * t' + U * v)| ≤ E * (1 : NNReal) * η) (zero : z = 0)
      (q : |v - ((1 : ℤˣ) : ℤ) * ∑ r, -(l / U) * w r * (x r - z r)| ≤ 4 * η) : |t - ∑ r, w r * x r| ≤ (E + 4 * U) * (1 + |κ|) * (1 + |a|) * η := by
    simp only [zero, mul_assoc, ← Finset.mul_sum, Pi.zero_apply, sub_zero, Units.val_one, Int.cast_one, NNReal.coe_one, one_mul, zero_mul, zero_add, e] at p q
    rw [show t - ∑ r, w r * x r = (l * t + U * v - U * (v - -(l / U) * ∑ r, w r * x r)) / l by field]
    grw [abs_div, abs_of_pos l0, abs_sub, abs_mul, p, q, abs_of_pos U0, el, div_inv_eq_mul]; exact le_of_eq (by ring)
  exact ⟨x false, values false, last (eq ..) first (zero fun _ _ => trivial) (second 1)⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
