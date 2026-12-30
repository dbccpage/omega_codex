import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.DivisorCutting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} [NeZero d] {B u : P → ℝ} {𝒯 : ∀ H : (convex P).Convex, Deg H → Set (Test H)}
open Fibres (polars polars_mem)
open FormsAsCovers.Summit.Boundary (Covers isDivisor_of_mem)
open FormsAsCovers.Tests.Space (inf_div)

variable (X B u 𝒯) in
def HasSmallNormOnCover : Prop := ∃ L : ℕ → List (P → ℝ), (∀ n : ℕ, Covers X B u (1 / (n + 1)) (L n)) ∧
  ∀ᶠ H in polars P, ∀ r > (0 : ℝ), ∀ a > 0, ∀ᶠ n in atTop, ∀ D ∈ L n, Full X (𝒯 H) (r • H.1) {D} a

omit [NeZero d] in
theorem HasSmallNormOnCover.mono (f : HasSmallNormOnCover X B u 𝒯) {v} (l : v ≤ u) : HasSmallNormOnCover X B v 𝒯 := let ⟨L, a, b⟩ := f; ⟨L, fun n => (a n).mono l le_rfl, b⟩

omit [NeZero d] in
theorem HasSmallNormOnCover.add {v} : HasSmallNormOnCover X B u 𝒯 → HasSmallNormOnCover X B v 𝒯 → HasSmallNormOnCover X B (u + v) 𝒯 := by
  rintro ⟨S, a, b⟩ ⟨S', a', b'⟩
  refine ⟨fun n => S (2 * n + 1) ++ S' (2 * n + 1), fun n => ((a _).add (a' _)).mono le_rfl (le_of_eq (by push_cast; field_simp; ring)), ?_⟩
  filter_upwards [b, b'] with H b b' r q ε p
  exact ((tendsto_atTop_mono (g := fun n : ℕ => 2 * n + 1) (by grind) tendsto_id).eventually ((b r q ε p).and (b' r q ε p))).mono fun _ => List.forall_mem_append.2

set_option maxHeartbeats 1600000 in
theorem HasSmallNormOnCover.boundsAt (fades : HasSmallNormOnCover X B u 𝒯) (theta : X.HasTheta B) (B0 : 0 ≤ B) (cB : IsConvex B) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) :
    ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = B → ∀ᶠ r : ℝ in atTop, ∀ c ≥ 0, Full X (𝒯 H) (r • H.1) ∅ c → BoundsAt X (𝒯 H) 0 {u} b 0 r := by
  obtain ⟨L, cover, parts⟩ := fades
  obtain ⟨A, A0, D, hD, eff⟩ := theta.exists B0
  obtain ⟨C₀, z, one, -, sharp⟩ := Frame.exists_sharp d
  have C1 : 1 ≤ Frame.cutCostErrorConstant d C₀ ∧ C₀ ≤ Frame.cutCostErrorConstant d C₀ := by constructor <;> nlinarith [Frame.mul_sq_le_cutConstant_for_cost (r := d) one]
  generalize hC : Frame.cutCostErrorConstant d C₀ = C at C1
  obtain ⟨C1, C2⟩ := C1
  have sum (n i) : 0 ≤ ((L n).take i).sum ∧ ((L n).take i).sum ∈ (convex P).Div :=
    ⟨List.sum_nonneg fun D m => ((cover n).1 D (List.mem_of_mem_take m)).1, list_sum_mem fun D m => ((cover n).1 D (List.mem_of_mem_take m)).2⟩
  have cD (k) : D k ∈ (convex P).Convex := sub_add_cancel (D k) _ ▸ add_mem (Divisors.unit_mem (hD k).2) ((convex P).Convex.smul_mem A0.le Divisors.majorant_mem)
  filter_upwards [parts, polars_mem du, polars_mem (Tests.Space.mem_div (Y := convex P) Divisors.majorant_mem), eventually_countable_forall.2 fun k => polars_mem (Tests.Space.mem_div (cD k)),
    eventually_countable_forall.2 fun x : ℕ × ℕ => polars_mem (inf_div du (sum x.1 x.2).2),
    eventually_countable_forall.2 fun n => (L n).finite_toSet.eventually_all.2 fun D m => polars_mem ((cover n).1 D m).2] with H parts mu maj mD mS mL big b eb
  obtain ⟨g, eg⟩ : ∃ g : Deg H, g.1 = u := ⟨⟨u, mu⟩, rfl⟩
  have round := (IsAmple.polar (A := X.self.all.rich H)).eventually
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (r := (80 * C)⁻¹) (by positivity)).eventually (round g)] with r r0 dg c c0 full ω pos ε ε0
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 3; have L0 := Turned.sliceCostConst_pos (r := d) one
  have s0 : 0 < lastPiecesConstCost C := by unfold lastPiecesConstCost; positivity
  have nb : IsConvex b.1 := eb ▸ cB
  have dom (G : Deg H) {x : ℝ} (p : 0 < x) : ∀ᶠ K : ℕ in atTop, Dom (X.self.all.rich H) ((x * r) • polar H) ((K : ℝ)⁻¹ • G) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos p r0)).eventually (round G), eventually_gt_atTop 0] with K k K0
    have := k.smul (x := (K : ℝ)⁻¹) (by positivity)
    rwa [smul_smul, inv_mul_cancel_left₀ (by positivity)] at this
  have share (x : ℝ) := exists_pos_mul_lt (div_pos ε0 three_pos) (Turned.sliceCostConst d C₀ ^ 3 * x)
  have small {η} (p : 0 < η) := ((eventually_loss_le X H pos r0 p).and (Ioc_mem_nhdsGT (b := 0) (a := (20 * C)⁻¹) (by positivity))).exists
  obtain ⟨⟨a, a0, la⟩, η, η0, lη⟩ := And.intro (share (290 * C ^ 4)) (share (11 * lastPiecesConstCost C * cost d 1 * C ^ 3 * (c * (1 + cost d 3))))
  obtain ⟨δ, first, δ0, δ1⟩ := small η0
  obtain ⟨n, narrow, each⟩ := (((tendsto_add_atTop_nat 1).eventually (dom (A • ⟨_, maj⟩) δ0)).and (parts r r0 a a0)).exists
  let m := (L n).length
  let S (i : ℕ) : Deg H := if i ≤ m then ⟨_, mS (n, i)⟩ else g
  obtain ⟨K, K0, tiny⟩ := ((eventually_gt_atTop 0).and ((finite_Iic (m + 1)).eventually_all.2 fun i _ => dom (S i) (x := (80 * C)⁻¹) (by positivity))).exists
  obtain ⟨ξ, ξ0, lξ⟩ := share ((K * (m + 1) : ℕ) * (c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost C))
  obtain ⟨θ, second, θ0, θ1⟩ := small ξ0
  obtain ⟨v, dv, v0, neg, le⟩ := (cover n).2
  have K1 : 0 ≤ (K : ℝ)⁻¹ := by positivity
  have top : S (m + 1) = g := by simp [S]
  obtain ⟨k, eff⟩ := (eff (δ := (K : ℝ)⁻¹ * (1 / (n + 1))) (u := ((K : ℝ)⁻¹ • (S (m + 1) - S m)).1) (by positivity) (mul_pos θ0 r0)
    (isDivisor_of_mem (Submodule.smul_mem _ _ (sub_mem (by simpa [top, eg]) (by simpa [S] using inf_div du (sum n m).2))))
    (isDivisor_of_mem (Submodule.smul_mem _ (K : ℝ)⁻¹ dv)) (smul_nonneg K1 v0) (neg.smul B0 v0 _) (by
      rw [mul_smul, ← smul_add]
      refine smul_le_smul_of_nonneg_left (fun p => ?_) K1
      have le' := le p; have v0' := v0 p; have := mul_pos (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) (X.weak_pos p)
      clear * - this le' v0' eg; simp [S, m, eg] at *; grind) big).exists
  filter_upwards [first, second] with ζ first second
  filter_upwards [eff, eventually_ge_atTop 0] with N eff N0 Y R _ _ _ E h μ o _ steady on τ admits
  have nef := o.nef (Y := Y); have am : IsAmple (Y.all.rich H) h := ⟨r, r0, o.round N0 nb⟩
  have kills : EquationAnnihilates g E := let ⟨_, e, k⟩ := on u rfl; Subtype.ext (e.trans eg.symm) ▸ k
  have low {x : ℝ} {G} (p : 0 < x) (l : Dom (X.self.all.rich H) ((x * r) • polar H) G) : Dom (Y.all.rich H) ((x * r) • (polar H + N • b)) G :=
    l.mono (mem_of_eq_of_mem (by module) ((X.self.all.rich H).nef.smul_mem (x := b) (show 0 ≤ x * r * N by positivity) nb))
  have up {G} (l) := o.dom (Y := Y) (g := G) (c := (80 * C)⁻¹) (by positivity) (low (by positivity) l)
  have unit {x G} (l : x ≤ (20 * C)⁻¹) (k : Dom (Y.all.rich H) (x • h) G) : Dom (Y.all.rich H) h G := one_smul ℝ h ▸ k.of_le nef (l.trans (inv_le_one_of_one_le₀ (by linarith only [C1])))
  let V : Deg H := ((K : ℝ)⁻¹ * (1 / (n + 1))) • ⟨_, mD k⟩
  have V0 : 0 ≤ V.1 := smul_nonneg (by positivity : 0 ≤ (K : ℝ)⁻¹ * (1 / (n + 1))) (hD k).1
  have dV : Dom (Y.all.rich H) ((δ * r) • (polar H + N • b)) (K • V) := by
    have unit := Submodule.smul_mem _ ((n + 1 : ℕ) : ℝ)⁻¹ (hD k).2
    have := (low δ0 narrow).add (show Dom _ 0 (((n + 1 : ℕ) : ℝ)⁻¹ • (⟨_, mD k⟩ - A • ⟨_, maj⟩) : Deg H) from
      ⟨(zero_add (M := Deg H) _).symm ▸ Divisors.unit_mem unit, (zero_sub (G := Deg H) _).symm ▸ Divisors.unit_mem (neg_mem unit)⟩)
    rw [add_zero] at this
    refine Eq.subst (motive := Dom _ _) ?_ this
    simp only [V]; match_scalars <;> field_simp; simp
  have gap {i} (l : i < m) : (S (i + 1) - S i).1 ∈ Icc 0 (L n)[i] := by
    have pos := ((cover n).1 _ (List.getElem_mem l)).1
    simp only [S, l.le, Nat.add_one_le_of_lt l, ite_true, Submodule.coe_sub, List.sum_take_succ _ _ l]
    constructor <;> intro p <;> have := pos p <;> dsimp at this ⊢ <;> clear * - this <;> grind
  have mono : Monotone (S · |>.1) := monotone_nat_of_le_succ fun i => by
    obtain l | rfl | l := lt_trichotomy i m
    exacts [sub_nonneg.1 (gap l).1, by simp [S, eg], by simp [S, l.not_ge, l.not_gt]]
  have nk : (θ * r) • (polar H + N • b) ∈ (Y.all.rich H).nef := (X.self.all.rich H).nef.smul_mem (mul_pos θ0 r0).le o.low
  have dk := o.dom θ0.le (.refl nk)
  obtain ⟨x, inj, mem, last⟩ := exists_denominator (Y := Y) (R := R) (h := h) (w := (K : ℝ)⁻¹ • (S (m + 1) - S m)) (v := V) (g := (θ * r) • (polar H + N • b)) nef (smul_nonneg K1 (sub_nonneg.2 (mono m.le_succ))) V0
    (unit (x := 2 * (80 * C)⁻¹) (by field_simp; norm_num) (smul_sub (K : ℝ)⁻¹ (S (m + 1)) (S m) ▸ ((up (tiny _ (mem_Iic.2 le_rfl))).sub (up (tiny m m.le_succ))).congr))
    (unit ((mul_le_of_le_one_left δ0.le K.cast_inv_le_one).trans δ1) (by
      have := (o.dom δ0.le dV).smul K1
      rwa [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)] at this)) nk (unit θ1 dk) (by subst eb; exact eff)
  obtain ⟨σ, f⟩ := sharp ⟨Y.all.rich H, ⟨R⟩⟩ h am
  have M := Frame.moves Y H
  have F : IsFrame (R := R) (Y.all.rich H) h C σ := f.isFrame M hC.le
  have add : TriAdditive fun E : (Y.all.axes H).Mod R => τ E.obj.chi := fun _ _ _ e => (congrArg τ (funext fun a => chi_additive _ _ a e)).trans (map_add τ ..)
  have loc := (((Turned.isLocal_size f M).mul (c := 290 * C ^ 4 * a) (by positivity)).add
    ((Turned.isLocal_loss f M δ0.le (δ1.trans (by gcongr)) (o.dom δ0.le dV) (Y.all.of (K • V) 1)).mul (c := 11 * lastPiecesConstCost C * cost d 1 * C ^ 3 * (c * (1 + cost d 3))) (by positivity))).add
    ((Turned.isLocal_loss f M θ0.le (θ1.trans (by gcongr)) dk x).mul (c := (K * (m + 1) : ℕ) * (c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost C)) (by positivity))
  refine (loc.abs_le L0.le add (p := fun I => Thick I h ∧ EquationAnnihilates g I) (fun φ I i => ?_) (fun φ I angles i => ?_) ⟨steady.thick, kills⟩).trans ?_
  · have k := f.cut M (σ.isExt φ I) (σ.below_lo ..).mono (σ.above_hi ..)
    have z := i.2.cuts (F.gentle (g := g) ((up dg).of_le nef (by gcongr; norm_num))).above (by linarith only [Real.two_le_pi]) (σ.cuts φ I)
    exact ⟨⟨i.1.under nef (under_of_below k), z.1⟩, i.1.under nef (under_of_below (k.third (σ.isExt φ I))), z.2⟩
  · have thick {σ J} (s : IsShare σ I J h C (lastPiecesConstCost C) (Y.all.rich H)) : Thick J h :=
      i.1.under nef (under_of_below ⟨one_pos, s0.le, (one_mul _).trans_le s.2, fun x p q e => (one_mul _).trans_le (s.3 x p q e)⟩)
    refine (abs_le_of_parts (E := I) (b := 0) (τ := (τ ·.obj.chi)) (Turned.isFrame_rotate F (-φ - 1 / 10)) nef
      ⟨show σ.above (_ - _) I from angles.1.mono (by linarith only), show σ.below (_ - _) I from angles.2.mono (by linarith only)⟩ (m := m) K0 (Subtype.ext (by simpa [S])) mono
      (top ▸ i.2) (top ▸ up dg) (fun i l => up (tiny i l)) ⟨δ0.le, δ1⟩ ⟨θ0.le, θ1.trans (inv_le_one_of_one_le₀ (by linarith only [C1]))⟩ V0 (o.dom δ0.le dV) dk last
      ⟨c0, fun _ _ _ e _ _ => add e, fun J s => full am (o.round (Y := Y) N0 nb) (thick s) (by simp [IsAnnihilatedByEquations]) τ admits⟩ a0.le le_rfl fun j l J s _ k => ?_).trans_eq (by ring)
    rw [add_zero]
    exact each _ (List.getElem_mem l) am (o.round (Y := Y) N0 nb) (thick s) (forall_eq.2 ⟨⟨_, mL n _ (List.getElem_mem l)⟩, rfl,
      k.mono (smul_nonneg K1 (gap l).1) ((smul_le_of_le_one_left (gap l).1 (K.cast_inv_le_one (α := ℝ))).trans (gap l).2)⟩) τ admits
  grw [first steady o dV ⟨_, _, Y.all.one (nsmul_nonneg V0 K), isUnit_one, rfl⟩ (of_mem (K • V) 1), second steady o (.refl nk) inj mem, zero_mul, steady.size]
  have μ0 := steady.nonneg
  linarith only [mul_le_mul_of_nonneg_right la.le μ0, mul_le_mul_of_nonneg_right lη.le μ0, mul_le_mul_of_nonneg_right lξ.le μ0]

theorem HasSmallNormOnCover.hasNorm (fades : HasSmallNormOnCover X B u 𝒯) (theta : X.HasTheta B) (B0 : 0 ≤ B) (cB : IsConvex B) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) :
    ∀ᶠ H in polars P, X.IsBig H.1 → Grows (𝒯 H) → (∀ᶠ r : ℝ in atTop, ∃ c ≥ 0, Full X (𝒯 H) (r • H.1) ∅ c) → ∀ ⦃b : Deg H⦄, b.1 = B → HasNorm X (𝒯 H) 0 {u} b 0 := by
  filter_upwards [fades.boundsAt theta B0 cB du u0] with H main big grows full b eb r r0 ω pos ε ε0
  obtain ⟨K, ⟨main, c, c0, full⟩, one⟩ := (((tendsto_id.atTop_mul_const r0).eventually ((main big eb).and full)).and (eventually_ge_atTop 1)).exists
  have K0 := one_pos.trans_le one; have := cost_twist_constant_pos d K
  filter_upwards [main c c0 full pos (ε / cost d K) (by positivity)] with ζ le
  filter_upwards [le] with N le Y R _ _ _ E h m o _ steady on τ admits
  have n := (Y.all.rich H).nef.smul_mem K0.le o.nef
  refine (le (h := K • h) ⟨mul_pos K0 r0, o.low, mem_of_eq_of_mem (by dsimp; module) ((X.self.all.rich H).nef.smul_mem K0.le o.rest)⟩ (by rw [sub_zero]; exact n)
    (steady.change o.nef K0 (.refl n)) on τ (grows ?_ admits)).trans_eq (by simp [field])
  exact show K • h - h ∈ (Y.all.rich H).nef from mem_of_eq_of_mem (by module) ((Y.all.rich H).nef.smul_mem (sub_nonneg.2 one) o.nef)

end FormsAsCovers.Summit.Strong
