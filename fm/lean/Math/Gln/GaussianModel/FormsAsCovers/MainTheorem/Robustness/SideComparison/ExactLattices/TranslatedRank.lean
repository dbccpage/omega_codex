import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorTame
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RootedCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorRank

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}
open Summit.Products.Rough (HasLengths)

def Part.sup {V : Type} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (A B : Part H ρ) : Part H ρ :=
  ⟨A.row ⊔ B.row, fun a Z => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨A.ne_top a Z, B.ne_top a Z⟩) ((Rk.sup_sup (A.row a) (B.row a) Z Z).trans_eq' (by rw [sup_idem]; rfl)),
    fun _ _ _ m => sup_le ((A.maps m).trans (Submodule.comap_mono le_sup_left)) ((B.maps m).trans (Submodule.comap_mono le_sup_right))⟩

theorem Part.read_sup {V : Type} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} (A B : Part H ρ) (J γ) :
    (A.sup B).read J γ = A.read J γ ⊔ B.read J γ := Sub.ext (funext fun a => (site γ).map_sup (A.row a) (B.row a))

variable (X) in
theorem exists_agree [NeZero d] (r : ℕ) : ∃ (m : ℕ) (C : ℝ), ∀ {ι : Type} {𝒰 : Ultrafilter ι} {H} (𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self) {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)] {φ : ∀ i, X.self.all.Alg H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} (A R J Z : ∀ i, Sub (X.self.all.deg H) (φ i)) {v b z : ι → Deg H}
    (F : ∀ i, (𝕋 i).base.Sheaf H) {S : ∀ i, Summit.Products.GradedSubmodules ((F i).M.twist (b i))} {am t c c' σ τ σ' τ' s η},
    (∀ i, Values.Grounds sectionSites freeCoverPerm (Summit.Products.GradedSubmodules.quot (S i)) ((A i).mod (Z i))) → (∀ i, (A i).IsFinite) → (∀ i, Z i = R i ⊔ J i) →
    Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := v) r 𝒰 am (fun i => {(z i).1}) t c σ τ → Values.Governs (H := fun _ => H) (𝕋 := 𝕋) r 𝒰 am (fun i => {(z i).1}) t c' σ' τ' → 0 < η →
    (∀ᶠ i in 𝒰, IsNearlyRegularMod (A i) (R i) (J i) (am i) (m + r + 1 : ℕ) s η) → (∀ᶠ i in 𝒰, Values.IsQuotient m (v i) (b i) (z i) (F i) (S i)) →
    (∀ k, ∃ B, ∀ᶠ i in 𝒰, Values.IsOddFreeCover m sectionSites freeCoverPerm (v i) B (Summit.Products.power ((F i).M.twist (m • v i + b i)) (Fin k))) →
    letI M i := (A i).sp (R i); |σ M - σ' M| ≤ C * η ∧ ∀ᶠ i in 𝒰, ∀ t ∈ Finset.Icc 1 r, len ((M i).obj (t • v i)) ≤ s := by
  obtain ⟨m, C, both⟩ := Values.exists_both d r
  refine ⟨m, C + 2 * r * r, fun {ι 𝒰 H} 𝕋 V _ _ φ A R J Z v b z F S am t c c' σ τ σ' τ' s η grounds fin eq g g' pos eased quot bed => ?_⟩
  choose f key using fun i => exists_divide (am i) (fin i) (eq i)
  replace key := eased.mono fun i k t lo (hi : t ≤ m + r + 1) => key i k t lo (Nat.cast_le.2 hi)
  have short := key.mono fun _ k t (i : t ∈ Finset.Icc 1 r) => k t (Finset.mem_Icc.1 i).1 (by have := (Finset.mem_Icc.1 i).2; omega)
  have close {σ} (k : Ranks.IsRank 𝒰 (L := fun i => Values.stage (𝕋 i) (am i) (Values.kind _ H ∅)) r σ) :=
    abs_le.1 (Fine.rank_close k (fun _ => rfl) f (short.mono fun _ k t i => (k t i).imp And.left And.left))
  have _ (i) : HasLengths ((A i).mod (Z i)) := fun a => ⟨(fin i).hasRows _ a⟩
  have sp (i) : Values.spaces ((A i).mod (Z i)) = (A i).sp (Z i) := ((fin i).sp_eq _).symm
  have same := both (H := fun _ => H) (J' := TestsBoundedBy.odd) (m := s) grounds g g' (by simp [Set.disjoint_left]) pos bed
    ((quot.and key).mono fun i => .imp_right fun k t l => sp i ▸ (k t l.1 (le_add_right (le_add_right l.2))).2)
  rw [show (fun i => Values.spaces ((A i).mod (Z i))) = _ from funext sp, abs_le] at same
  exact ⟨abs_le.2 ⟨by linarith only [same, close g.1, close g'.1], by linarith only [same, close g.1, close g'.1]⟩, short.mono fun _ k t i => (k t i).1.2⟩

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) (W : ∀ q, Window (A.g q) c.T) (j : Bool)

abbrev Rank := Values.Ground (fun _ => H) (flatGroundFieldEmbedding <| A.Y' ·) → ℝ

abbrev aim (u : E.I × ℕ → Deg H) (a y : ℝ) (q : E.I × ℕ) : Deg H := (a / 8 - y) • (u q - (A.r q).Z) + (a - a / 8) • ((W q).q - (A.r q).Z - (W q).e)

structure IsReady (K : ℕ) (δ a x : ℝ) (v u z : E.I × ℕ → Deg H) : Prop where
  turned (ξ) : Fine.IsTurned E.T.𝒰 (A.covers W j ξ) x v u (A.r · |>.Z)
  inner (ξ) : Inner.IsInner K δ a E.T.𝒰 (A.covers W j ξ)
  narrow : 8 * (K * x) ≤ a
  small : K * δ ≤ 1 ∧ δ ≤ 32⁻¹
  long : K + 1 ≤ c.K
  start (q : E.I × ℕ) : Cvx ((A.g q).u + (A.g q).h)
  fixed : ∃ k ≥ 1, ∀ᶠ q in E.T.𝒰, In k (v q) (A.g q).p
  large (q : E.I × ℕ) : Diagonal.IsLarge (v q).1 ∧ Diagonal.IsLarge (A.g q).p.1
  mem (q : E.I × ℕ) : (z q).1 ∈ A.𝒵 q ∧ 0 ≤ (z q).1
  little : ∀ᶠ q in E.T.𝒰, In (δ / 16) (A.r q).Z (z q)
  vol : ∃ κ, ∀ᶠ q in E.T.𝒰, X.vol (A.g q).p ≤ κ * X.vol (A.g q).u

theorem base_le (q) : Cvx ((A.g q).p - (A.r q).Z) := (((A.g q).le.add (A.r q).cQ).add (cvx (A.r q).ample)).congr (by rw [(A.r q).eq]; module)

theorem _root_.FormsAsCovers.Summit.Diagonal.IsLarge.exists_below {p : P → ℝ} (h : Diagonal.IsLarge p) : ∃ x > (0 : ℝ), x • H.1 ≤ p :=
  let ⟨t, z, l⟩ := ((eventually_gt_atTop 0).and (h.eventually_le H.2)).exists; ⟨t⁻¹, inv_pos.2 z, (inv_smul_le_iff_of_pos z).2 l⟩

variable {A W j} {δ a x y : ℝ} {v u z : E.I × ℕ → Deg H}

namespace IsReady
variable (h : A.IsReady W j K δ a x v u z)
include h

theorem le (m : y ∈ Set.Icc 0 (δ / 6)) : |a / 8 - y| ≤ δ / 6 := have k := h.inner A.still; abs_le.2 ⟨by linarith [k.nonneg, m.2], by linarith [k.le, k.pos, m.1]⟩

theorem aimed (m : y ∈ Set.Icc 0 (δ / 6)) : A.IsAimed W j K δ a x v u (A.aim W u a y) (A.aim W (W · |>.q) a y) := by
  obtain ⟨k, one, fixed⟩ := h.fixed
  have inner := h.inner A.still
  have := (h.turned A.still).aimed (θ := 0) (ε := 0) (y := y) (z := a / 8) a h.small.2 le_rfl le_rfl one (by linarith only [h.le m, inner.pos]) fixed
  simp only [zero_smul, add_zero, sub_zero] at this
  exact ⟨this, inner, by linarith only [h.narrow, inner.nonneg], h.long, (h.large · |>.1.nonneg), h.start⟩

theorem eventually_small_translation : ∀ᶠ q in E.T.𝒰, In δ (A.g q).p (z q) ∧ In δ (v q) (z q) := h.little.mono fun q k => by
  have δ0 := (h.inner A.still).pos
  have key {p : Deg H} (cv : Cvx p) (l : Cvx ((2 : ℝ) • p - (A.r q).Z)) : In δ p (z q) :=
    have l := (l.smul (x := δ / 16) (by positivity)).add (cv.smul (x := 7 / 8 * δ) (by positivity)); ⟨(k.1.add l).congr, (k.2.add l).congr⟩
  exact ⟨key (A.g q).cp ((A.base_le q).add (A.g q).cp).congr, key (cvx ((h.turned A.still).ample q)) ((h.turned A.still).base q).2⟩

end IsReady

variable (X) [NeZero d] (r : ℕ)

set_option maxHeartbeats 1600000 in
theorem eventually_agree : ∀ᶠ K : ℕ in atTop, ∃ Λ : ℝ, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j δ a x y v u z t b b' am} {σ τ σ' τ' : A.Rank},
    A.IsReady W j K δ a x v u z → y ∈ Set.Icc 0 (δ / 6) → Values.Governs (H := fun _ => H) (h := v) r E.T.𝒰 am (fun q => {(z q).1}) t b σ τ →
    Values.Governs (H := fun _ => H) r E.T.𝒰 am (fun q => {(z q).1}) t b' σ' τ' → letI M q := (A.top (A.aim W u a y) q).sp (A.bot W j a (A.aim W u a y) q)
    |σ M - σ' M| ≤ Λ * δ ∧ ∃ s, ∀ᶠ q in E.T.𝒰, ∀ t ∈ Finset.Icc 1 r, len ((M q).obj (t • v q)) ≤ s := by
  obtain ⟨m, C, both⟩ := exists_agree X r
  filter_upwards [eventually_ge_atTop (m + r + 4 + Inner.room d 1)] with K long
  obtain ⟨⟨Λ, Λ0, s, eased⟩, L, size⟩ := And.intro (exists_eventually_isNearlyRegularMod K X) (exists_bound (𝔠 := 𝔠) X K (by omega))
  refine ⟨C * Λ, fun {_ _ _ c _ _ _ H E A W j δ a x y v u z t b b' am σ τ σ' τ'} ready my g g' => ?_⟩
  have h := ready.aimed my
  generalize A.aim W u a y = α at h ⊢
  have small := h.ray.small
  let Z q := (((A.S q).lower j).twist (α q + a • (W q).e)).sup (((A.S q).lower j).twist (α q))
  replace eased := eased (n := (m + r + 1 : ℕ)) h.ray h.inner (fun _ => A.areRows W j) (by norm_cast; omega) (by norm_cast; omega) h.narrow
  have quot := (h.ray.dom.and ready.eventually_small_translation).mono fun q k => have cv := cvx (am q); (A.S q).isQuotient (n := m) (α := α q) (Z := Z q) j (W q) (fun _ => le_sup_right) (ready.mem q)
    (k.2.1.mono (A.g q).cp (small.trans (by norm_num))) (h.nonneg q) cv (In.mono k.1.1 cv (small.trans (by norm_num))) (k.2.2.mono cv (small.trans (by norm_num)))
  have bed (k) := (size h).mono fun q size => (A.S q).oddBed (n := m) (h := v q) (b := m • v q + (α q - (A.g q).h)) (B := bound c d L (m + m)) renumbers k
    fun t i => ENNReal.toReal_le_of_le_ofReal bound_nonneg (by
      rw [← add_assoc, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]; exact (Rk_site freeCoverPerm _ ⊥).ge.trans (size (add_le_add i.2 (le_refl (m : ℝ)))))
  have := both (flatGroundFieldEmbedding <| A.Y' ·) (A.top α) (A.bot W j a α) (A.killed j α) (fun q => (Z q).read _ _) (A.S · |>.sheaf)
    (fun q => (A.S q).frame.part.grounds sectionSites freeCoverPerm (Z q) (α q - (A.g q).h)) (fun _ => Part.isFinite _) (fun _ => Part.read_sup ..) g g' (mul_pos Λ0 h.inner.pos) eased quot (⟨_, bed ·⟩)
  exact ⟨this.1.trans_eq (mul_assoc ..).symm, s, this.2⟩

set_option maxHeartbeats 800000 in
theorem exists_value : ∃ Λ : ℝ, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j K δ a x v u z t b} {σ τ : A.Rank} {Y : E.I × ℕ → X.Over}
    {F : ∀ q, (Y q).Cx H}, A.IsReady W j K δ a x v u z → r + d ≤ K → Values.Governs (H := fun _ => H) r E.T.𝒰 (fun q => (A.g q).ap X.self) (fun q => {(z q).1}) t b σ τ →
    (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) →
    ∀ᶠ q in E.T.𝒰, |σ (fun q => ((A.S q).upper.read sectionSites freeCoverPerm).sp (((A.S q).lower j).read _ _)) - t q (F q).obj.chi| ≤ b * (Λ * c.η) := by
  refine ⟨2 + 4 * (2 ^ (d + 1) * (d + 2)), fun {_ _ _ c _ _ _ H E A W j K δ a x v u z t b σ τ Y F} h long g same => ?_⟩
  obtain ⟨⟨κ, vol⟩, _, complex⟩ := And.intro h.vol (eventually_complex X).exists
  choose Q spec using fun q => complex (A.S q).toLevel sectionSites j
  have shape (q) := (A.S q).shape (γ := freeCoverPerm) (n := K + 1) j (W q) (spec q) (h.large q).2.nonneg (mod_cast h.long)
  have η0 := c.η0
  have K0 := c.K0
  refine (g.shape (η := (2 + 4 * (2 ^ (d + 1) * (d + 2))) * c.η) (by positivity) ((vol.and h.eventually_small_translation).mono fun q k => ⟨(A.S q).hasBed j (W q) k.1 renumbers,
    ⟨((A.g q).ap X.self).axes, inferInstance, IsAmple.axes_h _, fun t i => ((shape q).irregularity_le_of_same_axes _ (IsAmple.axes_h _) i.1 (by have := i.2; omega)).trans (by linarith only [η0])⟩,
    fun y e => Subtype.ext e ▸ subquotient_act_eq_zero (Part.isFinite _) (h.mem q).2
      ((A.S q).upper_le j (W q) (h.mem q).1 (h.mem q).2 (k.2.1.mono (A.g q).cp (h.small.2.trans (by norm_num))))⟩)).mono fun q k => ?_
  rw [← show (Q q).obj.chi = (F q).obj.chi from congrArg DFunLike.coe (Transport.polyFun_ext_range (p := Grand.GradedComplexes.hilbert (Q q)) (q := Grand.GradedComplexes.hilbert (F q))
    (((A.g q).ap X.self).smul (show 0 < c.range d by positivity)) fun g m => ((spec q).chi m).trans (same q g m))]
  exact k ((shape q).mono (by omega) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) η0.le))

variable {X r} in
theorem IsReady.isRooted (h : A.IsReady W j K δ a x v u z) {w : E.I × ℕ → Deg H} (le : ∀ q, Cvx (2 • w q) ∧ Cvx ((A.g q).p - 2 • w q))
    (good : ∀ᶠ q in E.T.𝒰, IsAmple (X.self.all.rich H) (w q) ∧ (∃ x > (0 : ℝ), x • H.1 ≤ (w q).1) ∧ Dom (X.self.all.rich H) (w q) (z q)) :
    letI C := A.covers W j fun q => ⟨_, le q⟩; Values.IsRooted (H := fun _ => H) (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) E.T.𝒰 w z fun q => (C q).Γ.sp (C q).Rel :=
  h.vol.elim fun _ vol => ⟨_, (good.and (vol.and h.eventually_small_translation)).mono fun q k => ⟨k.1.1, k.1.2.1, (h.mem q).2, k.1.2.2,
    (A.S q).rooted j (W q) k.2.1 renumbers (cvx k.1.1) ((le q).2.add (cvx k.1.1)).congr, subquotient_act_eq_zero (Part.isFinite _) (h.mem q).2 fun D =>
      ((A.S q).upper_le j (W q) (h.mem q).1 (h.mem q).2 (k.2.2.1.mono (A.g q).cp (h.small.2.trans (by norm_num))) _).trans_eq (congrArg _ (add_right_comm ..))⟩⟩

set_option maxHeartbeats 1600000 in
theorem exists_rank : ∃ N₀ > 0, ∀ᶠ K : ℕ in atTop, ∃ Λ Λ' : ℝ, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j δ a x y v u z b b' b'' am}
    {t t' : E.I × ℕ → Transport.Test H} {σ τ : A.Rank} {Y : E.I × ℕ → X.Over} {F : ∀ q, (Y q).Cx H}, A.IsReady W j K δ a x v u z → y ∈ Set.Icc 0 (δ / 6) →
    (∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (A.covers W j ξ) (fun q => {(z q).1}) N₀ K δ x t t' v u u') →
    (∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (A.g q).p b ∧ Diagonal.SheafComparison.HasNorm X (t' q) (v q) b') →
    Values.Governs (H := fun _ => H) (h := v) r E.T.𝒰 am (fun q => {(z q).1}) t' b'' σ τ → (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) →
    letI M q := (A.top (A.aim W u a y) q).sp (A.bot W j a (A.aim W u a y) q)
    (∀ᶠ q in E.T.𝒰, |σ M - t q (F q).obj.chi| ≤ Λ * δ + Λ' * (1 + b) * c.η) ∧ ∃ s, ∀ᶠ q in E.T.𝒰, ∀ t ∈ Finset.Icc 1 r, len ((M q).obj (t • v q)) ≤ s := by
  refine (Fine.exists_core X).imp fun N₀ => .imp_right fun core => ?_
  obtain ⟨m, core, le⟩ := (core.and (eventually_ge_atTop r)).exists
  obtain ⟨Λ', value⟩ := exists_value (𝔠 := 𝔠) X m
  filter_upwards [core, eventually_agree (𝔠 := 𝔠) X m, eventually_ge_atTop (m + d)] with K ⟨Λ₂, core⟩ ⟨Λ₁, agree⟩ long
  refine ⟨Λ₁ + Λ₂, m * Λ', fun {_ _ _ c _ _ _ H E A W j δ a x y v u z b b' b'' am t t' σ τ Y F} h my feeds norm g same => ?_⟩
  obtain ⟨⟨k, one, fixed⟩, δ0, _⟩ := And.intro h.fixed (And.intro (h.inner A.still).pos h.small.2)
  obtain ⟨θ, θ0, eθ⟩ : ∃ θ > 0, θ * k = δ / 4 := ⟨δ / 4 / k, by positivity, by field_simp⟩
  have lθ := (le_mul_of_one_le_right θ0.le one).trans_eq eθ
  obtain ⟨w, ew⟩ : ∃ w : E.I × ℕ → Deg H, ∀ q, w q = (θ / 2) • (A.g q).p + (δ / 16) • (A.r q).Z := ⟨_, fun _ => rfl⟩
  have base (q) := (A.r q).cZ.smul (x := δ / 16) (by positivity)
  have ample (q) : IsAmple (X.self.all.rich H) (w q) := ew q ▸ (((A.g q).ap _).smul (half_pos θ0)).add (base q).nef
  have under (q) {l : ℝ} (lo : δ ≤ l) : Cvx (2 • w q) ∧ Cvx (l • (A.g q).p - 2 • w q) := ⟨((cvx (ample q)).add (cvx (ample q))).congr,
    (((A.g q).cp.smul (x := l - θ - δ / 8) (by linarith)).add ((A.base_le q).smul (x := δ / 8) (by positivity))).congr (by rw [ew]; module)⟩
  have fits (q) : Cvx (2 • w q) ∧ Cvx ((A.g q).p - 2 • w q) := (under q (l := 1) (by linarith)).imp_right (·.congr)
  let ξ : A.Twists := fun q => ⟨_, fits q⟩
  have eq (q D) : D + (A.aim W u a y q - (θ • (A.g q).p + (δ / 8) • (A.r q).Z)) + 2 • w q = D + A.aim W u a y q := by rw [ew]; module
  obtain ⟨_, feeds⟩ := feeds ξ
  obtain ⟨σ₁, _, σ₂, _, g₁, g₂, near⟩ := core (fun q => (A.S q).trueCover sectionSites freeCoverPerm j (W q) (ξ q)) (β := fun q => -(2 • w q)) (A := A.top (A.aim W u a y))
    (R := A.bot W j a (A.aim W u a y)) (A' := fun q => (A.S q).upper.read _ _) (R' := fun q => ((A.S q).lower j).read _ _)
    ((h.turned ξ).aimed (θ := θ) (ε := δ / 8) (y := y) (z := a / 8) a h.small.2 θ0.le (by positivity) one (by linarith only [h.le my, eθ]) fixed) (h.inner ξ) h.narrow h.small.1 (A.g · |>.big)
    (h.isRooted fits (h.little.mono fun q l => ⟨ample q, let ⟨x, x0, l⟩ := (h.large q).2.exists_below (H := H); ⟨θ / 2 * x, by positivity, by
      rw [ew, mul_smul]; exact le_add_of_le_of_nonneg (smul_le_smul_of_nonneg_left l (half_pos θ0).le) (smul_nonneg (by positivity) (A.r q).nonneg.2.1)⟩,
      ((Transport.Dom.zero (((A.g q).ap X.self).smul (half_pos θ0)).nef).add l).congr (ew q).symm⟩))
    ⟨⌈2 / θ⌉₊, .of_forall fun q => (((cvx (ample q)).smul (sub_nonneg.2 (Nat.le_ceil (2 / θ)))).add ((base q).smul (x := 2 / θ) (by positivity))).congr (b := ⌈2 / θ⌉₊ • w q - (A.g q).p)
      (by rw [ew]; match_scalars <;> field_simp <;> ring)⟩ feeds
    ((norm.and h.eventually_small_translation).mono fun q k => ⟨⟨(h.large q).2.exists_below, k.2.1, k.1.1⟩, ⟨(h.large q).1.exists_below, k.2.2, k.1.2⟩, (In.of (under q le_rfl).1 (under q le_rfl).2).neg⟩)
    (fun _ => Part.isFinite _) (fun q D cv => ⟨A.top_eq W j ξ (eq q D) cv, A.bot_eq W j ξ (eq q D)⟩)
    fun q D => ⟨congrArg (site freeCoverPerm <| (A.S q).upper.row ·) (neg_add_cancel_right D (2 • w q)).symm,
      congrArg (site freeCoverPerm <| ((A.S q).lower j).row ·) (neg_add_cancel_right D (2 • w q)).symm⟩
  obtain ⟨first, s, size⟩ := agree h my (g.mono le) g₁
  exact ⟨(value h long g₂ same).mono fun q last => ((abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add first near)) last)).trans_eq (by ring),
    s, size.mono fun _ k t i => k t (Finset.Icc_subset_Icc_right le i)⟩

end Setting
end FormsAsCovers.Summit.Robustness.Covers
