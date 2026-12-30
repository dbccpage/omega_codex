import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.RankFunctionsAgree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Transport Robustness Rays
open Grand.Limit (Divisors IsConvex)
open Products.Rough (shift)
open Robustness.Link (ShiftRepresentation)

variable {P : Type} [Divisors P] {d N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W : Deg H} {t : Generic.Test (X.self.all.axes H)} {Ω : Set P} {𝓦 : Set (P → ℝ)}
  {n : ℕ → ℕ} {h : ℕ → Deg H} {K δ a l₀ l₁ : ℝ} (Λ : Line N (delay d) z W t Ω 𝓦 n h K δ a l₀ l₁ (X := X))

variable (X h K) in
def IsAdmissibleRayTwist (e g : ℕ → Deg H) : Prop := ∀ i, (IsConvex (e i).1 ∧ 0 ≤ (e i).1) ∧ Dom (X.self.all.rich H) (K • (h i + e i)) (g i)

def Line.Gives [Fact (X.IsBig H.1)] [Fact (X.line.IsBig Λ.H'.1)] (𝒰 : Ultrafilter ℕ) (n₀ : ℕ) {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (x : ℝ) (b g : ℕ → Deg H)
    (p : ℕ → Deg Λ.H') (ρ : Values.Ground (fun _ => H) 𝕋 → ℝ) : Prop :=
  IsMeter (H := fun _ => H) (H' := fun _ => Λ.H') 𝒰 (opened d) n₀ (fun i => (Λ.linePolarisation i).toCircleProduct (T i)) b p (fun i => {(n i • Λ.w.K).1}) (x • fun i => Λ.τ i ∘ₗ shift (Λ.w.up (g i))) ρ

variable {Λ} in
theorem Line.Gives.mono [Fact (X.IsBig H.1)] [Fact (X.line.IsBig Λ.H'.1)] {𝒰 n₀ n₁} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat} {x b g p ρ} (k : Λ.Gives 𝒰 n₀ T x b g p ρ)
    (l : n₀ ≤ n₁) : Λ.Gives 𝒰 n₁ T x b g p ρ := k.imp fun _ => .imp fun _ => .imp_right (.imp fun _ => .imp_left l.trans')

theorem Line.normed {𝒰 : Ultrafilter ℕ} {e g x} (late : 𝒰 ≤ atTop (α := ℕ)) (one : 0 ≤ a ∧ |x| * a ≤ 1) (k : IsAdmissibleRayTwist X h K e g) :
    Values.Normed X.line 𝒰 (H := fun _ => Λ.H') N (n · • Λ.w.K) (x • fun i => Λ.τ i ∘ₗ shift (Λ.w.up (g i))) (fun i => Λ.p i + Λ.w.up (e i)) 1 :=
  have ⟨ρ, deep, _⟩ := Λ.rig k; have am (i) := ample_of (X := X.line) (ρ.fits i).high
  ⟨am, .of_forall fun i => forall_eq.2 (((ρ.fits i).high.kill _ (.inr rfl)).imp_right fun k => ⟨_, rfl, k.1, k.2⟩), deep_one deep (am · |>.nef) one.1 one.2 late fun _ => subset_rfl⟩

theorem Line.flat {e : Deg H} (cv : IsConvex e.1) : (IsConvex (Λ.w.up e).1 ∧ Link.slopes (Λ.w.up e) = 0) ∧ ∀ y, (Λ.w.up e).1 y = e.1 y.1 := 
  have k (v : ℝ × ℝ) : Tendsto (fun υ : ℝ => υ⁻¹ • v) atTop (nhds 0) := zero_smul ℝ v ▸ tendsto_inv_atTop_zero.smul_const v
  ⟨⟨convex_fst cv, Link.HasSlopes.eq (k (e.1 _, e.1 _))⟩, fun _ => rfl⟩

variable (d) in
set_option maxHeartbeats 1600000 in
theorem eventually_agrees (n₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {z W : Deg H} {t Ω 𝓦 n h K δ a l₀ l₁}
    (Λ : Line N (delay d) z W t Ω 𝓦 n h K δ a l₀ l₁ (X := X)) [Fact (X.IsBig H.1)] [Fact (X.line.IsBig Λ.H'.1)] {𝒰 : Ultrafilter ℕ} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat}
    {x ε e g ρ ρ'}, 𝒰 ≤ atTop (α := ℕ) → 0 ≤ a ∧ |x| * a ≤ 1 → δ ∈ Set.Icc 0 ε → 0 ≤ K → IsAdmissibleRayTwist X h K 0 g → IsAdmissibleRayTwist X h K e (g + lag d • e) → Λ.Gives 𝒰 n₀ T x h g Λ.p ρ →
    Λ.Gives 𝒰 n₀ T x (h + e) (g + lag d • e) (fun i => Λ.p i + Λ.w.up (e i)) ρ' → Agrees (𝕋 := 𝕋) 𝒰 N (lag d) h e (n · • Λ.w.K₀) 1 ε ρ ρ' := by
  filter_upwards [exists_agrees d (opened d) n₀] with N main P _ X Y H z W t Ω 𝓦 n h K δ a l₀ l₁ Λ _ _ 𝒰 𝕋 T x ε e g ρ ρ' late one less K0 short long first second
  convert main (H := fun _ => H) (H' := fun _ => Λ.H') (e := e) (W := (n · • Λ.w.K)) (x := 1) (ρ' := ρ') (ε := ε) (t := x • fun i => Λ.τ i ∘ₗ shift (Λ.w.up (g i)))
    (fun i => { Λ.linePolarisation i with slight := (Λ.linePolarisation i).slight.trans (mul_le_mul_of_nonneg_right less.2 (Nat.cast_nonneg _)) }) T (less.1.trans less.2) (by simp) (fun i => Λ.flat (long i).1.1)
    (by simpa only [Pi.zero_apply, map_zero, add_zero] using Λ.normed late one short)
    (Λ.normed (e := e) late one fun i => ⟨(long i).1, (short i).2.mono (((long i).1.1.const_mul K0).congr fun _ => by dsimp; ring)⟩) first ?_
    (.of_forall fun i => Λ.large.imp fun _ => .imp_right fun l => le_add_of_le_of_nonneg (l i) fun y => (long i).1.2 y.1) using 2 with i
  · exact Subtype.ext (congrArg (n i • ·) Λ.w.mid)
  refine Eq.subst (motive := fun t => IsMeter _ _ _ _ _ _ _ t ρ') ?_ second
  ext i χ
  change x * Λ.τ i (fun c => χ (c + Λ.w.up (g i + lag d • e i))) = 1 * (x * Λ.τ i fun c => χ (c + Λ.w.up (g i) + lag d • Λ.w.up (e i)))
  simp only [one_mul, map_add, map_nsmul, add_assoc]

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_faint_rank : ∃ J, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)] (𝒰 : Ultrafilter ℕ)
    {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {h : ℕ → Deg H} {p W : ℕ → Deg H'} {δ} (s : ∀ i, StrongRankDescent.SmallSlopeLinePolarisation (h i) (p i) N δ) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) {t u a}, (∀ i, IsAmple (Y.all.rich H) (h i)) →
    δ ∈ Set.Icc 0 1 → Values.Normed X.line 𝒰 (H := fun _ => H') N W t p 1 → (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • H'.1 ≤ (p i).1) ∧ AreSmall X.line.self {u} ((N : ℝ)⁻¹ • p i)) → δ ≤ a →
    Deep X.line 𝒰 (H := fun _ => H') t (fun i => {u, (W i).1}) p (a - δ) → ∃ ρ, IsMeter (H := fun _ => H) (H' := fun _ => H') 𝒰 (opened d) J (fun i => (s i).toCircleProduct (T i)) h p (fun i => {(W i).1}) t ρ ∧
      IsSmall (𝕋 := 𝕋) 𝒰 N h (fun i => {fun x => (W i).1 (x, 0), fun x => u (x, 0)}) a ρ := by
  obtain ⟨J, _, -, meters⟩ := Rays.exists_meters d 0
  refine ⟨StrongRankDescent.followed d J, meters.mono fun N main P _ X Y H H' _ _ 𝒰 𝕋 h p W δ s T t u a low unit ⟨am, small, deep⟩ narrow less edge => ?_⟩
  obtain ⟨σ, rank, near⟩ := main 𝒰 (H := fun _ => H) (H' := fun _ => H') (D := fun i => {(W i).1}) 𝕋 s T low (fun _ => Values.kind Y H ∅) unit am ((narrow.and small).mono fun _ => .imp_left And.left)
  refine ⟨σ t, (rank t deep).2, fun M Γ η m η0 uniform cover => ?_⟩
  obtain ⟨_, -, -, value⟩ := near (M := M) (D' := fun i => {u, (W i).1}) (m := m) η0 uniform (.of_forall fun i => Set.subset_insert ..) (by
    filter_upwards [narrow, small, cover] with i narrow small cover
    rw [StrongRankDescent.zeroSlices, Set.image_pair]; rw [Set.pair_comm] at cover; exact ⟨Set.forall_mem_insert.2 ⟨narrow.2 _ rfl, small⟩, cover⟩)
  simpa only [add_sub_cancel] using (value t deep).2 (a - δ) (sub_nonneg.2 less) edge

variable (d) in
set_option maxHeartbeats 1600000 in
theorem blind_eventually_boundary_independent (n₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {z W : Deg H} {t Ω 𝓦 n h K δ a l₀ l₁}
    (Λ : Line N (delay d) z W t Ω 𝓦 n h K δ a l₀ l₁ (X := X)) [Fact (X.IsBig H.1)] [Fact (X.line.IsBig Λ.H'.1)] {𝒰 : Ultrafilter ℕ} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, ShiftRepresentation (𝕋 i).base.flat}
    {x ε g ρ} {u e : Deg H}, 𝒰 ≤ atTop (α := ℕ) → 0 ≤ a ∧ |x| * a ≤ 1 → δ ∈ Set.Icc 0 1 → δ + |x| * δ ≤ ε → lag d ≤ K → IsAdmissibleRayTwist X h K 0 g → Λ.Gives 𝒰 n₀ T x h g Λ.p ρ →
    u.1 ∈ 𝓦 → IsConvex e.1 ∧ 0 ≤ e.1 → IsConvex (e.1 - a • u.1) → ∃ ρ', Agrees (𝕋 := 𝕋) 𝒰 N (lag d) h (fun _ => e) (n · • Λ.w.K₀) 1 ε ρ ρ' ∧
      IsSmall (𝕋 := 𝕋) 𝒰 N (h + fun _ => e) (fun i => {(n i • Λ.w.K₀).1, u.1}) ε ρ' := by
  obtain ⟨J, meters⟩ := exists_faint_rank d
  filter_upwards [meters, eventually_agrees d (n₀ + J)] with N main agrees P _ X Y H z W t Ω 𝓦 n h K δ a l₀ l₁ Λ _ _ 𝒰 𝕋 T x ε g ρ u e late one unit less far short gives mem cv more
  have pos := mul_nonneg (abs_nonneg x) unit.1
  have low (i) : IsAmple (Y.all.rich H) (h i) := add_zero (h i) ▸ ample_of (X := X) ((Λ.rig short).1.fits i).low
  have long : IsAdmissibleRayTwist X h K (fun _ => e) (g + lag d • fun _ => e) := fun i => ⟨cv, ((short i).2.add (.of_abs (x := lag d) (y := K) (h := e) cv.1 (by rwa [Nat.abs_cast]))).congr
    (by dsimp only [Pi.zero_apply]; module) (by dsimp only [Pi.add_apply, Pi.smul_apply]; module)⟩
  obtain ⟨⟨am, small, deep⟩, narrow, edge⟩ := And.intro (Λ.normed late one long)
    ((Λ.rig long).2.2 mem (.of_forall fun i => (more.add (v := (h i).1) (low i).nef).congr fun _ => by dsimp; ring))
  have faint := Fine.deep_comp (s := id) (deep_times edge (am · |>.nef) unit.1 (le_sub_iff_add_le'.2 less)) late fun _ => subset_rfl
  dsimp only [id] at faint
  obtain ⟨ρ', meter, small⟩ := main (h := h + fun _ => e) (p := fun i => Λ.p i + Λ.w.up e) (W := (n · • Λ.w.K)) 𝒰
    (fun i => Rays.more (Λ.linePolarisation i) (Λ.flat cv.1).1.1 (Λ.flat cv.1).2 (Λ.flat cv.1).1.2) T (u := (Λ.w.up u).1) (a := ε) (low · |>.add cv.1) unit ⟨am, small, deep⟩
    ((narrow.filter_mono late).mono fun i => .intro (Λ.large.imp fun _ => .imp_right fun l => le_add_of_le_of_nonneg (l i) fun y => cv.2 y.1)) (by linarith only [pos, less])
    faint
  refine ⟨ρ', agrees Λ late one ⟨unit.1, by linarith only [pos, less]⟩ ((Nat.cast_nonneg _).trans far) short long (gives.mono le_self_add)
    (Line.Gives.mono (Λ := Λ) (T := T) (x := x) (g := g + lag d • fun _ => e) meter le_add_self), ?_⟩
  convert small using 3 with i
  exacts [(congrArg (n i • ·) Λ.w.mid :), rfl]

end FormsAsCovers.Summit.Prime.Strong
