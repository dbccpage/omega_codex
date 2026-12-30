import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.UniformLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.Doubling

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
variable {N S E E' i j J : ℕ} {z W U : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P} {𝓦 : Set (P → ℝ)} {K a σ κ δ ε l Δ x : ℝ} {Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S} {n : ℕ → ℕ}
  {h : ℕ → Deg H} {s g : ℕ → Deg Λ.H'} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {𝒰 : Ultrafilter ℕ}

theorem of_nef {a : Deg H} (c : a ∈ (Y.all.rich H).nef) : Cvx a := c

theorem deep_congr {τ τ' : ℕ → Test H} {p : ℕ → Deg H} {𝓕 D} (k : Deep X 𝓕 (H := fun _ => H) τ D h a) (e : ∀ m, τ' m = τ m) (f : h = p) : Deep X 𝓕 (H := fun _ => H) τ' D p a := by
  rwa [funext e, ← f]

theorem meter_congr [Fact (X.IsBig H.1)] {H' : (convex (P × ℝ)).Convex} [Fact (X.line.IsBig H'.1)] {τ τ' : ℕ → Test H'} {p q : ℕ → Deg H'} {T D ρ}
    (k : Rays.IsMeter (H := fun _ => H) (H' := fun _ => H') (𝕋 := 𝕋) 𝒰 i J T h p D τ ρ) (e : ∀ m, τ' m = τ m) (f : p = q) :
    Rays.IsMeter (H := fun _ => H) (H' := fun _ => H') 𝒰 i J T h q D τ' ρ := by rwa [funext e, ← f]

variable (Λ κ δ E i j n h s) in
structure SlopedWallSystem.Bears : Prop where
  pos : 0 < κ ∧ 0 ≤ δ
  late (m : ℕ) : m < n m
  past (m : ℕ) : Cvx (s m - Λ.least U κ E i j (n m))
  lean (m : ℕ) : IsLean (s m).1 0 (n m * δ)
  mid (m : ℕ) : Λ.k.mid (s m) = h m
  eff : ∃ c > (0 : ℝ), ∀ m, c • H.1 ≤ (h m).1

variable (Λ E n) in
abbrev SlopedWallSystem.rayCircleProduct (T : ∀ m, ShiftRepresentation (𝕋 m).base.flat) (m : ℕ) : PolarisedCircleProduct (𝕋 m).base.flat H Λ.H' := ⟨T m, (3 * N * (E * n m)).toPNat', Λ.k.polar⟩

instance : Fact (X.line.IsBig Λ.H'.1) := ⟨Λ.k.big⟩

variable (Λ 𝒰 J E i n h s) in
def SlopedWallSystem.Reads [Fact (X.IsBig H.1)] (T : ∀ m, ShiftRepresentation (𝕋 m).base.flat) (τ : ℕ → Test Λ.H') (ρ : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ) : Prop :=
  (∀ am : ∀ m, IsAmple (Y.all.rich H) (h m), Robustness.Ranks.IsRank 𝒰 (L := fun m => Robustness.Values.stage (𝕋 m) (am m) (Robustness.Values.kind Y H ∅)) N ρ) ∧
    Rays.IsMeter (H := fun _ => H) (H' := fun _ => Λ.H') 𝒰 (Rays.opened d) J (Λ.rayCircleProduct E n T) h (Λ.ray E n s) (Λ.eqs i n) τ ρ

namespace SlopedWallSystem.Bears
variable (b : Bears E i j κ δ Λ n h s)
include b

theorem less (le : E' ≤ E) : Bears E' i j κ δ Λ n h s :=
  { b with past := fun m => ((b.past m).add (((Λ.nef.2.1 j |> Λ.k.convex_up₂).smul (sub_nonneg.2 (Nat.cast_le.2 le))).smul (x := 2 * n m) (by positivity))).congr }

theorem rest (m) : Cvx (s m - κ • Tests.Space.polar Λ.H' - (n m : ℝ) • Λ.Ω i) :=
  (((b.past m).add (Λ.k.convex_up₂ Λ.nef.1)).add ((Λ.k.convex_up₂ (Λ.nef.2.1 j)).smul (x := n m * (2 * E)) (by positivity))).congr

theorem wall (m) : Cvx (s m - (n m : ℝ) • Λ.Ω i) := ((b.rest m).add ((Cvx.of (a := Tests.Space.polar Λ.H') Λ.H'.2).smul b.pos.1.le)).congr

theorem nef (m) : Cvx (s m) := ((b.wall m).add ((Λ.nef.2.2.1 i).smul (n m).cast_nonneg)).congr

theorem ample (E' m) : IsAmple (X.line.self.all.rich Λ.H') (Λ.ray E' n s m) := ⟨κ, b.pos.1, show Cvx (_ - κ • Tests.Space.polar Λ.H') from
  (((b.rest m).add ((Λ.nef.2.2.1 i).smul (n m).cast_nonneg)).add (Λ.k.convex_tips₂.smul (x := E' * n m) (by positivity))).congr⟩

theorem middle (E' m) : Λ.k.mid (Λ.ray E' n s m) = h m := .trans (Subtype.ext (funext fun _ => add_eq_left.2 (mul_eq_zero_of_right _ abs_zero))) (b.mid m)

theorem low (Y : X.Over) (m) : IsAmple (Y.all.rich H) (h m) := by
  obtain ⟨x, pos, (c : Cvx (Λ.ray 0 n s m - x • Tests.Space.polar Λ.H'))⟩ := b.ample 0 m
  replace c := Λ.k.convex_mid₂ c
  rw [map_sub, map_smul, b.middle, show Λ.k.mid (Tests.Space.polar Λ.H') = Tests.Space.polar H from Subtype.ext Λ.k.polar] at c
  exact ⟨x, pos, c⟩

theorem above (m) : (Λ.k.up (h m)).1 ≤ (s m).1 := fun x => b.mid m ▸ sub_nonneg.1 ((zero_mul _).ge.trans (b.lean m x).1)

theorem large (pos : 0 < E') : ∃ c > (0 : ℝ), ∀ m, c • Λ.H'.1 ≤ (Λ.ray E' n s m).1 := by
  obtain ⟨⟨c, c0, eff⟩, v, v0, -, sloped⟩ := And.intro b.eff ((eventually_gt_atTop 0).and (Robustness.ExactTestTheory.eventually_sloped Λ.H'.2)).exists
  refine ⟨min c v⁻¹, by positivity, fun m x => (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 (le_of_abs_le (sloped x))) (by positivity)).trans ?_⟩
  rw [mul_add, show Λ.H'.1 (x.1, 0) = _ from congrFun Λ.k.polar x.1]
  refine add_le_add (((mul_le_mul_of_nonneg_right (min_le_left ..) (Λ.big.nonneg _)).trans (eff m x.1)).trans (b.above m x)) ?_
  grw [min_le_right, inv_mul_cancel_left₀ v0.ne']; exact le_mul_of_one_le_left (abs_nonneg _) (mod_cast Nat.mul_pos pos (b.late m).pos)

theorem small (E' m) : AreSmall X.line.self (Λ.eqs i n m) ((N : ℝ)⁻¹ • Λ.ray E' n s m) := forall_eq.2 ⟨nsmul_nonneg (Λ.nonneg i).2 _, _, rfl,
  ((Dom.smul (A := X.line.self.all.rich Λ.H') (h := (N : ℝ)⁻¹ • Λ.Ω i) (g := (Λ.w i).K) (Λ.high i) (n m).cast_nonneg).congr rfl (Nat.cast_smul_eq_nsmul ..)).mono
    (nef_of <| (((b.wall m).add (Λ.k.convex_tips₂.smul (x := E' * n m) (by positivity))).smul (inv_nonneg.2 N.cast_nonneg)).congr)⟩

theorem circle (pos : 0 < N ∧ 0 < E') (m) : ((3 * N * (E' * n m)).toPNat' : ℕ) = 3 * N * (E' * n m) := PNat.toPNat'_coe (by have := (b.late m).pos; obtain ⟨_, _⟩ := pos; positivity)

theorem slight (pos : 0 < N ∧ 0 < E') {c : ℝ} (c0 : 0 ≤ c) (le : 2 * c * δ ≤ ε * E') (m) : c * StrongRankDescent.breadth (s m) ≤ ε * (3 * N * (E' * n m)).toPNat' := by
  have : 0 ≤ ε := nonneg_of_mul_nonneg_left (le.trans' (by have := b.pos.2; positivity)) (mod_cast pos.2)
  grw [b.circle pos, (b.lean m).breadth_le, ← show 1 ≤ 3 * N by omega]; push_cast; linarith only [mul_le_mul_of_nonneg_left le (n m).cast_nonneg]

def linePolarisation (pos : 0 < N ∧ 0 < E') (le : 2 * δ ≤ ε * E' ∧ ε ≤ 1) (m) {p} (eq : p = Λ.ray E' n s m) : StrongRankDescent.SmallSlopeLinePolarisation (h m) p N ε where
  L := (3 * N * (E' * n m)).toPNat'
  polar := Λ.k.polar
  mid := eq ▸ congrArg Subtype.val (b.middle E' m)
  u := Λ.k.up (h m)
  g := (E' * n m : ℝ) • Λ.k.tips
  flat _ := rfl
  ends := ⟨E' * n m, by positivity, fun _ => by push_cast; rfl⟩
  le := by rw [eq, add_sub_cancel_right]; exact b.above m
  rest := by rw [eq, add_sub_cancel_right]; exact b.nef m
  slight := by rw [eq, add_sub_cancel_right]; exact (one_mul _).ge.trans (b.slight pos zero_le_one (by rw [mul_one]; exact le.1) m)
  short := by
    grw [eq, b.circle pos, IsLean.breadth_le (u := Λ.ray E' n s m) ((b.lean m).add (.ends _))]; push_cast
    linarith only [mul_le_mul_of_nonneg_left (le.1.trans (mul_le_of_le_one_left E'.cast_nonneg le.2)) (show (0 : ℝ) ≤ N * n m by positivity)]

theorem deep (work : Λ.Work U 𝓦 K a κ l Δ E i) (late : (𝒰 : Filter ℕ) ≤ atTop) (le : |x| * a ≤ 1) {k} (few : k ≤ K) (dom : ∀ m, Dom (X.line.self.all.rich Λ.H') (k • Λ.ray E n s m) (g m)) :
    Deep X.line 𝒰 (H := fun _ => Λ.H') (x • Λ.test E n g) (Λ.eqs i n) (Λ.ray E n s) 1 :=
  deep_one (work b.late b.past fun m => (dom m).of_le (b.ample E m).nef few).1 (b.ample E · |>.nef) Λ.pos.1.le le late fun _ => subset_rfl

theorem normed {τ τ' : ℕ → Test Λ.H'} {p} (deep : Deep X.line 𝒰 (H := fun _ => Λ.H') τ (Λ.eqs i n) (Λ.ray E' n s) 1) (e : ∀ m, τ' m = τ m) (f : Λ.ray E' n s = p) :
    Robustness.Values.Normed X.line 𝒰 (H := fun _ => Λ.H') N (fun m => n m • (Λ.w i).K) τ' p 1 := by subst f; exact ⟨b.ample E', .of_forall (b.small E'), deep_congr deep e rfl⟩

theorem add {c : ℕ → Deg Λ.H'} {e : ℕ → Deg H} (pos : 0 ≤ ε) (cv : ∀ m, Cvx (c m) ∧ IsLean (c m).1 0 (n m * ε) ∧ Λ.k.mid (c m) = e m ∧ 0 ≤ (e m).1) :
    Bears E i j κ (δ + ε) Λ n (h + e) (s + c) :=
  ⟨⟨b.pos.1, add_nonneg b.pos.2 pos⟩, b.late, fun m => ((b.past m).add (cv m).1).congr (sub_add_eq_add_sub ..), fun m => by simpa only [add_zero, mul_add] using! (b.lean m).add (cv m).2.1,
    fun m => (map_add ..).trans (congrArg₂ _ (b.mid m) (cv m).2.2.1), b.eff.imp fun _ => .imp_right fun k m => le_add_of_le_of_nonneg (k m) (cv m).2.2.2⟩

end SlopedWallSystem.Bears

theorem SlopedWallSystem.test_shift (g u : ℕ → Deg Λ.H') (m) : (x • Λ.test E n g) m ∘ₗ shift (u m) = (x • Λ.test E n fun m => g m + u m) m :=
  LinearMap.ext fun F => congrArg (fun F => x * (E * n m * Λ.τ F)) (shift_shift (g m) (u m) F)

theorem SlopedWallSystem.Reads.mono [Fact (X.IsBig H.1)] {T : ∀ m, ShiftRepresentation (𝕋 m).base.flat} {τ ρ J'} (k : Reads E i J Λ n h s 𝒰 T τ ρ) (le : J ≤ J') : Reads E i J' Λ n h s 𝒰 T τ ρ :=
  k.imp_right (.imp fun _ => .imp fun _ => .imp_right (.imp fun _ => .imp_left (·.trans le)))

variable (Λ 𝒰 J E i n h s ε) in
structure SlopedWallSystem.TestRanks [Fact (X.IsBig H.1)] (T : ∀ m, ShiftRepresentation (𝕋 m).base.flat) (ρ : (ℕ → Test Λ.H') → Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ) : Prop where
  reads {τ : ℕ → Test Λ.H'} : Deep X.line 𝒰 (H := fun _ => Λ.H') τ (Λ.eqs i n) (Λ.ray E n s) 1 → Reads E i J Λ n h s 𝒰 T τ (ρ τ)
  linear {ι : Type} [Fintype ι] (c : ι → ℝ) {τ : ι → ℕ → Test Λ.H'} : (∀ p, Deep X.line 𝒰 (H := fun _ => Λ.H') (τ p) (Λ.eqs i n) (Λ.ray E n s) 1) →
    (∀ m {Y : X.line.Over} (Q : Y.Cx Λ.H') g, ∑ p, c p * τ p m (shift g Q.obj.chi) = 0) →
      Rays.RanksNearlyAgree 𝒰 (H := fun _ => H) N h (fun m => Λ.k.mid (n m • (Λ.w i).K)) ((∑ p, |c p|) * N ^ 2) ((∑ p, |c p|) * N ^ 2 * ε) (fun M => ∑ p, c p * ρ (τ p) M) 0

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_reads : ∀ᶠ J : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H} {t Θ 𝓦 K a σ S}
    {Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 K a σ S} {E i j κ δ n h s} {ε : ℝ}, SlopedWallSystem.Bears E i j κ δ Λ n h s → 0 < E → 2 * δ ≤ ε * E ∧ ε ≤ 1 → ∀ (𝒰 : Ultrafilter ℕ) {Y : X.Over}
    {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} (T : ∀ m, ShiftRepresentation (𝕋 m).base.flat), ∃ ρ, SlopedWallSystem.TestRanks E i J ε Λ n h s 𝒰 T ρ := by
  obtain ⟨I, _, -, main⟩ := Rays.exists_meters d 0
  filter_upwards [eventually_ge_atTop (StrongRankDescent.followed d I)] with J le
  filter_upwards [main, eventually_gt_atTop 0] with N main N0 P _ X H _ z W U t Θ 𝓦 K a σ S Λ E i j κ δ n h s ε b E0 slight 𝒰 Y 𝕋 T
  obtain ⟨ρ, rank, near⟩ := main 𝒰 (H := fun _ => H) (H' := fun _ => Λ.H') (D := Λ.eqs i n) 𝕋 (b.linePolarisation ⟨N0, E0⟩ slight · rfl) T (b.low Y) (fun _ => Robustness.Values.kind Y H ∅)
    ⟨nonneg_of_mul_nonneg_left (slight.1.trans' (by have := b.pos.2; positivity)) (mod_cast E0), slight.2⟩ (b.ample E) (.of_forall fun m => ⟨(b.large E0).imp fun _ => .imp_right (· m), b.small E m⟩)
  refine ⟨ρ, fun one => .mono ⟨fun _ => (rank _ one).1, (rank _ one).2⟩ le, fun c τ one zero M Γ η m pos uniform cover => ?_⟩
  obtain ⟨Q, -, -, value⟩ := near pos uniform (.of_forall fun _ => subset_rfl) (cover.mono fun m k => ⟨b.small E m, by rwa [StrongRankDescent.zeroSlices, Set.image_singleton]⟩)
  obtain ⟨k, near⟩ := (eventually_all.2 fun p => (value _ (one p)).1).exists
  rw [Pi.zero_apply, ← zero k (Q k) (-(Rays.delay d • Λ.ray E n s k)), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun p _ => le_of_eq_of_le (by rw [← mul_sub, abs_mul]; rfl) (mul_le_mul_of_nonneg_left (near p) (abs_nonneg (c p)))).trans_eq ?_)
  rw [← Finset.sum_mul]; ring

end FormsAsCovers.Summit.Prime.Strong
