import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.RayChanges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Rays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.TermRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Robustness.Covers
open Grand.Limit (Divisors)
open Products.Rough (shift)
open Transport (AreSmall Dom)
open Rays (lag IsLow Rank)
variable {P ι : Type} [Divisors P] [Fintype ι] {d N S E i j : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {z W U h g : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P}
  {𝓦 : Set (P → ℝ)} {K a σ δ κ : ℝ} {Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S} {n : ℕ → ℕ} {R : ℕ → Deg H} {s : ℕ → Deg Λ.H'}

def Spreads (Good : ι → Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Rank (X := X) H 𝕋 → Prop) (K : ℕ → Deg H) (n : ℕ → ℕ) (N : ℕ) (ε : ℝ) (h : Deg H) (Φ : ℕ → Deg H) (g : ι → Deg H)
    (𝕋) (τ : Rank (X := X) H 𝕋) : Prop := ∃ (l : ℕ) (ρ : ι → _), (∀ p, Good p h Φ (g p) 𝕋 (ρ p)) ∧
  Rays.RanksNearlyAgree (hyperfilter ℕ) (H := fun _ => H) N (h + Φ ·) (n · • K l) ((Fintype.card ι + 1) * N ^ 2) ((Fintype.card ι + 1) * N ^ 2 * ε) τ fun M => ∑ p, ρ p M

theorem SlopedWallSystem.Bears.mono_of_error_le (b : Bears E i j κ δ Λ n R s) {δ'} (le : δ ≤ δ') : Bears E i j κ δ' Λ n R s :=
  { b with pos := b.pos.imp_right (·.trans le), lean := fun m => (b.lean m).mono le_rfl (by gcongr) }

theorem SlopedWallSystem.Bears.thin (b : Bears E i j κ δ Λ n R s) (m) : AreSmall X.self {(n m • Λ.k.mid (Λ.w i).K).1} ((N : ℝ)⁻¹ • R m) := by
  have dom := (b.small E m).dom (v := n m • (Λ.w i).K) rfl
  rw [← b.middle E m]
  exact forall_eq.2 ⟨nsmul_nonneg (fun _ => (Λ.nonneg i).2 _) _, _, rfl, Summit.Line.isConvex_middle dom.1, Summit.Line.isConvex_middle dom.2⟩

omit [NeZero d] in
theorem dom_of_low {c k : ℝ} {v} (l : IsLow h g c) (cv : Cvx h ∧ Cvx v) (le : c ∈ Set.Icc 0 k) : Dom (X.self.all.rich H) (k • (h + v)) g :=
  have more := (cv.1.smul (sub_nonneg.2 le.2)).add (cv.2.smul (le.1.trans le.2))
  ⟨((more.add (cv.1.smul le.1)).add l.1.1).congr (b := k • (h + v) + g), (more.add l.1.2).congr (b := k • (h + v) - g)⟩

variable [Fact (X.IsBig H.1)]

variable (Λ E n δ) in
def SlopedWallSystem.IsGood (J o : ℕ) (T : ∀ 𝕋 : Summit.Near.EvenSiteBaseChange X.self, Robustness.Link.ShiftRepresentation 𝕋.base.flat) (x : ℝ) (h : Deg H) (Φ : ℕ → Deg H) (g : Deg H) (𝕋) (ρ : Rank (X := X) H 𝕋) : Prop :=
  (IsLow h h 1 ∧ IsLow h g (d + 3 : ℕ) ∧ ∀ m, Cvx (Φ m) ∧ 0 ≤ (Φ m).1) ∧ ∃ i κ r l Δ, SlopedWallSystem.Bears E i 0 κ δ Λ n (h + Φ ·) r ∧ Λ.Work U 𝓦 K a κ l Δ E i ∧
    (∀ m, Cvx ((2 : ℝ) • r m - Λ.k.up (h + Φ m))) ∧ SlopedWallSystem.Reads E i J Λ n (h + Φ ·) r (hyperfilter ℕ) (T <| 𝕋 ·) (x • Λ.test E n (Λ.twist E n o g (h + Φ ·))) ρ

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_likens : ∀ᶠ J : ℕ in atTop, ∀ o : ℕ, ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H}
    {t Θ 𝓦 k a σ S} {Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 (twistStepBound d o k) a σ S} {E : ℕ} {ι 𝒳 𝓑 w q Z M δ₀ x C η α ω} {δ ε : ℝ} {n : ℕ → ℕ}
    {R : ∀ 𝕋 : Summit.Near.EvenSiteBaseChange X.self, Robustness.Link.ShiftRepresentation 𝕋.base.flat}, Λ.Decides ι 𝒳 𝓑 w q Z E J o M δ₀ x C η α ω → (Cvx w ∧ 0 ≤ w.1) → (∀ i, Cvx (Z i) ∧ 0 ≤ (Z i).1) →
    S ≤ E ∧ δ₀ ≤ δ ∧ (d + 3 : ℕ) ≤ k ∧ 4 * (lag d + o + 2) * δ ≤ ε * E → ε ≤ 1 ∧ |x| * a ≤ 1 → (∀ m, m < n m) → (∀ 𝕋 q, (R 𝕋).op q ∈ Set.range 𝕋.base.flat.change.j) →
      Rays.Likens ι 𝒳 𝓑 w q Z (fun i => Λ.k.mid (Λ.w i).K) n N M (o + (2 * d + 3)) T (T + T : ℕ) ε C η α ω (Λ.IsGood E δ n J o R x) := by
  filter_upwards [exists_joined d, exists_reads d] with J joined reads o
  filter_upwards [joined o, reads] with N joined reads
  filter_upwards [Rays.eventually_zigzag d o (d + 3)] with T zigzag
  intro P _ X H _ z W U t Θ 𝓦 k a σ S Λ E ι 𝒳 𝓑 w q Z M δ₀ x C η α ω δ ε n R decides hw hZ ⟨long, steep, few, slight⟩ small late grounded
  have E0 := Λ.pos.2.2.trans_le long; have k0 := (d + 3).cast_nonneg.trans few
  filter_upwards [decides, self_mem_nhdsWithin] with γ decides (γ0 : 0 < γ)
  obtain ⟨l, -, work⟩ := Λ.work γ γ0
  obtain ⟨i, ⟨s, bears, likes⟩, work⟩ := (decides.and (work E long 1 one_pos)).exists
  replace bears := (bears late).mono_of_error_le steep
  have nef (m) : Cvx (Λ.ray E n (s <| n ·) m) := (bears.ample E m).nef
  choose τ meters using fun 𝕋 : ℕ → _ => reads bears E0 ⟨slight.trans' (mul_le_mul_of_nonneg_right (mod_cast by omega) bears.pos.2), small.1⟩ (hyperfilter ℕ) (R <| 𝕋 ·)
  replace meters (𝕋) := (meters 𝕋).reads (bears.deep (g := (o • Λ.ray E n (s <| n ·) ·)) (k := o) work Nat.hyperfilter_le_atTop small.2
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity))
    fun m => show In o _ _ from ⟨(((nef m).add (nef m)).smul o.cast_nonneg).congr, Cvx.zero.congr⟩)
  refine ⟨i, bears.low _, _, fun 𝕋 => (meters 𝕋).1 _, ?_, fun B S inf sub => (likes B inf sub).mono fun θ k => k.mono fun θ' ⟨y, y0, 𝓛, fractions, r, k⟩ =>
    ⟨y, y0, 𝓛, fractions, r, fun D => (k D).imp_right fun k whole 𝕋 Y units => k whole late _ Nat.hyperfilter_le_atTop (fun _ => grounded _) (meters 𝕋) units⟩⟩
  intro h Φ g 𝕋 ρ 𝓞 ⟨⟨own, twist, hΦ⟩, j, κ, r, _, _, first, works, half, read⟩ low poles
  have both {i l} (le : i ≤ l) (m) : (n m • Λ.k.mid (Λ.w l).K).1 ∈ Set.Icc 0 (n m • Λ.k.mid (Λ.w i).K).1 :=
    ⟨nsmul_nonneg (fun _ => (Λ.nonneg l).2 _) _, nsmul_le_nsmul_right (fun _ => Λ.deeper le _) _⟩
  refine ⟨max j i, zigzag (Z := fun m => (n m : ℝ) • Z i) (V := (n · • Λ.k.mid (Λ.w j).K)) (V' := (n · • Λ.k.mid (Λ.w i).K))
    ⟨own, fun m => ⟨⟨(hΦ m).1, (hZ i).1.smul (n m).cast_nonneg⟩, ⟨(hΦ m).2, smul_nonneg (n m).cast_nonneg (hZ i).2⟩,
      fun x z => ⟨(poles x z).2 m, mul_smul x _ (Z i) ▸ (poles _ (mul_nonneg z (n m).cast_nonneg)).1⟩⟩⟩ low twist ⟨⟨γ, γ0, hw.1.congr (add_sub_cancel_right ..).symm⟩, γ, γ0, le_add_of_nonneg_left hw.2⟩
    (fun m => ⟨⟨rfl, add_right_comm ..⟩, ⟨both le_sup_left m, both le_sup_right m⟩, first.thin m, bears.thin m⟩) ((max_choice j i).imp (by rw [·]) (by rw [·])) fun e₁ e₂ e => ?_⟩
  exact joined (G := 0) first bears works work ⟨E0, k0, slight⟩ ⟨small.1, small.2, Nat.hyperfilter_le_atTop⟩ half
    (fun m => ⟨dom_of_low twist ⟨own.1.1, (hΦ m).1⟩ ⟨by positivity, few⟩, show In k (Λ.ray E n (s <| n ·) m) 0 from ⟨((nef m).smul k0).congr, ((nef m).smul k0).congr⟩⟩) e read
    (by simpa only [map_zero, add_zero] using meters 𝕋)

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_spreads (l m ν : ℕ) : ∃ c : Rays.Rows (d + 1) l → ℝ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {h g : Deg H} {u : Fin l → Deg H}, IsLow h h 1 →
    IsLow h (g + m • h) (2 * m) → (∀ s, IsLow h (∑ i ∈ s, u i) 1) → (∀ i, Fibres.Finer.FibreRefinement.IsLeg X (u i).1) → ∃ G : _ → Deg H, (∀ p, IsLow h (G p) (d + 3 : ℕ)) ∧
    ∀ {N o : ℕ} {z W U U' : Deg H} {t t' Θ 𝓦 k a σ S} (Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 (twistStepBound d o k) a σ S) {ξ} (keel : (Λ.turn ξ).IsSlopedWallSystem N z t' Θ U' 𝓦 (twistStepBound d o k) a σ S)
      {E i J κ δ₀ n} {Φ : ℕ → Deg H} {s : ℕ → Deg Λ.H'} {l₁ l₂ Δ₁ Δ₂} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self} {ρ : (ℕ → Transport.Test Λ.H') → Rank H 𝕋}
      {δ ε x : ℝ} {T : ∀ 𝕋 : Summit.Near.EvenSiteBaseChange X.self, Robustness.Link.ShiftRepresentation 𝕋.base.flat}, letI Γ : SlopedWallSystem N z W t' Θ U' 𝓦 _ a σ S := ⟨_, keel⟩
      ξ = ∏ i, .X (ν • u i).1 → SlopedWallSystem.Holds E i 0 κ δ₀ Γ n (h + Φ ·) s → SlopedWallSystem.TestRanks E i J ε Γ n (h + Φ ·) s (hyperfilter ℕ) (T <| 𝕋 ·) ρ →
      Λ.Work U 𝓦 (twistStepBound d o k) a κ l₁ Δ₁ E i → Γ.Work U' 𝓦 (twistStepBound d o k) a κ l₂ Δ₂ E i → Cvx (U' - U) ∧ δ₀ ≤ δ ∧ m ≤ k ∧ (d + 3 : ℕ) ≤ k → (∀ m, Cvx (Φ m) ∧ 0 ≤ (Φ m).1) →
      (|x| * a ≤ 1 ∧ ∀ p, |c p * x| * a ≤ 1) →
        Spreads (fun p => Λ.IsGood E δ n J o T (c p * x)) (fun _ => Λ.k.mid (Λ.w i).K) n N ε h Φ G 𝕋 (ρ (x • Γ.test E n (Γ.twist E n o g (h + Φ ·)))) := by
  obtain ⟨c, main⟩ := Rays.exists_spread (d + 1) l m ν
  refine ⟨c, fun {P _ X H _ h g u} own twist short legs => ?_⟩
  obtain ⟨G, low, sum⟩ := main own twist short
  refine ⟨G, low, ?_⟩
  intro N o z W U U' t t' Θ 𝓦 k a σ S Λ ξ keel E i J κ δ₀ n Φ s l₁ l₂ Δ₁ Δ₂ 𝕋 ρ δ ε x T eq holds meters work work' ⟨more, steep, k₁, k₂⟩ base small
  let Γ : SlopedWallSystem N z W t' Θ U' 𝓦 _ a σ S := ⟨_, keel⟩
  have k0 := m.cast_nonneg.trans k₁
  have bears : SlopedWallSystem.Bears E i 0 κ δ₀ Λ n (h + Φ ·) s := ⟨holds.pos, holds.late, fun m => ((holds.toBears.3 m).add (Λ.k.convex_up₂ more)).congr
    (show s m - Λ.least U' κ E i 0 (n m) + Λ.k.up (U' - U) = s m - Λ.least U κ E i 0 (n m) by simp only [Ribs.least, map_sub]; module), holds.lean, holds.mid, holds.eff⟩
  have half (m) : Cvx ((2 : ℝ) • s m - Γ.k.up (h + Φ m)) := holds.half m
  have few : 2 * (k + (2 * d + 3)) + o ≤ twistStepBound d o k := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have deep (p) := bears.deep work Nat.hyperfilter_le_atTop (small.2 p) few (bears.dom_twist half o k0 (fun m => dom_of_low (low p) ⟨own.1.1, (base m).1⟩ ⟨by positivity, k₂⟩) le_rfl)
  have whole := holds.toBears.deep work' Nat.hyperfilter_le_atTop small.1 few (holds.toBears.dom_twist (g := g) half o k0 (fun j =>
    have w := (own.1.1.smul (sub_nonneg.2 k₁)).add ((base j).1.smul k0); show In k _ _ from ⟨(w.add twist.1.1).congr, (w.add twist.1.2).congr⟩) le_rfl)
  refine ⟨i, _, fun p => ⟨⟨own, low p, base⟩, i, κ, s, _, _, bears.mono_of_error_le steep, work, half, meters.reads (deep p)⟩, fun M Γ' η b pos uniform covered => ?_⟩
  have key := meters.linear (ι := Option (Rays.Rows (d + 1) l)) (·.elim 1 fun _ => -1) (τ := (·.elim (x • Γ.test E n (Γ.twist E n o g (h + Φ ·)))
    fun p => (c p * x) • Λ.test E n (Λ.twist E n o (G p) (h + Φ ·)))) (Option.forall.2 ⟨whole, deep⟩) (fun j Y Q v => ?_) pos uniform covered
  · simpa [Fintype.sum_option, ← sub_eq_add_neg, add_comm (1 : ℝ)] using! key
  obtain ⟨w, e⟩ : ∃ w : Deg Λ.H', ∀ g, shift (Λ.twist E n o g (h + Φ ·) j) (shift v Q.obj.chi) = fun a => Q.obj.chi (a + Λ.k.up g + w) :=
    ⟨Λ.twist E n o 0 (h + Φ ·) j + v, fun g => funext fun a => congrArg Q.obj.chi (by simp only [SlopedWallSystem.twist, map_sub, map_zero]; abel)⟩
  replace sum : Fibres.derive Λ.H' (FormsAsCovers.Tests.Cox.const (d + 1) 0) (ξ.rename (· ∘ Prod.fst)) (shift 0 (shift (Λ.twist E n o g (h + Φ ·) j) (shift v Q.obj.chi))) =
      ∑ p, c p • shift (Λ.twist E n o (G p) (h + Φ ·) j) (shift v Q.obj.chi) := funext fun a => by
    simp only [eq, map_prod, MvPolynomial.rename_X, e, Finset.sum_apply, show ∀ χ : Deg Λ.H' → ℝ, shift 0 χ = χ from fun χ => funext fun _ => congrArg χ (add_zero _)]
    refine sum Λ.k.up (χ := (Q.obj.chi <| · + w)) (Fibres.theory Λ.H' Y).one_le (fun v cv => funext fun a => ?_) (fun i a => ?_) a
    · rw [fwdDiff_iter_comp_add, Robustness.Exact.diff_chi (A := Y.all.rich Λ.H') (Λ.k.convex_up₂ cv)]; rfl
    obtain ⟨_, φ, leg⟩ := legs i
    simpa only [add_right_comm _ w] using Robustness.Top.isAffine (u := Λ.k.up (u i)) ⟨_, X.toLine.exp _ φ, (congrArg (· ⊔ 0) (X.toLine.5 _ φ)).trans (congrArg (· ∘ Prod.fst) leg)⟩ Q (a + w)
  have last := congrArg (x * (E * n j) * Λ.τ ·) sum
  simp only [map_sum, _root_.map_smul, Finset.mul_sum] at last
  simp only [Fintype.sum_option, Option.elim, neg_mul, one_mul, Finset.sum_neg_distrib, add_neg_eq_zero]
  have key (c y : ℝ) : x * (E * n j) * (c * y) = c * x * (E * n j * y) := by ring
  exact ((mul_assoc ..).symm.trans last).trans (Finset.sum_congr rfl fun p _ => key ..)

end FormsAsCovers.Summit.Prime.Strong
