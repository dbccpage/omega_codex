import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.SubquotientRayChange

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open RamanujanBound Filter
open Transport (IsAmple AreSmall)
open Robustness.Values (Bed Hall)
open Robustness.Covers (Cvx)

variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {𝕏 : Summit.Model P d} {H : (convex P).Convex} (𝒰 : Ultrafilter ι) {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self}

local notation "Rank" => Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ

def HasComparableRanks (O : ι → Robustness.Compare.Order 𝕏 H) (n : ℕ) (C η θ' B ω θ α : ℝ) (τ : Rank) : Prop := ∀ (V : Bool → Robustness.Values.Ground (fun _ => H) 𝕋) (m : ℝ),
  (∀ᶠ i in 𝒰, (∀ j, ∀ k ∈ Set.Icc 1 n, len ((V j i).obj (k • (O i).k)) ≤ m) ∧
    ∃ S : Robustness.Compare.LatticeWithQuotients (O i) (𝕋 i) (fun j => ((Transport.Frame.rowModuleFunctor _ _).obj (V j i)).twist (d • (O i).k)) C η θ',
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • (O i).k + (O i).k) ≤ B ∧ Hall S.Γ.R (x • (O i).k + (O i).k) (θ • (O i).k) ω) → |τ (V true) - τ (V false)| ≤ α

variable (𝓞 : AddSubmonoid (Deg H)) (h : Deg H) (B W : ι → Deg H) (J K : ℕ) (c ε : ℝ)

def IsRayChangeStep (ρ : Rank) (r w : ι → Deg H) (ρ' : Rank) (u : ι → Deg H) : Prop := ∃ k ≤ K, ∃ e W' : ι → Deg H, Agrees (H := fun _ => H) 𝒰 J k r e W' 1 ε ρ ρ' ∧ (k + (2 * d + 3)) • e + u = w ∧
  (∀ i, (IsAmple (𝕏.self.all.rich H) (r i) ∧ Cvx (e i) ∧ Cvx (u i)) ∧ (IsBetweenRays 𝓞 (r i) h (B i) c True ∧ IsBetweenRays 𝓞 (e i) h (B i) c False ∧ IsBetweenRays 𝓞 (u i) h (B i) c False) ∧
    (W i).1 ∈ Set.Icc 0 (W' i).1) ∧ ∀ᶠ i in 𝒰, AreSmall 𝕏.self {(W' i).1} ((J : ℝ)⁻¹ • (r i + e i)) ∧ Cvx (r i + e i + W i)

def Zigzag (ρ : Rank) (R w : ι → Deg H) (τ : Rank) (A w' : ι → Deg H) : Prop := (∀ᶠ i in 𝒰, (∀ x ≥ (0 : ℝ), x • B i ∈ 𝓞) ∧ Cvx (B i) ∧ Cvx (h + B i + W i)) ∧
  ∃ (top : Rank) (u : _), ∀ q ∈ [(ρ, R, w), (τ, A, w')], ∃ σ r v, IsRayChangeStep 𝒰 𝓞 h B W J K c ε q.1 q.2.1 q.2.2 σ v ∧ IsRayChangeStep 𝒰 𝓞 h B W J K c ε σ r v top u

def IsSturdy (Γ : ∀ i, Bed H (𝕋 i)) : Prop := ∀ r u : ι → Deg H, (∀ i, IsBetweenRays 𝓞 (r i) h (B i) (c + c) True ∧ IsBetweenRays 𝓞 (u i) h (B i) c False) →
  ∃ B, ∀ ω > 0, ∀ᶠ θ : ℝ in nhdsWithin 0 (.Ioi 0), ∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 : ℝ) J, (Γ i).R.dim (x • r i + u i) ≤ B ∧ Hall (Γ i).R (x • r i + u i) (θ • r i) ω

variable (d) in
theorem exists_zigzag [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ J K : ℕ, ∀ c ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P ι : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {H} {𝒰 : Ultrafilter ι}
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self} {Γ : ∀ i, Bed H (𝕋 i)} {V : ∀ i, GrMod (𝕏.self.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {Y X : ∀ i, Generic.Part (V i)} {W : ι → Deg H}
    {𝓞 h η m ε B ρ τ R A w w'},
    (∀ᶠ i in 𝒰, SummandHypotheses (Γ i) (Y i) (X i) 𝓞 (W i) h n η m) → IsSturdy 𝒰 𝓞 h B J c Γ → Zigzag (𝕋 := 𝕋) 𝒰 𝓞 h B W J K c ε ρ R w τ A w' → Weak.ample H h → 0 < η → 0 ≤ m → ε ≤ 1 →
    ∃ r s, |r - s| ≤ J * (8 * (C * η) + 4 * (ε * m)) ∧ ∀ j ≤ J, Reads (H := fun _ => H) j (C * η) r 𝒰 R ρ (fun i => ((Y i).mod (X i)).twist (w i)) ∧
      Reads (H := fun _ => H) j (C * η) s 𝒰 A τ fun i => ((Y i).mod (X i)).twist (w' i) := by
  obtain ⟨C, C1, main⟩ := exists_steps d
  have C0 := one_pos.trans_le C1
  have t0 : 0 < subquotientRuleConstant d := by unfold subquotientRuleConstant; positivity
  refine ⟨max (subquotientRuleConstant d) (d + 4) * C, one_le_mul_of_one_le_of_one_le (le_sup_of_le_right (by norm_cast; omega)) C1, fun J K c c0 => (main J K c c0).mono ?_⟩
  rintro n main P ι _ 𝕏 H 𝒰 𝕋 Γ V Y X W 𝓞 h η m ε B ρ τ R A w w' calm thick ⟨base, top, u, both⟩ am η0 m0 one
  obtain ⟨v, main⟩ := main (calm.and base) am η0 m0
  rw [mul_assoc _ C]
  have step {ρ r w ρ' u} (k : IsRayChangeStep (𝕋 := 𝕋) 𝒰 𝓞 h B W J K c ε ρ r w ρ' u) : |v ρ w - v ρ' u| ≤ J * (2 * (max (subquotientRuleConstant d) (d + 4) * (C * η)) + ε * m) ∧
      ∀ j ≤ J, Reads (H := fun _ => H) j (max (subquotientRuleConstant d) (d + 4) * (C * η)) (v ρ w) 𝒰 r ρ fun i => ((Y i).mod (X i)).twist (w i) := by
    obtain ⟨k, le, e, W', same, rfl, all, small⟩ := k
    refine (main same le ⟨(all · |>.1), (all · |>.2.1), small.mono fun _ => And.left, thick _ u fun i => ⟨(all i).2.1.1.add (all i).2.1.2.1, (all i).2.1.2.2⟩⟩ (all · |>.2.2)
      (small.mono fun _ => And.right)).imp (fun l => ?_) fun l j i => (l j i).imp fun _ => .imp fun _ => .imp_right fun l => l.mono fun _ => .imp_left (casts_bare · (by gcongr; exact le_sup_right))
    rw [one_mul, mul_add ε] at l
    grw [l, mul_le_of_le_one_left (show 0 ≤ subquotientRuleConstant d * (C * η) by positivity) one, ← le_sup_left]; linarith only
  obtain ⟨⟨_, _, _, a, b⟩, _, _, _, e, f⟩ := And.intro (both _ (.head _)) (both _ (.tail _ (.head _)))
  refine ⟨_, _, ?_, fun j l => ⟨(step a).2 j l, (step e).2 j l⟩⟩
  grw [abs_sub_le _ (v top u), abs_sub_comm (v top u), (abs_sub_le ..).trans (add_le_add (step a).1 (step b).1), (abs_sub_le ..).trans (add_le_add (step e).1 (step f).1)]; linarith only

end FormsAsCovers.Summit.Prime.Rays
