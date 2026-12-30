import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.RankOnInfiniteModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Ranks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.CoveredModuleRank

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound Transport Generic QuaternionForms Filter
open FormsAsCovers.Rate.Fast (HasRows)
open Transport.Frame (gauge_eq)
open Robustness.Values (Bed Hall)

local notation "Cvx" => Grand.Limit.IsConvex

variable {P ι : Type} [Grand.Limit.Divisors P] {d J N : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {η ε m : ℝ}

section

variable {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {Q M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {Γ Δ Δ' : Bed H 𝕋} {S T : Set (Deg H)} {W u : Deg H}

omit [NeZero d] in
theorem Stands.twisted (s : Stands Γ Δ Q M W S η) (of : ∀ {M ι}, Δ.R.IsRowMatrixModel M ι → ∃ ι, Δ'.R.IsRowMatrixModel (M.twist u) ι) (sub : ∀ a ∈ T, a + u ∈ S) : Stands Δ' Δ' (Q.twist u) (M.twist u) W T η := by
  obtain ⟨⟨_, _, p, shown, onto⟩, f, near⟩ := And.intro s.onto s.near
  obtain ⟨ι, shown⟩ := of shown
  exact ⟨fun _ => ⟨le_rfl, fun _ _ => id⟩, ⟨_, ι, (GrMod.twistF _ _ u).map p, shown, fun _ => onto _⟩, fun _ _ => s.kills ..,
    ⟨fun a => f.app ⟨a + u, sub a a.2⟩, fun a b _ m => f.comm ⟨a + u, _⟩ ⟨b + u, _⟩ (by rwa [add_sub_add_right_eq_sub])⟩, fun a => near ⟨a + u, _⟩⟩

omit [NeZero d] in
theorem Stands.deeper (s : Stands Γ Δ Q M W S η) (le : W.1 ≤ u.1) (pos : 0 ≤ W.1) : Stands Γ Δ Q M u S η := { s with
  kills a b := by
    have := M.act_comp (a := a) (b := a + (u - W)) (x := 𝕐.all.of (u - W) 1) (by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..) b (𝕐.all.of W 1)
    rw [s.kills, Limits.comp_zero, ← Tests.Filtration.of_mul (𝕐.all.one pos) (𝕐.all.one (sub_nonneg.2 le)) (add_sub_cancel W u), mul_one] at this
    exact this.symm }

end

variable (𝒰 : Ultrafilter ι) {H : ι → (convex P).Convex} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} (Γ : ∀ i, Bed (H i) (𝕋 i)) (W : ∀ i, Deg (H i)) (S : ∀ i, Set (Deg (H i)))

structure Leg (Q : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)) (J K N : ℕ) (η m : ℝ) (h e u : ∀ i, Deg (H i)) : Prop where
  degrees (i : ι) : IsAmple (𝕐.all.rich (H i)) (h i) ∧ Cvx (e i).1 ∧ Cvx (u i).1
  uniform : ∃ B, ∀ ω > 0, ∀ᶠ θ : ℝ in nhdsWithin 0 (.Ioi 0), ∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 : ℝ) J, (Γ i).R.dim (x • (h i + e i) + u i) ≤ B ∧ Hall (Γ i).R (x • (h i + e i) + u i) (θ • (h i + e i)) ω
  rows : ∀ᶠ i in 𝒰, (∀ a ∈ stops (routes d K (h i) (e i)) N, a + u i ∈ S i) ∧ (∀ q ∈ routes d K (h i) (e i), Runs ((Q i).twist (u i)) N η m q) ∧
    AreSmall 𝕐 {(W i).1} ((J : ℝ)⁻¹ • (h i + e i))

variable {𝒰 Γ W S} {V : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {X Y : ∀ i, Generic.Part (V i)}

set_option maxHeartbeats 800000 in
theorem exists_value (known : ∀ᶠ i in 𝒰, IsKnown (Γ i) (Y i) (X i) (W i) (S i) η) (pos : 0 < η) (m0 : 0 ≤ m) : ∃ v : (Robustness.Values.Ground H 𝕋 → ℝ) → (∀ i, Deg (H i)) → ℝ,
    (∀ ρ ⦃n h u⦄, (∀ᶠ i in 𝒰, ∀ k ∈ Finset.Icc 1 n, k • h i + u i ∈ S i ∧ elen (((Y i).mod (X i)).obj (k • h i + u i)) ≤ .ofReal m) →
      Reads n ((d + 4) * η) (v ρ u) 𝒰 h ρ fun i => ((Y i).mod (X i)).twist (u i)) ∧
    ∀ ⦃J K N h e u x ε ρ ρ' W'⦄, Agrees 𝒰 J K h e W' x ε ρ ρ' → (∀ i, (W i).1 ∈ Set.Icc 0 (W' i).1) → J + (d + 2) ≤ N → Leg 𝒰 Γ W' S (fun i => (Y i).mod (X i)) J K N η m h e u →
      |x * v ρ ((K + (2 * d + 3)) • e + u) - v ρ' u| ≤ J * (subquotientRuleConstant d * η + ε * (m + subquotientRuleConstant d * η)) := by
  choose Δ F fin s using fun i => exists_stands (Γ i) (X i) (Y i) (S i) (W i) pos.le
  obtain ⟨Q, eq⟩ : ∃ Q : ∀ i, GrMod (𝕐.all.deg (H i)) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ), ∀ i, (Y i).mod (X i) = Q i := ⟨_, fun _ => rfl⟩
  replace s := known.mono fun i k => eq i ▸ s i k
  have long i a : elen (((Y i).mod (X i)).obj a) = elen ((Q i).obj a) := congrArg (fun Q : GrMod _ (ModuleCat _) => elen (Q.obj a)) (eq i)
  simp only [long, eq]
  clear long eq known
  refine ⟨fun ρ u => ρ fun i => (spaces (fin i)).twist (u i), fun ρ n h u rows => ⟨_, m, rfl, ?_⟩, fun J K N h e u x ε ρ ρ' W' k deep le leg => ?_⟩
  · filter_upwards [s, rows] with i s rows
    obtain ⟨f, near⟩ := s.near
    refine ⟨casts_spaces (M := (F i).twist (u i)) (casts_twist f (by positivity) fun j m => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rows j m).2, (rows j m).1,
      add_le_of_le_of_nonpos ((gauge_eq ..).ge.trans (near _).2) (Rk.eq_zero fun v _ => (near _).1 v).le⟩) fun _ => fin i _, fun j m => ?_⟩
    refine (FormsAsCovers.Rate.Fast.len_toSpaces ..).trans_le (ENNReal.toReal_le_of_le_ofReal m0 (le_trans ?_ (rows j m).2))
    rw [elength_eq_rank_top_bot, elength_eq_rank_top_bot]
    exact (Rk.mono_left (LinearMap.range_eq_top.2 (near ⟨_, (rows j m).1⟩).1).ge).trans (le_self_add.trans (Rk.range_add_ker _).le)
  choose Δ' of hall using fun i => exists_twist_dim_eq_hall (Δ i) (leg.degrees i).2.2
  have all := (s.and leg.rows).mono fun i l => And.intro ((l.1.deeper (deep i).2 (deep i).1).twisted (of i) l.2.1) l.2.2
  have := k (M := fun i => (spaces (fin i)).twist (u i)) (Γ := Δ') (η := subquotientRuleConstant d * η) (m := m + subquotientRuleConstant d * η) (by unfold subquotientRuleConstant; positivity)
    (leg.uniform.imp fun _ l ω p => (l ω p).mono fun _ l => (s.and l).mono fun i l x m =>
      ⟨(hall i _).1.trans_le ((l.1.less _).1.trans (l.2 x m).1), (hall i _).2 ((l.1.less _).2 _ _ (l.2 x m).2)⟩)
    (all.mono fun i l => ⟨⟨(leg.degrees i).1, (leg.degrees i).2.1, fun a b => zero_spaces (fin i) (l.1.kills a b), fun q mem => l.1.rows (fun _ => fin i _) mem (l.2.1 q mem) le pos.le m0⟩,
      (l.1.covers (fun _ => fin i _) (.head _) (l.2.1 _ (.head _)) le pos.le m0 l.2.2 le_rfl).1⟩)
  exact le_of_eq_of_le (congrArg (|x * ρ · - _|) (funext fun i => (Robustness.Values.twist_eq (spaces (fin i)) (by simp)).symm)) this

end FormsAsCovers.Summit.Prime.Rays
