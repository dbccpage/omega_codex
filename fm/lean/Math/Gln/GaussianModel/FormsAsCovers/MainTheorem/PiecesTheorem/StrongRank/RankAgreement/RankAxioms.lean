import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Finset
open Robustness.Values (Bed IsUniform)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d N K : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] {D : Scale ℕ (𝕐.all.rich H)} {C l L ε : ℝ} {Φ : Deg H} (O : CellChoice f c)

variable (D K C l L ε Φ) in
structure CellChoice.StrongRankData where
  τ : ℤˣ → (∀ m, (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m).Mod) → ℝ
  rank (s : ℤˣ) : Robustness.Ranks.IsRank D.𝒰 (K + 2 * d + 2) (τ s)
  E : ℕ → Set (P → ℝ)
  small : ∀ᶠ m in D.𝒰, Transport.AreSmall 𝕐 (E m) ((K : ℝ)⁻¹ • D.h m) ∧ ∀ {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} (O.𝕋 m).base.Cᵐᵒᵖ)} {y : RamanujanBound.Axes.Form _}, y.g = Φ →
    IsWeak (𝕐.all.rich H) (withUnit (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m) y).κ (D.h m) V → ∀ g : Deg H, g.1 ∈ E m → ∀ n ∈ Set.Icc 1 K, V.act (n • D.h m) (n • D.h m + g) (𝕐.all.of g 1) = 0
  close {Γ : ∀ m, Bed H (O.𝕋 m)} {M T M' : ∀ m, (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m).Mod} {Q : ∀ m, (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m).Cx} (u : ∀ m, M m ⟶ T m) (v : ∀ m, M' m ⟶ T m) {η ℓ : ℝ} :
    0 < η → 0 ≤ ℓ → IsUniform D.𝒰 D.h K Γ → Robustness.Ranks.IsDeep D.𝒰 Q →
    (∀ᶠ m in D.𝒰, Robustness.Values.Covers (Γ m) (E m) (D.h m) K η (M' m) ∧ IsNear (D.κ m) (D.h m) (K + 2 * d + 2) (M m) (Q m) η ∧
      ∀ n ∈ Set.Icc 1 K, RamanujanBound.isoError ((u m).app (n • D.h m)) ≤ η ∧ RamanujanBound.isoError ((v m).app (n • D.h m)) ≤ η ∧ RamanujanBound.len ((M m).obj (n • D.h m)) ≤ ℓ + η) →
    |τ 1 M + τ (-1) M| ≤ C * (η + ε * ℓ) ∧ ∀ s, ∀ᶠ m in D.𝒰, |τ s M - l * ((s : ℤ) * D.t (Q m))| ≤ L * η + C * (ε * ℓ)

namespace CellChoice
variable {O} (μ : O.StrongRankData K D C l L ε Φ) (M : Generic.Weak N D.𝒰 fun m => D.stage (Op (c.Λ m).L)ᵐᵒᵖ m) (e : M.V = R.module h c) (S : R.IsFed f)
  (uniform : IsUniform D.𝒰 D.h K (Inner.bed O h S)) (ρ : (O.weak M e).FiniteModuleReading (K + 2 * d + 2))

theorem one_le_loss : 1 ≤ loss d K :=
  have : 0 ≤ Robustness.Ranks.weight d := by unfold Robustness.Ranks.weight; positivity
  one_le_mul_of_one_le_of_one_le (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

variable [NeZero N]
include uniform

set_option maxHeartbeats 800000 in
theorem StrongRankData.exists_complex {X Y η ℓ} (odd : O.IsOdd M e Y) (x : (O.weak M e).Steady X) (y : (O.weak M e).Steady Y) (pos : 0 < η) (ℓ0 : 0 ≤ ℓ) (reg : (O.weak M e).KoszulHomologyLE Y X η)
    (short : ∀ᶠ m in D.𝒰, ∀ n ∈ Icc 1 K, gap (Y m) (X m) (n • (M.𝔹 m).h) ≤ ℓ) (pole : ∀ m, (M.y m).g = Φ := by exact fun _ => rfl) :
    letI δ := loss d K * (N * η)
    |μ.τ 1 (ρ.mod Y X) + μ.τ (-1) (ρ.mod Y X)| ≤ C * (δ + ε * ℓ) ∧ ∃ Q : ∀ m, (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m).Cx, Robustness.Ranks.IsDeep D.𝒰 Q ∧ ∀ᶠ m in D.𝒰,
      (Casts ((Y m).mod (X m)) ((Transport.Frame.rowModuleFunctor _ _).obj (ρ.mod Y X m)) (D.κ m) (D.h m) (K + 2 * d + 2) (N * η) ∧
        IsNear (D.κ m) (D.h m) (K + 2 * d + 2) (ρ.mod Y X m) (Q m) (N * η)) ∧ ∀ s, |μ.τ s (ρ.mod Y X) - l * ((s : ℤ) * D.t (Q m))| ≤ L * δ + C * (ε * ℓ) := by
  obtain ⟨Γ, T, M', u, v, beds, cover⟩ := O.covered M e S uniform ρ x y odd pos reg (μ.small.mono fun m k => ⟨k.1, k.2 (pole m) ((O.weak M e).weak m)⟩)
  obtain ⟨Q, deep, near⟩ := ρ.rounds x y pos reg
  have p : 0 < N * η := mul_pos (Nat.cast_pos.2 (NeZero.pos N)) pos
  have le := le_mul_of_one_le_left p.le (one_le_loss (d := d) (K := K))
  refine (μ.close u v (p.trans_le le) ℓ0 beds deep ?_).imp_right fun k => ⟨Q, deep, near.and (eventually_all.2 k)⟩
  filter_upwards [cover, near, short] with m cover ⟨cast, near⟩ short
  refine ⟨cover.1, ⟨near.has, near.roof.mono le, fun n i => (near.irreg n i).trans le⟩, fun n i => ⟨(cover.2 n i).1, (cover.2 n i).2, ?_⟩⟩
  replace i := mem_Icc.2 i
  have cv : Cvx (n • (M.𝔹 m).h : Deg H).1 := (convex P).Convex.nsmul_mem (M.nef m) n
  have less (k : ℕ) : RamanujanBound.elen (((Y m).mod (X m)).obj (n • (M.𝔹 m).h + k • (M.y m).g)) ≤ RamanujanBound.elen (((Y m).mod (X m)).obj (n • (M.𝔹 m).h)) := by
    induction k with | zero => rw [zero_smul, add_zero] | succ k l => ?_
    have := (y m).epi (X := X m) (.inl rfl) (cv.add ((convex P).Convex.nsmul_mem (M.nef_unit m) k)) (show n • (M.𝔹 m).h + k • (M.y m).g + (M.y m).g =
      n • (M.𝔹 m).h + (k + 1) • (M.y m).g by rw [succ_nsmul, add_assoc])
    exact ((RamanujanBound.imageLength_of_epi (((Y m).mod (X m)).act (n • (M.𝔹 m).h + k • (M.y m).g) _ (M.y m).x)).ge.trans (RamanujanBound.imageLength_le_src _)).trans l
  specialize less (n * M.w m)
  rw [mul_smul, ← smul_add, M.eq m, Generic.Part.elen_mod_obj _ _ (n • (M.𝔹 m).h)] at less
  specialize short n i; replace i := Icc_subset_Icc_right (show K ≤ K + 2 * d + 2 by omega) i
  obtain ⟨g, small⟩ := cast.near
  have a := ENNReal.toReal_mono (cast.finite (rung i).2) (RamanujanBound.imageLength_le_src (g.app (rung i)))
  have b := (ENNReal.toReal_mono ((gauge_eq ..).trans_ne (Weak.Cone.ne_top _ cv _ _)) less).trans short
  specialize small n i
  rw [error, Transport.Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _)] at small
  have key {x y r e : ℝ} (a : r ≤ x) (b : x ≤ ℓ) (c : x + y - 2 * r ≤ e) : y ≤ ℓ + e := by linarith only [a, b, c]
  exact key a b (small.trans le)

variable (d N K C) in
def unit : ℝ := (K + 2 * d + 2 : ℕ) ^ 2 + C + C * (loss d K * N)

omit uniform [NeZero N] in
theorem unit_pos (C0 : 0 ≤ C) : 0 < unit d N K C := by have := one_pos.trans_le (one_le_loss (d := d) (K := K)); unfold unit; positivity

set_option maxHeartbeats 800000 in
theorem StrongRankData.rules (ρ₀ : (O.weak M e).FiniteModuleReading (reach d)) (wide : reach d ≤ K + 2 * d + 2) (C0 : 0 ≤ C) (l0 : 0 ≤ l) (ε0 : 0 < ε)
    (pole : ∀ m, (M.y m).g = Φ := by exact fun _ => rfl) : letI U := unit d N K C
    Strong.Rules (K := fun m => (O.𝕋 m).base.C) (N + (K + 2 * d + 2)) ρ₀ (l / U) ((L * (loss d K * N) + l * (5 * reach d ^ 2 * N + 1)) / U) ε (O.IsOdd M e)
      fun s Y X => μ.τ s (ρ.mod Y X) / U := by
  have pos := unit_pos (d := d) (N := N) (K := K) C0
  have z : 0 ≤ C * (loss d K * N) := by have := one_pos.trans_le (one_le_loss (d := d) (K := K)); positivity
  have sq := sq_nonneg ((K + 2 * d + 2 : ℕ) : ℝ)
  refine ⟨fun s _ _ _ x y z u v => by rw [← add_div]; exact div_le_div_of_nonneg_right (ρ.add (μ.rank s) x y z u v) pos.le, fun s X => by rw [ρ.zero X (μ.rank s), zero_div],
    fun s _ _ _ _ η x y x' y' u v k => ?_, fun {X Y η m} _ odd x y _ η0 k => ?_⟩
  · have := ρ.near (μ.rank s) x y x' y' u v (k.mono fun _ k n i => k n (Icc_subset_Icc_right le_add_self i))
    have η0 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans this) (by positivity)
    rw [← sub_div, abs_div, abs_of_pos pos, div_le_iff₀' pos]; exact this.trans (mul_le_mul_of_nonneg_right (by unfold unit; linarith only [z, C0]) η0)
  have m0 : 0 ≤ m := k.exists.elim fun _ k => (mul_nonneg ε0.le ENNReal.toReal_nonneg).trans (k 1 (mem_Icc.2 (by omega))).2
  have reg : (O.weak M e).KoszulHomologyLE Y X η := k.mono fun _ k n i => (k n (Icc_subset_Icc_right le_self_add i)).1
  obtain ⟨close, Q, deep, near⟩ := μ.exists_complex (ℓ := m / ε) M e S uniform ρ odd x y η0 (by positivity) reg
    (k.mono fun _ k n i => (le_div_iff₀' ε0).2 (k n (Icc_subset_Icc_right (by omega) i)).2) pole
  rw [mul_div_cancel₀ _ ε0.ne'] at close near
  refine ⟨?_, fun s => ?_⟩
  · rw [← add_div, abs_div, abs_of_pos pos, div_le_iff₀' pos, unit]; linarith only [close, mul_nonneg sq (add_nonneg η0.le m0), mul_nonneg z m0, mul_nonneg C0 η0.le]
  obtain ⟨i, a, -, b⟩ := ((abs_rank_sub (D.extends_bracket (fun m => (O.𝕋 m).base.Cᵐᵒᵖ) s) deep (near.mono fun _ k => k.1.2.less wide) η0).and near).exists
  have c := ρ.compare (D.extends_bracket (fun m => (O.𝕋 m).base.Cᵐᵒᵖ) s).toIsRank ρ₀ wide le_rfl ⟨x, y, reg⟩ ⟨x, y, reg⟩ η0 (.of_forall fun _ => ⟨⟨fun _ => 𝟙 _, by simp⟩, fun _ => .id _⟩)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos, unit]
  linarith! only [le_of_abs_le (b s), mul_le_mul_of_nonneg_left (neg_le_of_abs_le a) l0, mul_le_mul_of_nonneg_left (le_of_abs_le c) l0, mul_nonneg sq m0, mul_nonneg z m0]

end FormsAsCovers.Summit.Prime.CellChoice
