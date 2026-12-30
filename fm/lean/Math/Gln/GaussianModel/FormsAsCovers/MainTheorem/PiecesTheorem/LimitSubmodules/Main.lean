import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.RanksAndHeights

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (NearSectionPair Sites Scaled whole whole_apply)

variable {P ι ρ : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] {d q t c k : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {m : ℝ}

def corner (F : Products.Lat.Frame ι X H) (g : Products.Lat.Point) (n : ι) (deg : ℝ × ℝ →ₗ[ℝ] Deg H) : Deg H := F.deg (Function.update g .slow 0) n + deg (1, 0)

omit [NeZero d] in
theorem corner_add (S : Products.Generic.Site E) (slow : S.g .slow = 1) {n} {deg : ℝ × ℝ →ₗ[ℝ] Deg H} {α β : ℕ} (x : (α + 1 : ℝ) • deg (1, 0) = F.slow.deg n)
    (y : (β + 1 : ℝ) • deg (0, 1) = F.deg (Dir.fast.by S.L.f) n) (i : ℕ) : corner F S.g n deg + deg (α, 0) + 2 ^ i • deg (α + 1, β + 1) = F.deg (S.far i) n := by
  have split (a b : ℝ) : deg (a, b) = a • deg (1, 0) + b • deg (0, 1) := by rw [← map_smul, ← map_smul, ← map_add]; simp
  rw [Products.Generic.Site.far]
  nth_rw 2 [show S.g = Function.update S.g .slow 0 + Dir.slow.by 1 by ext1 i; cases i <;> simp [slow]]
  simp only [F.deg_add, Leg.up, F.deg_by, Products.Lat.Frame.dir] at y ⊢
  rw [corner, split α, split (α + 1)]; push_cast; linear_combination (norm := module) (1 + 2 ^ i : ℝ) • x + (2 ^ i : ℝ) • y

omit [NeZero d] in
theorem corner_sub (S : Products.Generic.Site E) (slow : S.g .slow = 1) {n} {deg Λ : ℝ × ℝ →ₗ[ℝ] Deg H} {α β : ℕ} (x : (α + 1 : ℝ) • Λ (1, 0) = F.slow.deg n)
    (y : (β + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by S.L.f) n) {G : AddSubgroup (Deg H)} (same : ∀ a b : ℕ, Λ (a, b) - deg (a, b) ∈ G) (i : ℕ) :
    F.deg (S.far i) n - (corner F S.g n deg + deg (α, 0) + 2 ^ i • deg (α + 1, β + 1)) ∈ G :=
  Set.mem_of_eq_of_mem (by rw [← corner_add S slow x y, corner, corner]; push_cast; module) (add_mem (add_mem (same 1 0) (same α 0)) (nsmul_mem (same (α + 1) (β + 1)) (2 ^ i)))

namespace Ready
variable {h : Ready E} {ν ν' : Mult ι} (Δ : StepScaleParameters d (F.r₁ + 1)) {p : Presented ((E.pow ν').pow ν)} {N₀ : ((E.pow ν').pow ν).Sub} {N : ((h.stage.pow ν').pow ν).Sub} {g : Products.Lat.Point}
  {L : Leg ι} {M : Margins} {l : ρ → ℕ} {α β D : ι → ℕ} {e 𝔥 : ι → Deg H}

set_option maxHeartbeats 1600000 in
theorem eventually_good (side) {𝒯 v} (st : (h.site ν ν' p N g L).IsStable M 𝒯 (h.stage.natural ν ν') m v) (follows : h.Follows ν ν' N₀ N) (slow : g .slow = 1)
    (one : 1 ≤ M.C) (l0 : 0 ≤ M.l) (δ0 : 0 < M.δ) (η0 : 0 ≤ M.η) (m0 : 0 < m) (t0 : 0 < t) (eq : t * q = M.q) (first : ∃ r, l r = 0) (last : IsGreatest (.range l) q)
    (card : (4 * Yoneda.size 1 c + 12 + 1) * Fintype.card ρ = M.c + 1) (deg : ∀ n, 𝔥 n = F.deg (tick .one q 1) n + e n) (tiny : F.Tiny e) (cv : ∀ n, Limit.IsConvex (e n).1 ∧ 0 ≤ (e n).1)
    (low : Tendsto (fun n => D n / (α n + 1 : ℝ)) F.𝒰 (𝓝 0)) (large : Tendsto β F.𝒰 atTop) (bound : ∀ n, D n ≤ (k + 1) * (β n + 1)) :
    ∃ b, ∀ᶠ n in F.𝒰, ∀ {R Ω : Type} [OpField R] [OpField Ω] [Consts (E.Y n).C R] [Serves (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {Φ : Sites T A}
      {φ : R →ₒ Ω} (Γ : Yoneda.Standard Ξ φ T.reserved) (z : Scalars (E.Y n) (2 ^ Δ.i • 𝔥 n)) [Yoneda.IsChain (E.Y n) (l · • 𝔥 n)] {o m'}
      {σ : Scaled (Y := E.Y n) (Products.GradedSubmodules.quot (N₀ n)) Φ o (l · • 𝔥 n)} (W : (h.term ν ν' Δ (h.site ν ν' p N g L) M m q n (𝔥 n) z.x).Twists σ m'),
      T.Clears → ∀ {Λ : ℝ × ℝ →ₗ[ℝ] Deg H}, (α n + 1 : ℝ) • Λ (1, 0) = F.slow.deg n → (β n + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by L.f) n →
      (∀ a b : ℕ, Λ (a, b) - T.legs side (a, b) ∈ principal (E.Y n) H) → Transport.IsAmple ((E.Y n).all.rich H) (𝔥 n) →
      (∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, (T.deg 1).1 p < U p + (𝔥 n).1 p) → Sites.Injects σ.R → ∀ {U : Set Site} {V Z : A.L.Sub Unit} {ζ}, U.Countable →
      (∀ s ∈ Inner.Folding.fresh (E.Y n) (l · • 𝔥 n) U, Keeps (σ.G.fold s) V) → FormsAsCovers.Labels.Built (Sites.level Γ σ.G (D n)) c Z → dist V Z ≤ ζ → 6 * ζ < M.ζ * m' →
        ∃ V' γ Z, dist V V' ≤ 4 * ζ ∧ Labels (h.site ν ν' p N g L) M 𝒯 v m t q (𝔥 n) b n γ Z ∧ Nonempty (W.Pinned (V := h.all ν ν' n) (N n).1 Γ V' γ fun i a => (Z (t * a) (2 ^ i) n).1 _) := by
  obtain ⟨root, zero⟩ := first
  have back (n) : t • (t : ℝ)⁻¹ • e n = e n := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]
  let A : SystemShape ρ M.q F := ⟨L, fun r => ⟨t * l r, Nat.lt_succ_of_le (eq ▸ Nat.mul_le_mul_left t (last.2 ⟨r, rfl⟩))⟩, root, by simp [zero], ((t : ℝ)⁻¹ • e ·),
    fun n => (D n / (α n + 1 : ℝ)) • F.slow.deg n, β, k, fun n => ⟨Divisors.smul_mem (by positivity) (cv n).1, Divisors.smul_mem (by positivity) (F.slow.isConvex n)⟩,
    fun θ p => (tiny (t * θ) (by positivity)).mono fun n k => by
      have up {a b : Deg H} (e : (t : ℝ)⁻¹ • a = b) (c : Limit.IsConvex a.1) : Limit.IsConvex b.1 := e ▸ Divisors.smul_mem (by positivity) c
      refine k.imp (up ?_) (up ?_) <;> match_scalars <;> field_simp, tiny_smul low .slow,
    (tiny_smul (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp large).mul_const (L.f : ℝ)) .fast).congr fun n => by rw [F.deg_by, smul_smul]⟩
  refine (eventually_answers Δ A st follows slow one l0 δ0 η0 m0 t0 eq (l := l) (fun _ => rfl) (fun n => smul_nonneg (by positivity) (cv n).2)
    (0 : Fin (4 * Yoneda.size 1 c + 12 + 1)) (by simpa using card)).imp fun b answers => ?_
  filter_upwards [answers] with n answers R Ω _ _ _ _ Ξ T B 𝔸 Φ φ Γ z _ o m' σ W clears Λ x y same ample pos inj U V Z ζ count sub built near small
  have : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  have := Fact.mk inj
  have above : (D n, D n) ≤ Yoneda.flipped side (D n, (d + 1) ^ 2 + (k + 1) * (β n + 1)) := Yoneda.le_flipped side ⟨le_rfl, le_add_left (bound n)⟩
  obtain ⟨ξ⟩ := same (D n) ((d + 1) ^ 2 + (k + 1) * (β n + 1))
  have extra : Λ (whole (D n, (d + 1) ^ 2 + (k + 1) * (β n + 1))) = A.extra n + (k + 1) • A.fast n := by
    have split (a b : ℝ) : Λ (a, b) = a • Λ (1, 0) + b • Λ (0, 1) := by rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [whole_apply, split]; simp only [SystemShape.extra, SystemShape.step, SystemShape.fast, A, ← x, ← y]; push_cast; match_scalars <;> field_simp
  rw [whole_apply] at extra
  obtain ⟨V', γ, _, close, ⟨Z, labels, rfl⟩, good⟩ := W.exists_good (V := h.all ν ν' n) (K := (N n).1) Γ F.big (h.taut_pow ν ν' n) (follows n).2 clears last.1 zero above small
    (p := fun γ model => ∃ Z, Labels (h.site ν ν' p N g L) M 𝒯 v m t q (𝔥 n) b n γ Z ∧ model = fun i a => (Z (t * a) (2 ^ i) n).1 _) (fun x mem => by
      obtain ⟨γ, Z, labels, obeys⟩ := answers (fun j i => .of fun r s => (E.Y n).steady ξ.1.1 * (x j i).2 r s) fun i j r s =>
        ⟨wideSec_mono (le_of_eq ((Submodule.coe_add ..).symm.trans <| congrArg _ (by
        rw [T.deg_flipped, whole_apply, extra, A.row_eq t0 eq (l := l) (fun _ => rfl), A.row_eq t0 eq (l := l) (fun _ => rfl), back, ← deg]; dsimp only [A]; module))) 
          ((E.Y n).wide.mul (steady_mem ξ.2.1) (NearSectionPair.near_mono (Yoneda.whole_mono above) (mem i j).2 r s)), fun lt => mul_eq_zero_of_right _ <|
          triangular σ Γ (l := fun r => OrderDual.toDual (l r)) (fun _ _ lt _ => seq_null (h := 𝔥 n) (deg n ▸ (F.convex_deg _ n).add (cv n).1) pos lt) (mem i j).1
            (Nat.lt_of_mul_lt_mul_left (a := t) lt)⟩
      rw [back, ← deg] at labels
      exact ⟨γ, _, ⟨Z, labels, rfl⟩, (obeys T z ample (by rw [back, deg])).congr fun i => congrArg (piece (V := h.all ν ν' n) (N n).1 _ · root _) <|
        IsSteady.solved_mul (V := h.all ν ν' n) (K := (N n).1) ξ (fun _ _ _ m => by simpa only [one_smul] using keeps_rel (follows n).2 m 1) (x := (x · · |>.2))
          (fun j i r s => wideSec_mono (le_of_eq (congrArg _ (by dsimp only; abel))) (NearSectionPair.near_mono (Yoneda.whole_mono above) (mem j i).2 r s))
          (fun r => (add_sub_add_left_eq_sub ..).trans (congrArg₂ _ extra.symm (T.deg_flipped ..))) 0⟩) count sub built near
  exact ⟨V', γ, Z, close, labels, good⟩

end FormsAsCovers.Summit.Prime.Ends.Ready
