import Gln.GaussianModel.RankTwo.Planes.BoundedLines.SmallPolynomials

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Reduction Lattices Pascal Codes Shadow Filter Finset Matrix
variable {τ : Scale} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} {F : Frame W (area τ)} {φ : Spec L K} (Γ : Grid)
  {n : Ideal FldInt} (k : Letters.Level n) {P : Board} {r : Leg} {ϱ l h ε η c : ℝ} {R : ℕ} (M : Window F φ) (k' : Letters.Level n)

theorem site_gen (p : RayPrime) (r : Leg) (N : ℕ) (a) : site P N (p.gen • a) = (p.leg * r / .real N).val.1 • lat (r⁻¹.val.1 • axes P) a := by
  have e : r.val.1 * r⁻¹.val.1 = 1 := congrArg Prod.fst r.val_mul_inv
  have n (x : Arch) : (fldRoot N ^ 2)⁻¹ • x = (Leg.real N)⁻¹.val.1 * x := by
    ext v; rw [ArchOf.mul_apply, ← Leg.real_inv, Leg.val_real, fldRoot_inv, inv_pow]; rfl
  ext1 j
  simp only [site, n, lat_apply, mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv (p.leg * r), Leg.val_mul, p.val_leg, Prod.fst_mul, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, toAdele_fst, map_mul]
  grind

variable (P r h ε) in
structure Window.Fits : Prop where
  h_le : h ≤ 1 / 32
  one_le : 1 ≤ h * (P.w * r)
  w_le : (P.w : ℝ) ≤ P.s
  k_le : M.k ≤ h * (P.w * r) + 1
  near (i) : ∀ p ∈ M.primes i, (((p.leg * r / .real (τ.N i) : Leg) : ℝ) ∈ Set.Icc (1 - h) (1 + h) ∧ ‖(p.leg * r / .real (τ.N i)).val.1 - 1‖ ≤ ε) ∧
    k'.1 = (Letters.residue p.gen : Letters.Residue n) • k.1
  fine : Fine (r⁻¹.val.1 • axes P)

namespace Window.Fits
variable {M k k'} (f : M.Fits k P r h ε k')
include f

local notation "𝐙" => Prod.fst (Leg.val r⁻¹) • axes P
local notation "𝐒" => (1 + 6 * h) * (Board.s P * r)
local notation "𝐖" => (1 + 6 * h) * (Board.w P * r)

theorem h_pos : 0 < h := pos_of_mul_pos_left (one_pos.trans_le f.one_le) (by positivity)

theorem card_le : #(triangle 𝐒 𝐖) ≤ (1 / 2 + 11 * h) * ((r / (1 + h)) ^ 2 * (P.s * P.w)) := by
  have := f.h_pos; have := f.h_le
  have a := f.one_le
  have b : 1 ≤ h * (P.s * r) := by grw [← f.w_le]; exact a
  calc _ ≤ (1 + 8 * h) * (P.s * r) * ((1 + 8 * h) * (P.w * r)) / 2 := by grw [card_triangle_le (by positivity) (by positivity)]; gcongr ?_ * ?_ / _ <;> linarith
    _ = ((1 + 8 * h) * (1 + h)) ^ 2 / 2 * ((r / (1 + h)) ^ 2 * (P.s * P.w)) := by field
    _ ≤ _ := by gcongr ?_ * _; grw [show (1 + 8 * h) * (1 + h) ≤ 1 + 37 / 4 * h by nlinarith]; nlinarith

variable [Basics] [Congruences] [Letters.Clear n] (Φ : Polys τ P ϱ l) (sq : ∀ a, ‖lat (r⁻¹.val.1 • axes P) a‖ ≤ reach Γ.side → a ∈ square R) (small : ε * reach Γ.side ≤ 1)
  (e : Adele.cellSize * Γ.mesh + ε * reach Γ.side ≤ η)
include sq small e

open Classical in
theorem splits : ∃ pos : ∀ i, RayPrime → (Fin 2 → Fin ⌊(r / (1 + h))⁻¹ * τ.N i⌋₊) → _, ∀ᶠ i in τ.𝒰, ∀ p ∈ M.primes i,
    Splits (p.residuePow M.k) (pascal 𝐒 𝐖) {θ ∈ (square R ×ˢ univ).powerset | Typical Γ 𝐙 k' η θ} (Φ.f i) (Γ.tile k P (τ.N i)) (pos i p) := by
  have h0 := f.h_pos; have := f.h_le
  choose y hy using f.fine
  refine ⟨fun i p b a => (fun j => (b j : FldInt)) + p.gen • y ((p.leg * r / .real (τ.N i))⁻¹.val.1 • site P (τ.N i) fun j => (b j : ℕ)) + p.gen • a, ?_⟩
  filter_upwards [Φ.int, (τ.tendsto_cast.const_mul_atTop (div_pos (by linarith : 0 < 1 - h) r.pos)).eventually_gt_atTop (max 𝐒 𝐖)] with i int big p n
  obtain ⟨⟨⟨lo, hi⟩, near⟩, res⟩ := f.near i p n
  have := M.principal i p n
  have gen := site_gen (P := P) p r (τ.N i)
  have N0 : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  have val : p.1 = ((p.leg * r / .real (τ.N i) : Leg) : ℝ) / r * τ.N i := by rw [Leg.coe_div, Leg.coe_mul, Leg.coe_real N0, p.coe_leg]; field
  generalize p.leg * r / .real (τ.N i) = σ at *
  refine ⟨fun b m => exists_restrict (S := 𝐒) (W := 𝐖) (c := (1 + 6 * h) * σ) (by positivity) (by positivity) (by positivity) ?_
    (by grw [val, ← lo]; exact big) (f := (Φ.f i · m)) ?_ _, fun b => ?_, fun z => ?_⟩
  · have a : (M.k : ℝ) / (P.w * r) ≤ 2 * h := (div_le_iff₀ (by positivity)).2 (by linarith [f.k_le, f.one_le])
    have b : (M.k : ℝ) / (P.s * r) ≤ 2 * h := by grw [← f.w_le]; exact a
    calc _ = (1 + (M.k / (P.s * r) + M.k / (P.w * r)) * σ : ℝ) := by field
      _ ≤ _ := by grw [a, b]; nlinarith
  · convert int m using 1; exacts [Φ.zero.symm, by rw [val]; field, by rw [val]; field]
  · generalize (fun j => (b j : ℕ) : Pt) = b
    specialize hy (σ⁻¹.val.1 • site P (τ.N i) b)
    generalize y _ = y at hy
    obtain ⟨θ, s, t, H⟩ := exists_typical k' (colour k (b + p.gen • y)) sq (u := σ.val.1 • (σ⁻¹.val.1 • site P (τ.N i) b + lat 𝐙 y)) (by
      have := (norm_nonneg _).trans near
      grw [← two_le_reach Γ.side_pos] at small
      grw [norm_smul_le, hy, ← sub_add_cancel σ.val.1 1, norm_add_le, near, norm_one]; linarith) near small e
    refine ⟨θ, mem_filter.2 ⟨mem_powerset.2 s, t⟩, fun a t => ?_⟩
    rw [H, Γ.mem_tile, and_iff_left (Φ.top.ge trivial), site_add, site_add, gen, gen, smul_add, smul_smul, ← Prod.fst_mul, σ.val_mul_inv, Prod.fst_one, one_smul, colour_add _ (_ + _)]
    congr! 3; rw [colour, res, smul_mulVec, ← mulVec_smul, colour]; congr 1
  · choose j lt t e using fun j => p.exists_nat 1 (z j)
    rw [pow_one] at lt e
    refine ⟨fun m => ⟨j m, (lt m).trans_le (Nat.le_floor (by grw [val, inv_div, hi]))⟩, t - y (σ⁻¹.val.1 • site P (τ.N i) (j ·)), funext fun m => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linear_combination -e m

theorem test (s : Γ.side ≤ ϱ) {Y : Γ.Tile n → L.Sub Unit} (n : ∀ t, Neutral (Y t)) (o : ∀ t, On F.sitesᶜ (Y t)) (c0 : 0 ≤ c) :
    ((∀ θ, Typical Γ 𝐙 k' η θ → rk (sols F (pascal 𝐒 𝐖) Y θ) ≤ c) → rk (Φ.low F Γ k φ ⊓ φ (marked _ Y)) ≤ c / (r / (1 + h)) ^ 2) ∧
    ((∀ θ, Typical Γ 𝐙 k' η θ → #(triangle 𝐒 𝐖) - rk (sols F (pascal 𝐒 𝐖) Y θ) ≤ c) → exc (Φ.low F Γ k φ) (φ (marked _ Y)) ≤ c / (r / (1 + h)) ^ 2) := by
  classical
  have := f.h_pos
  have ratio : (area τ).Ratio (fun i => Fintype.card (Fin 2 → Fin ⌊(r / (1 + h))⁻¹ * τ.N i⌋₊)) ((r / (1 + h))⁻¹ ^ 2) :=
    (((Width.N τ).ratio_floor (by positivity)).pow 2).congr fun i => by simp [area]; ring
  obtain ⟨B⟩ := nonempty_space ratio
  obtain ⟨_, H⟩ := f.splits Γ Φ sq small e
  have H := M.rk_sols (triSpace τ P) B (Γ.space τ k P) _ H n o c0
  simp only [← Φ.low_eq k s M, F.rk_sub B ratio, inv_pow, ← div_eq_mul_inv, Fintype.card_coe] at H
  exact H.imp (fun H k => H fun θ m => k θ (mem_filter.1 m).2) fun H k => H fun θ m => k θ (mem_filter.1 m).2

end Window.Fits
end RankTwoForms.Planes.Bounded
