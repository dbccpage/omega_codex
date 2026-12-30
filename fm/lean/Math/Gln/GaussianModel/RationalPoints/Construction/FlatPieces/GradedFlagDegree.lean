import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.OnePosition
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.MemberSteps
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.PairDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Loss SlopeInstability
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum}

def Setup.localDeg (s : Setup b C n N) (l : Lines c s.h.R) (ρ : Rec N s.h.R) (v : Bool × Fin s.h.R) (x : c.spectrum.N) (X : (s.fibre l).Member ρ) : ℝ :=
  (s.vars (active ρ)).deg (s.probe x v (kept ρ v)) X.1 - (s.vars (active ρ)).deg (s.probe x v (kept ρ v)) ((s.fibre l).lower ρ) +
    #(kept ρ v) * (b.a * ‖x‖ ^ 2 / b.rank) * rk X

def Loss.order {R : ℕ} (σ : Bool) (π : Equiv.Perm (Fin R)) : Equiv.Perm (Fin R) := bif σ then π⁻¹ else 1

namespace Loss
variable (s : Setup b C n N) (l : Lines c s.h.R) (z : c.spectrum.N) (A : Finset (Fin N)) (σ : Bool) (i : Fin s.h.R)

theorem moves : Moves (s.links l) (K := c.C.toClass) (T := (s.vars (A.image fun ℓ => (σ, ℓ, i))).sites) (order σ · i) := by
  refine ⟨fun π => ?_, s.const_H, ?_⟩
  · simp only [Vars.sites, Setup.vars_axes, Set.iUnion_subset_iff, forall_mem_image]
    exact fun ℓ _ => Set.subset_iUnion_of_subset ℓ (by cases σ <;> simp [Setup.sites, order])
  · rintro (_ | ℓ) i j
    exacts [Class.inter _ fun _ => Class.comap _ (l.const i j), Class.pow _ (by rw [Setup.links_bond, Setup.bond]; in_class)]

theorem keptAt_order (ρ : Rec N s.h.R) (π) (m : π ∈ ρ.fits) : keptAt ρ.left (order σ π i) = kept ρ (σ, i) := by
  cases σ; exacts [rfl, by simp [keptAt, kept, side, order, ← Record.mem_fits.1 m]]

omit [Sheaves L] [Places L] in
theorem sum_steps {h : HardFlag L C n} {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] (D : Fibre h ι Λ) {G : ∀ ρ, Flag (D.Member ρ)} {d : ∀ ρ, D.Member ρ → ℝ}
    {p : Record Λ h.R → Prop} [DecidablePred p] (bot : ∀ ρ, d ρ ⊥ = 0)
    (k : ∀ t, 0 ≤ ∑ ρ, ((G ρ).meanOn (D.gr ρ ((h.F t).pow ι)) + if p ρ then d ρ (D.gr ρ ((h.F t).pow ι)) else 0)) :
    0 ≤ ∑ ρ, (Flag.pair (G ρ) (D.F₁ ρ) + if p ρ then flagDeg (d ρ) (D.F₁ ρ) else 0) := by
  have e (ρ t) : D.F₁ ρ t = D.gr ρ ((h.F t).pow ι) := rfl
  have hasDeg (ρ) : HasDeg (d ρ) (D.F₁ ρ) := hasDeg_of_finite
    ((h.finite.image fun X : L.Sub Unit => D.gr ρ (X.pow ι)).subset (by rintro _ ⟨u, rfl⟩; rw [e]; exact Set.mem_image_of_mem _ (Set.mem_range_self u))) (bot ρ)
  refine (Flag.Integrates.zero.le (Flag.Integrates.sum univ fun ρ => ((G ρ).integrates_pair (D.F₁ ρ)).add
    ((hasDeg ρ).integrates.mul (if p ρ then 1 else 0))) fun t => ?_).trans (by simp only [boole_mul, le_rfl])
  by_cases neg : t ≤ 0 <;> simp only [neg, ↓reduceIte, sub_zero, boole_mul]
  · simp [e, top_unique ((Flag.lawSupportedIn_Icc_iff.1 h.levels).1.ge.trans (h.F.antitone neg))]
  · simpa only [e] using k t

theorem exists_centredBoundedFlagNoise_links [c.spectrum.Growth] : ∃ y : ∀ π, CentredBoundedFlagNoise (#A * reach z + |#A * (b.a * ‖z‖ ^ 2 / b.rank)| + 1) (s.links l) π (order σ π i),
    ∀ o : ∀ ρ, Loss.Off (ρ := ρ) fun π => (y π).up ρ.left,
      0 ≤ ∑ ρ, (Flag.pair (o ρ).flag ((s.fibre l).F₁ ρ) + if kept ρ (σ, i) = A then flagDeg (s.localDeg l ρ (σ, i) z) ((s.fibre l).F₁ ρ) else 0) := by
  have m := moves s l A σ i
  generalize v : s.vars _ = V at m
  obtain ⟨x, hx⟩ : ∃ x, x = s.probe z (σ, i) A := ⟨_, rfl⟩
  have one (π : Equiv.Perm (Fin s.h.R)) := one_pair (V := V) (x := x) (z := z) (A := A) b (F := fun ℓ => s.axis (!σ, ℓ, (bif σ then π⁻¹ else π) i))
    (G := fun ℓ => s.axis (σ, ℓ, i)) (B := fun ℓ => s.bond ℓ (order σ π i) (π (order σ π i))) (X := lo (s.links l) π (order σ π i))
    (Y := hi (s.links l) π (order σ π i))
    (fun a b e => by simp only [Set.disjoint_union_left, Set.disjoint_union_right]; and_intros <;> exact s.disjoint (by simp [e]))
    (fun ℓ => s.disjoint (by simp)) (fun a b e => by simpa using axis_inj s e) (by simp [s.width]) (by rw [← v]; exact image_image)
    (fun ℓ m => v ▸ width_eq s (mem_image_of_mem _ m)) (fun ℓ m => by rw [hx]; exact ite_eq_left ⟨ℓ, m, rfl⟩)
    (fun ℓ => by
      cases σ
      · rw [Setup.bond, Axis.symm (s.disjoint (by simp)) b.divisor.smooth.isOpen, b.adj, inf_comm (Axis.T ..)]; simp [order]
      · simp [Setup.bond, order]) (fun _ => rfl) fun _ => rfl
  obtain ⟨fin, y, k⟩ := m.exists_centredBoundedFlagNoise_member (δ := degree V x) V.countable slope_degree
    (fun π a => (one π).2.1 a _ (le_add_of_nonneg_right (abs_nonneg (#A * (b.a * ‖z‖ ^ 2 / b.rank))))) (fun π => (one π).2.2.1)
    (by grw [abs_sub, abs_neg, abs_of_nonpos (one 1).1.2]; linarith [(one 1).1.1]) (fun π => (one π).2.2.2) (keptAt_order s σ i)
  clear one
  refine ⟨y, fun o => sum_steps _ (by simp [Setup.localDeg, Layout.lower_le_upper]) fun t => ?_⟩
  have const : c.C ((s.h.F t).pow s.ι) := Class.pow _ (s.const_F t)
  have on : On s.S ((s.h.F t).pow s.ι) := Class.pow _ (s.on_F t)
  refine (k o _ const on).trans (sum_le_sum fun ρ _ => add_le_add le_rfl (ite_congr rfl (fun e => ?_) fun _ => rfl).le)
  have deg {X} (k : c.C X) (o : On s.S X) : V.deg x (((s.fibre l).gr ρ X).1 ⊓ V.amb.pow _) = (s.vars (active ρ)).deg x ((s.fibre l).gr ρ X).1 :=
    deg_eq s l ρ z σ i (by rw [Fibre.val_gr]; exact (sh_layout s l).grade ρ (Y := ⊥) (sh_const s k o)) ((s.fibre l).gr ρ X).le (by rw [e, v]) (by rw [e, hx])
      (degree_C.1 (fin ρ X k o)).2
  have bot := deg (Class.bot _) (Class.bot _)
  rw [Flag.Map.bot, Flag.Between.val_bot, inf_eq_left.2 (Layout.lower_le_upper ..)] at bot
  rw [degree_d, degree_d, bot, deg const on, Setup.localDeg, Fibre.rk_eq, e, ← hx]; ring

end Loss

variable (b) in
theorem loss [c.spectrum.Growth] (x : Finset (Fin N) → c.spectrum.N) : ∃ K : ℝ, ∀ {C η : ℝ} {n : ℕ} (s : Setup b C n N) (l : Lines c s.h.R), 0 ≤ η →
    (s.fibre l).Recorded η → -(K * η * √s.h.R * Nat.card s.ι) ≤ ∑ ρ, ∑ v, SlopeInstability.flagDeg (s.localDeg l ρ v (x (kept ρ v))) ((s.fibre l).F₁ ρ) := by
  refine ⟨∑ _ : Bool, ∑ A : Finset (Fin N), (#A * reach (x A) + |#A * (b.a * ‖x A‖ ^ 2 / b.rank)| + 1), fun {C η n} s l pos rec => ?_⟩
  have e (ρ : Rec N s.h.R) (v) := (Fintype.sum_ite_eq (kept ρ v) fun A => flagDeg (s.localDeg l ρ v (x A)) ((s.fibre l).F₁ ρ)).symm
  conv_rhs => rw [sum_comm, Fintype.sum_prod_type]
  simp only [sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_congr rfl fun i _ => (sum_congr rfl fun ρ _ => e ρ (σ, i)).trans sum_comm, sum_comm]
  refine sum_le_sum fun A _ => ?_
  choose y k using fun i => exists_centredBoundedFlagNoise_links s l (x A) A σ i
  have a := sum_nonneg (s := univ) fun i _ => k i fun ρ => off_up ρ (y i)
  simp only [sum_add_distrib] at a
  linarith [sum_pair_le (order σ) y rec pos (by have := reach_nonneg (x A); positivity)]

end GaussianFoundations.Points.Construction.GaussianMixingBounds
