import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.MatchedPair
import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingExistence

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset Lin.Sub Recording GaussianFoundations.Flag MeasureTheory

theorem isLat_closure {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P : α → Prop} (h : IsLat P) : IsLat (· ∈ closure {a | P a}) :=
  ⟨subset_closure h.bot, subset_closure h.top, fun a b => map_mem_closure₂ continuous_inf a b fun _ p _ => h.inf p,
    fun a b => map_mem_closure₂ continuous_sup a b fun _ p _ => h.sup p⟩

theorem in_sum {α σ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {P : α → Prop} (h : IsLat P) (c : IsClosed {a | P a})
    {l : List σ} {g : σ → Flag α} (m : ∀ i ∈ l, (g i).In P) : (l.map g).sum.In P := by
  induction l with
  | nil => exact h.zero
  | cons i l ih => exact (m i (by simp)).add (ih fun j k => m j (by simp [k])) h c

variable {L : Lin} [World L] {C K η : ℝ} {n : ℕ} {ι Λ α β : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] [Finite α] [Finite β] {h : HardFlag L C n}
  {Z : Links h ι Λ α β} {π : Equiv.Perm (Fin h.R)} {r : Finset (Option Λ × Fin h.R)} {i : Fin h.R} {l : List (Fin h.R)}

variable (Z K π i) in
structure CentredBoundedFlagNoise where
  flag (a) : Flag (Local Z π i a)
  on (a t) : On (place Z π i) (flag a t).1
  bounded (a) : (flag a).LawSupportedIn (.Icc (-K) K)
  mean : ∑ a, (flag a).mean = 0

namespace CentredBoundedFlagNoise
variable (y : CentredBoundedFlagNoise K Z π i)

def up (r) : Flag (Part Z π r) := (y.flag (keptAt r i)).map (lift Z π r i)

def level (a : Finset Λ) : ℝ := (y.flag a).mean / rk (⊤ : Local Z π i a)

theorem mean_eq (a) : (y.flag a).mean = y.level a * rk (⊤ : Local Z π i a) :=
  (div_mul_cancel_of_imp fun e => by simpa only [e, zero_mul, sq_nonpos_iff] using (y.flag a).mean_sq_le).symm

theorem rk_top (i) : rk (⊤ : Part Z π r) = coRank Z π r i * rk (⊤ : Local Z π i (keptAt r i)) := by
  simpa using rk_lift (Z := Z) (π := π) (r := r) (i := i) (X := ⊤) (pair_on ..).2

theorem meanOn_up {Y} (m : Y ∈ closure {Y | Other Z π r i Y}) : (y.up r).meanOn Y = y.level (keptAt r i) * rk Y := by
  by_cases e : rk (⊤ : Local Z π i (keptAt r i)) = 0
  · simp [le_bot_iff.1 ((le_top (a := Y)).trans (rk_eq_zero.1 (by rw [rk_top i, e, mul_zero])).le)]
  refine mul_left_cancel₀ e (((((y.up r).integrates_meanOn Y).mul _).unique ((y.flag (keptAt r i)).integrates_mean.mul (rk Y)) fun t => ?_).trans ?_)
  · rw [mul_sub, up, Flag.map_apply, rk_inf_lift (y.on ..) m]; split <;> ring
  · rw [mean_eq]; ring

theorem mean_up : (y.up r).mean = y.level (keptAt r i) * rk (⊤ : Part Z π r) := by simpa using y.meanOn_up (subset_closure (isLat_other Z π r i).top)

theorem pair_up {G : Flag (Part Z π r)} (m : G.In (· ∈ closure {Y | Other Z π r i Y})) : pair (y.up r) G = y.level (keptAt r i) * G.mean :=
  ((y.up r).integrates_pair G).unique (G.integrates_mean.mul _) fun t => by rw [y.meanOn_up (m t), mean_up]; split <;> ring

theorem norm_up : ‖y.up r‖ ^ 2 ≤ rk (⊤ : Part Z π r) * K ^ 2 := by
  simpa [norm_sq] using integral_mono_ae (y.up r).integrable_sq (integrable_const (K ^ 2))
    (Filter.Eventually.mono ((y.bounded _).map (lift Z π r i)) fun x m => sq_le_sq' m.1 m.2)

theorem sum_level (f : Finset (Option Λ × Fin h.R) → ℝ) (e : ∀ r, f (others Λ i ∩ r) = f r) :
    ∑ r, y.level (keptAt r i) * (f r * rk (⊤ : Part Z π r)) = 0 := by
  refine Eq.trans (sum_congr rfl fun r _ => ?_) ((sum_split i (fun r => f r * coRank Z π r i) fun a => (y.flag a).mean).trans (by rw [y.mean, mul_zero]))
  rw [e, CentredBoundedFlagNoise.mean_eq, CentredBoundedFlagNoise.rk_top i, show coRank Z π (others Λ i ∩ r) i = coRank Z π r i by simp [coRank, coLo, coHi]]; ring

theorem sum_mean_up : ∑ r, (y.up r).mean = 0 := by simpa [mean_up] using y.sum_level 1 fun _ => rfl

end CentredBoundedFlagNoise

def total (y : ∀ i, CentredBoundedFlagNoise K Z π i) (r) (l : List (Fin h.R)) : Flag (Part Z π r) := (l.map fun i => (y i).up r).sum

section
variable (y : ∀ i, CentredBoundedFlagNoise K Z π i)

@[simp] theorem total_nil : total y r [] = 0 := rfl
@[simp] theorem total_cons : total y r (i :: l) = (y i).up r + total y r l := rfl

theorem off_total : (total y r l).In fun X => On Z.Sᶜ X.1 :=
  in_sum (P := fun X : Part Z π r => On Z.Sᶜ X.1) ⟨Class.inf _ (Z.fibre.on_rest ..) (Z.fibre.on_word ..), Z.fibre.on_word .., (On _).inf, (On _).sup⟩
    ((On.closed Z.Sᶜ ι).preimage Between.isometry.continuous) fun i _ _ => off_lift ((y i).on ..)

theorem mean_total : (total y r l).mean = (l.map fun j => (y j).level (keptAt r j)).sum * rk (⊤ : Part Z π r) := by
  induction l <;> simp [*, CentredBoundedFlagNoise.mean_up, add_mul]

theorem sum_mean_total : ∑ r, (total y r l).mean = 0 := by induction l <;> simp [sum_add_distrib, CentredBoundedFlagNoise.sum_mean_up, *]

theorem sum_norm_total (d : l.Nodup) : ∑ r, ‖total y r l‖ ^ 2 ≤ l.length * (Nat.card ι * K ^ 2) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨m, d⟩ := List.nodup_cons.1 d
    have ne {j} (k : j ∈ l) : j ≠ i := ne_of_mem_of_not_mem k m
    have a : ∑ r, pair ((y i).up r) (total y r l) = 0 := by
      rw [sum_congr rfl fun r _ => (y i).pair_up (G := total y r l)
        (in_sum (isLat_closure (isLat_other ..)) isClosed_closure fun j k t => subset_closure (other_lift ((y j).on ..) (ne k)))]
      simp only [mean_total]
      exact (y i).sum_level _ fun r => congrArg _ (List.map_congr_left fun j k => by simp [keptAt, others, ne k])
    have b := sum_le_sum (s := univ) fun r _ => (y i).norm_up (r := r)
    simp only [← sum_mul, Between.rk_def, Between.val_top, inf_eq_left.2 (Z.layout.rest_le ..), Z.grid] at b
    simp only [total_cons, Flag.norm_add_sq, sum_add_distrib, ← mul_sum, a, List.length_cons, Nat.cast_succ]
    linarith [ih d]

end

variable {ρ : Record (Option Λ) h.R} {X Y : ∀ π, Part Z π ρ.left} {g g' : ∀ π, Flag (Part Z π ρ.left)}

variable (ρ) in
def join (X : ∀ π, Part Z π ρ.left) : Z.fibre.Member ρ := ⟨ρ.fits.sup fun π => (X π).1 ⊓ Z.fibre.H π,
  inf_le_left.trans (sup_mono_fun fun π _ => inf_le_inf_right _ ((le_inf le_rfl (Z.layout.rest_le ..)).trans (X π).ge)),
  sup_mono_fun fun π _ => inf_le_inf_right _ (X π).le⟩

theorem join_mono (l : ∀ π, X π ≤ Y π) : join ρ X ≤ join ρ Y := Between.le_def.2 (sup_mono_fun fun π _ => inf_le_inf_right _ (l π))

theorem join_congr (e : ∀ π ∈ ρ.fits, X π = Y π) : join ρ X = join ρ Y := Between.ext (sup_congr rfl fun π m => by rw [e π m])

theorem join_bot : (join ρ fun π => (⊥ : Part Z π ρ.left)) = ⊥ :=
  le_bot_iff.1 (Between.le_def.2 (le_inf (sup_mono_fun fun _ _ => inf_le_inf_right _ inf_le_left) (join ..).le))

theorem join_inf : join ρ X ⊓ join ρ Y = join ρ fun π => X π ⊓ Y π := Between.ext <| by
  simp only [join, Between.val_inf, Fibre.sup_eq_mix, ← Maass.Partition.mix_inf]; congr! 2; split <;> simp

theorem rk_join (o : ∀ π, On Z.Sᶜ (X π).1) : rk (join ρ X) = ∑ π ∈ ρ.fits, rk (h.H π) * rk (X π) := by
  rw [Fibre.rk_eq, join, Z.fibre.rk_sup _ o, Layout.lower, Z.fibre.rk_sup _ (Z.fibre.on_rest · _)]
  simp [Between.rk_def, Z.layout.rest_le, mul_sub]

variable (g) in
def Off : Prop := ∀ π t, On Z.Sᶜ (g π t).1

theorem Off.isLaw (o : Off g) : IsLaw (fun t => join ρ (g · t)) (∑ π ∈ ρ.fits, (rk (h.H π)).toNNReal • (g π).law) := by
  have e (s) : (∑ π ∈ ρ.fits, (rk (h.H π)).toNNReal • (g π).law).real s = ∑ π ∈ ρ.fits, rk (h.H π) * (g π).law.real s := by
    rw [Measure.real, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]; simp [Measure.real]
  refine ⟨inferInstance, ?_, fun t => by simp [e, rk_join (o · t)],
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_finsetSum_measure.2 fun π _ => (g π).integrable_sq.smul_measure_nnreal)⟩
  simp only [e, law_univ]; exact (rk_join (X := fun _ => ⊤) (Z.fibre.on_word · _)).symm

def Off.flag (o : Off g) : Flag (Z.fibre.Member ρ) := ⟨_, fun _ _ l => join_mono fun π => (g π).antitone l, _, o.isLaw⟩

theorem Off.flag_apply (o : Off g) (t) : o.flag t = join ρ (g · t) := rfl

theorem Off.norm_sq (o : Off g) : ‖o.flag‖ ^ 2 = ∑ π ∈ ρ.fits, rk (h.H π) * ‖g π‖ ^ 2 := by
  rw [Flag.norm_sq, o.flag.law_eq o.isLaw.tail, integral_finsetSum_measure fun π _ => (g π).integrable_sq.smul_measure_nnreal]
  simp [Flag.norm_sq, NNReal.smul_def]

theorem Off.mean_eq (o : Off g) : o.flag.mean = ∑ π ∈ ρ.fits, rk (h.H π) * (g π).mean := by
  rw [Flag.mean, o.flag.law_eq o.isLaw.tail, integral_finsetSum_measure fun π _ => (g π).integrable.smul_measure_nnreal]
  simp [Flag.mean, NNReal.smul_def]

theorem Off.flag_const (o : Off g) {c : ℝ} (e : ∀ π ∈ ρ.fits, g π = const c) : o.flag = const c := Flag.ext fun t =>
  (join_congr (Y := fun _ => const c t) fun π m => by rw [e π m]).trans (by simp only [const_apply]; split; exacts [rfl, join_bot])

theorem Off.flag_add {f : ∀ π, Flag (Part Z π ρ.left)} (o : Off g) (o' : Off g') (k : Off f) (e : ∀ π, f π = g π + g' π) : o.flag + o'.flag = k.flag := by
  refine Flag.add_eq (fun a b => ?_) (by simp only [Off.mean_eq, e, mean_add, mul_add, sum_add_distrib, le_rfl])
  rw [flag_apply, flag_apply, flag_apply, join_inf]; exact join_mono fun π => by rw [e]; exact inf_le_add _ _ le_rfl

theorem Off.meanOn (o : Off g) (π) : o.flag.meanOn (Z.fibre.summands ρ π) = if π ∈ ρ.fits then rk (h.H π) * (g π).mean else 0 := by
  have e : Z.fibre.summands ρ π = join ρ fun σ => if σ = π then ⊤ else ⊥ := Between.ext <| by
    rw [← sup_singleton (f := Z.fibre.summands ρ), Fibre.val_sup_summands]
    simp only [join, Layout.lower, Fibre.sup_eq_mix]
    rw [← Maass.Partition.mix_sup]
    · congr! 2 with σ; by_cases m : σ ∈ ρ.fits <;> by_cases k : σ = π <;> simp_all [Z.layout.rest_le]
    all_goals intro σ; split <;> first | exact Class.bot _ | exact Z.fibre.apart (Z.fibre.on_word ..) | exact Z.fibre.apart (Z.fibre.on_rest ..)
  have k {X : ∀ π, Part Z π ρ.left} (o : ∀ π, On Z.Sᶜ (X π).1) :
      rk (join ρ X ⊓ Z.fibre.summands ρ π) = (if π ∈ ρ.fits then rk (h.H π) else 0) * rk (X π) := by
    rw [e, join_inf, rk_join fun σ => Class.inf _ (o σ) (by split; exacts [Z.fibre.on_word .., Class.inf _ (Z.fibre.on_rest ..) (Z.fibre.on_word ..)])]
    simp [apply_ite (X _ ⊓ ·), apply_ite rk]
  have t : rk (⊤ ⊓ Z.fibre.summands ρ π) = _ := k (X := fun _ => ⊤) (Z.fibre.on_word · _)
  rw [top_inf_eq] at t
  rw [(o.flag.integrates_meanOn _).unique ((g π).integrates_mean.mul (if π ∈ ρ.fits then rk (h.H π) else 0)) fun u => by
    rw [flag_apply, k (o · u), t, mul_sub, mul_ite, mul_zero], ite_mul, zero_mul]

theorem sum_fits (f : Equiv.Perm (Fin h.R) → Finset (Option Λ × Fin h.R) → ℝ) :
    ∑ ρ : Record (Option Λ) h.R, ∑ π ∈ ρ.fits, rk (h.H π) * f π ρ.left = ∑ π, rk (h.H π) * ∑ r, f π r := by
  rw [← sum_congr rfl fun ρ _ => Fintype.sum_ite_mem .., sum_comm]; simp only [Record.sum_fits, Record.of_left, mul_sum]

variable (ρ) in
theorem off_up {p : Equiv.Perm (Fin h.R) → Fin h.R} (y : ∀ π, CentredBoundedFlagNoise K Z π (p π)) : Off (ρ := ρ) fun π => (y π).up ρ.left := fun π _ => off_lift ((y π).on ..)

theorem sum_pair_le (τ : Equiv.Perm (Fin h.R) → Equiv.Perm (Fin h.R)) (y : ∀ i π, CentredBoundedFlagNoise K Z π (τ π i)) (rec : Z.fibre.Recorded η) (pos : 0 ≤ η) (k : 0 ≤ K) :
    ∑ i, ∑ ρ, pair (off_up ρ (y i)).flag (Z.fibre.F₁ ρ) ≤ K * η * √h.R * Nat.card ι := by
  obtain ⟨y, rfl⟩ : ∃ z : ∀ π i, CentredBoundedFlagNoise K Z π i, y = fun i π => z π (τ π i) :=
    ⟨fun π => Equiv.piCongrLeft _ (τ π) (y · π), by simp only [Equiv.piCongrLeft_apply_apply]⟩
  have o (l : List (Fin h.R)) (ρ) : Off (ρ := ρ) fun π => total (y π) ρ.left (l.map (τ π)) := fun π => off_total _
  have a (ρ l) : (l.map fun i => pair (off_up ρ fun π => y π (τ π i)).flag (Z.fibre.F₁ ρ)).sum ≤ pair (o l ρ).flag (Z.fibre.F₁ ρ) := by
    induction l with
    | nil => rw [(o [] ρ).flag_const (c := 0) fun _ _ => rfl]; simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, ← (off_up ρ fun π => y π (τ π i)).flag_add (o l ρ) (o (i :: l) ρ) fun _ => by rw [List.map_cons, total_cons]]
      exact (add_le_add le_rfl ih).trans (le_pair_add_left ..)
  have b := rec (fun ρ => (o (.finRange _) ρ).flag) 0 (fun ρ t => Z.fibre.free_sup _ fun π _ => o _ ρ π t) fun π => by
    simp only [Off.meanOn, Record.sum_fits, ← mul_sum]
    exact (mul_eq_zero_of_right _ (sum_mean_total (y π))).trans (by simp)
  have z : (parts Unit h.partition).label 0 = 0 := by simpa using (parts Unit h.partition).norm_label 0
  have v : ∑ ρ, ‖(o (.finRange _) ρ).flag‖ ^ 2 ≤ h.R * (Nat.card ι * K ^ 2) := by
    simp only [Off.norm_sq]; rw [sum_fits fun π r => ‖total (y π) r ((List.finRange _).map (τ π))‖ ^ 2]
    exact h.partition.mean_le fun π _ => by simpa using sum_norm_total (y π) ((List.nodup_finRange _).map (τ π).injective)
  rw [z, pair_zero_right, mul_zero, zero_add] at b
  refine sum_comm.le.trans ((sum_le_sum fun ρ _ => (Fin.sum_univ_def _).le.trans ((a ρ _).trans (Flag.pair_comm ..).le)).trans (b.trans ?_))
  grw [v, show (Nat.card ι : ℝ) * (h.R * (Nat.card ι * K ^ 2)) = h.R * (Nat.card ι * K) ^ 2 by ring, Real.sqrt_mul (by simp), Real.sqrt_sq (by positivity)]
  linarith

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
