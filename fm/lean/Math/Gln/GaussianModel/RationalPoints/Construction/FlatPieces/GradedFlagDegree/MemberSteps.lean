import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.Variance
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.ConstantFactors

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset Lin.Sub Recording GaussianFoundations.Flag MeasureTheory SlopeInstability
variable {L : Lin} [World L] {C g r : ℝ} {n : ℕ} {ι Λ α β : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] [Finite α] [Finite β] {h : HardFlag L C n}
  {Z : Links h ι Λ α β} {K : Class L} {T : Set Site} (δ : Degree K T) {p : Equiv.Perm (Fin h.R) → Fin h.R} {ρ : Record (Option Λ) h.R}

variable (Z p) in
structure Moves : Prop where
  sub (π) : T ⊆ place Z π (p π)
  H (π) : K (h.H π)
  link (ℓ i j) : K (Z.link ℓ i j)

namespace Moves
variable {δ} (m : Moves Z (K := K) (T := T) p)
include m

theorem off : Z.S ⊆ Tᶜ := Set.subset_compl_comm.1 ((m.sub 1).trans place_subset)

theorem step_join {M : ∀ π, Part Z π ρ.left} {u : ℝ}
    (s : ∀ π, δ.Step (Z.layout.rest π ρ.left ⊓ Z.fibre.H π) (Z.layout.word π ρ.left ⊓ Z.fibre.H π) u ((M π).1 ⊓ Z.fibre.H π)) :
    δ.Step (Z.fibre.lower ρ) (Z.fibre.upper ρ) u (join ρ M).1 := by
  refine ⟨Class.finsetSup _ fun π _ => (s π).mem, sup_mono_fun fun π _ => (s π).ge, (join ρ M).le, fun {X} x lo hi => ?_⟩
  have add (t : Finset _) : ∑ π ∈ t, (δ.d ((M π).1 ⊓ Z.fibre.H π) - u * rk ((M π).1 ⊓ Z.fibre.H π)) ≤
      δ.d (t.sup fun π => (M π).1 ⊓ Z.fibre.H π) - u * rk (t.sup fun π => (M π).1 ⊓ Z.fibre.H π) := by
    induction t using Finset.induction with
    | empty => simp [δ.super.bot]
    | insert π t k ih =>
      have := (δ.super.tilt u).super (s π).mem (δ.C.finsetSup (s := t) fun π _ => (s π).mem)
      rw [inf_assoc, Fibre.sup_inf_H, ite_eq_right k, inf_bot_eq, δ.super.bot, rk_bot] at this
      rw [sum_insert k, sup_insert]; linarith
  have below (π) {t : Finset _} (k : π ∉ t) : (X ⊔ t.sup Z.fibre.H) ⊓ Z.fibre.H π ≤ if π ∈ ρ.fits then Z.layout.word π ρ.left ⊓ Z.fibre.H π else ⊥ := by
    have := Z.fibre.sup_inf_H π (ρ.fits ∪ t) fun σ => if σ ∈ t then ⊤ else Z.layout.word σ ρ.left
    simp only [mem_union, k, or_false, ↓reduceIte] at this
    rw [← this, inf_comm, sup_union]
    exact inf_le_inf_left _ (sup_le_sup (hi.trans (sup_mono_fun fun σ _ => by split <;> simp)) (sup_mono_fun fun σ m => by simp [m]))
  refine le_trans ?_ ((Fintype.sum_ite_mem ..).le.trans (add ρ.fits))
  obtain ⟨o⟩ : Nonempty (LinearOrder (Equiv.Perm (Fin h.R))) := ⟨.lift' _ (Fintype.equivFin _).injective⟩
  refine (δ.grade (U := Z.fibre.H) (fun π => K.pow (m.H π)) (fun π => Class.pow _ (On.mono (Z.on_H π) m.off))
    (by simpa [Maass.Partition.mix, Links.layout] using h.partition.mix_top (ι := ι)) (by simp [← mul_sum, h.direct]) x u).trans (sum_le_sum fun π _ => ?_)
  have b := below π (t := {b | b < π}) (by simp)
  split_ifs at b ⊢ with k
  · have c (π) : δ.C (Z.fibre.H π) := Class.pow _ (δ.coef (m.H π) (On.mono (Z.on_H π) m.off))
    exact (s π).max (Class.inf _ (Class.sup _ x (Class.finsetSup _ fun σ _ => c σ)) (c π))
      (le_inf (le_sup_of_le_left ((Finset.sup_le_iff.1 lo) π k)) inf_le_right) b
  · rw [le_bot_iff.1 b, δ.super.bot]; simp

theorem step_lift {π} {l u : ℝ} {G : Flag (Local Z π (p π) (keptAt ρ.left (p π)))} (lev : Levels G l u)
    (s : ∀ t, δ.Step (lo Z π (p π) (keptAt ρ.left (p π))) (hi Z π (p π) (keptAt ρ.left (p π))) t (G t).1) (o : ∀ t, On (place Z π (p π)) (G t).1) (t) :
    δ.Step (Z.layout.rest π ρ.left ⊓ Z.fibre.H π) (Z.layout.word π ρ.left ⊓ Z.fibre.H π) t ((lift Z π ρ.left (p π) (G t)).1 ⊓ Z.fibre.H π) := by
  have q := co_on Z π ρ.left (p π)
  have k : K (Z.fibre.H π) := K.pow (m.H π)
  have on : On (place Z π (p π))ᶜ (Z.fibre.H π) := Class.pow _ (On.mono (Z.on_H π) (Set.subset_compl_comm.1 place_subset))
  have e {A B} (a : On (place Z π (p π)) A) (b : On (place Z π (p π)) B) : stairs (coLo Z π ρ.left (p π)) (coHi Z π ρ.left (p π)) A B ⊓ Z.fibre.H π =
      stairs (coLo Z π ρ.left (p π) ⊓ Z.fibre.H π) (coHi Z π ρ.left (p π) ⊓ Z.fibre.H π) A B :=
    (sup_inf_pow (On.indep_compl (Z.on_H π) (Class.inf _ (mem_coLo fun _ _ => Z.off ..) (Class.pow _ (On.mono b place_subset)))).symm
      (On.indep_compl (Z.on_H π) (Class.inf _ (mem_coHi fun _ _ => Z.off ..) (Class.pow _ (On.mono a place_subset)))).symm).trans
      (congrArg₂ _ (inf_right_comm ..) (inf_right_comm ..))
  rw [val_lift, rest_eq Z π _ (p π), word_eq Z π _ (p π), e (o t) (pair_on ..).2, e (pair_on ..).1 (pair_on ..).2, inf_right_comm]
  exact δ.step_stairs (m.sub π) (K.inf (mem_coLo fun _ _ => m.link ..) k) (K.inf (mem_coHi fun _ _ => m.link ..) k)
    ⟨Class.inf _ q.1 on, Class.inf _ q.2 on, inf_le_inf_right _ q.le⟩ (pair_on ..).le lev s o t

theorem exists_centredBoundedFlagNoise_member (c : T.Countable) (zero : δ.slope = 0) (b : ∀ π a, δ.Bounded (lo Z π (p π) a) (hi Z π (p π) a) r)
    (sum : ∀ π, ∑ a, (δ.d (hi Z π (p π) a) - δ.d (lo Z π (p π) a)) = 0) {A : Finset Λ} (small : |g| ≤ r)
    (slope : ∀ π, δ.d (hi Z π (p π) A) - δ.d (lo Z π (p π) A) = (rk (hi Z π (p π) A) - rk (lo Z π (p π) A)) * g)
    {κ : Record (Option Λ) h.R → Finset Λ} (e : ∀ ρ, ∀ π ∈ ρ.fits, keptAt ρ.left (p π) = κ ρ) :
    (∀ ρ X, K X → On Z.S X → δ.C (Z.fibre.gr ρ X).1) ∧ ∃ y : ∀ π, CentredBoundedFlagNoise (r + 1) Z π (p π), ∀ (o : ∀ ρ, Off (ρ := ρ) fun π => (y π).up ρ.left) X, K X → On Z.S X →
      0 ≤ ∑ ρ, ((o ρ).flag.meanOn (Z.fibre.gr ρ X) +
        if κ ρ = A then δ.d (Z.fibre.gr ρ X).1 - δ.d (Z.fibre.lower ρ) - g * rk (Z.fibre.gr ρ X) else 0) := by
  choose G lev s on using fun π a => δ.exists_steps (m.sub π) (pair_on Z π (p π) a) ((abs_nonneg g).trans small) (b π a) c
  have mean (π a) := δ.super.mean_eq (pair_on ..).le (lev π a) (s π a)
  let z (π) : CentredBoundedFlagNoise (r + 1) Z π (p π) := ⟨G π, on π, fun a => lawSupportedIn_Icc_iff.2 ⟨(lev π a).eq_top (by linarith), fun _ l => (lev π a).eq_bot l.le⟩, by simp only [mean, sum]⟩
  have w (ρ) : Off (ρ := ρ) fun π => (z π).up ρ.left := fun _ _ => off_lift (on ..)
  have step (ρ t) : δ.Step _ _ t ((w ρ).flag t).1 := m.step_join fun π => m.step_lift (lev π _) (s π _) (on π _) t
  have levels (ρ) : Levels (w ρ).flag (-r) (r + 1) := ⟨(lev 1 ∅).le, by simp only [Off.flag_apply, CentredBoundedFlagNoise.up, z, Flag.map_apply, (lev _ _).top, Map.top]; rfl,
    by simp only [Off.flag_apply, CentredBoundedFlagNoise.up, z, Flag.map_apply, (lev _ _).bot, Map.bot, join_bot]⟩
  have total : ∑ ρ, (δ.d (Z.fibre.upper ρ) - δ.d (Z.fibre.lower ρ)) = 0 := by
    simp only [← δ.super.mean_eq (Layout.lower_le_upper ..) (levels _) (step _), Off.mean_eq]
    rw [sum_fits fun π r => ((z π).up r).mean]; simp [CentredBoundedFlagNoise.sum_mean_up]
  have top (ρ) : δ.C (Z.fibre.upper ρ) := by simpa only [(levels ρ).top, Between.val_top] using (step ρ (-r)).mem
  have fin (ρ X) (k : K X) (x : On Z.S X) : δ.C (Z.fibre.gr ρ X).1 :=
    Class.inf _ (Class.sup _ (δ.coef k (On.mono x m.off)) (Class.finsetSup _ fun σ _ => top σ)) (top ρ)
  refine ⟨fin, fun π => ⟨fun a => if a = A then const g else G π a, fun a => ?_, fun a => ?_, (sum_congr rfl fun a _ => ?_).trans (sum π)⟩, fun o X k x => ?_⟩
  · have q := pair_on Z π (p π) a
    split; exacts [IsLat.const (P := fun X : Local Z π (p π) a => On _ X.1) ⟨Class.inf _ q.1 q.2, q.2, (On _).inf, (On _).sup⟩ g, on π a]
  · split; exacts [lawSupportedIn_comp _ _ measurableSet_Icc fun _ => by grind, (z π).bounded a]
  · split
    · subst a; simp [slope, Between.rk_def, (pair_on ..).le]
    · exact mean ..
  have fin (ρ) := fin ρ X k x
  have x := On.mono x m.off
  have grade := δ.super.grade top Z.fibre.sup_upper (δ.coef k x)
  rw [δ.d_coef k x, δ.d_coef K.top (Class.top _), zero, mul_zero, mul_zero, sub_zero] at grade
  refine (add_nonneg grade total.ge).trans (sum_add_distrib.ge.trans (sum_le_sum fun ρ _ => (sub_add_sub_cancel ..).le.trans ?_))
  split
  · rw [(o ρ).flag_const (c := g) fun π f => by simp [CentredBoundedFlagNoise.up, (e ρ π f).trans ‹_›], meanOn_const]
    exact (add_sub_cancel ..).ge
  · rw [show (o ρ).flag = (w ρ).flag from Flag.ext fun t => join_congr fun π f => by simp [CentredBoundedFlagNoise.up, z, (e ρ π f).trans_ne ‹_›], add_zero]
    exact δ.super.le_meanOn (Layout.lower_le_upper ..) (levels ρ) (step ρ) (fin ρ)

end Moves
end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
