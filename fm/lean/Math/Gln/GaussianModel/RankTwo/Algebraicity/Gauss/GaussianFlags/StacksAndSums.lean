import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Flags
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums
import Gln.GaussianModel.MaassForms.RemoteFields.DivisorConstruction.Interpolation.Flags
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Degrees.StackLimits

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Flag Maass Filter Topology Set MeasureTheory
open GaussianFoundations.Nullstellensatz (Spins RankOneConstantFlag img)
open Maass.Remote.DivisorConstruction.Interpolate (flagLim)
open Maass.Legs.ReciprocityClassField.Degrees (digit measurableSet_digit)

variable {k : Lin} [Tensor k] [Complete k] {u : Label k ℝ} {P : Spins} {z : ℕ → RankOneConstantFlag k} {w : RankOneConstantFlag (Fun k)} {y : ℕ → k.Sub Unit} {a b : ℝ}

theorem dist_digits {A : ℝ → k.Sub Unit} {X} (v : u.IsUniform) (h : u.HasIntegral A X) (m : Antitone A) {n : ℕ} (p : 0 < n) :
    dist X ((u.partition _ (measurableSet_digit n)).mix fun a => A (a / n)) ≤ 2 / n := by
  have q : (0 : ℝ) < n := by positivity
  refine (v.dist_le_of_shift' (ε := 1 / n) h (u.hasIntegral_mix _ _ fun _ => h.off _) m
    (fun s t l => m (by simp only [digit, Fin.clamp]; gcongr)) (by positivity) fun t a b => ⟨m ?_, m ?_⟩).trans (by simp [div_eq_mul_inv])
  · simp only [digit, Fin.clamp, div_le_iff₀ q]
    grw [min_le_left, Nat.floor_le (by positivity)]; gcongr; simp
  · have := Nat.lt_floor_add_one ((t + 1 / n) * n); have : 0 < 1 / (n : ℝ) := by positivity
    simp only [digit, Fin.clamp, Nat.cast_min, le_div_iff₀ q, le_min_iff]
    constructor <;> nlinarith [one_div_mul_cancel q.ne']

theorem hasIntegral_ultralimit {A : ℕ → ℝ → k.Sub Unit} (v : u.IsUniform) (h : ∀ i, u.HasIntegral (A i) (y i)) (m : ∀ i, Antitone (A i))
    (o : ∀ t, (u.image (Fun.const k).toEmb).Off (ulim _ (A · t))) :
    (u.image (Fun.const k).toEmb).HasIntegral (fun t => ulim _ (A · t)) (ulim _ y) := by
  have anti : Antitone fun t => ulim (hyperfilter ℕ) (A · t) := fun _ _ l => ultralimit_mono₄ (.of_forall fun i => m i l)
  have g := Label.hasIntegral_of_antitone anti o
  refine ⟨g.1, dist_le_zero.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)) ((eventually_gt_atTop 0).mono fun n p => ?_))⟩
  have a := dist_digits (v.image _) g anti p
  have b := dist_ultralimit_le (𝒰 := hyperfilter ℕ) (.of_forall fun i => dist_digits v (h i) (m i) p)
  refine (dist_triangle_right _ _ _).trans ((add_le_add a (le_of_eq_of_le (congrArg _ ?_) b)).trans (le_of_eq (by ring)))
  simp only [Partition.mix, ultralimit_finsetSup, ultralimit_inf, ultralimit_pow, ulim_const_eq_ultrapowerDiagonal]; rfl

def Stacks (z : ℕ → RankOneConstantFlag k) (a b : ℝ) (y : ℕ → k.Sub Unit) : Prop :=
  ∃ (u : Label k ℝ) (S : Set Site), u.IsUniform ∧ u.In (On S) ∧ (∀ n t, On Sᶜ (z n t)) ∧ ∀ n, u.HasIntegral (fun t => z n (a + (b - a) * t)) (y n)

theorem exists_on_flags (z : ℕ → RankOneConstantFlag k) : ∃ S : Set Site, S.Countable ∧ ∀ n t, On S (z n t) := by
  choose S c o using fun n => Maass.Gauss.exists_sites (z n)
  exact ⟨_, countable_iUnion c, fun n t => On.mono (o n t) (subset_iUnion ..)⟩

theorem exists_stacks [IsRich k] (z : ℕ → RankOneConstantFlag k) (l : a ≤ b) : ∃ y, Stacks z a b y := by
  obtain ⟨S, c, o⟩ := exists_on_flags z
  obtain ⟨u, T, v, -, -, d, i⟩ := (rich_top (Ω := k)).packings.exists_isUniform c
  have o n t := On.mono (o n t) d.subset_compl_right
  exact ⟨_, u, T, v, i, o, fun n => u.hasIntegral_of_antitone (Maass.Gauss.antitone_window _ l) fun _ => i.off (o ..)⟩

theorem stacks_ind [IsRich k] (y : ℕ → k.Sub Unit) : Stacks (fun n => ind (y n)) 0 1 y := by
  obtain ⟨y', u, S, v, i, o, h⟩ := exists_stacks (fun n => ind (y n)) zero_le_one
  refine ⟨u, S, v, i, o, fun n => ⟨(h n).1, (h n).2.trans (v.eq (h n) (u.hasIntegral_on i (by simpa [ind_apply, one_pos.not_ge] using o n 1)) fun t m => ?_)⟩⟩
  simp [ind_apply, m.1, m.2.le]

structure HasValues (w : RankOneConstantFlag (Fun k)) (z : ℕ → RankOneConstantFlag k) : Prop where
  unif : UnifSq (hyperfilter ℕ) z
  near : Near w fun t => ulim _ (z · t)

theorem exists_hasValues (h : UnifSq (hyperfilter ℕ) z) : ∃ w, HasValues w z := ⟨_, h, near_reg ((flagLim k _).tame (fun _ => rfl) h)⟩

theorem isCopySum {x : RankOneConstantFlag k} (o : ∀ t, On (P.sites {0}) (x t)) : ∀ d, IsCopySum x d (copySum P x d)
  | 0 => .zero
  | d + 1 => (isCopySum o d).succ _ _ (DeFinettiTheory.on_copySum o d) fun t => On.mono (P.on_copy (o t) d) (P.sites_subset_compl (by simp))

namespace HasValues
variable (h : HasValues w z)
include h

theorem tends : (flagLim k _).Tends z w := ⟨_, fun _ => rfl, h.near⟩

theorem «on» {S} (o : ∀ n t, On S (z n t)) : ∀ t, On S (w t) := h.near.isIn (P := fun X => On S X) (On.closed S Unit) fun t => on_ultralimit (.of_forall (o · t))

theorem lawSupportedIn_of_forall (s : ∀ n, (z n).LawSupportedIn (Icc 0 1)) : w.LawSupportedIn (Icc 0 1) := by
  simp only [lawSupportedIn_Icc_iff, forall_and] at s ⊢
  refine ⟨by simpa [s.1] using h.near.le 0, fun t l => ?_⟩
  obtain ⟨r, l, l'⟩ := exists_between l
  simpa [s.2 _ r l] using (h.near l').1

protected theorem copySum (d) : HasValues (copySum P w d) fun n => copySum P (z n) d := by
  induction d with
  | zero =>
    refine ⟨Remote.DivisorConstruction.Interpolate.unifSq _ fun _ => by simp +contextual [copySum, lawSupportedIn_Icc_iff, Flag.zero_apply, one_pos.trans], fun s t l => ?_⟩
    have e (t) : ulim (hyperfilter ℕ) (fun _ => (0 : RankOneConstantFlag k) t) = (0 : RankOneConstantFlag (Fun k)) t := by simp only [Flag.zero_apply]; split <;> simp
    simpa only [copySum, e, and_self] using Flag.antitone _ l.le
  | succ d g =>
    have c : HasValues (img (P.copy d) w) fun n => img (P.copy d) (z n) :=
      ⟨by simpa [UnifSq, sqTail] using h.unif, fun s t l => by simpa using h.near l⟩
    obtain ⟨v, e⟩ := exists_hasValues (g.unif.add c.unif)
    rwa [g.tends.add c.tends g.unif c.unif e.tends (.of_forall fun _ => rfl)] at e

theorem isStack (s : Stacks z a b y) (l : a < b) : IsStack (Fun.const k).range w a b (ulim _ y) := by
  obtain ⟨u, S, v, i, o, s⟩ := s
  have j : (u.image (Fun.const k).toEmb).In (On S) := fun V => (Fun.const k).on (i V)
  have f := hasIntegral_ultralimit v s (fun _ => Maass.Gauss.antitone_window _ l.le) fun _ => j.off (on_ultralimit (.of_forall fun _ => o ..))
  have m := Maass.Gauss.antitone_window w l.le
  have g := Label.hasIntegral_of_antitone m fun _ => j.off (h.on o _)
  refine ⟨_, v.image (Fun.const k).toEmb, fun V => ⟨u V, trivial, rfl⟩, g.1, (g.eq_iff f).2 ?_⟩
  rw [v.image]
  exact ae_restrict_of_ae (Near.ae (fun s t r => h.near (by gcongr)) m)

end HasValues
end RankTwoForms.Algebraicity₂.Gauss
