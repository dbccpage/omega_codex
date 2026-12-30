import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K K' K'' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor K''] [ValuedField K'']
  {ι κ : Type} [Finite ι] [Finite κ] {s θ : ℝ}

def polyball (t : ι → ℝ) : K.Mod ι := inter fun i => (ball (t i) : K.Mod Unit).comap (.pull fun _ => i)

theorem mem_polyball {t : ι → ℝ} {x} : x ∈ (polyball t : K.Mod ι) ↔ ∀ i, (fun _ => x i) ∈ (ball (t i) : K.Mod Unit) := by simp [polyball]

@[simp] theorem polyball_const (s : ℝ) : (polyball fun _ => s : K.Mod ι) = ball s := by ext; rw [mem_polyball, mem_ball_iff]

theorem polyball_anti {t u : ι → ℝ} (h : ∀ i, t i ≤ u i) : (polyball u : K.Mod ι) ≤ polyball t :=
  fun _ m => mem_polyball.2 fun i => ball_le_ball (h i) (mem_polyball.1 m i)

theorem polyball_elim (t : ι → ℝ) (u : κ → ℝ) : (polyball (Sum.elim t u) : K.Mod _) = (polyball t).prod (polyball u) := by ext; simp [mem_polyball]

theorem polyball_max (t u : ι → ℝ) : (polyball fun i => max (t i) (u i) : K.Mod ι) = polyball t ⊓ polyball u := by
  ext; simp only [mem_inf, mem_polyball, ← ball_inf_ball, forall_and]

@[simp] theorem twist_polyball (s) (t : ι → ℝ) : twist s (polyball t : K.Mod ι) = polyball (s + t ·) := by simp [polyball]
@[simp] theorem move_polyball (g) (t : ι → ℝ) : move g (polyball t : K.Mod ι) = polyball t := by simp [polyball]
@[simp] theorem span_polyball (t : ι → ℝ) : span (polyball t : K.Mod ι) = ⊤ := by ext; simp [polyball]

theorem eventually_polyball (t : ι → ℝ) : ∀ᶠ s in atTop, 0 < s ∧ ball s ≤ (polyball t : K.Mod ι) ∧ (polyball t : K.Mod ι) ≤ ball (-s) := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_ge_atTop |t i|] with s p h
  simp only [← polyball_const]; exact ⟨p, polyball_anti fun i => (abs_le.1 (h i)).2, polyball_anti fun i => (abs_le.1 (h i)).1⟩

@[fun_prop] theorem continuous_polyball : Continuous (polyball : (ι → ℝ) → K.Mod ι) := continuous_mod_inter fun _ => by unfold ball; fun_prop

section
variable {Z : K.Mod ι} (p : 0 < s) (z : ball s ≤ Z)
include p z

theorem continuous_len_lat : Continuous fun X : K.Sub ι => len (lat X) Z := by
  have w : (ball 0 : K.Mod ι) ≲ Z := ⟨s, by simpa⟩
  refine (LipschitzWith.of_le_add_mul' s fun X Y => ?_).continuous
  have h := len_le_mul_excess (Y := lat X) (Z := lat Y ⊔ Z) (A := Y) p.le (le_sup_of_le_right (twist_lat s X ▸ inf_le_of_right_le z))
    (le_sup_of_le_left (lat_inf_sub X Y ▸ lat_mono inf_le_right))
  rw [span_lat] at h
  grw [len_mono_left (le_sup_left (b := lat Y)) Z, len_sup_eq .., h, excess_le_dist₂, add_comm]

theorem tendsto_len_saturate (M : K.Mod ι) : Tendsto (fun n => len (twist (-n) M ⊓ ball 0) Z) atTop (𝓝 (len (lat (span M)) Z)) := by
  have w : (ball 0 : K.Mod ι) ≲ Z := ⟨s, by simpa⟩
  have l (n) : twist (-n) M ⊓ ball 0 ≤ lat (span M) := inf_le_inf_right _ (twist_le_sub.2 (le_sub_span M))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => len (lat (span M)) Z + s * (rk (lead n M) - rk (span M)))
    (by simpa using (((tendsto_lead_atTop M).sub_const (rk (span M))).const_mul s).const_add (len (lat (span M)) Z)) tendsto_const_nhds
    (fun n => ?_) fun n => len_mono_left (l n) Z
  have h := mul_rk_fib_le (twist (-n) M ⊓ ball 0) p.le
  rw [fib_inf_ball, ← lead] at h
  linarith [len_eq_of_le_left (l n) Z, len_eq_of_le_left (l n) (ball s), len_lat_ball (span M) p.le,
    len_mono_right (lat (span M)) (sup_le_sup_left z (twist (-n) M ⊓ ball 0))]

theorem tendsto_len_ker (X : K.Sub ι) (g : Mat ι κ) :
    Tendsto (fun n => len (lat X ⊓ (ball n).comap g) Z) atTop (𝓝 (len (lat (X ⊓ Lin.Sub.ker g)) Z)) := by
  have w : (ball 0 : K.Mod ι) ≲ Z := ⟨s, by simpa⟩
  have v : (lat X).map g ≲ (lat X ⊓ Z).map g := by within
  refine (zero_add (len _ Z) ▸ (tendsto_len_inf_ball _ _ v).add_const _).congr fun n => ?_
  have k : Lin.Sub.ker g ≤ (ball n : K.Mod κ).comap g := Lin.Sub.comap_mono g bot_le
  have h := len_exact g (inf_le_left (a := lat X ⊓ (ball n).comap g) (b := Z)) (by within)
  have e (M : K.Mod ι) : (M ⊓ (ball n).comap g).map g = M.map g ⊓ ball n := by ext; simp; grind
  rw [len_inf, inf_right_comm _ _ Z, e, e, inf_assoc, inf_assoc (_ ⊓ Z), inf_eq_right.2 k, inf_right_comm, len_inf, lat_inf_ker, len_inf_of_le inf_le_right] at h
  linarith

end

def SameCongruences (Z : K.Mod ι) (Z' : K'.Mod ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat ι κ) (t : κ → ℝ), (polyball t).comap f = Z ∧ (polyball t).comap f = Z'

namespace SameCongruences
variable {Y Z : K.Mod ι} {Y' Z' : K'.Mod ι}

protected theorem polyball (t : ι → ℝ) : SameCongruences (polyball t : K.Mod ι) (polyball t : K'.Mod ι) := ⟨ι, ‹_›, 1, t, by simp, by simp⟩

protected theorem ball (s : ℝ) : SameCongruences (ball s : K.Mod ι) (ball s : K'.Mod ι) := ⟨ι, ‹_›, 1, fun _ => s, by simp, by simp⟩

protected theorem inf : SameCongruences Y Y' → SameCongruences Z Z' → SameCongruences (Y ⊓ Z) (Y' ⊓ Z') := by
  rintro ⟨_, _, f, t, rfl, rfl⟩ ⟨_, _, g, u, rfl, rfl⟩
  refine ⟨_, inferInstance, f.pair g, Sum.elim t u, ?_, ?_⟩ <;> ext <;> simp [mem_polyball]

protected theorem comap (g : Mat κ ι) : SameCongruences Z Z' → SameCongruences (Z.comap g) (Z'.comap g) := by
  rintro ⟨_, _, f, t, rfl, rfl⟩; refine ⟨_, ‹_›, f.comp g, t, ?_, ?_⟩ <;> ext <;> simp

protected theorem twist (s : ℝ) : SameCongruences Z Z' → SameCongruences (twist s Z) (twist s Z') := by
  rintro ⟨_, _, f, t, rfl, rfl⟩; exact ⟨_, ‹_›, f, (s + t ·), by simp, by simp⟩

protected theorem symm : SameCongruences Z Z' → SameCongruences Z' Z := fun ⟨_, _, f, t, e⟩ => ⟨_, ‹_›, f, t, e.symm⟩

theorem exists_le : SameCongruences Z Z' → ∃ s > 0, ball s ≤ Z := fun ⟨_, _, f, t, e, _⟩ =>
  (eventually_polyball t).exists.imp fun s h => ⟨h.1, e ▸ (ball_le_comap f s).trans (Lin.Sub.comap_mono f h.2.1)⟩

theorem ball_within (h : SameCongruences Z Z') : ball 0 ≲ Z := h.exists_le.imp fun _ h => by simpa using h.2

end SameCongruences

def SameLengthsAtAllDepths (X : K.Sub ι) (X' : K'.Sub ι) : Prop := ∀ ⦃Z Z'⦄, SameCongruences Z Z' → len (lat X') Z' = len (lat X) Z

namespace SameLengthsAtAllDepths
variable {X : K.Sub ι} {X' : K'.Sub ι} {X'' : K''.Sub ι} {Y Z : K.Mod ι} {Y' Z' : K'.Mod ι}

protected theorem refl (X : K.Sub ι) : SameLengthsAtAllDepths X X := by rintro _ _ ⟨_, _, f, t, rfl, rfl⟩; rfl

theorem isClosed : IsClosed {X : K.Sub ι × K'.Sub ι | SameLengthsAtAllDepths X.1 X.2} := by
  simp only [SameLengthsAtAllDepths, Set.ofPred_forall]
  refine isClosed_iInter fun Z => isClosed_iInter fun Z' => isClosed_iInter fun z => ?_
  obtain ⟨⟨s, p, l⟩, s', p', l'⟩ := And.intro z.exists_le z.symm.exists_le
  exact isClosed_eq (continuous_len_lat p' l').snd' (continuous_len_lat p l).fst'

variable (h : SameLengthsAtAllDepths X X') (f : Mat ι κ)
include h

protected theorem symm : SameLengthsAtAllDepths X' X := fun _ _ z => (h z.symm).symm

protected theorem trans (k : SameLengthsAtAllDepths X' X'') : SameLengthsAtAllDepths X X'' := by
  rintro _ _ ⟨_, _, f, t, rfl, rfl⟩; exact (k (.comap f (.polyball t))).trans (h (.comap f (.polyball t)))

theorem len_inf (y : SameCongruences Y Y') (z : SameCongruences Z Z') : len (lat X' ⊓ Y') Z' = len (lat X ⊓ Y) Z := by
  linarith [h y, h (y.inf z), len_inf_eq (lat X) Y Z ((lat_le_ball X).trans_within (y.inf z).ball_within),
    len_inf_eq (lat X') Y' Z' ((lat_le_ball X').trans_within (y.inf z).symm.ball_within)]

theorem test_eq (θ : ℝ) : test θ f X' = test θ f X := by rw [test, test, len_map .., len_map .., h (.comap f (.ball θ))]

theorem rk_map : rk (X'.map f) = rk (X.map f) := tendsto_nhds_unique ((tendsto_test_atTop f X').congr (h.test_eq f)) (tendsto_test_atTop f X)

theorem inf_ker : SameLengthsAtAllDepths (X ⊓ Lin.Sub.ker f) (X' ⊓ Lin.Sub.ker f) := fun _ _ z =>
  have ⟨_, p, l⟩ := z.exists_le; have ⟨_, p', l'⟩ := z.symm.exists_le
  tendsto_nhds_unique ((tendsto_len_ker p' l' X' f).congr fun n => h.len_inf (.comap f (.ball n)) z) (tendsto_len_ker p l X f)

protected theorem map : SameLengthsAtAllDepths (X.map f) (X'.map f) := fun Z Z' z => by
  obtain ⟨⟨s, p, l⟩, s', p', l'⟩ := And.intro z.exists_le z.symm.exists_le
  have e {K : Lin} [Tensor K] [ValuedField K] (X : K.Sub ι) {Z} (w : ball 0 ≲ Z) (n) :
      len (twist (-n) ((lat X).map f) ⊓ ball 0) Z = len (lat X ⊓ (ball n).comap f) ((twist n Z).comap f) := by
    rw [← len_map .., ← len_twist n ..]; congr 1
    rw [Hom.map_inf, twist_twist, twist_ball, add_neg_cancel, twist_zero, add_zero]; ext; simp; grind
  simpa using tendsto_nhds_unique ((tendsto_len_saturate p' l' ((lat X').map f)).congr fun n => by
    rw [e X' z.symm.ball_within, h.len_inf (.comap f (.ball n)) ((z.twist n).comap f), ← e X z.ball_within]) (tendsto_len_saturate p l ((lat X).map f))

end SameLengthsAtAllDepths
end RankTwoForms.ValuedField
