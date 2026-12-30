import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Λ : Type}

variable (n K Λ) in
structure Source extends Forms n K, Jets n K Λ where
  metric : Λ → Fin 2 → Pt → ℝ
  gauss_metric : metric gauss = 0
  mean : Λ → Weight Pt
  [isMean : ∀ v, (mean v).IsMean]
  ae_le (v) : (mean v).ae ≤ large
  height_eq (v D) : ∀ᶠ y in (mean v).ae, toForms.weight y D + ∑ k, Divisor.deg D k * metric v k y = height v D
  value : (Pt → Bop K) → Λ → Bop K
  value_add {a b} : a ∈ toForms.ring → b ∈ toForms.ring → Off sites a → Off sites b → value (a + b) = value a + value b
  value_mul {a b} : a ∈ toForms.ring → b ∈ toForms.ring → Off sites a → Off sites b → value (a * b) = value a * value b
  value_const {c : Bop K} : c.On sitesᶜ → value (fun _ => c) = fun _ => c
  value_perm {a} {g : Equiv.Perm Site} : a ∈ toForms.ring → Off sites a → (∀ s ∈ sites, g s = s) → value (g • a) = g • value a
  lenIn_value {a} (v s t) : a ∈ toForms.ring → Off sites a → lenIn s t (value a v) = mean v fun y => lenIn s t (a y)
  rank_value {a} (v) : a ∈ toForms.ring → Off sites a → (value a v).rank = mean v fun y => (a y).rank
  len_jets {a} (v E s t) : a ∈ toForms.ring → Off sites a →
    len ((diag _ (Bop.val (value a v))).act (lat (jet v E E).range) ⊓ ball s) (ball t) = rk (proj E).range * lenIn s t (value a v)
  maximum {D a} {t : ℝ} (v) : a ∈ forms D → Off sites a → Deep (t - height v D) (value a v) →
    ∀ᶠ y in large, ‖a y‖ ≤ (ℓ : ℝ) ^ (toForms.weight y D + ∑ k, Divisor.deg D k * metric v k y - t)
  exists_act {D E a} : a ∈ forms (E - D) → Off sites a → ∃ A, toJets.Carries (value a) D E A

theorem Limit.deep_of_lenIn {x : Bop K} {t : ℝ} (h : ∀ s, lenIn s t x ≤ 0) : Deep t x := by
  obtain ⟨s, l⟩ := x.exists_deep
  exact Bop.len_eq_zero_iff.1 (le_antisymm (by simpa [lenIn, Bop.deep_iff.1 l, Bop.len] using h s) (Bop.len_nonneg ..))

namespace Source
attribute [instance] isMean
variable (Y : Source n K Λ) {D E : Divisor n} {a : Y.Pt → Bop K}

def act (D E : Divisor n) (a : Y.Pt → Bop K) : K.Map (Fin (Y.dim D)) (Fin (Y.dim E)) := Classical.epsilon (Y.Carries (Y.value a) D E)

theorem carries (h : a ∈ Y.forms (E - D)) (o : Off Y.sites a) : Y.Carries (Y.value a) D E (Y.act D E a) := Classical.epsilon_spec (Y.exists_act h o)

theorem act_eq {A} (h : Y.Carries (Y.value a) D E A) : Y.act D E a = A := (Classical.epsilon_spec ⟨_, h⟩).unique h

@[simp] theorem value_one : Y.value 1 = 1 := Y.value_const (c := 1) (by simp)
@[simp] theorem act_one (D) : Y.act D D 1 = Y.proj D := Y.act_eq (Y.value_one ▸ .one)

theorem deep_value {v t} (h : a ∈ Y.ring) (o : Off Y.sites a) (l : ∀ᶠ y in (Y.mean v).ae, Deep t (a y)) : Deep t (Y.value a v) :=
  Limit.deep_of_lenIn fun s => by
    rw [Y.lenIn_value v s t h o]
    exact (Weight.mono_ae (f := fun y => lenIn s t (a y)) (g := fun _ => 0) _
      (l.mono fun y l => (len_of_le (inf_le_of_left_le (Bop.deep_iff.1 l))).le)).trans (by simp)

abbrev frames : Frames n K where
  toForms := Y.toForms
  sites := Y.sites
  countable := Y.countable
  dim := Y.dim
  act := Y.act
  act_add h k o p := Y.act_eq (Y.value_add ⟨_, h⟩ ⟨_, k⟩ o p ▸ (Y.carries h o).add (Y.carries k p))
  act_mul h k o p := Y.act_eq (Y.value_mul ⟨_, h⟩ ⟨_, k⟩ o p ▸ (Y.carries h o).comp (Y.carries k p))
  act_const D _ o := Y.act_eq (by rw [Y.value_const o, act_one]; exact .const o)
  act_perm h o f := Y.act_eq (Y.value_perm ⟨_, h⟩ o f ▸ (Y.carries h o).perm f)
  act_le {D E a} h o := by
    have c := Y.carries h.mem o
    rw [← c.comp_proj, act_comp, Y.proj_act]
    refine (c.act_le (t := 0) (Y.deep_value ⟨_, h.mem⟩ o ?_)).trans (by simp [Y.gauss_lattice])
    filter_upwards [h.le.filter_mono (Y.ae_le _), Y.height_eq Y.gauss (E - D)] with y l e
    simp only [Y.gauss_metric, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at e
    simpa [Deep, e] using l
  unit := Y.unit
  unit_pos := Y.unit_pos
  rk_frame D := by rw [act_one, Y.rk_proj]

abbrev list (v : Λ) : Y.frames.List where
  metric := Y.metric v
  mean := Y.mean v
  full_le := Y.ae_le v
  height := Y.height v
  height_eq := Y.height_eq v
  value a := Y.value a v
  jet := Y.jet v

@[simp] theorem frame_eq (D) : Y.frames.frame D = (Y.proj D).range := congr(Lin.Map.range $(Y.act_one D))
@[simp] theorem lattice_eq (v D) : (Y.list v).lattice D = Y.lattice v D := by rw [Frames.List.lattice, frame_eq]; exact Y.into v le_rfl

abbrev vertex (v : Λ) : Y.frames.Vertex where
  toList := Y.list v
  value_add h k o p := congr($(Y.value_add ⟨_, h⟩ ⟨_, k⟩ o p) v)
  value_mul h k o p := congr($(Y.value_mul ⟨_, h⟩ ⟨_, k⟩ o p) v)
  value_const o := congr($(Y.value_const o) v)
  value_perm h o f := congr($(Y.value_perm ⟨_, h⟩ o f) v)
  lenIn_value s t h := Y.lenIn_value v s t ⟨_, h⟩
  rank_value h := Y.rank_value v ⟨_, h⟩
  len_jets E s t h o := (Y.len_jets v E s t ⟨_, h⟩ o).trans (by rw [frame_eq, Y.lenIn_value v s t ⟨_, h⟩ o]; rfl)
  on_jet := Y.on_jet v
  jet_act F h o := (Y.carries h o).jet v F
  bounded D := Y.lattice_eq v D ▸ Y.toJets.bounded v D
  onto l := by rw [lattice_eq]; exact Y.onto v l
  into l := by rw [lattice_eq, frame_eq]; exact Y.into v l
  range_le := Y.range_le v
  maximum {D a t} h l := by
    obtain ⟨g, o⟩ := Y.exists_off Y.countable h
    simpa [Frames.List.weight] using Y.maximum v (Y.perm_mem g h) o (Limit.deep_of_lenIn fun s => by
      simpa [Y.lenIn_value v _ _ ⟨_, Y.perm_mem g h⟩ o, Frames.List.length] using l s)

end Source
end SteinbergForms.Filling
