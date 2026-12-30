import Gln.GaussianModel.RankTwo.Foundations.Mean
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace RankTwoForms
open Filter Topology

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible show RankTwoForms.Bdd _); first | assumption | fun_prop))

variable {P Q α : Type*} {f g : P → ℝ} {s t : Set P} {a b c ε : ℝ}

namespace Bdd

theorem exists_pos (h : Bdd f) : ∃ C > 0, ∀ z, |f z| ≤ C := let ⟨C, h⟩ := h; ⟨Max.max C 1, by positivity, fun z => le_max_of_le_left (h z)⟩
theorem of_le (p : ∀ z, 0 ≤ f z) (le : ∀ z, f z ≤ g z) (h : Bdd g := by fun_prop) : Bdd f :=
  let ⟨_, h⟩ := h; of_mem fun z => ⟨p z, (le z).trans (le_of_abs_le (h z))⟩
theorem of_abs_le (le : ∀ z, |f z| ≤ g z) (h : Bdd g := by fun_prop) : Bdd f := h.imp fun _ h z => (le z).trans (le_of_abs_le (h z))

@[fun_prop] theorem exp (h : Bdd f) : Bdd fun z => Real.exp (f z) := h.map Real.continuous_exp
@[fun_prop] theorem posPart (h : Bdd f) : Bdd fun z => (f z)⁺ := h.max (const 0)

@[fun_prop] theorem prod (s : Finset α) {f : α → P → ℝ} (h : ∀ a, Bdd (f a)) : Bdd fun z => ∏ a ∈ s, f a z := by
  simpa only [← Finset.prod_fn] using Finset.prod_induction (s := s) f Bdd (fun _ _ => mul) (const 1) fun a _ => h a

end Bdd

namespace Weight
variable (w : Weight P)

@[ext] theorem ext {w v : Weight P} (h : ∀ f, w f = v f) : w = v := DFunLike.ext _ _ h

protected theorem congr (h : ∀ z, f z = g z) : w f = w g := congrArg w (funext h)

@[gcongr] theorem mono' (b : Bdd f) (b' : Bdd g) (h : ∀ z, f z ≤ g z) : w f ≤ w g := w.mono h b b'

theorem le_mass_mul (h : ∀ z, f z ≤ c) (b : Bdd f := by fun_prop) : w f ≤ w.mass * c := by simpa using w.mono h
theorem mass_mul_le (h : ∀ z, c ≤ f z) (b : Bdd f := by fun_prop) : w.mass * c ≤ w f := by simpa using w.mono h
theorem abs_le_mass_mul (h : ∀ z, |f z| ≤ c) : |w f| ≤ w.mass * c := have b : Bdd f := ⟨c, h⟩; (w.abs_le b).trans (w.le_mass_mul h b.abs)
theorem le_const [w.IsMean] (h : ∀ z, f z ≤ c) (b : Bdd f := by fun_prop) : w f ≤ c := by simpa using w.mono h
theorem const_le [w.IsMean] (h : ∀ z, c ≤ f z) (b : Bdd f := by fun_prop) : c ≤ w f := by simpa using w.mono h
theorem abs_le_const [w.IsMean] (h : ∀ z, |f z| ≤ c) : |w f| ≤ c := by simpa using w.abs_le_mass_mul h
theorem abs_sub_le_const [w.IsMean] (h : ∀ z, |f z - g z| ≤ c) : |w f - w g| ≤ c := by simpa using w.abs_le_const h

theorem mem_Icc [w.IsMean] (h : ∀ z, f z ∈ Set.Icc a b) : w f ∈ Set.Icc a b := ⟨w.const_le (h · |>.1) (.of_mem h), w.le_const (h · |>.2) (.of_mem h)⟩

theorem abs_sub_le (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : |w f - w g| ≤ w fun z => |f z - g z| := by
  simpa using w.abs_le (b.sub b')

theorem indicator_const (s : Set P) (c : ℝ) : w (s.indicator fun _ => c) = w.prob s * c := by
  rw [← restrict_apply, const, mass_restrict]

theorem ite_const (p : P → Prop) [DecidablePred p] (c : ℝ) : (w fun z => if p z then c else 0) = w.prob {z | p z} * c :=
  (w.congr fun z => by simp [Set.indicator_apply]).trans (w.indicator_const _ c)

@[simp] theorem prob_nonneg (s : Set P) : 0 ≤ w.prob s := w.mass_restrict s ▸ mass_nonneg _
@[simp] theorem prob_empty : w.prob ∅ = 0 := by simp [prob]
@[simp] theorem prob_univ : w.prob .univ = w.mass := by simp [prob]

theorem prob_union_add_inter (s t : Set P) : w.prob (s ∪ t) + w.prob (s ∩ t) = w.prob s + w.prob t := by
  simp only [prob, ← map_add, Set.indicator_union_add_inter_apply]

theorem prob_union (h : Disjoint s t) : w.prob (s ∪ t) = w.prob s + w.prob t := by simpa [h.inter_eq] using w.prob_union_add_inter s t
theorem prob_union_le (s t : Set P) : w.prob (s ∪ t) ≤ w.prob s + w.prob t := by simp [← w.prob_union_add_inter s t]
theorem prob_compl (s : Set P) : w.prob sᶜ = w.mass - w.prob s := eq_sub_of_add_eq (by simp [← w.prob_union disjoint_compl_left])
theorem prob_not (p : P → Prop) : w.prob {z | ¬p z} = w.mass - w.prob {z | p z} := w.prob_compl {z | p z}

theorem prob_inter_add_diff (s t : Set P) : w.prob (s ∩ t) + w.prob (s \ t) = w.prob s := by
  rw [← w.prob_union (Set.disjoint_left.2 fun _ a b => b.2 a.2)]; simp

@[gcongr] theorem prob_mono (h : s ⊆ t) : w.prob s ≤ w.prob t := by simp [← w.prob_inter_add_diff t s, Set.inter_eq_right.2 h]

@[simp] theorem prob_le_mass (s : Set P) : w.prob s ≤ w.mass := w.prob_univ ▸ w.prob_mono s.subset_univ
@[simp] theorem prob_le_one [w.IsMean] (s : Set P) : w.prob s ≤ 1 := (w.prob_le_mass s).trans_eq IsMean.mass_eq

theorem le_prob_inter (s t : Set P) : w.prob s - w.prob tᶜ ≤ w.prob (s ∩ t) := by
  linarith [w.prob_inter_add_diff s t, w.prob_mono (s := s \ t) (t := tᶜ) fun _ => And.right]

theorem prob_biUnion_le (u : Finset α) (s : α → Set P) : w.prob (⋃ k ∈ u, s k) ≤ ∑ k ∈ u, w.prob (s k) :=
  u.apply_union_le_sum w.prob_empty (w.prob_union_le _ _)

theorem prob_exists_le [Fintype α] (p : α → P → Prop) : w.prob {z | ∃ k, p k z} ≤ ∑ k, w.prob {z | p k z} :=
  (w.prob_mono fun z => by simp).trans (w.prob_biUnion_le .univ _)

@[simp] theorem mass_map (e : P → Q) : (w.map e).mass = w.mass := rfl
@[simp] theorem prob_map (e : P → Q) (s : Set Q) : (w.map e).prob s = w.prob (e ⁻¹' s) := rfl
@[simp] theorem mass_times (p b) : (w.times g p b).mass = w g := w.congr fun _ => mul_one _
@[simp] theorem prob_restrict (s t : Set P) : (w.restrict s).prob t = w.prob (s ∩ t) := by simp only [prob, restrict_apply, Set.indicator_indicator]

instance [h : w.IsMean] (e : P → Q) : (w.map e).IsMean := ⟨h.1⟩

theorem le_add_prob (s : Set P) (off : ∀ z ∉ s, f z ≤ g z) (on : ∀ z ∈ s, f z ≤ g z + c) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) :
    w f ≤ w g + w.prob s * c := by
  rw [← indicator_const, ← map_add]
  exact w.mono fun z => by by_cases h : z ∈ s <;> simp [*]

theorem markov (p : ∀ z, 0 ≤ f z) (h : ∀ z ∈ s, c ≤ f z) (b : Bdd f := by fun_prop) : w.prob s * c ≤ w f := by
  simpa using w.le_add_prob s (c := -c) (fun z _ => p z) (by simpa)

theorem prob_ge_le (p : ∀ z, 0 ≤ f z) (pos : 0 < c) (b : Bdd f := by fun_prop) : w.prob {z | c ≤ f z} ≤ w f / c :=
  (le_div_iff₀ pos).2 (w.markov p fun _ => id)

theorem prob_gt_le (p : ∀ z, 0 ≤ f z) (pos : 0 < c) (b : Bdd f := by fun_prop) : w.prob {z | c < f z} ≤ w f / c :=
  (le_div_iff₀ pos).2 (w.markov p fun _ => le_of_lt (α := ℝ))

def ae : Filter P := comk (w.prob · ≤ 0) (by simp) (fun _ h _ le => (w.prob_mono le).trans h) fun s a t b => (w.prob_union_le s t).trans (add_nonpos a b)

theorem ae_iff {p : P → Prop} : (∀ᶠ z in w.ae, p z) ↔ w.prob {z | ¬p z} = 0 := (w.prob_nonneg _).ge_iff_eq'
theorem ae_iff_prob {p : P → Prop} : (∀ᶠ z in w.ae, p z) ↔ w.prob {z | p z} = w.mass := by rw [ae_iff, prob_not, sub_eq_zero, eq_comm]
theorem frequently_iff {p : P → Prop} : (∃ᶠ z in w.ae, p z) ↔ 0 < w.prob {z | p z} := by simp only [Filter.Frequently, ae_iff, not_not, (w.prob_nonneg _).lt_iff_ne']

instance [w.IsMean] : w.ae.NeBot := (frequently_true_iff_neBot _).1 (w.frequently_iff.2 (by simp))

theorem nonempty [w.IsMean] : Nonempty P := nonempty_of_neBot w.ae

@[simp] theorem ae_map (e : P → Q) : (w.map e).ae = w.ae.map e := rfl

theorem ae_restrict_iff {p : P → Prop} : (∀ᶠ z in (w.restrict s).ae, p z) ↔ ∀ᶠ z in w.ae, z ∈ s → p z := by
  simp only [ae_iff, prob_restrict, Classical.not_imp]; rfl

theorem mono_ae (h : ∀ᶠ z in w.ae, f z ≤ g z) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : w f ≤ w g := by
  obtain ⟨C, k⟩ := b.sub b'
  simpa only [w.ae_iff.1 h, zero_mul, add_zero] using
    w.le_add_prob {z | ¬f z ≤ g z} (fun _ => not_not.1) (fun z _ => sub_le_iff_le_add'.1 (le_of_abs_le (k z))) b b'

theorem congr_ae (h : ∀ᶠ z in w.ae, f z = g z) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : w f = w g :=
  (w.mono_ae (h.mono fun _ => Eq.le)).antisymm (w.mono_ae (h.mono fun _ => Eq.ge))

theorem prob_mono_ae (h : ∀ᶠ z in w.ae, z ∈ s → z ∈ t) : w.prob s ≤ w.prob t := by
  rw [← mass_restrict, ← (ae_iff_prob _).1 (w.ae_restrict_iff.2 h), prob_restrict]; exact w.prob_mono fun _ => And.right

theorem restrict_mono (h : ∀ z ∈ s, f z ≤ g z) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : w.restrict s f ≤ w.restrict s g :=
  mono_ae _ (w.ae_restrict_iff.2 (.of_forall h))

theorem restrict_congr (h : ∀ z ∈ s, f z = g z) : w.restrict s f = w.restrict s g := by simp only [restrict_apply, Set.indicator_congr h]

theorem le_of_forall_pos (h : ∀ ε > 0, ∀ᶠ z in w.ae, f z ≤ g z + ε) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : w f ≤ w g := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt e w.mass
  exact (w.mono_ae (h δ d)).trans (by simpa using lt.le)

theorem eq_of_tendsto (h : Tendsto f w.ae (𝓝 a)) (b : Bdd f := by fun_prop) : w f = w.mass * a := by
  rw [← const]
  exact (w.le_of_forall_pos fun _ e => h.eventually_le_const (lt_add_of_pos_right _ e)).antisymm
    (w.le_of_forall_pos fun ε e => (h.add_const ε).eventually_const_le (lt_add_of_pos_right _ e))

theorem eq_zero_iff (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : w f = 0 ↔ ∀ ε > 0, ∀ᶠ z in w.ae, f z ≤ ε :=
  ⟨fun h ε e => w.ae_iff.2 (le_antisymm (by simpa [h] using w.prob_gt_le p e) (by simp)),
    fun h => le_antisymm (by simpa using w.le_of_forall_pos (f := f) (g := fun _ => 0) (by simpa)) (w.nonneg p)⟩

theorem frequently_lt (h : w f < w g) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : ∃ᶠ z in w.ae, f z < g z :=
  fun k => h.not_ge (w.mono_ae (k.mono fun _ => not_lt.1))

variable [w.IsMean]

theorem frequently_lt_const (h : w f < c) (b : Bdd f := by fun_prop) : ∃ᶠ z in w.ae, f z < c := w.frequently_lt (by simpa)
theorem frequently_const_lt (h : c < w f) (b : Bdd f := by fun_prop) : ∃ᶠ z in w.ae, c < f z := w.frequently_lt (by simpa)

theorem frequently_forall_lt [Fintype α] {f : α → P → ℝ} {c : α → ℝ} (p : ∀ k z, 0 ≤ f k z) (pos : ∀ k, 0 < c k) (h : ∑ k, w (f k) / c k < w.prob s)
    (b : ∀ k, Bdd (f k) := by fun_prop) : ∃ᶠ z in w.ae, z ∈ s ∧ ∀ k, f k z < c k := fun k => h.not_ge <|
  (w.prob_mono_ae (by simpa using k)).trans ((w.prob_exists_le fun k z => c k ≤ f k z).trans (Finset.sum_le_sum fun k _ => w.prob_ge_le (p k) (pos k) (b k)))

theorem frequently_forall_lt_const [Fintype α] {f : α → P → ℝ} (p : ∀ k z, 0 ≤ f k z) (h : ∑ k, w (f k) < c) (b : ∀ k, Bdd (f k) := by fun_prop) :
    ∃ᶠ z in w.ae, ∀ k, f k z < c :=
  (w.frequently_lt_const ((w.map_sum ..).trans_lt h) (.sum _ b)).mono fun z h k => (Finset.single_le_sum (fun k _ => p k z) (Finset.mem_univ k)).trans_lt h

end Weight
end RankTwoForms
