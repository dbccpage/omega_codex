import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.SmallNumbers

noncomputable section

open Filter

namespace FontaineMazurTheory.Fine.Scale

universe u

variable {I : Type u} (S : Scale I)

structure Ruler where
  Dim : Type u
  [field : Field Dim]
  [order : LinearOrder Dim]
  [ordered : IsStrictOrderedRing Dim]
  real : ℝ →+*o Dim
  value : (I → ℝ) → Dim
  value_add : ∀ f g : I → ℝ, value (fun i => f i + g i) = value f + value g
  value_const_mul : ∀ (c : ℝ) (f : I → ℝ), value (fun i => c * f i) = real c * value f
  value_nonpos : ∀ {f}, S.Small f → value f ≤ 0

namespace Ruler

attribute [instance] field order ordered
attribute [simp] value_add value_const_mul

variable {S} (r : S.Ruler) (f g : I → ℝ) (c : ℝ)

@[simp] theorem value_neg : r.value (fun i => -f i) = -r.value f := by
  simpa only [map_neg, map_one, neg_one_mul] using r.value_const_mul (-1) f

@[simp] theorem value_sub : r.value (fun i => f i - g i) = r.value f - r.value g := by simp [sub_eq_add_neg]

@[simp] theorem value_mul_const : r.value (fun i => f i * c) = r.value f * r.real c := by
  simp only [mul_comm _ c, value_const_mul, mul_comm (r.real c)]

@[simp] theorem value_div_const : r.value (fun i => f i / c) = r.value f / r.real c := by
  simp [div_eq_mul_inv]

@[simp] theorem value_sum {J : Type*} (s : Finset J) (f : J → I → ℝ) :
    r.value (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, r.value (f j) := by
  rw [← Finset.sum_fn]
  exact map_sum (AddMonoidHom.mk' r.value r.value_add) f s

variable {f g} {e : I → ℝ}

theorem value_le (h : S.Small fun i => f i - g i) : r.value f ≤ r.value g := by simpa using r.value_nonpos h

theorem value_le_of_le (h : S.Small e) (le : ∀ i, f i ≤ g i + e i) : r.value f ≤ r.value g :=
  r.value_le (h.mono fun i => by linarith [le i])

theorem value_mono (le : ∀ i, f i ≤ g i) : r.value f ≤ r.value g := r.value_le (small_of_nonpos (by simpa))

theorem value_eq (h : S.Small e) (le : ∀ i, |f i - g i| ≤ e i) : r.value f = r.value g :=
  le_antisymm (r.value_le (h.mono fun i => (abs_sub_le_iff.1 (le i)).1))
    (r.value_le (h.mono fun i => (abs_sub_le_iff.1 (le i)).2))

@[simp] theorem value_const : r.value (fun _ => c) = 0 :=
  le_antisymm (r.value_nonpos (S.small_const c)) (by simpa using r.value_nonpos (S.small_const (-c)))

theorem value_nonneg (le : ∀ i, 0 ≤ f i) : 0 ≤ r.value f := by simpa using r.value_mono le

@[simp] theorem real_le_real {a b : ℝ} : r.real a ≤ r.real b ↔ a ≤ b :=
  ((OrderHomClass.mono r.real).strictMono_of_injective r.real.toRingHom.injective).le_iff_le

@[simp] theorem real_lt_real {a b : ℝ} : r.real a < r.real b ↔ a < b := lt_iff_lt_of_le_iff_le r.real_le_real

end Ruler

theorem exists_ruler (U : Ultrafilter I) :
    ∃ r : S.Ruler, ∀ f, r.value f ≤ 0 → ∃ g, S.Small g ∧ ∀ᶠ i in U, f i ≤ g i := by
  let K := Germ (U : Filter I) ℝ
  let N : Submodule ℝ K :=
    { carrier := {x | ∃ g : I → ℝ, S.Small g ∧ |x| ≤ (g : K)}
      zero_mem' := ⟨0, S.small_const 0, by simp⟩
      add_mem' := fun ⟨f, hf, le⟩ ⟨g, hg, le'⟩ => ⟨f + g, hf.add hg, (abs_add_le ..).trans (add_le_add le le')⟩
      smul_mem' := fun c x ⟨f, hf, le⟩ => ⟨_, hf.const_mul |c|, by
        induction x using Germ.inductionOn with | _ x
        exact Eventually.mono (p := fun i => |x i| ≤ f i) le fun i h =>
          show |c * x i| ≤ |c| * f i by rw [abs_mul]; gcongr⟩ }
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  let p := s ∘ₗ N.mkQ
  have near (x) : x - p x ∈ N := (Submodule.Quotient.eq N).1 (LinearMap.congr_fun hs (N.mkQ x)).symm
  have zero (x) (h : x ∈ N) : p x = 0 := by simp [p, (Submodule.Quotient.mk_eq_zero N).2 h]
  refine ⟨⟨K, ⟨(Germ.coeRingHom _).comp (Pi.constRingHom I ℝ), fun _ _ => Germ.const_le⟩, fun f => p f,
    fun f g => p.map_add f g, fun c f => (p.map_smul c f).trans ?_, fun {f} h => ?_⟩, fun f h => ?_⟩
  · induction p f using Germ.inductionOn
    rfl
  · by_contra! pos
    refine pos.ne' (zero _ ?_)
    obtain le | le := le_total 0 (f : K)
    · exact ⟨f, h, (abs_of_nonneg le).le⟩
    · obtain ⟨g, hg, k⟩ := near f
      exact ⟨g, hg, by rw [abs_of_nonpos le]; linarith [(abs_le.1 k).1]⟩
  · obtain ⟨g, hg, k⟩ := near f
    change p f ≤ 0 at h
    exact ⟨g, hg, show (f : K) ≤ g by linarith [(abs_le.1 k).2]⟩

variable {S}

theorem small_of_forall_orderedFieldApproximation {f : I → ℝ} (h : ∀ r : S.Ruler, r.value f ≤ 0) : S.Small f := by
  let l : Filter I :=
    { sets := {s | ∃ g, S.Small g ∧ ∀ i, g i < f i → i ∈ s}
      univ_sets := ⟨_, S.small_one, by simp⟩
      sets_of_superset := fun ⟨g, hg, k⟩ le => ⟨g, hg, fun i lt => le (k i lt)⟩
      inter_sets := fun ⟨_, hg, k⟩ ⟨_, hg', k'⟩ =>
        ⟨_, hg.max hg', fun i lt => (max_lt_iff.1 lt).imp (k i) (k' i)⟩ }
  obtain e | ne := l.eq_or_neBot
  · obtain ⟨g, hg, k⟩ := empty_mem_iff_bot.2 e
    exact hg.mono fun i => not_lt.1 (k i)
  obtain ⟨r, hr⟩ := S.exists_ruler (.of l)
  obtain ⟨g, hg, k⟩ := hr f (h r)
  obtain ⟨i, le, lt⟩ := (k.and (Ultrafilter.of_le l (show {i | g i < f i} ∈ l from ⟨g, hg, fun _ => id⟩))).exists
  exact (le.not_gt lt).elim

theorem exists_orderedFieldApproximation_littleO (U : Ultrafilter I) (t : I → ℝ) (h k) :
    ∃ r : (littleO U t h k).Ruler, ∀ f, r.value f ≤ 0 ↔ (littleO U t h k).Small f := by
  obtain ⟨r, hr⟩ := (littleO U t h k).exists_ruler U
  refine ⟨r, fun f => ⟨fun le ε pos => ?_, r.value_nonpos⟩⟩
  obtain ⟨g, hg, le⟩ := hr f le
  filter_upwards [le, hg ε pos] with i using le_trans

end FontaineMazurTheory.Fine.Scale
