import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls

variable {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] {P Q : Type} {α : Type*} {N J : K.Sub Unit} {A A' : P → K.Sub Unit} {Λ Λ' : ℝ} {S : Set Site}

@[simp] theorem sampled_perm (g) (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : sampledSystem₂ (perm g N) (fun z => perm g (A z)) = sampledSystem₂ N A :=
  (sample_eq_iff.2 ⟨g, rfl, by simp⟩).symm

theorem sampled_congr [HasLim A] [HasLim A'] (e : ∀ z, N ⊓ A z = N ⊓ A' z) : sampledSystem₂ N A = sampledSystem₂ N A' := sample_eq_iff.2 ⟨1, by simp [e]⟩

@[simp] theorem sampled_inf_kernel (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : sampledSystem₂ N (fun z => N ⊓ A z) = sampledSystem₂ N A := sampled_congr (by simp)

namespace Samp
variable (X Y : Samp K P) (w : Weight P) (z : P)

section
variable (N A) [HasLim A]

@[simp] theorem size_sampled : (sampledSystem₂ N A).size = rk N := by obtain ⟨g, n, a⟩ := exists_perm N A; simp [size, n]

@[simp] theorem rank_sampledSystem : (sampledSystem₂ N A).rank z = exc N (A z) := by obtain ⟨g, n, a⟩ := exists_perm N A; simp [rank, n, a]

@[simp] theorem mean_rank_sampled : w (sampledSystem₂ N A).rank = w.share A N := congrArg w (funext fun z => rank_sampledSystem N A z)

@[simp] theorem hull_sampled (l : 0 ≤ Λ := by positivity) : (sampledSystem₂ N A).hull w Λ = w.hull Λ N A := by
  obtain ⟨g, n, a⟩ := exists_perm N A; rw [hull, n, a, w.hull_perm, w.hull_inf_kernel N A]

@[simp] theorem deficit_sampled (l : 0 ≤ Λ := by positivity) : (sampledSystem₂ N A).deficit w Λ = w.deficit Λ N A := by simp [deficit, Weight.deficit, l]

end

theorem mean_rank : w X.rank = w.share X.kernel X.source := rfl
theorem deficit_eq (Λ : ℝ) : X.deficit w Λ = w.deficit Λ X.source X.kernel := rfl
theorem rank_eq : X.rank z = X.size - rk (X.kernel z) := excess_of_ge₂ (X.kernel_le z)
@[simp] theorem rank_nonneg : 0 ≤ X.rank z := exc_nonneg ..
@[simp] theorem size_nonneg : 0 ≤ X.size := rk_nonneg _
theorem rank_le_size : X.rank z ≤ X.size := excess_le_rk₂ ..
theorem size_le_one : X.size ≤ 1 := rk_le_one _
theorem rank_le_one : X.rank z ≤ 1 := (X.rank_le_size z).trans X.size_le_one
@[fun_prop] theorem _root_.RankTwoForms.Bdd.rank (X : α → Samp K P) (z : α → P) : Bdd fun a => (X a).rank (z a) := Bdd.exc ..
@[fun_prop] theorem _root_.RankTwoForms.Bdd.size (X : α → Samp K P) : Bdd fun a => (X a).size := Bdd.rk ..
@[fun_prop] theorem _root_.RankTwoForms.Bdd.bdd_sample_hull (X : α → Samp K P) (Λ : ℝ) : Bdd fun a => (X a).hull w Λ := Bdd.hull ..

@[simp] theorem size_one : (1 : Samp K P).size = 1 := by simp [one_def]
@[simp] theorem rank_one : (1 : Samp K P).rank z = 1 := by simp [one_def]

@[simp] theorem size_mul : (X * Y).size = X.size * Y.size := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [sampledSystem_mul n a n' a', size_sampled, (On.indep_compl n n').rk_inf]

@[simp] theorem rank_mul : (X * Y).rank z = X.rank z * Y.rank z := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [sampledSystem_mul n a n' a', rank_sampledSystem, excess_inf_sup_of_on_compl₂ n (a z) n' (a' z)]

@[simp] theorem size_pow (m : ℕ) : (X ^ m).size = X.size ^ m := by induction m <;> simp [pow_succ, *]
@[simp] theorem rank_pow (m : ℕ) : (X ^ m).rank z = X.rank z ^ m := by induction m <;> simp [pow_succ, *]

@[simp] theorem size_prod (s : Finset α) (X : α → Samp K P) : (∏ a ∈ s, X a).size = ∏ a ∈ s, (X a).size := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem rank_prod (s : Finset α) (X : α → Samp K P) : (∏ a ∈ s, X a).rank z = ∏ a ∈ s, (X a).rank z := by
  induction s using Finset.cons_induction <;> simp [*]

theorem rank_mul' : (X * Y).rank = fun z => X.rank z * Y.rank z := funext (rank_mul X Y)

@[simp] theorem hull_nonneg (l : 0 ≤ Λ := by positivity) : 0 ≤ X.hull w Λ := w.hull_nonneg _ _
@[simp] theorem deficit_nonneg (Λ : ℝ) : 0 ≤ X.deficit w Λ := w.deficit_nonneg ..
@[simp] theorem hull_zero : X.hull w 0 = 0 := w.hull_zero ..
theorem hull_le_size (Λ : ℝ) : X.hull w Λ ≤ X.size := w.hull_le_rk ..
theorem hull_le_mul (Λ : ℝ) : X.hull w Λ ≤ Λ * w X.rank := w.hull_le_mul ..
@[gcongr] theorem hull_mono (p : Λ ≤ Λ') : X.hull w Λ ≤ X.hull w Λ' := w.hull_mono_left _ p le_rfl
@[gcongr] theorem deficit_mono (p : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) : X.deficit w Λ ≤ X.deficit w Λ' := w.deficit_mono p fun _ => le_rfl
theorem concaveOn_hull : ConcaveOn ℝ Set.univ (X.hull w) := w.concaveOn_hull ..
@[fun_prop] theorem continuous_hull : Continuous (X.hull w) := w.continuous_hull ..
@[simp] theorem hull_one (l : 0 ≤ Λ := by positivity) : (1 : Samp K P).hull w Λ = min 1 (Λ * w.mass) := by simp [one_def, l]

variable (x : Galois.Point K K')

theorem map_sampled (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : (sampledSystem₂ N A).map x = sampledSystem₂ (x N) fun z => x (N ⊓ A z) := by
  obtain ⟨g, n, a⟩ := exists_perm N A; simp only [map, n, a, x.map_perm, sampled_perm]

theorem map_sampled_of_le [HasLim A] (h : ∀ z, A z ≤ N) : (sampledSystem₂ N A).map x = sampledSystem₂ (x N) fun z => x (A z) := by simp [map_sampled, h]

@[simp] theorem map_sampled_toPoint (σ : SitedFieldEmbedding K K') (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : (sampledSystem₂ N A).map σ.toPoint = sampledSystem₂ (σ N) fun z => σ (A z) := by
  simp [map_sampled]

@[simp] theorem size_map : (X.map x).size = X.size := (size_sampled ..).trans (x.rk_eq _)

@[simp] theorem rank_map : (X.map x).rank = X.rank := funext fun z => by
  rw [map, rank_sampledSystem, excess_of_ge₂ (x.mono (X.kernel_le z)), x.rk_eq, x.rk_eq, rank_eq, size]

theorem hull_map_le (l : 0 ≤ Λ := by positivity) : (X.map x).hull w Λ ≤ X.hull w Λ := (hull_sampled _ _ w).trans_le (w.hull_spec_le x.toSpec _ _)

theorem deficit_le_map (l : 0 ≤ Λ := by positivity) : X.deficit w Λ ≤ (X.map x).deficit w Λ := by
  simp only [deficit, rank_map]; linarith [X.hull_map_le w x l]

@[simp] theorem map_map (y : Galois.Point K' K'') : (X.map x).map y = X.map (y.comp x) := map_sampled_of_le y fun z => x.mono (X.kernel_le z)

@[simp] protected theorem map_one : (1 : Samp K P).map x = 1 := by simp [one_def, map_sampled]

@[simp] protected theorem map_mul : (X * Y).map x = X.map x * Y.map x := by
  obtain ⟨N, A, S, s, -, n, a, l, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨M, B, T, t, d, m, b, l', rfl⟩ := Y.exists_off s
  have := HasLim.of_on s a; have := HasLim.of_on t b
  have m := On.compl m d; have b z := On.compl (b z) d
  rw [sampledSystem_mul n a m b, map_sampled_of_le x l, map_sampled_of_le x l', map_sampled, sampledSystem_mul (x.on n) (x.on <| a ·) (x.on m) (x.on <| b ·),
    ← sampled_inf_kernel (x N ⊓ x M), x.map_inf_of_indep ⟨S, n, m⟩]
  congr 1; funext z
  refine x.eq_of_le ?_ ?_
  · rw [← x.map_inf_of_indep ⟨S, n, m⟩, ← x.map_sup_of_indep ⟨S, a z, b z⟩]; exact x.inf_le ..
  have e := excess_inf_sup_of_on_compl₂ n (a z) m (b z)
  have f := excess_inf_sup_of_on_compl₂ (x.on n) (x.on (a z)) (x.on m) (x.on (b z))
  rw [excess_of_ge₂ (l z), excess_of_ge₂ (l' z), excess_eq_rank_sub_rank_inf₂, (On.indep_compl n m).rk_inf] at e
  rw [excess_of_ge₂ (x.mono (l z)), excess_of_ge₂ (x.mono (l' z)), excess_eq_rank_sub_rank_inf₂, (x.indep ⟨S, n, m⟩).rk_inf] at f
  simp only [x.rk_eq] at f; linarith

@[simps] def mapHom : Samp K P →* Samp K' P := ⟨⟨(·.map x), Samp.map_one x⟩, (Samp.map_mul · · x)⟩

@[simp] protected theorem map_pow (m : ℕ) : (X ^ m).map x = X.map x ^ m := map_pow (mapHom x) X m
@[simp] protected theorem map_prod (s : Finset α) (X : α → Samp K P) : (∏ a ∈ s, X a).map x = ∏ a ∈ s, (X a).map x := map_prod (mapHom x) X s

variable (e : Q → P)

def comp : Samp K Q := sampledSystem₂ X.source fun z => X.kernel (e z)

instance : HasLim fun z => X.kernel (e z) := .comp X.kernel e

@[simp] theorem comp_sampled (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] : (sampledSystem₂ N A).comp e = sampledSystem₂ N fun z => A (e z) := by
  have := HasLim.comp A e
  obtain ⟨g, n, a⟩ := exists_perm N A; simp only [comp, n, a, sampled_perm, sampled_inf_kernel]

@[simp] theorem size_comp : (X.comp e).size = X.size := size_sampled ..
@[simp] theorem rank_comp (z) : (X.comp e).rank z = X.rank (e z) := rank_sampledSystem ..
theorem hull_comp (w : Weight Q) (l : 0 ≤ Λ := by positivity) : (X.comp e).hull w Λ = X.hull (w.map e) Λ := hull_sampled _ _ w
@[simp] theorem comp_id : X.comp id = X := X.sampled_source_kernel
@[simp] theorem comp_comp {R : Type} (f : R → Q) : (X.comp e).comp f = X.comp fun z => e (f z) := comp_sampled ..
@[simp] theorem one_comp : (1 : Samp K P).comp e = 1 := comp_sampled ..
theorem map_comp : (X.comp e).map x = (X.map x).comp e := (map_sampled_of_le x fun _ => X.kernel_le _).trans (comp_sampled e (x X.source) (x <| X.kernel ·)).symm

@[simp] theorem mul_comp : (X * Y).comp e = X.comp e * Y.comp e := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  have := HasLim.comp A e; have := HasLim.comp A' e
  simp only [sampledSystem_mul n a n' a', comp_sampled, sampledSystem_mul n (a <| e ·) n' (a' <| e ·)]

@[simp] theorem pow_comp (m : ℕ) : (X ^ m).comp e = X.comp e ^ m := by induction m <;> simp [pow_succ, *]

@[simp] theorem prod_comp (s : Finset α) (X : α → Samp K P) : (∏ a ∈ s, X a).comp e = ∏ a ∈ s, (X a).comp e := by
  induction s using Finset.cons_induction <;> simp [*]

variable {X Y} {X' Y' Z : Samp K P}

theorem isSub_sampled_of_le [HasLim A] (l : J ≤ N) : (sampledSystem₂ J A).IsSub (sampledSystem₂ N A) := ⟨J, N, A, ‹_›, l, rfl, rfl⟩

theorem isSub_iff [HasLim A] : X.IsSub (sampledSystem₂ N A) ↔ ∃ J ≤ N, sampledSystem₂ J A = X := by
  refine ⟨?_, fun ⟨J, l, e⟩ => e ▸ isSub_sampled_of_le l⟩
  rintro ⟨J, M, B, _, l, rfl, e⟩
  obtain ⟨g, rfl, a⟩ := sample_eq_iff.1 e
  refine ⟨perm g J, (perm g).mono l, (sample_eq_iff.2 ⟨g, rfl, fun z => ?_⟩).symm⟩
  simpa only [Hom.map_inf, ← inf_assoc, inf_eq_left.2 ((perm g).mono l)] using congr(perm g J ⊓ $(a z))

namespace IsSub

@[refl, simp] protected theorem refl (X : Samp K P) : X.IsSub X := X.ind fun _ _ _ => isSub_sampled_of_le le_rfl

@[trans] protected theorem trans (h : X.IsSub Y) (h' : Y.IsSub Z) : X.IsSub Z := by
  obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h'
  obtain ⟨I, i, rfl⟩ := isSub_iff.1 h
  exact isSub_sampled_of_le (i.trans l)

theorem mul_right (h : X.IsSub Y) (Z : Samp K P) : (X * Z).IsSub (Y * Z) := by
  obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h
  obtain ⟨⟨S, s, n, a⟩, U, u, j⟩ := And.intro (exists_common_sites N A) (exists_on J)
  obtain ⟨M, B, T, t, d, m, b, -, rfl⟩ := Z.exists_off (s.union u)
  have := HasLim.of_on t b
  rw [sampled_mul_of_disjoint d (On.inl n) (On.inl <| a ·) m b, sampled_mul_of_disjoint d (On.inr j) (On.inl <| a ·) m b]
  exact isSub_sampled_of_le (inf_le_inf_right _ l)

@[gcongr] protected theorem mul (h : X.IsSub Y) (h' : X'.IsSub Y') : (X * X').IsSub (Y * Y') :=
  (h.mul_right X').trans (by simpa only [mul_comm Y] using h'.mul_right Y)

@[gcongr] protected theorem prod {s : Finset α} {X Y : α → Samp K P} (h : ∀ a ∈ s, (X a).IsSub (Y a)) : (∏ a ∈ s, X a).IsSub (∏ a ∈ s, Y a) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ e => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (e h.2)

@[gcongr] protected theorem pow (h : X.IsSub Y) (m : ℕ) : (X ^ m).IsSub (Y ^ m) := by simpa using IsSub.prod (s := .range m) fun _ _ => h

variable (h : X.IsSub Y)
include h

theorem size_le : X.size ≤ Y.size := by obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h; simpa using rk_mono l
theorem rank_le : X.rank z ≤ Y.rank z := by obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h; simpa using excess_mono₃ l le_rfl

theorem hull_le (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ Y.hull w Λ := by
  obtain ⟨J, N, A, _, i, rfl, rfl⟩ := h; simpa [l] using w.hull_mono_left A le_rfl i

theorem hull_le_add (l : 0 ≤ Λ := by positivity) : Y.hull w Λ ≤ X.hull w Λ + (Y.size - X.size) := by
  obtain ⟨J, N, A, _, i, rfl, rfl⟩ := h; simpa [l, excess_of_ge₂ i] using w.hull_le_add_excess Λ N J A

protected theorem map (σ : SitedFieldEmbedding K K') : (X.map σ.toPoint).IsSub (Y.map σ.toPoint) := by
  obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h; simpa only [map_sampled_toPoint] using isSub_sampled_of_le (σ.mono l)

protected theorem comp : (X.comp e).IsSub (Y.comp e) := by
  obtain ⟨J, N, A, _, l, rfl, rfl⟩ := h; have := HasLim.comp A e; simpa only [comp_sampled] using isSub_sampled_of_le l

end IsSub
end Samp
end RankTwoForms
