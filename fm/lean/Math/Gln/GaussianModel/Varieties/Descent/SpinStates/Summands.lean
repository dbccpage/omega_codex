import Gln.GaussianModel.Varieties.Descent.Formulas
import Gln.GaussianModel.Varieties.Descent.Convolution
import Gln.GaussianModel.Varieties.Descent.ConjugateTypes
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F U J κ α : Type} [OpField F] [OpField U] {μ m m' : Option J → Submodule F F} {u v u' v' f : F} {A B X : Submodule F F} {T : Set Site}

theorem exists_moved [MulAction Sym α] [Nominal α] (x : α) (c : T.Countable) {e : Frame} (d : Disjoint T (.range e)) :
    ∃ g : Sym, (∀ s ∈ T, g s = s) ∧ Lies (T ∪ .range e) (g • x) :=
  (exists_move_into (Nominal.lies x) c (Set.infinite_range_of_injective e.injective) d).imp fun _ => And.imp_right (·.mono (by gcongr; simp))

variable (μ m u v) in
structure Part : Prop where
  le (j) : m j ≤ m none
  into (j) : img (m j) u ≤ μ j
  back (j) : img (μ j) v ≤ m j
  top : v ∈ m none
  inv {x} : x ∈ m none → x * u * v = x

namespace Part
variable (h : Part μ m u v)
include h

theorem absorb : v * u * v = v := h.inv h.top
theorem idem : v * u * (v * u) = v * u := by rw [← mul_assoc, h.absorb]
theorem img_le_top : img A v ≤ m none := img_le.2 fun x _ => Ideal.mul_mem_left _ x h.top

theorem keeps (k : Part μ m' u' v') (l : ∀ j, img (m j) f ≤ m' j) (j) : v * f * u' ∈ keeping (μ j) := by
  rw [mem_keeping, ← img_img, ← img_img]; exact (img_mono ((img_mono (h.back j)).trans (l j))).trans (k.into j)

protected theorem exc (l : X ≤ m none) (k : v * u ∈ keeping B) : exc (img X u) B = exc X (img B v) := by
  rw [relDim_img_eq_relDim_pre, ← relDim_inf_self, ← relDim_inf_self (C := img B v)]
  exact congrArg _ (Submodule.ext fun x => and_congr_right fun m => ⟨fun b => mem_img.2 ⟨_, b, h.inv (l m)⟩, by rintro ⟨x, b, rfl⟩; simpa [mul_assoc] using k x b⟩)

theorem along (φ : F →+* U) [Module.Finite F (m none)] : Part (along φ <| μ ·) (along φ <| m ·) (φ u) (φ v) :=
  ⟨(along_mono <| h.1 ·), (along_img.ge.trans <| along_mono <| h.2 ·), (along_img.ge.trans <| along_mono <| h.3 ·), Ideal.mem_map_of_mem _ h.4, fun k => by
    obtain ⟨e, p⟩ := exists_projects (m none)
    rw [← (p.along φ).mul k]; simpa [mul_assoc] using congr(_ * φ $(h.5 p.mem))⟩

theorem inf (p : Projects f X) (k : ∀ j, f ∈ keeping (m j)) : Part μ (m · ⊓ X) u (v * f) :=
  ⟨fun j => inf_le_inf_right _ (h.1 j), fun j => (img_mono inf_le_left).trans (h.2 j), fun j => img_img.ge.trans ((img_mono (h.3 j)).trans (p.img_eq (k j)).le),
    ⟨k _ _ h.4, X.smul_mem v p.mem⟩, fun l => by rw [← mul_assoc, h.5 l.1, p.mul l.2]⟩
end Part

theorem img_unit (θ : Fˣ) : img X θ = pre X θ⁻¹.1 := by ext; simp [← θ.eq_mul_inv_iff_mul_eq]

theorem Part.conj {θ : Fˣ} (h : Part μ (fun j => img (m j) θ) u v) : Part μ m (θ * u) (v * θ⁻¹.1) := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨fun j x k => by simpa using a j (mul_mem_img k), by simpa using b, fun j => img_le.2 fun x k => mul_assoc x .. ▸ (img_unit θ).le (c j (mul_mem_img k)), (img_unit θ).le d,
    fun k => by simp [← mul_assoc, e (mul_mem_img k)]⟩

theorem exc_solve_inf_le_sum {ι : Type} [Fintype ι] (out : ι → F) (eqs : κ → ι → F) (Y Z : ι → Submodule F F) :
    exc (solve out eqs Y) (solve out eqs (Y ⊓ Z)) ≤ ∑ a, exc (Y a) (Z a) := by
  have e Y : solve out eqs Y = (.pi .univ Y ⊓ ⨅ k, (Fintype.linearCombination F (eqs k)).ker : Submodule F _).map (Fintype.linearCombination F out) := by
    ext; simp [mem_solve, Fintype.linearCombination_apply, and_assoc]
  rw [← excess_marked, e, e]
  refine Marked.excess_map_le₄.trans (Marked.excess_inf_le₃.trans ?_)
  rw [Marked.excess_eq_zero_of_le₂ inf_le_right, add_zero]
  refine (Marked.excess_mono₄ inf_le_left le_rfl).trans_eq ?_
  rw [Marked.excess_of_ge₃ (Submodule.pi_mono fun _ _ => inf_le_left), Marked.rdim_submodule_pi_eq_sum, Marked.rdim_submodule_pi_eq_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => relDim_eq_sub_inf.symm

theorem Made.exists_flat (h : Made μ (lying F T) A) : ∃ t : Flat J F, Lies T t.coef ∧
    (∀ {m u v}, Part μ m u v → Lies Tᶜ u → Lies Tᶜ v → t.eval m = img A v) ∧
      ∃ s : Finset (Option J), ∀ {g η}, 0 ≤ η → g ⫫ t.coef → (∀ j ∈ s, exc (img (μ j) g) (μ j) ≤ η) → exc (img A g) A ≤ Fintype.card t.ι * η := by
  classical
  obtain ⟨ι, κ, _, _, out, eqs, j, a, b, rfl⟩ := h.flat
  let t : Flat (Option J) F := ⟨j, (·.elim out eqs)⟩
  have l : ∀ k p, Lies T (t.coef k p) := Option.rec a b
  refine ⟨⟨(j · |>.join), t.coef⟩, by simpa only [lies_pi], fun {m u v} h x y => .symm <| t.img_eq (m := (·.elim ⊤ μ)) (m' := (m ·.join)) (fun _ _ => commute_lies (l ..) y)
    (Option.rec h.img_le_top h.back) (fun _ _ => commute_lies (l ..) x) (Option.rec le_top h.into) fun _ _ k => h.inv (h.le _ k), (Finset.univ.image j).eraseNone, fun {g η} pos d near => ?_⟩
  rw [relDim_img_eq_relDim_pre]
  refine (relDim_mono le_rfl (img_le_iff_le_pre.1 (t.img_le (m := fun j => j.elim ⊤ μ ⊓ pre (j.elim ⊤ μ) g) (m' := (·.elim ⊤ μ)) (fun k p => ((d.symm.apply k).apply p).commute)
    fun _ => img_le.2 fun _ => And.right))).trans ((exc_solve_inf_le_sum out eqs _ fun a => pre ((j a).elim ⊤ μ) g).trans ((Finset.sum_le_card_nsmul _ _ η fun a _ => ?_).trans_eq (by simp)))
  cases e : j a
  exacts [(relDim_self (A := ⊤)).trans_le pos, relDim_img_eq_relDim_pre.ge.trans (near _ (by simpa using ⟨a, e⟩))]

theorem exists_sum [Fintype κ] [Countable J] (m : κ → Option J → Submodule F F) [∀ k j, Module.Finite F (m k j)] (le : ∀ k j, m k j ≤ m k none)
    (small : ∀ k, Fintype.card κ * rdim F (m k none) ≤ 1) {T : κ → Set Site} (c : ∀ k, (T k).Countable) (l : ∀ k j, Lies (T k) (m k j)) {e : Frame} (d : ∀ k, Disjoint (T k) (.range e)) :
    ∃ (μ : Option J → F) (u v : κ → F), (∀ j, μ j * μ j = μ j ∧ Lies (⋃ k, T k ∪ .range e) (μ j)) ∧ Pairwise (u · * v · = 0) ∧
      ∀ k, Part (F ∙ μ ·) (m k) (u k) (v k) ∧ Lies (T k ∪ .range e) (u k) ∧ Lies (T k ∪ .range e) (v k) ∧ ∀ j, Commute (v k * u k) (μ j) ∧ Lies (T k ∪ .range e) (v k * u k * μ j) := by
  classical
  cases isEmpty_or_nonempty κ; · exact ⟨0, 0, 0, fun _ => ⟨by simp, (lying F _).zero_mem⟩, isEmptyElim, isEmptyElim⟩
  obtain ⟨D, un, lD⟩ := exists_units F κ e.fst
  have one k : ∃ (p : Option J → F) (u v : F), Lies (T k ∪ .range e) (p, u, v) ∧ (∀ j, Projects (p j) (m k j)) ∧ v ∈ m k none ∧ u * v = p none ∧ u * D k k = u ∧ D k k * v = v := by
    choose p h using fun j => exists_projects (m k j)
    obtain ⟨a, b, eq⟩ := Neumann.exists_factor (x := p none) (y := D k k) <| le_of_mul_le_mul_left (a := (Fintype.card κ : ℝ)) ((h none).dim ▸ (small k).trans_eq <| by
      simpa [img_top] using (Marked.Marriage.rdim_eq_card_mul_rdim_corner un k (X := ⊤) fun _ _ _ => id).trans (by rw [img_top, realDim_span_singleton])) (by positivity)
    obtain ⟨g, fix, o⟩ := exists_moved (p, p none * a * D k k, D k k * b * p none) ((c k).union (Set.countable_range e.fst)) (e := e.snd)
      (.union_left ((d k).mono_right (Set.range_comp_subset_range _ e)) (disjoint_frames.1 Frame.fst_apart_snd))
    have fm j := (l k j).fixed fun s m => fix s (.inl m)
    have fD := (lD k k).fixed fun s m => fix s (.inr m)
    have i : D k k * D k k = D k k := by simp [un.mul]
    refine ⟨g • p, g • (p none * a * D k k), g • (D k k * b * p none), o.mono (Set.union_assoc .. ▸ Set.union_subset_union_right _
      (Set.union_subset (Set.range_comp_subset_range _ e) (Set.range_comp_subset_range _ e))), fun j => fm j ▸ (h j).smul g,
      smul_mul' g _ (p none) ▸ Ideal.mul_mem_left _ _ (fm none ▸ (h none).smul g).mem, ?_, by simp [fD, mul_assoc, i], by simp [fD, ← mul_assoc, i]⟩
    rw [← smul_mul']
    exact congrArg _ (by simpa [mul_assoc, (h none).idem, ← mul_assoc (D k k) (D k k), i] using congr(p none * $eq * p none))
  choose p u v o pr top inv ud dv using one
  simp only [lies_prod, lies_pi] at o
  have uv k l : u k * v l = if k = l then p l none else 0 := by
    split; · simp only [*]
    rw [← ud, ← dv, mul_assoc, ← mul_assoc (D ..), un.mul, ite_eq_right ‹_›]; simp
  have left k j : u k * ∑ l, v l * p l j * u l = p k none * p k j * u k := by simp [Finset.mul_sum, ← mul_assoc, uv]
  have right k j : (∑ l, v l * p l j * u l) * v k = v k * p k j := by simp [Finset.sum_mul, mul_assoc, uv, (pr k none).mul (le k j (pr k j).mem)]
  have corner k j : v k * u k * ∑ l, v l * p l j * u l = v k * p k j * u k := by rw [mul_assoc, left]; simp only [← mul_assoc, (pr k none).mul (top k)]
  have lies k j : v k * p k j * u k ∈ lying F (T k ∪ .range e) := mul_mem (mul_mem (o k).2.2 ((o k).1 j)) (o k).2.1
  refine ⟨fun j => ∑ k, v k * p k j * u k, u, v, fun j => ⟨by rw [Finset.mul_sum]; simp only [← mul_assoc, right]; simp only [mul_assoc _ (p ..) (p ..), (pr ..).idem],
    (lying F _).sum_mem fun k _ => Lies.mono (lies k j) (Set.subset_iUnion (T · ∪ _) k)⟩, fun _ _ n => by simp [uv, n], fun k =>
    ⟨⟨le k, fun j => img_le.2 fun x h => Ideal.mem_span_singleton'.2 ⟨x * u k, ?_⟩, fun j => ?_, top k, fun h => by rw [mul_assoc, inv, (pr ..).mul h]⟩, (o k).2.1, (o k).2.2,
      fun j => ⟨by rw [commute_iff_eq, corner, ← mul_assoc, right], corner k j ▸ lies k j⟩⟩⟩
  · rw [mul_assoc, left]; simp only [← mul_assoc, (pr k none).mul (le k j h), (pr k j).mul h]
  · rw [img_span, right, Submodule.span_singleton_le_iff_mem]; exact Ideal.mul_mem_left _ _ (pr k j).mem
end GaussianVarieties.Descent
