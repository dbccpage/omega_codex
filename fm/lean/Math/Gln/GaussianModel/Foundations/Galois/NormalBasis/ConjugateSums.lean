import Gln.GaussianModel.Foundations.Galois.Action

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set

theorem exists_sum {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (X : I → α) (V : Set I) :
    ∃ Y ∈ closure ((fun s : Finset I => s.sup X) '' {s | ↑s ⊆ V}), ∀ i ∈ V, X i ≤ Y := by
  classical
  let f (s : Finset V) := (s.image (↑)).sup X
  have m : Monotone f := fun _ _ h => Finset.sup_mono (Finset.image_mono _ h)
  have t := (tendsto_atTop_ciSup (rk_strictMono.monotone.comp m) ⟨rk (⊤ : α), forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  obtain ⟨Y, t⟩ := cauchySeq_tendsto_of_complete (u := f) <| Metric.cauchySeq_iff'.2 fun ε p =>
    (Metric.cauchySeq_iff'.1 t ε p).imp fun s h r l => by rw [dist_comm, dist_of_le (m l)]; exact (le_abs_self _).trans_lt (h r l)
  exact ⟨Y, mem_closure_of_tendsto t (.of_forall fun s => ⟨_, by simp, rfl⟩), fun i h => ge_of_tendsto t <|
    (eventually_ge_atTop {⟨i, h⟩}).mono fun s l => Finset.le_sup (Finset.mem_image_of_mem Subtype.val (Finset.singleton_subset_iff.1 l))⟩

namespace Action
variable {L : Lin} [Sited L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : Action G L) {A B Y : L.Sub ι} {V V' : Set G} {g : G} {S : Set Site}

def span (V : Set G) (A : L.Sub ι) : L.Sub ι := (exists_sum (ρ · A) V).choose

theorem le_span (h : g ∈ V) : ρ g A ≤ ρ.span V A := (exists_sum (ρ · A) V).choose_spec.2 g h

theorem span_of_finset {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (h : ∀ s : Finset G, ↑s ⊆ V → p (s.sup (ρ · A))) : p (ρ.span V A) :=
  closure_minimal (image_subset_iff.2 h) c (exists_sum (ρ · A) V).choose_spec.1

theorem span_le_iff : ρ.span V A ≤ Y ↔ ∀ g ∈ V, ρ g A ≤ Y :=
  ⟨fun h _ m => (ρ.le_span m).trans h, fun h => ρ.span_of_finset (p := (· ≤ Y)) isClosed_Iic fun _ l => Finset.sup_le fun g m => h g (l m)⟩

theorem span_mem {P : Class L} (c : P.Closed) (h : ∀ g ∈ V, P (ρ g A)) : P (ρ.span V A) :=
  ρ.span_of_finset (c ι) fun _ l => P.finsetSup fun g m => h g (l m)

theorem on_span (h : On S A) : On S (ρ.span V A) := ρ.span_mem (On.closed S) fun g _ => (ρ g).on h

@[gcongr] theorem span_mono (h : V ⊆ V') (l : A ≤ B) : ρ.span V A ≤ ρ.span V' B :=
  ρ.span_le_iff.2 fun g m => ((ρ g).mono l).trans (ρ.le_span (h m))

theorem self_le_span (h : 1 ∈ V) : A ≤ ρ.span V A := by simpa using ρ.le_span (A := A) h

@[simp] theorem span_empty : ρ.span ∅ A = ⊥ := bot_unique (by simp only [span_le_iff]; simp)
@[simp] theorem span_bot : ρ.span V (⊥ : L.Sub ι) = ⊥ := bot_unique (by simp only [span_le_iff]; simp)

theorem span_union : ρ.span (V ∪ V') A = ρ.span V A ⊔ ρ.span V' A := eq_of_forall_ge_iff (by simp [span_le_iff, or_imp, forall_and])
theorem span_sup : ρ.span V (A ⊔ B) = ρ.span V A ⊔ ρ.span V B := eq_of_forall_ge_iff (by simp [span_le_iff, forall_and])

theorem span_finsetSup {I : Type*} (s : Finset I) (A : I → L.Sub ι) : ρ.span V (s.sup A) = s.sup fun i => ρ.span V (A i) := by
  induction s using Finset.cons_induction <;> simp [span_sup, *]

theorem map_span {f : L.Sub ι → L.Sub κ} (c : Continuous f) (o : On S A) (bot : f ⊥ = ⊥)
    (sup : ∀ X Y, On S X → On S Y → f (X ⊔ Y) = f X ⊔ f Y) (e : ∀ g, f (ρ g A) = ρ g (f A)) : f (ρ.span V A) = ρ.span V (f A) := by
  refine le_antisymm (ρ.span_of_finset (p := (f · ≤ _)) (isClosed_Iic.preimage c) fun s l => ?_) (ρ.span_le_iff.2 fun g m => ?_)
  · exact (Finset.sup_induction (p := fun X => On S X ∧ f X ≤ ρ.span V (f A)) (by simp [bot])
      (fun X h Y k => ⟨(On S).sup h.1 k.1, (sup X Y h.1 k.1).trans_le (sup_le h.2 k.2)⟩)
      fun g m => ⟨(ρ g).on o, (e g).trans_le (ρ.le_span (l m))⟩).2
  · rw [← e, ← sup_eq_right, ← sup _ _ ((ρ g).on o) (ρ.on_span o), sup_eq_right.2 (ρ.le_span m)]

theorem span_perm (π) : ρ.span V (perm π A) = perm π (ρ.span V A) :=
  (ρ.map_span (perm π).continuous (on_univ A) (by simp) (by simp) (by simp)).symm

theorem apply_span : ρ g (ρ.span V A) = ρ.span ((· * g⁻¹) ⁻¹' V) A := eq_of_forall_ge_iff fun Y => by
  rw [← (ρ g⁻¹).le_iff, inv_apply_apply, span_le_iff, span_le_iff, (mul_right_surjective g⁻¹).forall]; simp [mul_apply]

theorem span_apply : ρ.span V (ρ g A) = ρ.span ((g⁻¹ * ·) ⁻¹' V) A := eq_of_forall_ge_iff fun Y => by
  rw [span_le_iff, span_le_iff, (mul_left_surjective g⁻¹).forall]; simp [mul_apply]

theorem rk_span_mul : rk (ρ.span ((· * g) ⁻¹' V) A) = rk (ρ.span V A) := by rw [← (ρ g⁻¹).rk_eq (ρ.span V A), apply_span, inv_inv]

theorem fixed_span : ρ.fixed (ρ.span univ A) := ρ.fixed_apply.2 fun _ => ρ.apply_span

theorem exists_finset_span (V : Set G) (A : L.Sub ι) {ε : ℝ} (p : 0 < ε) : ∃ s : Finset G, ↑s ⊆ V ∧ rk (ρ.span V A) < rk (s.sup (ρ · A)) + ε := by
  by_contra! h
  linarith [ρ.span_of_finset (p := fun X => rk X + ε ≤ rk (ρ.span V A)) (isClosed_le (by fun_prop) continuous_const) h]

variable {ρ} in
theorem Tame.exists_nhds (h : ρ.Tame A) {ε : ℝ} (p : 0 < ε) : ∃ O ∈ 𝓝 1, rk (ρ.span O A) ≤ rk A + ε :=
  let ⟨_, r, e⟩ := h ε p; ⟨_, e, (rk_mono (ρ.span_le_iff.2 fun _ => id)).trans r⟩

theorem exists_rk_span_le [IsTopologicalGroup G] [CompactSpace G] (h : V ∈ 𝓝 1) :
    ∃ n : ℕ, ∀ {ι : Type} [Finite ι] (A : L.Sub ι), rk (ρ.span univ A) ≤ n * rk (ρ.span V A) := by
  obtain ⟨s, e⟩ := CompactSpace.elim_nhds_subcover (fun g : G => (· * g⁻¹) ⁻¹' V) fun g =>
    (continuous_mul_const _).tendsto' _ _ (mul_inv_cancel g) h
  refine ⟨s.card, fun A => ?_⟩
  have l : ρ.span univ A ≤ s.sup fun g => ρ.span ((· * g⁻¹) ⁻¹' V) A := ρ.span_le_iff.2 fun g m =>
    let ⟨_, k, m⟩ := mem_iUnion₂.1 (e.ge m); Finset.le_sup_of_le k (ρ.le_span m)
  refine (rk_mono l).trans ?_
  simpa only [Finset.sup_bot, excess_bot₂, rk_span_mul, Finset.sum_const, nsmul_eq_mul] using
    exc_finsetSup_le_sum s (fun g => ρ.span ((· * g⁻¹) ⁻¹' V) A) fun _ => ⊥

end Action
end GaussianFoundations.Galois
