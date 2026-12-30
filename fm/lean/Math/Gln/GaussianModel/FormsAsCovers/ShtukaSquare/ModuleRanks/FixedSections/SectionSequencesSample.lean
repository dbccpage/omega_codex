import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Kernels

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
variable {K F σ α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Countable α] [Countable β] {d : ℕ} {X : Tower K F late σ d} {D w t : σ → ℚ} {η : ℝ}

local notation "R" => UltraPower F late

theorem exists_sequences {F G : Type} [Nonempty F] [Nonempty G] [Nonempty β] (good : F → F → ℕ → G → Prop) (err : ℕ → F → F → ℝ) (p : α → ℕ → Prop) (q : ℝ → β → F → Prop)
    (mono : ∀ η η' b s, η ≤ η' → q η b s → q η' b s)
    (h : ∀ η > 0, ∀ (A : Set α) (B : Set β), A.Finite → B.Finite → ∀ᶠ m in late, ∃ s z i g, good s z i g ∧ err m s z ≤ η ∧ (∀ a ∈ A, p a i) ∧ ∀ b ∈ B, q η b s) :
    ∃ (s z : ℕ → F) (i : ℕ → ℕ) (g : ℕ → G), (∀ η > 0, ∀ b, ∀ᶠ m in late, q η b (s m)) ∧ (∀ η > 0, ∀ᶠ m in late, err m (s m) (z m) ≤ η) ∧ (∀ a, ∀ᶠ m in late, p a (i m)) ∧
      ∀ᶠ m in late, good (s m) (z m) (i m) (g m) := by
  obtain ⟨x, h⟩ := exists_choices (α := α ⊕ β) (β := F × F × ℕ × G) (P := fun η a m x => good x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ err m x.1 x.2.1 ≤ η ∧ a.elim (p · x.2.2.1) (q η · x.1))
    (fun _ _ a _ _ l h => ⟨h.1, h.2.1.trans l, by cases a; exacts [h.2.2, mono _ _ _ _ l h.2.2]⟩) fun η η0 S fin =>
      (h η η0 _ _ (fin.preimage Sum.inl_injective.injOn) (fin.preimage Sum.inr_injective.injOn)).mono fun _ ⟨s, z, i, g, a, b, c, e⟩ =>
        ⟨(s, z, i, g), fun u m => ⟨a, b, by cases u; exacts [c _ m, e _ m]⟩⟩
  have b := Classical.arbitrary β
  exact ⟨(x · |>.1), (x · |>.2.1), (x · |>.2.2.1), (x · |>.2.2.2), fun η q t => (h η q (.inr t)).mono fun _ h => h.2.2, fun η q => (h η q (.inr b)).mono fun _ h => h.2.1,
    fun a => (h 1 one_pos (.inl a)).mono fun _ h => h.2.2, (h 1 one_pos (.inr b)).mono fun _ h => h.1⟩

theorem eventually_sample {c} (mem : c ∈ X.scalars w) (pw : Pos w) (z : Pos t) (q : 0 < η) :
    ∀ᶠ n in late, ∀ s ∈ span Kᵐᵒᵖ (X.pad w n ∪ {c}), ∀ᶠ i in late, excess K (X.κ i) (tens {s} (X.pad t i)) (od '' X.pad (w + t) i) ≤ η := by
  refine (X.mul pw z q).mono fun n k s j => (k.and (X.smul z mem)).mono fun i ⟨k, l⟩ => ?_
  refine (excess_le_of_span (tens_subset_span (singleton_subset_iff.2 j) subset_span) subset_span).trans ?_
  rw [union_tens]; refine (excess_union ..).trans ?_
  rwa [excess_eq_zero (S := tens {c} _), add_zero]
  refine tens_subset.2 ?_
  rintro b rfl s j; exact subset_span ⟨_, l ⟨s, j, rfl⟩, by rw [map_mul, (X.scalar mem).odd_eq_self, (X.scalar mem).ev_eq]⟩

theorem exists_terms [Serves K F] {p : α → ℕ → Prop} (demand : ∀ a, ∀ᶠ i in late, p a i) {s : ℕ → F} (m : X.Terms late D fun n => {s n}) (pw : Pos w) :
    ∃ (τ z : ℕ → F) (i : ℕ → ℕ) (g : ℕ → 𝔖), X.Terms late w (fun n => {τ n}) ∧ (∀ η > 0, ∀ᶠ m in late, ‖ev (s m) * od (τ m) - z m‖ ≤ η) ∧
      (∀ a, ∀ᶠ m in late, p a (i m)) ∧ ∀ᶠ m in late, IsUnit (τ m) ∧ z m ∈ span Kᵐᵒᵖ ((g m • ·) '' X.pad (D + w) (i m)) := by
  obtain ⟨c, mem⟩ := X.nonempty pw
  obtain ⟨τ, z, i, g, h, rest⟩ := exists_sequences (fun (τ z : F) i (g : 𝔖) => IsUnit τ ∧ z ∈ span Kᵐᵒᵖ ((g • ·) '' X.pad (D + w) i)) (fun m τ z => ‖ev (s m) * od τ - z‖) p
    (fun η (t : σ → ℚ) τ => Pos t → ∀ᶠ i in late, excess K (X.κ i) (tens {τ} (X.pad t i)) (od '' X.pad (w + t) i) ≤ η) (fun _ _ _ _ l h p => (h p).mono fun _ h => h.trans l)
    fun η η0 A B a b => by
      obtain ⟨θ, θ0, k⟩ := Tower.exists_common mem pw η0
      refine (m pw θ0).mono fun n h => ?_
      obtain ⟨i, k, h, x, y⟩ := (k.and <| h.and <| (a.eventually_all.2 fun a _ => demand a).and <|
        b.eventually_all.2 fun t _ => eventually_imp_distrib_left.2 fun z : Pos t => eventually_sample mem pw z η0).exists
      obtain ⟨τ, j, u, g, e, ne, k⟩ := k _ _ (finite_singleton _) (X.finite ..) h
      obtain ⟨q, mq, v, eq⟩ := k (s n) (mem_singleton _)
      exact ⟨τ, q, i, g, ⟨u, mq⟩, (congrArg norm eq).trans_le ((rank_mul_le_left ..).trans ne), x, fun t m z => y t m z τ j⟩
  exact ⟨τ, z, i, g, fun t η p q => (h η q t).mono fun _ h => h p, rest⟩

variable [NeZero d]

theorem exists_samples [Serves K F] {p : α → ℕ → Prop} (demand : ∀ a, ∀ᶠ i in late, p a i) {s : R} (m : s ∈ X.𝒜 (real D)) (pw : Pos w) :
    ∃ τ, (τ ∈ X.𝒜 (real w) ∧ IsUnit τ) ∧ ∃ (z : ℕ → F) (i : ℕ → ℕ) (g : ℕ → 𝔖), .mk late z = ev s * τ ∧ (∀ a, ∀ᶠ m in late, p a (i m)) ∧
      ∀ᶠ m in late, z m ∈ span Kᵐᵒᵖ ((g m • ·) '' X.pad (D + w) (i m)) := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨τ, z, i, g, terms, near, demand, h⟩ := exists_terms demand (Tower.terms_of_mem m) pw
  refine ⟨od (.mk late τ), ⟨Tower.od_mem_graded_piece (X.mem_of_rat fun t z => X.mk_im_le fun η q => by simpa only [approx_add, approx_rat] using terms z q),
    (Tower.isUnit_mk (h.mono fun _ h => h.1)).map od⟩, z, i, g, ?_, demand, h.mono fun _ h => h.2⟩
  rw [eq_comm, ← sub_eq_zero, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub, ← norm_le_zero_iff]
  exact le_of_forall_gt_imp_ge_of_dense fun η q => le_of_tendsto (UltraPower.tendsto_rank late _) (by simpa only [Pi.sub_apply, Pi.mul_apply] using near η q)

end FormsAsCovers.Blur.ModuleRanks.Fixed
