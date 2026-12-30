import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Basic

namespace RamanujanBound.Formal
open Submodule Function ENNReal

variable {R S M N P : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]

namespace Rank

variable (R) in
def sp (l : List M) : Submodule R M := span R {x | x ∈ l}

theorem listSpan_le₂ {l : List M} {A : Submodule R M} : sp R l ≤ A ↔ ∀ x ∈ l, x ∈ A := span_le
@[simp] theorem listSpan_nil₃ : sp R ([] : List M) = ⊥ := by simp [sp]
@[simp] theorem listSpan_cons₃ (x : M) (l : List M) : sp R (x :: l) = (R ∙ x) ⊔ sp R l := eq_of_forall_ge_iff fun _ => by simp [listSpan_le₂]
@[simp] theorem listSpan_append₃ (l m : List M) : sp R (l ++ m) = sp R l ⊔ sp R m := by induction l <;> simp [sup_assoc, *]
theorem fg_listSpan₂ (l : List M) : (sp R l).FG := fg_span l.finite_toSet

variable [RankRing R] [RankRing S] {A B : Submodule R M} {x y : M} {l m : List M}

noncomputable def cost (A : Submodule R M) (x : M) : ℝ≥0∞ := ⨅ a : {a : R // x - a • x ∈ A}, .ofReal (rk a.1)

theorem cost_addedDimension_le_rank {a : R} (h : x - a • x ∈ A) : cost A x ≤ .ofReal (rk a) := iInf_le_of_le ⟨a, h⟩ le_rfl

theorem cost_dimIncrement_exchange (A : Submodule R M) (x y : M) : cost A y + cost (A ⊔ R ∙ y) x ≤ cost A x + cost (A ⊔ R ∙ x) y := by
  refine le_iInf_add_iInf fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_
  obtain ⟨z, hz, _, hd, e⟩ := mem_sup.1 hb
  obtain ⟨d, rfl⟩ := mem_span_singleton.1 hd
  have r : (1 - b) • y - (d * a) • x ∈ A := by
    convert A.add_mem hz (A.smul_mem d ha) using 1
    rw [sub_smul, one_smul, ← e, smul_sub, mul_smul]; abel
  obtain ⟨g, hg⟩ := exists_rk_sub_le a d
  generalize d * a = c at r hg
  obtain ⟨h, hh⟩ := RankRing.regular c
  have u : y - (b + c * (h * (1 - b))) • y ∈ A := by
    convert A.sub_mem r (A.smul_mem (c * h) r) using 1
    rw [smul_sub, smul_smul _ c, hh, add_smul, smul_smul, mul_assoc, sub_smul, one_smul]; abel
  have v : x - (a - g * c) • x ∈ A ⊔ R ∙ y := by
    convert add_mem_sup (A.sub_mem ha (A.smul_mem g r)) (smul_mem _ (g * (1 - b)) (mem_span_singleton_self y)) using 1
    rw [smul_sub, smul_smul, smul_smul, sub_smul]; abel
  refine (add_le_add (cost_addedDimension_le_rank u) (cost_addedDimension_le_rank v)).trans ?_
  rw [← ofReal_add (rk_nonneg _) (rk_nonneg _), ← ofReal_add (rk_nonneg _) (rk_nonneg _)]
  exact ofReal_le_ofReal (by linarith [rk_add_le b (c * (h * (1 - b))), rk_mul_le_left c (h * (1 - b))])

noncomputable def totalDimensionIncrementCost : Submodule R M → List M → ℝ≥0∞
  | _, [] => 0
  | A, x :: l => cost A x + totalDimensionIncrementCost (A ⊔ R ∙ x) l

theorem cost_dimIncrements_perm (h : l.Perm m) : totalDimensionIncrementCost A l = totalDimensionIncrementCost A m := by
  induction h generalizing A with
  | nil => rfl
  | cons x _ ih => simp only [totalDimensionIncrementCost, ih]
  | swap x y l => simp only [totalDimensionIncrementCost, ← add_assoc, sup_right_comm A (R ∙ x), (cost_dimIncrement_exchange A x y).antisymm (cost_dimIncrement_exchange A y x)]
  | trans _ _ a b => exact a.trans b

theorem cost_dimIncrements_append : totalDimensionIncrementCost A (l ++ m) = totalDimensionIncrementCost A l + totalDimensionIncrementCost (A ⊔ sp R l) m := by
  induction l generalizing A <;> simp [totalDimensionIncrementCost, add_assoc, sup_assoc, *]

theorem cost_dimIncrements_eq_zero (h : sp R l ≤ A) : totalDimensionIncrementCost A l = 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons x l ih =>
    rw [listSpan_cons₃, sup_le_iff] at h
    simpa [totalDimensionIncrementCost, ih (le_sup_of_le_left h.2)] using cost_addedDimension_le_rank (A := A) (x := x) (a := 0) (by simpa using h.1)

theorem cost_dimIncrements_le_add (m : List M) : totalDimensionIncrementCost A l ≤ totalDimensionIncrementCost A m + totalDimensionIncrementCost (A ⊔ sp R m) l := by
  rw [← cost_dimIncrements_append, cost_dimIncrements_perm List.perm_append_comm, cost_dimIncrements_append]; exact le_self_add

theorem cost_dimIncrements_mono (h : sp R l ≤ sp R m) : totalDimensionIncrementCost A l ≤ totalDimensionIncrementCost A m := by
  simpa [cost_dimIncrements_eq_zero (le_sup_of_le_right h)] using cost_dimIncrements_le_add (A := A) (l := l) m

section
variable [Module S N] {σ : R →+* S}

theorem cost_dimIncrements_map_le (r : ∀ a, rk (σ a) = rk a) (f : M →ₛₗ[σ] N) {B : Submodule S N} (h : A ≤ B.comap f) : totalDimensionIncrementCost B (l.map f) ≤ totalDimensionIncrementCost A l := by
  induction l generalizing A B with
  | nil => exact le_rfl
  | cons x l ih =>
    exact add_le_add (le_iInf fun a => r a ▸ cost_addedDimension_le_rank (by simpa using h a.2))
      (ih (sup_le (h.trans (comap_mono le_sup_left)) ((span_singleton_le_iff_mem _ _).2 (mem_sup_right (mem_span_singleton_self (f x))))))

theorem le_dimIncrements_map_for_cost (s : Surjective σ) (r : ∀ a, rk (σ a) = rk a) (f : M →ₛₗ[σ] N) {B : Submodule S N} (h : B.comap f ≤ A) :
    totalDimensionIncrementCost A l ≤ totalDimensionIncrementCost B (l.map f) := by
  induction l generalizing A B with
  | nil => exact le_rfl
  | cons x l ih =>
    refine add_le_add (le_iInf fun ⟨a, ha⟩ => ?_) (ih fun y hy => ?_)
    · obtain ⟨a, rfl⟩ := s a
      exact (r a).symm ▸ cost_addedDimension_le_rank (h (by simpa using ha))
    · obtain ⟨z, hz, _, hd, e⟩ := mem_sup.1 (mem_comap.1 hy)
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 hd
      obtain ⟨a, rfl⟩ := s a
      exact mem_sup.2 ⟨y - a • x, h (by simpa [← e]), _, smul_mem _ a (mem_span_singleton_self x), by simp⟩
end

theorem cost_exists_dimIncrements_le_add [Module R N] (f : N →ₗ[R] M) (A : Submodule R M) (l : List M) {ε : ℝ≥0∞} (h : ε ≠ 0) :
    ∃ m : List N, totalDimensionIncrementCost (A ⊔ sp R (m.map f)) l ≤ totalDimensionIncrementCost (A ⊔ f.range) l + ε := by
  induction l generalizing A ε with
  | nil => exact ⟨[], by simp [totalDimensionIncrementCost]⟩
  | cons x l ih =>
    have h : ε / 2 ≠ 0 := by simpa
    obtain ⟨m, hm⟩ := ih (A ⊔ R ∙ x) h
    have t : cost (A ⊔ f.range) x ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top (cost_addedDimension_le_rank (a := 1) (by simp))
    obtain ⟨⟨a, ha⟩, lt⟩ := iInf_lt_iff.1 (lt_add_right t h)
    obtain ⟨z, hz, _, ⟨y, rfl⟩, e⟩ := mem_sup.1 ha
    refine ⟨y :: m, ?_⟩
    rw [totalDimensionIncrementCost, totalDimensionIncrementCost, ← ENNReal.add_halves ε, add_add_add_comm, sup_right_comm A f.range]
    refine add_le_add ((cost_addedDimension_le_rank (a := a) ?_).trans lt.le) (le_trans ?_ hm)
    · exact e ▸ add_mem_sup hz (subset_span (by simp))
    · have := cost_dimIncrements_map_le (l := l) (A := A ⊔ (R ∙ x) ⊔ sp R (m.map f)) (B := A ⊔ sp R ((y :: m).map f) ⊔ R ∙ x) (fun _ => rfl) .id
        (by rw [comap_id, sup_right_comm]; gcongr; simp)
      simpa using this

end Rank
open Rank

@[irreducible] noncomputable def dim (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [RankRing R] : ℝ≥0∞ :=
  ⨆ l : List M, totalDimensionIncrementCost (⊥ : Submodule R M) l

variable [RankRing R]

theorem Rank.dim_def : dim R M = ⨆ l : List M, totalDimensionIncrementCost (⊥ : Submodule R M) l := by rw [dim]
theorem Rank.totalDimensionIncrementCost_le_dim (l : List M) : totalDimensionIncrementCost (⊥ : Submodule R M) l ≤ dim R M := by rw [dim]; exact le_iSup _ l

theorem dim_le_of_semilinear_injective [RankRing S] [Module S N] {σ : R →+* S} (s : Surjective σ) (r : ∀ a, rk (σ a) = rk a)
    (f : M →ₛₗ[σ] N) (h : Injective f) : dim R M ≤ dim S N :=
  dim_def.trans_le (iSup_le fun _ => (le_dimIncrements_map_for_cost s r f (LinearMap.ker_eq_bot.2 h).le).trans (totalDimensionIncrementCost_le_dim _))

theorem dim_le_of_semilinear_surjective [RankRing S] [Module S N] {σ : R →+* S} (r : ∀ a, rk (σ a) = rk a)
    (f : M →ₛₗ[σ] N) (h : Surjective f) : dim S N ≤ dim R M :=
  dim_def.trans_le (iSup_le (h.list_map.forall.2 fun _ => (cost_dimIncrements_map_le r f bot_le).trans (totalDimensionIncrementCost_le_dim _)))

variable [Module R N] [Module R P]

theorem dim_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Exact f g) (i : Injective f) (s : Surjective g) : dim R N = dim R M + dim R P := by
  have k : g.ker = f.range := h.linearMap_ker_eq
  refine le_antisymm (dim_def.trans_le (iSup_le fun l => ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)) ?_
  · obtain ⟨m, hm⟩ := cost_exists_dimIncrements_le_add f ⊥ l (ε := ε) (by simpa using e.ne')
    rw [add_assoc]
    refine (cost_dimIncrements_le_add (m.map f)).trans (add_le_add ((cost_dimIncrements_map_le (fun _ => rfl) f bot_le).trans (totalDimensionIncrementCost_le_dim _)) (hm.trans ?_))
    exact add_le_add ((le_dimIncrements_map_for_cost surjective_id (fun _ => rfl) g (le_sup_of_le_right k.le)).trans (totalDimensionIncrementCost_le_dim _)) le_rfl
  · rw [dim_def (M := M), dim_def (M := P)]
    refine iSup_add_iSup_le fun l => s.list_map.forall.2 fun m => le_trans ?_ (totalDimensionIncrementCost_le_dim (l.map f ++ m))
    rw [cost_dimIncrements_append]
    exact add_le_add (le_dimIncrements_map_for_cost surjective_id (fun _ => rfl) f (LinearMap.ker_eq_bot.2 i).le)
      (cost_dimIncrements_map_le (fun _ => rfl) g (by simp [listSpan_le₂, h.apply_apply_eq_zero]))

theorem Rank.dim_le_iff {A : Submodule R M} {c : ℝ≥0∞} : dim R A ≤ c ↔ ∀ l, sp R l ≤ A → totalDimensionIncrementCost (⊥ : Submodule R M) l ≤ c := by
  refine ⟨fun h l s => ?_, fun h => dim_def.trans_le (iSup_le fun l => ?_)⟩
  · have := (cost_dimIncrements_map_le (B := ⊥) (l := l.attachWith _ (listSpan_le₂.1 s)) (fun _ => rfl) A.subtype bot_le).trans ((totalDimensionIncrementCost_le_dim _).trans h)
    simpa using this
  · exact (le_dimIncrements_map_for_cost surjective_id (fun _ => rfl) A.subtype A.ker_subtype.le).trans (h _ (listSpan_le₂.2 (List.forall_mem_map.2 fun x _ => x.2)))

theorem Rank.dim_listSpan_eq_totalDimensionIncrement (l : List M) : dim R (sp R l) = totalDimensionIncrementCost (⊥ : Submodule R M) l :=
  le_antisymm (dim_le_iff.2 fun _ => cost_dimIncrements_mono) (dim_le_iff.1 le_rfl l le_rfl)

theorem Rank.dim_singleton (x : M) : dim R (R ∙ x) = cost (⊥ : Submodule R M) x := by
  have := dim_listSpan_eq_totalDimensionIncrement (R := R) [x]
  rwa [listSpan_cons₃, listSpan_nil₃, sup_bot_eq, totalDimensionIncrementCost, totalDimensionIncrementCost, add_zero] at this

end RamanujanBound.Formal
