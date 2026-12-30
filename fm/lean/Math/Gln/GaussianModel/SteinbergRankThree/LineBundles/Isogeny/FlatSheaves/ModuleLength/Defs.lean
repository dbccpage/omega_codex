import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Mathlib.Order.Filter.Finite
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
variable {S M N α : Type} [Ring S] [HasDim S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] {A B : Submodule S M}
  {C : Submodule S N} (f : M →ₗ[S] N)

variable (S M) in
abbrev size : ℝ := realDim (⊤ : Submodule S M)

theorem realDim_le_of_injOn [FinDim C] (h : ∀ x ∈ A, f x ∈ C) (i : ∀ x ∈ A, f x = 0 → x = 0) : realDim A ≤ realDim C :=
  realDim_map_eq i ▸ realDim_mono (Submodule.map_le_iff_le_comap.2 h)

theorem eventually_lt_realDim {s : Set M} {l : Filter α} {B : α → Submodule S M} [∀ i, FinDim (B i)] (h : ∀ x ∈ s, ∀ᶠ i in l, x ∈ B i) {r : ℝ}
    (k : r < realDim (.span S s)) : ∀ᶠ i in l, r < realDim (B i) := by
  obtain ⟨_, m, ⟨t, rfl⟩, k⟩ := exists_fg_lt_realDim k
  obtain ⟨u, a, b⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 m)
  filter_upwards [(Filter.eventually_all_finset u).2 fun x m => h x (a m)] with i m
  exact k.trans_le (realDim_mono ((Submodule.span_le.2 b).trans (Submodule.span_le.2 m)))

variable (S M) in
class Strict : Prop where
  eq_bot {A : Submodule S M} : dim A = 0 → A = ⊥

theorem realDim_eq_zero_iff₂ [Strict S M] [FinDim A] : realDim A = 0 ↔ A = ⊥ :=
  ⟨fun h => Strict.eq_bot (by rw [← ofReal_realDim, h, ENNReal.ofReal_zero]), fun h => h ▸ realDim_bot⟩

theorem Strict.of_injective [Strict S N] (i : Function.Injective f) : Strict S M :=
  ⟨fun h => Submodule.map_injective_of_injective i ((Strict.eq_bot (nonpos_iff_eq_zero.1 (h ▸ dim_map_le f _))).trans (Submodule.map_bot f).symm)⟩

instance [Strict S M] : Strict S (α → M) := ⟨fun {A} h => A.eq_bot_iff.2 fun x m => funext fun a =>
  (Strict.eq_bot (A := A.map (.proj a)) (nonpos_iff_eq_zero.1 (h ▸ dim_map_le _ A))).le ⟨x, m, rfl⟩⟩
instance [Strict S M] : Strict S A := .of_injective A.subtype A.injective_subtype

def hull (A : Submodule S M) : Submodule S M := sSup {B | dim (B.map A.mkQ) = 0}

theorem le_hull_iff : B ≤ hull A ↔ dim (B.map A.mkQ) = 0 := by
  refine ⟨fun h => nonpos_iff_eq_zero.1 ((dim_mono (Submodule.map_mono h)).trans ?_), fun h => le_sSup h⟩
  rw [hull, sSup_eq_iSup', Submodule.map_iSup, dim_iSup_of_directed]
  · exact iSup_le fun B => B.2.le
  refine fun B C => ⟨⟨B.1 ⊔ C.1, nonpos_iff_eq_zero.1 ?_⟩, by simp⟩
  grw [Submodule.map_sup, dim_sup_le, B.2.out, C.2.out, add_zero]

theorem le_hull (A : Submodule S M) : A ≤ hull A := le_hull_iff.2 (by simp)

@[simp] theorem realDim_hull (A : Submodule S M) : realDim (hull A) = realDim A := by
  rw [realDim, ← dim_quot_add _ A, le_hull_iff.1 le_rfl, zero_add, inf_of_le_right (le_hull A), realDim]

theorem le_hull_of_realDim_le [FinDim B] (h : A ≤ B) (k : realDim B ≤ realDim A) : B ≤ hull A := by
  rwa [le_hull_iff, ← ofReal_realDim, ← excess, excess_of_ge h, ENNReal.ofReal_eq_zero, sub_nonpos]

theorem hull_le_comap (h : A ≤ C.comap f) : hull A ≤ (hull C).comap f := by
  rw [← Submodule.map_le_iff_le_comap, le_hull_iff, ← Submodule.map_comp, ← nonpos_iff_eq_zero, ← (le_hull_iff (A := A)).1 le_rfl]
  exact dim_map_le_dim_map fun x _ => by simpa using @h x

instance : Strict S (M ⧸ hull A) := ⟨fun {B} h => by
  obtain ⟨B, rfl⟩ := Submodule.map_surjective_of_surjective (hull A).mkQ_surjective B
  rw [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ, le_hull_iff, ← dim_map_add (A.liftQ (hull A).mkQ (by simp [le_hull])), ← Submodule.map_comp,
    Submodule.liftQ_mkQ, h, zero_add, Submodule.ker_liftQ, Submodule.ker_mkQ, ← nonpos_iff_eq_zero]
  exact (dim_mono inf_le_right).trans (le_hull_iff.1 le_rfl).le⟩
