import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Group
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.ReadingHypotheses

noncomputable section

open Real FontaineMazurTheory.Traces Function CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.Scale

variable {I J : Type*} (S : Scale I) {P : I → Points} (β : ∀ i, (P i).Pairing) {A C D : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]

structure IsTightFor (f : ∀ i, A i →+ C i) (Z : ∀ i, (P i).Point (A i)) : Prop where
  onto : ∀ i, Surjective (f i)
  self : S.Arrow (fun _ a => a) Z Z
  short : S.Short fun i => ‖Z i ∔ (P i).info (f i)‖

structure IsSection (f : ∀ i, A i →+ C i) (Z : ∀ i, (P i).Point (A i)) : Prop extends S.IsTightFor f Z where
  pole : S.Small fun i => (β i).pair ((P i).noise (f i)) (Z i)

variable {S β} {f : ∀ i, A i →+ C i} {Z Z' : ∀ i, (P i).Point (A i)}

theorem _root_.FontaineMazurTheory.Fine.mass_info_of_surjective (P : Points) {A C : Type} [AddCommGroup A] [Finite A]
    [AddCommGroup C] {f : A →+ C} (onto : Surjective f) : P.mass (P.info f) = log (Nat.card C) := by
  rw [P.mass_info (isUniform_addMonoidHom f), logRange_of_surjective onto]

namespace IsTightFor

variable (h : S.IsTightFor f Z)
include h

theorem isCrudeSubgroup : S.IsCrudeSubgroup₂ Z :=
  h.self.isCrudeSubgroup_of_short (fun i => (f i).ker) (by simpa only [Points.info_eq_infoMod_ker] using h.short)

theorem mass [S.Moderate A] : S.Small fun i => |(P i).mass (Z i) + log (Nat.card (C i))| := by
  have short : S.Short fun i => dist (Z i ∔ (P i).info (f i)) 0 := h.short
  simpa [mass_info_of_surjective _ (h.onto _)] using short.small_mass

theorem near (k : S.Short fun i => dist (Z i) (Z' i)) : S.IsTightFor f Z' :=
  ⟨h.onto, (h.isCrudeSubgroup.near k).self, (h.short.add k).mono (fun _ => EuclideanCone.norm_nonneg _) fun i => by
    have a := dist_triangle_left (Z' i ∔ (P i).info (f i)) 0 (Z i ∔ (P i).info (f i))
    have b := dist_coneAdd_coneAdd_le (Z i) ((P i).info (f i)) (Z' i) ((P i).info (f i))
    simp only [← EuclideanCone.norm_def, dist_self] at a b
    linarith⟩

theorem pull {T : Scale J} {p : J → I} (hp : S.Pulls T p) : T.IsTightFor (fun j => f (p j)) fun j => Z (p j) :=
  ⟨fun _ => h.onto _, h.self.pull p hp, hp h.short⟩

theorem dim_group [S.Moderate A] [∀ i, (β i).IsLocal] (E : Elements S β) : E.dim (E.group Z) = E.entropy C := by
  have := h.isCrudeSubgroup
  rw [E.dim_group, ← E.value_neg]
  exact E.value_eq h.mass fun i => by rw [← neg_add', abs_neg]

theorem isSection [m : S.Moderate A] {V : I → Type} [∀ i, Fintype (V i)] {β : ∀ i, V i → (P i).Pairing}
    (pole : S.Small fun i => 𝔼 v, (β i v).pair ((P i).noise (f i)) (Z i)) :
    (S.average V).IsSection (fun j => β j.1 j.2) (fun j => f j.1) fun j => Z j.1 := by
  have low : S.Small fun i => -⟪(P i).noise (f i), Z i⟫ := small_of_elements (fun i => (P i).innerPairing) fun E => by
    have := h.isCrudeSubgroup
    have := m.of_surjective _ h.onto
    simpa [E.dim_group_inf_ker] using E.dim_nonneg (E.group Z ⊓ (E.map f).ker)
  exact ⟨h.pull Small.average, .average_of_expect pole (low.average.mono fun j => neg_le_neg (Points.Pairing.inner_le_pair ..))⟩

end IsTightFor

namespace IsSection

variable (h : S.IsSection β f Z)
include h

theorem pull {T : Scale J} {p : J → I} (hp : S.Pulls T p) :
    T.IsSection (fun j => β (p j)) (fun j => f (p j)) fun j => Z (p j) := ⟨h.toIsTightFor.pull hp, hp h.pole⟩

variable [m : S.Moderate A] (E : Elements S β)

theorem eq_zero (x) (mem : x ∈ E.group Z) (zero : E.map f x = 0) : x = 0 := by
  have := h.isCrudeSubgroup
  have := m.of_surjective _ h.onto
  have bot := (E.dim_nonpos_iff _).1 ((E.dim_group_inf_ker Z f).trans_le (E.value_nonpos h.pole))
  exact bot.le ⟨mem, zero⟩

variable [∀ i, (β i).IsLocal]

theorem exists_mem (y) : ∃ x ∈ E.group Z, E.map f x = y := by
  have := h.isCrudeSubgroup
  have := m.of_surjective _ h.onto
  exact E.surjOn_of_injOn _ ⊤ _ (by simp) (h.eq_zero E) (by simp [h.dim_group E]) y trivial

end IsSection

variable [∀ i, Finite (C i)] [S.Moderate A] [S.Moderate C] [∀ i, (β i).IsLocal] {Z : ∀ i, (P i).Point (A i × C i)}

theorem IsSection.exists_form (h : S.IsSection β (fun _ => .fst _ _) Z) (E : Elements S β) :
    ∃ l, E.IsDefHom l ∧ ∀ x r, E.pair x r ∈ E.group Z ↔ l x = r := by
  have := h.isCrudeSubgroup
  obtain ⟨l, hl, e⟩ := E.exists_eq_graph (E.group Z) (h.dim_group E).ge
    ((E.dim_group_inf_ker Z _).trans_le (E.value_nonpos h.pole))
  exact ⟨l, hl, by simp [e]⟩

theorem IsSection.exists_vector (h : S.IsSection β (fun _ => .snd _ _) Z) (E : Elements S β) :
    ∃ u, E.IsDefHom u ∧ ∀ x z, E.pair x z ∈ E.group Z ↔ u z = x := by
  have := h.isCrudeSubgroup
  obtain ⟨u, hu, e⟩ := E.exists_hom_of_dim (E.group Z) E.snd E.fst (h.dim_group E).ge
    ((E.dim_group_inf_ker Z _).trans_le (E.value_nonpos h.pole)) fun _ a b => E.prod_ext (by simpa) (by simpa)
  exact ⟨u, hu, by simp [e]⟩

end FontaineMazurTheory.Fine.Scale
