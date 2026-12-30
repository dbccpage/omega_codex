import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Continuation
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.CountableConditions

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub MeasureTheory

variable [SteinbergRankThree.Datum] {n : ℕ} {k Ω K : Lin} [Tensor k] [Tensor Ω] [Tensor K] [ValuedField K] {Y : Fibre n K} {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι}
  {X : Ω.Sub ι} {𝓜 : Filter (Probe Ω Y)}

theorem IsRange.exists_on : IsRange A → ∃ S : Set Site, S.Countable ∧ ∀ y, On S (A y) := by
  rintro ⟨_, D, κ, _, f, ⟨a, m, e⟩, rfl⟩
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : ι × κ => ⟨D, m p.1 p.2⟩
  exact ⟨S, c, fun y => Class.HasMap.image (e y ▸ FilledFibreForms.on_toMap fun i j => o (i, j) y) (Class.top _)⟩

theorem Algebraic.exists_on (a : Algebraic A) : ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in ae (outer Y), On S (A y) := by
  choose B b s using fun j : ℕ => a _ (Nat.one_div_pos_of_nat (n := j))
  choose S c o using fun j => (b j).exists_on
  refine ⟨_, Set.countable_iUnion c, (Small.ae (f := fun y => Metric.infDist (A y) {X | On (⋃ j, S j) X}) fun ε e => ?_).mono fun y l =>
    ((On.closed _ ι).mem_iff_infDist_zero ⟨⊤, Class.top (On _)⟩).2 (l.antisymm Metric.infDist_nonneg)⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt e
  exact ((s j).weaken l.le).mono fun y => (Metric.infDist_le_dist_of_mem (y := B j y) (by exact On.mono (o j y) (Set.subset_iUnion S j))).trans_eq (dist_comm ..)

namespace Sample
variable (s : Sample 𝓜)
include s

theorem on (h : Continues 𝓜 A X) {S : Set Site} (c : S.Countable) (o : On S X) : ∀ᶠ y in MeasureTheory.ae (outer Y), On S (A y) := by
  obtain ⟨T, t, on⟩ := h.1.exists_on
  obtain ⟨g, fix, d⟩ := GaussianFoundations.exists_copy (T := T \ S) (A := T \ S) c (t.mono Set.sdiff_subset) (t.mono Set.sdiff_subset) Set.disjoint_sdiff_right
  filter_upwards [on, s.unique (On.fixed o fix ▸ h.perm g) h] with y o e using On.of_copy (On.mono o (by simp)) fix d e

theorem exists_map [Complete k] [Complete Ω] [Complete K] (small : IsPart (⊤ : SubField k)) {a : SitedFieldEmbedding k Ω} (χ : SitedFieldEmbedding Ω K)
    (const : ∀ᶠ p in 𝓜, p.emb.comp a = χ.comp a) {Q : Type} {B : Q → Ω.Sub Unit} (gen : a.range.adjoin B = ⊤) (sep : TopologicalSpace.IsSeparable (.range B))
    (fin : ∀ q, ∃ S : Set Site, S.Finite ∧ On S (B q)) (h : ∀ q, ∃ A, Continues 𝓜 A (B q)) :
    ∃ φ : Y.Pt → SitedFieldEmbedding Ω K, (∀ y, (φ y).comp a = χ.comp a) ∧ ∀ q, Continues 𝓜 (φ · (B q)) (B q) := by
  classical
  obtain ⟨J, sub, count, dense⟩ := sep.exists_countable_dense_subset
  have := count.to_subtype
  have this (j : J) : ∃ A, Continues 𝓜 A j.1 ∧ ∃ S : Set Site, S.Finite ∧ On S j.1 ∧ ∀ y, On S (A y) := by
    obtain ⟨q, e⟩ := sub j.2
    obtain ⟨⟨S, f, o⟩, A, h⟩ := e ▸ And.intro (fin q) (h q)
    have e : A =ᶠ[MeasureTheory.ae (outer Y)] fun y => if On S (A y) then A y else χ j.1 := (s.on h f.countable o).mono (by simp +contextual)
    exact ⟨_, ⟨h.1.congr e, (h.2.and e).mono fun _ h => (congrArg rk h.2).symm.trans h.1, fun ε p => ((h.3 ε p).and (s.ae e)).mono fun _ h => h.2 ▸ h.1⟩, S, f, o,
      fun y => by split; exacts [‹_›, χ.on o]⟩
  choose A h on using this
  have all : ⊤ ≤ a.range.adjoin fun j : J × Unit => j.1.1 := gen.ge.trans <| SubField.adjoin_le_adjoin fun q =>
    closure_minimal (fun X m => by exact SubField.adjoin_self a.range (fun j : J × Unit => j.1.1) (⟨X, m⟩, ())) ((a.range.adjoin fun j : J × Unit => j.1.1).closed Unit) (dense ⟨q, rfl⟩)
  have type := Local.Ranks.eventually_sameType (l := MeasureTheory.ae (outer Y)) small (a := a) (u := χ.comp a) (A := fun j : J × Unit => j.1.1)
    (v := fun y j => A j.1 y) (by simpa using on) (by fun_prop) (.of_forall fun y j => continuous_const (y := A j y)) fun m p q Z => by
      have c := Continues.pi (A := fun y i => perm (p i) (A (q i).1 y)) s fun i => (h (q i).1).perm (p i)
      filter_upwards [c.2, s.ae_exc_eq c (.const (X := a Z) (C := χ.comp a Z) (const.mono fun _ h => congr($h Z)) (by simp))] with y r e
      rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at e; linarith
  have this (y) : ∃ φ : SitedFieldEmbedding Ω K, φ.comp a = χ.comp a ∧ (SameType (a.transfer (χ.comp a)) (fun j : J × Unit => j.1.1) (A ·.1 y) → ∀ j : J, A j y = φ j.1) := by
    by_cases t : SameType (a.transfer (χ.comp a)) (fun j : J × Unit => j.1.1) (A ·.1 y)
    · obtain ⟨σ, p, q⟩ := t.exists_emb
      exact ⟨σ.after (.id _) fun _ _ _ => all trivial, SitedFieldEmbedding.ext fun _ _ X => (p _ (a.range_self X)).trans (by simp), fun _ j => (q (j, ())).symm⟩
    exact ⟨χ, rfl, t.elim⟩
  choose φ c e using this
  refine ⟨φ, c, fun q => (s.isClosed φ).closure_subset_iff.2 (fun X m => ?_) (dense ⟨q, rfl⟩)⟩
  replace e := type.mono fun y t => e y t ⟨X, m⟩
  exact ⟨(h _).1.congr e, by simp, fun ε p => (((h ⟨X, m⟩).3 ε p).and (s.ae e)).mono fun _ h => by simpa only [h.2] using h.1⟩

end SteinbergForms.Filling.Map.Sample
