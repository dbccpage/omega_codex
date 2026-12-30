import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingMatrixCoefficient
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.DefinableDimension

noncomputable section

open MeasureTheory Finset FontaineMazurTheory.Traces FontaineMazurTheory.Character

namespace FontaineMazurTheory.Fine

theorem mem_sup_range {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {s : Finset J} {u : J → X →+ Y} {y : Y} :
    y ∈ s.sup (fun j => (u j).range) ↔ ∃ z : J → X, ∑ j ∈ s, u j (z j) = y := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · have : s.sup (fun j => (u j).range) ≤ (∑ j ∈ s, (u j).comp (Pi.evalAddMonoidHom (fun _ => X) j)).range :=
      Finset.sup_le fun j hj => by
        rintro _ ⟨z, rfl⟩
        exact ⟨Pi.single j z, by simp [Pi.single_apply, apply_ite, hj]⟩
    simpa using this h
  · rintro ⟨z, rfl⟩
    exact sum_mem fun j hj => le_sup (f := fun j => (u j).range) hj ⟨_, rfl⟩

theorem exists_sum_eq_zero_of_mem {J X Y : Type*} [DecidableEq J] [AddCommGroup X] [AddCommGroup Y] {s t : Finset J}
    {u : J → X →+ Y} {a : J} (out : a ∉ s) (le : insert a s ⊆ t) {x : X} (h : u a x ∈ s.sup fun j => (u j).range) :
    ∃ z : J → X, z a = x ∧ ∑ j ∈ t, u j (z j) = 0 := by
  obtain ⟨z, hz⟩ := mem_sup_range.1 h
  refine ⟨fun j => if j ∈ s then -z j else if j = a then x else 0, by simp [out], ?_⟩
  rw [← sum_subset le (by simp +contextual), sum_insert out, sum_congr rfl (g := fun j => -u j (z j)) (by simp +contextual)]
  simp [out, hz]

namespace Elements

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)
  {A R : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (R i)] [S.Moderate A] [S.Moderate R]

theorem dim_add_rank_le (X : AddSubgroup (E.El A)) [E.IsDef X] (u : E.El R →+ E.El A) (w : E.El R →+ E.El R)
    [E.IsDefHom u] [E.IsDefHom w] (h : ∀ z, u z ∈ X → w z = 0) : E.dim X + E.rank w ≤ E.dim (u.range ⊔ X) := by
  have : E.rank u = E.dim u.range := rfl
  linarith [E.dim_sup_add_dim_inf u.range X, E.dim_comap X u, E.dim_mono (X := X.comap u) (X' := w.ker) h,
    E.rank_add_dim_ker u, E.rank_add_dim_ker w]

section

variable {J : Type} (s : Finset J) (u : J → E.El R →+ E.El A) (w : J → E.El R →+ E.El R)

abbrev valued : AddSubgroup (E.El fun i => A i × R i) := s.sup fun j => (E.both (u j) (w j)).range

theorem map_fst_valued : (E.valued s u w).map E.fst = s.sup fun j => (u j).range := by
  ext y; simp [mem_sup_range]

theorem dim_valued_eq_iff [∀ j, E.IsDefHom (u j)] [∀ j, E.IsDefHom (w j)] :
    E.dim (E.valued s u w) = E.dim (s.sup fun j => (u j).range) ↔
      ∀ z : J → E.El R, ∑ j ∈ s, u j (z j) = 0 → ∑ j ∈ s, w j (z j) = 0 := by
  rw [← E.map_fst_valued s u w, ← (E.dim_map_le _ _).ge_iff_eq', E.le_dim_map_iff]
  have (z : J → E.El R) : ∑ j ∈ s, E.pair (u j (z j)) (w j (z j)) = E.pair (∑ j ∈ s, u j (z j)) (∑ j ∈ s, w j (z j)) :=
    E.prod_ext (by simp) (by simp)
  simp +contextual [mem_sup_range, this]

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure]

theorem exists_reading_infinitesimal_rank (u : K → E.El R →+ E.El A) (l : E.El A →+ E.El R) (M : ℂ →+ E.El R →+ E.El R)
    [∀ k, E.IsDefHom (u k)] [E.IsDefHom l] [∀ c, E.IsDefHom (M c)] (mul : ∀ a b z, M (a * b) z = M a (M b z))
    (inv : ∀ {J : Type} (s : Finset J) (k : J → K) (b : J → ℂ) κ,
      E.dim (E.valued s (fun j => u (k j * κ)) fun j => M (b j)) = E.dim (E.valued s (fun j => u (k j)) fun j => M (b j)))
    {s : ℕ} (big : E.entropy A < (s + 1) * E.rank (M 1)) {F : K → ℂ} (meas : Measurable F) {C : ℝ}
    (hF : ∀ᵐ k ∂μ, (∀ z, l (u k z) = M (F k) z) ∧ ‖F k‖ ≤ C) :
    ∃ f : K → ℂ, Continuous f ∧ Module.rank ℂ (translates f) ≤ s ∧
      ∀ k (n : ℕ), n * E.rank (l.comp (u k) - M (f k)) ≤ E.entropy A := by
  have span {J : Type} (s : Finset J) (k : J → K) (κ) :
      E.dim (s.sup fun j => (u (k j * κ)).range) = E.dim (s.sup fun j => (u (k j)).range) := by
    rw [← (E.dim_valued_eq_iff s (fun j => u (k j * κ)) fun _ => M 0).2 (by simp), inv s k (fun _ => 0),
      (E.dim_valued_eq_iff s (fun j => u (k j)) fun _ => M 0).2 (by simp)]
  let Ann (m) (k : Fin m → K) : Submodule ℂ (Fin m → ℂ) :=
    { carrier := {b | ∀ z : Fin m → E.El R, ∑ j, u (k j) (z j) = 0 → ∑ j, M (b j) (z j) = 0}
      zero_mem' := by simp
      add_mem' h h' z e := by simp [sum_add_distrib, h z e, h' z e]
      smul_mem' c b h z e := by simp [mul, ← map_sum, h z e] }
  obtain ⟨f, cont, rank, ae, rel⟩ := exists_coefficient (Reads := fun k b => ∀ z, l (u k z) = M b z) (s := s) meas hF Ann
    (fun m k κ b h => (E.dim_valued_eq_iff univ (fun j => u (k j)) fun j => M (b j)).1 <| by
      rw [← inv _ _ _ κ, ← span _ _ κ, dim_valued_eq_iff]
      exact fun z e => by simp only [← h, ← map_sum, e, map_zero])
    fun m k top => by
      have (t : Finset (Fin m)) : #t * E.rank (M 1) ≤ E.dim (t.sup fun j => (u (k j)).range) := by
        induction t using Finset.induction with
        | empty => simp
        | insert a t out ih =>
          have := E.dim_add_rank_le (t.sup fun j => (u (k j)).range) (u (k a)) (M 1) fun x h => by
            obtain ⟨z, rfl, e⟩ := exists_sum_eq_zero_of_mem (u := fun j => u (k j)) out (subset_univ _) h
            have := (top ▸ Submodule.mem_top : Pi.single a 1 ∈ Ann m k) z e
            rwa [sum_eq_single a (by simp +contextual) (by simp), Pi.single_eq_same] at this
          rw [sup_insert, card_insert_of_notMem out]; push_cast; linarith
      have := lt_of_mul_lt_mul_right (((this univ).trans (E.dim_le _)).trans_lt big) (E.rank_nonneg _)
      rw [card_univ, Fintype.card_fin] at this
      exact Nat.lt_succ_iff.1 (mod_cast this)
  refine ⟨f, cont, rank, fun k₀ n => ?_⟩
  obtain ⟨k, hk⟩ := exists_general_position ae k₀
  refine le_trans ?_ (E.dim_le ((range n).sup fun j => (u (k j)).range))
  induction n with
  | zero => simp
  | succ n ih =>
    have last : k n * ((k n)⁻¹ * k₀) = k₀ := by simp
    have good := (hk · n)
    generalize (k n)⁻¹ * k₀ = κ at last good
    have := E.dim_add_rank_le ((range n).sup fun j => (u (k j * κ)).range) (u (k n * κ)) (l.comp (u k₀) - M (f k₀))
      fun x h => by
        obtain ⟨z, rfl, e⟩ := exists_sum_eq_zero_of_mem (u := fun j => u (k j * κ)) notMem_range_self range_add_one.ge h
        have r := rel (n + 1) (fun j => k j * κ) (z ·) ((sum_range _).symm.trans e)
        have e := congrArg l e
        rw [← sum_range fun j => M (f (k j * κ)) (z j), sum_range_succ, last] at r
        rw [map_sum, sum_range_succ, last, sum_congr rfl fun j hj => good j (mem_range.1 hj) _, map_zero] at e
        exact sub_eq_zero.2 (add_left_cancel (e.trans r.symm))
    rw [← span _ _ κ] at ih ⊢
    rw [range_add_one, sup_insert]; push_cast; linarith

end Elements

end FontaineMazurTheory.Fine
