import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Saturated

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M : System Λ}

theorem Over.nonempty_map (O : Over M fun _ _ => .univ) (neutral : O.N.IsNeutral) (dims : M.DimsMultiply)
    (mul : M.IsMultiplicative) : Nonempty (M.Map O.N) := by
  classical
  have p {ι κ : Type} [Fintype ι] [Fintype κ] (X : M.Sub ι) (Y : M.Sub κ) := O.passes (X := X) (Y := Y) trivial trivial
  have v {ι : Type} [Fintype ι] (X : M.Sub ι) := (p X X).val_eq
  have bound {ι : Type} [Fintype ι] (δ : ι → Λ) {S} (h : M.FinDeg S) :
      O.N.Bound 0 δ (M.deg 0 S) (M.deg δ S - M.deg 0 S) (O.φ S) :=
    p S S (.bound ..) ((mul.degMultiplies 0 h).bound (mul.degMultiplies δ h) h (dims S))
  have keeps {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι ℚ) (B) :
      O.φ (A.infComap t B) = (O.φ A).infComap t (O.φ B) := by
    refine eq_of_le_of_val_le (Sub.le_infComap_iff.2 ⟨(p _ _).le (Sub.infComap_le_left _ _ _),
      (p _ _).mem_hom (Sub.mem_hom_infComap _ _ _)⟩) ?_
    linarith [(p A B (.pair t _) ⟨dims _, dims _, rfl⟩).2.2, v A, v B, v (A.infComap t B),
      val_mapSup_add_val_infComap A t B, val_mapSup_add_val_infComap (O.φ A) t (O.φ B)]
  exact ⟨{ app := O.φ, app_infComap := keeps, val_sub := fun _ _ => by rw [v, v] },
    fun m S => (eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 (p S _ (.hom m 1) (Sub.one_mem_hom_iff_le.2 le_rfl)))
      (by simp [v])).symm,
    fun h => (bound 0 h).finDeg, fun h => ((bound 0 h).le_deg neutral).1,
    fun δ _ h => sub_eq_iff_eq_add'.2 ((bound δ h).le_deg neutral).2⟩

theorem exists_isPerfect (dims : M.DimsMultiply) (mul : M.IsMultiplicative) :
    ∃ N : System Λ, N.IsPerfect ∧ Nonempty (M.Map N) := by
  obtain ⟨O, 𝒲, h, mem⟩ := exists_saturated dims mul.isNeutral
  have v {ι : Type} [Fintype ι] (X : M.Sub ι) := (O.passes (X := X) (Y := X) trivial trivial).val_eq
  have bot (ι) [Fintype ι] : ⊥ ∈ 𝒲 ι := eq_of_le_of_val_le (b := O.φ (⊥ : M.Sub ι)) bot_le (by simp [v]) ▸ mem ⊥
  have top : ⊤ ∈ 𝒲 Unit := eq_of_le_of_val_le (a := O.φ (⊤ : M.Sub Unit)) le_top (by simp [v]) ▸ mem ⊤
  exact ⟨_, h.isPerfect bot top, (O.restrict (h.subsystem bot top) fun _ fin => ⟨fin, mem _⟩).nonempty_map h.neutral dims mul⟩

end FontaineMazurTheory.System
