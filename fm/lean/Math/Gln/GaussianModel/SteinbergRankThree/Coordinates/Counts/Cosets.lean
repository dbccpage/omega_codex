import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.RowLatticeVolume
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology

variable [Datum] {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} {m m' n : ℕ}

structure Represents (γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (m' m : ℕ) (a : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) : Prop where
  card : (n + 1 : ℝ) = (ℓ ^ (3 * m) / (‖γ.det‖ * ℓ ^ (3 * m'))) ^ 3
  mem (s) : a s ∈ matricesWithRowsInSubgroup m
  cover : ∀ b ∈ matricesWithRowsInSubgroup m, ∃ s, ∃ c ∈ matricesWithRowsInSubgroup m', b = c * γ + a s

theorem exists_represents (d : γ.det ≠ 0) (h : Inside γ m' m) : ∃ (n : ℕ) (a : Fin (n + 1) → _), Represents γ m' m a := by
  let _ : MeasurableSpace Row := borel _
  have : BorelSpace Row := ⟨rfl⟩
  let μ : MeasureTheory.Measure Row := .addHaar
  let H := (levelSubgroup₈ m').map (Matrix.vecMulLinear γ).toAddMonoidHom
  have o : IsOpen (H : Set Row) := (Matrix.vecMulLinear γ).isOpenMap_of_finiteDimensional
    (fun x => ⟨Matrix.vecMul x γ⁻¹, by simp [d]⟩) _ (RowVolume.isOpen_rowBall m')
  have : CompactSpace (levelSubgroup₈ m) := isCompact_iff_compactSpace.1 (RowVolume.coe_rowLevelSubgroup m ▸ isCompact_closedBall ..)
  let Q := levelSubgroup₈ m ⧸ H.addSubgroupOf (levelSubgroup₈ m)
  have : Finite Q := AddSubgroup.quotient_finite_of_isOpen _ (o.preimage continuous_subtype_val)
  have := Fintype.ofFinite Q
  have cover (x) (l : x ∈ levelSubgroup₈ m) : ∃ s : Q, x - s.out ∈ H :=
    ⟨(⟨x, l⟩ : levelSubgroup₈ m), (QuotientAddGroup.eq_iff_sub_mem (N := H.addSubgroupOf (levelSubgroup₈ m))).1 (QuotientAddGroup.out_eq' _).symm⟩
  have e := RowVolume.eq_card_mul μ o (C := levelSubgroup₈ m) (AddSubgroup.map_le_iff_le_comap.2 h) (fun s : Q => s.out) (fun s => s.out.2)
    (fun s t h => by simpa using (QuotientAddGroup.eq_iff_sub_mem (N := H.addSubgroupOf (levelSubgroup₈ m)) (x := s.out) (y := t.out)).2 h) cover
  rw [show μ.real H = _ from RowVolume.image_vecMul μ d (levelSubgroup₈ m'), RowVolume.measureReal_levelSubgroup μ m, RowVolume.measureReal_levelSubgroup μ m', ← mul_assoc ‖_‖, ← mul_assoc,
    mul_left_inj' (RowVolume.measureReal_rowBall_pos μ 0).ne'] at e
  obtain ⟨n, c⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := Fin 3 → Q))
  let q := Fintype.equivFinOfCardEq c
  refine ⟨n, fun s => .of fun j => (q.symm s j).out.1, ?_, fun s j => (q.symm s j).out.2, fun b l => ?_⟩
  · rw [e, mul_div_cancel_right₀ _ (by simp [d, NeZero.ne]), ← Nat.cast_add_one, ← c]; simp
  · choose s x l e using fun j => cover _ (l j)
    refine ⟨q s, .of x, l, funext fun j => ?_⟩
    rw [q.symm_apply_apply]; exact eq_add_of_sub_eq (e j).symm

theorem det_matL_ne_zero (δ : Dˣ) : (matL δ.1).det ≠ 0 := (unitMat δ).det_ne_zero

theorem eventually_represents (δ : Dˣ) {V : Set Addr} (hV : V ∈ 𝓝 0) : ∀ᶠ m' in atTop, ∀ m, Inside (matL δ) m' m →
    ∃ (n : ℕ) (a : Fin (n + 1) → D), (Represents (matL δ) m' m fun s => matL (a s)) ∧ ∀ s, addr (a s) ∈ V := by
  filter_upwards [eventually_exists_site ((continuous_mul_const (addr δ.1)).tendsto' 0 0 (zero_mul _) hV)] with m' k m h
  obtain ⟨n, b, r⟩ := exists_represents (det_matL_ne_zero δ) h
  choose a x y using fun s => k (b s * matL δ⁻¹.1) 0
  have e (s) : matL (a s * δ) = (matL (a s) - b s * matL δ⁻¹.1) * matL δ + b s := by
    rw [sub_mul, mul_assoc, ← map_mul matL δ⁻¹.1, Units.inv_mul]; simp
  refine ⟨n, fun s => a s * δ, ⟨r.card, fun s => e s ▸ add_mem (h.mul_mem (x s)) (r.mem s), fun c l => ?_⟩, fun s => by simpa using y s⟩
  obtain ⟨s, c, l', rfl⟩ := r.cover c l
  exact ⟨s, _, sub_mem l' (x s), by rw [e, sub_mul c]; abel⟩

end SteinbergRankThree.Coordinates
