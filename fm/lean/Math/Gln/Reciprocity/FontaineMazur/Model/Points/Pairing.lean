import Gln.Reciprocity.FontaineMazur.Model.Points.Limit
import Gln.Reciprocity.FontaineMazur.Model.Volume
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Filter Topology Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
  EuclideanCone.Ultralimit RealFiltration ParabolicBundle FiltrationCone
open scoped NNReal

namespace FontaineMazurTheory.Model.ReceivesFamilies

open FontaineMazurTheory.Bundle

local notation "𝒰" => hyperfilter ℕ

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {E : Bundle Λ}
  {V : FieldDepths P F}

theorem filtLat_eq_inf {δ : Λ} (hδ : 0 ≤ δ) {x : RealFiltration E.Sub} {n : ℕ} (hx : x.HasIntegerJumps n) :
    filtLat δ x = Finset.univ.inf' Finset.univ_nonempty fun j : Fin (2 * n + 1) =>
      (x.step (n - j + 1)).cut ((n : ℝ) • δ +ᵥ E.o) ((n - j : ℝ) • δ +ᵥ E.o) := by
  have mono {a b : ℝ} (h : a ≤ b) : a • δ +ᵥ E.o ≤ b • δ +ᵥ E.o :=
    inf_eq_left.1 (by rw [← Lat.inf_vadd, inf_eq_left.2 (smul_le_smul_of_nonneg_right h hδ)])
  refine le_antisymm (Finset.le_inf' _ _ fun j _ => (filtLat_le_iff hδ hx.isBounded).2 fun a => ?_) ?_
  · obtain low | low := le_or_gt a (n - j)
    · exact (Sub.cut_of_le _ ((mono low).trans (Sub.le_cut ..))).le
    obtain high | high := lt_or_ge (n : ℝ) a
    · rw [hx.isBounded.bot _ high, Sub.bot_cut]
    refine (Sub.cut_mono ?_ (mono high) le_rfl).trans (Sub.cut_le_iff.1 le_rfl).2
    have : (n - j : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact low)
    rw [← hx.step_ceil a]
    exact x.antitone_step (by simpa using (Int.cast_le (R := ℝ)).2 this)
  · refine le_of_forall_le fun Y hY => (le_filtLat_iff hδ hx.isBounded).2 fun a => ?_
    simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_const] at hY
    obtain low | low := le_or_gt a (-n)
    · rw [hx.isBounded.top _ low, Sub.top_cut]; exact le_sup_left.trans le_sup_left
    obtain high | high := lt_or_ge (n : ℝ) a
    · exact ((hY 0).trans (Sub.cut_le _ (mono (by simp)))).trans ((mono high.le).trans (Sub.le_cut ..))
    have h₁ : -(n : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa)
    have h₂ : ⌈a⌉ ≤ n := Int.ceil_le.2 (by simpa)
    obtain ⟨j, eq⟩ : ∃ j : ℕ, ⌈a⌉ = n - j + 1 := ⟨(n + 1 - ⌈a⌉).toNat, by omega⟩
    have eq' : (⌈a⌉ : ℝ) = n - j + 1 := by rw [eq]; push_cast; rfl
    have le : Y ≤ (x.step a).cut ((n : ℝ) • δ +ᵥ E.o) (a • δ +ᵥ E.o) := (hY ⟨j, by omega⟩).trans <|
      Sub.cut_mono (by rw [← hx.step_ceil a, eq']) le_rfl (mono (by linarith [Int.ceil_lt_add_one a]))
    exact (le_inf le le_sup_left).trans <| (Sub.cut_inf _ _ le_sup_right).trans_le <|
      Sub.cut_mono le_rfl inf_le_right le_rfl

theorem IsGrid.tendsto_degreeChange {X : AdelicModel F} {π : ReceivesFamilies E V X} {n z Z}
    (h : π.IsGrid n z Z) (𝔭) (t : ℝ≥0) {S S'} (hS : π.Lim S S') :
    Tendsto (fun k => 𝔭.normalizedLogNorm / 2 ^ k *
      (X.lattices 𝔭).pairing.degreeChange (FastGrowingBounds.dyadicScale k • t • z k) (S k)) 𝒰
      (𝓝 ((filtLat (V 𝔭) (t • Z)).vol S')) := by
  have lim := π.tendsto_vol 𝔭 (a := fun j : Fin (2 * n + 1) => t * (n - j))
    (T' := fun j => Z.step (n - j + 1)) (fun i j le => by dsimp only; gcongr; exact le)
    (fun i j le => Z.antitone_step (by gcongr; exact le)) (h.limit.isBounded.bot _ (by simp))
    (fun _ => h.step _) hS
  rw [filtLat_smul (V.nonneg 𝔭) h.limit.isBounded, filtLat_eq_inf (smul_nonneg t.coe_nonneg (V.nonneg 𝔭)) h.limit]
  convert lim using 2 with k
  · rw [smul_smul, degreeChange_smul_eq_volume _ (h.jumps k), div_mul_eq_mul_div]
    simp [FastGrowingBounds.dyadicScale, mul_assoc]
  · simp [smul_smul, mul_comm]

theorem continuous_pair_right {X : Type*} [CatZeroCone X] {ν : ℝ} (B : BusemannPairing X ν) (y : X) :
    Continuous (B.pair y) :=
  (LipschitzWith.of_le_add_mul' (‖y‖ * ν) fun x x' => by
    linarith [B.pair_sub_pair_le_mul_dist_right y x x']).continuous

theorem Converges.pairing_eq {X : FiltrationCone F} {π : ReceivesFamilies E V X.toAdelicModel} {ξ η : X}
    {x y} (hy : π.Converges η y) (hx : π.Converges ξ x) (𝔭) :
    pairing (V 𝔭) y x = 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair η ξ := by
  obtain ⟨B, eq⟩ := exists_filtrationPairing E (V.nonneg 𝔭)
  rw [← eq]
  refine Converges.induction ξ x hx (isClosed_eq ((continuous_pair_right _ _).comp continuous_snd)
    (continuous_const.mul ((continuous_pair_right _ _).comp continuous_fst))) fun t R z Z h => ?_
  refine Converges.induction η y hy (isClosed_eq (by fun_prop) (by fun_prop)) fun t' R' z' Z' h' => ?_
  rw [BusemannPairing.smul_left, BusemannPairing.smul_left, mul_left_comm, eq,
    pairing_eq_lovasz_vol (V.nonneg 𝔭) (h.limit.isBounded.smul t)]
  refine congrArg _ (tendsto_nhds_unique ?_ (((X.lattices 𝔭).pairing.tendsto_atScales FastGrowingBounds.dyadicScale_pos
    h'.represents (h.represents.smul t)).const_mul _))
  refine (h'.tendsto_lovasz (χ := fun k S => 𝔭.normalizedLogNorm / 2 ^ k *
    (X.lattices 𝔭).pairing.degreeChange (FastGrowingBounds.dyadicScale k • t • z k) S) (by simp)
    fun _ _ => h.tendsto_degreeChange 𝔭 t).congr fun k => ?_
  rw [lovasz_const_mul, FiltrationPairing.eq_lovasz _ (h'.jumps k).isFinite, div_mul_eq_mul_div, mul_div_assoc]
  rfl

end FontaineMazurTheory.Model.ReceivesFamilies
