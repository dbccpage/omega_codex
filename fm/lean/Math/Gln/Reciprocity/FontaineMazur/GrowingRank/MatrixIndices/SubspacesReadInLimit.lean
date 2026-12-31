import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.LimitSystem
import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.LatticeIntersectionLength
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Filter Topology ValuedModule RankModule MetricLattice NumberField IsDedekindDomain Matrix FontaineMazurTheory.Model FontaineMazurTheory.System.Constants
open Fintype (card)
open Finset (univ univ_nonempty)

namespace FontaineMazurTheory.Format.Wide

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {T : Tower} (V : Wide T) {α β : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] [∀ k, Fintype (β k)]
  [∀ k, AddCommGroup (β k)] {ι F : Type} [Fintype ι] [Field F] [NumberField F] {σ : F →+* AlgebraicClosure ℚ}
  {X : AdelicModel F} (R : TowerReading T σ X) (p : ∀ k, Slot (α k)) (S U : ∀ k, X.M.Sub (α k))

theorem extension_tile {L J κ : Type} [Field L] [NumberField L] [Fintype J] [Fintype κ] {τ : F →+* L} {Y : AdelicModel L}
    (φ : Model.Extension τ X Y) (e : J × ι ≃ κ) (S : J → X.M.Sub ι) : φ.app (tile e S) = tile e fun j => φ.app (S j) :=
  φ.isLax.map_pi ..

def read : V.W.Sub Unit := V.lim p fun k => reindex (Equiv.prodPUnit _).symm (R.app k (S k))

open Classical in
theorem read_sup : V.read R p (fun k => S k ⊔ U k) = V.read R p S ⊔ V.read R p U := by
  simp only [read, sup_lim, reindex_sup]
  exact V.lim_congr p <| R.eventually.mono fun k ⟨_, e, _, h⟩ => congrArg _ (by simpa [h] using e.app_mapSup (S k) 1 (U k))

open Classical in
theorem read_inf : V.read R p (fun k => S k ⊓ U k) = V.read R p S ⊓ V.read R p U := by
  simp only [read, inf_lim, reindex_inf]
  exact V.lim_congr p <| R.eventually.mono fun k ⟨_, e, _, h⟩ => congrArg _ (by simpa [h] using e.app_infComap (S k) 1 (U k))

theorem tendsto_val_read : Tendsto (fun k => val (S k) / card (α k)) 𝒰 (𝓝 (val (V.read R p S))) :=
  (V.tendsto_val p _).congr' <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simp only [val_reindex, h]; exact congrArg (· / _) (e.dim_app _)

theorem read_pow (S : ℕ → X.M.Sub Unit) : V.read R p (fun k => (S k).pow _) = V.old.app (R.lim S) := by
  rw [TowerReading.lim, V.app_lim_eq_lim_repeated p]
  refine V.lim_congr p <| R.eventually.mono fun k ⟨_, e, _, h⟩ => Sub.ext fun x => ?_
  simp only [repeated, h, e.app_pow, mem_reindex, mem_tile, Sub.mem_pow, Sub.mem_toSubmodule]
  rfl

theorem read_bot : V.read R p (fun _ => ⊥) = ⊥ := by simpa using V.read_pow R p fun _ => ⊥

theorem read_top : V.read R p (fun _ => ⊤) = ⊤ := by simpa using V.read_pow R p fun _ => ⊤

theorem rename_read (f) : (V.act (.rename f)).app (V.read R p S) =
    V.read R (fun k => (p k).map f) fun k => (Model.rename X.toGaussianModel f).app (S k) :=
  (V.act_lim ..).trans <| V.lim_congr _ <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simp only [h, e.app_rename, reindex, app_tile, move]

theorem read_inl (s : ∀ k, Slot (α k × β k)) :
    V.read R s (fun k => tile (.prodComm ..) fun _ => S k) = V.read R (fun k => (s k).part .inl) S := by
  simp only [read, lim_part]
  refine V.lim_congr s <| R.eventually.mono fun k ⟨_, e, _, h⟩ => Sub.ext fun x => ?_
  simp only [h, extension_tile, mem_pad_inl, mem_reindex, mem_tile]
  rfl

theorem read_inr (s : ∀ k, Slot (β k × α k)) :
    V.read R s (fun k => tile (.refl _) fun _ => S k) = V.read R (fun k => (s k).part .inr) S := by
  simp only [read, lim_part]
  refine V.lim_congr s <| R.eventually.mono fun k ⟨_, e, _, h⟩ => Sub.ext fun x => ?_
  simp only [h, extension_tile, mem_pad_inr, mem_reindex, mem_tile]
  rfl

variable {S} in
theorem has_read {a : ℝ} (h : ∀ b < a, ∀ᶠ k in 𝒰, DegAtLeast X (S k) (b * 2 ^ k * card (α k))) : V.Has (V.read R p S) a := by
  refine Low.has V (fun b lt => ?_) p
  filter_upwards [h b lt, R.eventually] with k ⟨mem, le⟩ ⟨_, e, _, h⟩
  rw [h]
  exact (DegAtLeast.tile _ fun _ => ⟨e.definable _ mem, le.trans (e.le_boxDeg _ mem)⟩).mono (by simp)

theorem spread_read (S : ι → ∀ k, X.M.Sub (α k)) :
    V.system.spread (fun i => V.read R p (S i)) (V.read R p U) = V.lim p fun k => R.app k (spread (S · k) (U k)) := by
  have box : (Sub.box fun i => V.read R p (S i)) = V.lim p fun k => tile (.prodComm ι _) fun i => R.app k (S i k) :=
    V.tile_lim p (.prodPUnit ι) fun k x => by simp only [mem_tile, mem_reindex]; rfl
  change (V.read R p U).mapSup _ (Sub.box fun i => V.read R p (S i)) = _
  rw [box, read, mapSup_lim]
  refine V.lim_congr p <| R.eventually.mono fun k ⟨_, e, _, h⟩ => eq_of_forall_ge_iff fun Y => ?_
  simp only [h, spread, e.app_mapSup, extension_tile, selectionMatrix_map, Sub.mapSup_le_iff, Sub.mem_hom, mem_reindex,
    onTuples_block, onTuples_selectionMatrix]
  simp only [onTuples_apply, Matrix.map_apply, of_apply, map_one, one_smul, Fintype.sum_unique]
  exact and_congr_left' ⟨fun H x hx => H (fun q => x q.1) hx, fun H x hx => H _ hx⟩

theorem tendsto_vol (𝔭) (a : ι → ℝ) (A : ∀ k, X.M.Sub (α k × ι)) :
    Tendsto (fun k => 𝔭.normalizedLogNorm * meanVolume (X.lattices 𝔭).toIntegralStructure (2 ^ k * a ·) (A k) / 2 ^ k)
      𝒰 (𝓝 (V.vol (a · • T.places.field σ 𝔭) (V.lim p fun k => R.app k (A k)))) := by
  classical
  obtain ⟨b, hb, eq⟩ := T.rep_field σ 𝔭
  refine Tendsto.congr_dist (V.sums_vol (fun i => T.rep_smul (a i) hb) p _) <| squeeze_zero'
    (.of_forall fun _ => dist_nonneg) ?_ (tendsto_div_scale (2 * card ι * 𝔭.normalizedLogNorm))
  filter_upwards [R.eventually, Nat.hyperfilter_le_atTop (eventually_ge_atTop 𝔭.residueChar)]
    with k ⟨τ, e, hτ, h⟩ (le : 𝔭.residueChar ≤ k)
  rw [dist_comm, Real.dist_eq, FieldTower.total, ← sub_div, abs_div, abs_pow, abs_two]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [means, meanVolume, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, abs_div, Nat.abs_cast]
  rw [div_le_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ ((e.volume_eq 𝔭 (fun q : α k × ι => 2 ^ k * a q.2) (A k)).trans_eq (by simp; ring))
  refine congrArg (|_ - ·|) (Finset.sum_subset_zero_on_sdiff (fun 𝔓 mem => ?_) (fun 𝔓 mem => ?_) fun 𝔓 mem => ?_).symm
  · let := τ.toAlgebra
    obtain rfl := (ProfileModel.mem_above τ).1 mem
    rwa [FieldTower.mem_primeSupport_factorial, ← HeightOneSpectrum.residueChar_under (K := F)]
  · have : ProfileModel.below τ 𝔓 ≠ 𝔭 := by simpa using (Finset.mem_sdiff.1 mem).2
    simp [eq k τ hτ, this]
  · simp only [Pi.smul_apply, eq k τ hτ, if_pos ((ProfileModel.mem_above τ).1 mem), h, smul_eq_mul, mul_comm (a _), mul_assoc]

theorem tendsto_vol_floor (𝔭) {d : ι → ℝ} (nonneg : 0 ≤ d) (A : ∀ k, X.M.Sub (α k × ι)) :
    Tendsto (fun k => 𝔭.normalizedLogNorm *
      meanVolume (X.lattices 𝔭).toIntegralStructure (fun i => -(⌊d i * 2 ^ k⌋₊ : ℝ)) (A k) / 2 ^ k)
      𝒰 (𝓝 (V.vol (fun i => -d i • T.places.field σ 𝔭) (V.lim p fun k => R.app k (A k)))) := by
  refine (V.tendsto_vol R p 𝔭 (fun i => -d i) A).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (tendsto_div_scale (|𝔭.normalizedLogNorm| * ∑ _ : ι, 1))
  rw [Real.dist_eq, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_pow, abs_two]
  gcongr _ * ?_ / _
  refine (abs_meanVolume_sub_le ..).trans ?_
  rw [dist_self, zero_div, mul_zero, add_zero]
  refine Finset.sum_le_sum fun i _ => abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [Nat.floor_le (mul_nonneg (nonneg i) (by positivity : (0 : ℝ) ≤ 2 ^ k)), Nat.lt_floor_add_one (d i * 2 ^ k)]

variable {V} {G : Ground T.Λ} [G.Perms] (Q : V.system.FiniteDegreeReading G)

theorem tendsto_val_lattice [Nonempty ι] (𝔭) (S : ι → ∀ k, X.M.Sub (α k)) (d : ι → ℝ)
    (fin : ∀ i, V.system.FinDeg (V.read R p (S i))) (nonneg : 0 ≤ d) :
    Tendsto (fun k => 𝔭.normalizedLogNorm *
      val (univ.inf' univ_nonempty fun i => (X.lattices 𝔭).lattice (S i k) ⌊d i * 2 ^ k⌋₊) / (card (α k) * 2 ^ k)) 𝒰
      (𝓝 (val (univ.inf' univ_nonempty fun i => (Q.sub (V.read R p (S i))).red (d i • T.places.field σ 𝔭)))) := by
  obtain ⟨S, bot, rfl⟩ : ∃ S' : Option ι → ∀ k, X.M.Sub (α k), (S' none = fun _ => ⊥) ∧ (fun i => S' (some i)) = S :=
    ⟨fun i => i.elim (fun _ => ⊥) S, rfl, rfl⟩
  obtain ⟨d, zero, rfl⟩ : ∃ d' : Option ι → ℝ, d' none = 0 ∧ (fun i => d' (some i)) = d := ⟨fun i => i.elim 0 d, rfl, rfl⟩
  replace nonneg : ∀ i, 0 ≤ d i := Option.forall.2 ⟨zero.ge, nonneg⟩
  have pos (i : Option ι) : 0 ≤ d i • T.places.field σ 𝔭 := smul_nonneg (nonneg i) (FieldDepths.nonneg _ 𝔭)
  have bot' : V.read R p (S none) = ⊥ := by rw [bot, read_bot]
  have top : Q.sub ⊤ = ⊤ := eq_of_le_of_val_le le_top (by rw [Q.val_sub System.FinDeg.top, val_top_unit]; exact G.dim_eq.le)
  have eq := Q.vol_eq (T := fun i => V.read R p (S i)) (δ := fun i => -d i • T.places.field σ 𝔭) none
    (Option.forall.2 ⟨bot' ▸ System.FinDeg.bot, fin⟩) bot' (fun i => by simpa [zero] using pos i) System.FinDeg.top
  have red (Y : G.Sub) (c : ℝ) : Y.cut (-d none • T.places.field σ 𝔭 +ᵥ G.o) (-c • T.places.field σ 𝔭 +ᵥ G.o) =
      Y.red (c • T.places.field σ 𝔭) := by simp [zero, Bundle.Sub.red]
  simp only [vol_zero, add_zero, add_sub_cancel_left, top, Bundle.Lat.vol_top, red] at eq
  rw [inf'_option _ fun i => by rw [zero, zero_smul, Bundle.Sub.red_zero]; exact Bundle.Sub.red_le_o (pos _) _] at eq
  have := (V.tendsto_vol_floor R p 𝔭 nonneg fun k => spread (S · k) ⊤).sub (V.tendsto_vol_floor R p 𝔭 nonneg fun k => spread (S · k) ⊥)
  rw [← spread_read, ← spread_read, read_top, read_bot] at this
  rw [eq]
  refine this.congr fun k => ?_
  have key := volume_spread (X.lattices 𝔭).toIntegralStructure (S · k) none (congrFun bot k) fun i => ⌊d i * 2 ^ k⌋₊
  rw [inf'_option _ fun i => lattice_le_of_val _ (by simp [PlaceModule.IntegralStructure.val_lattice, zero])] at key
  simp only [meanVolume, ← key]
  ring

theorem tendsto_lengthMod (𝔭) {S U : ∀ k, X.M.Sub (α k)} {d : ℝ} (hS : V.system.FinDeg (V.read R p S))
    (hU : V.system.FinDeg (V.read R p U)) (nonneg : 0 ≤ d) :
    Tendsto (fun k => 𝔭.normalizedLogNorm * relVal ((X.lattices 𝔭).lattice (S k) ⌊d * 2 ^ k⌋₊)
      ((X.lattices 𝔭).lattice (U k) ⌊d * 2 ^ k⌋₊) / (card (α k) * 2 ^ k)) 𝒰
      (𝓝 (lengthMod (d • T.places.field σ 𝔭) (Q.sub (V.read R p S)) (Q.sub (V.read R p U)))) := by
  have := (tendsto_val_lattice R p Q 𝔭 (fun _ : Unit => S) (fun _ => d) (fun _ => hS) fun _ => nonneg).sub
    (tendsto_val_lattice R p Q 𝔭 (fun b => bif b then S else U) (fun _ => d) (Bool.forall_bool.2 ⟨hU, hS⟩) fun _ => nonneg)
  simpa [lengthMod, relVal, mul_sub, sub_div] using this

end FontaineMazurTheory.Format.Wide
