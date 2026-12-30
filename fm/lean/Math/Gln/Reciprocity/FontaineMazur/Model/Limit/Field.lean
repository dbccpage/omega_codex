import Gln.Reciprocity.FontaineMazur.Model.Limit.Degree
import Gln.Reciprocity.FontaineMazur.Model.Tower.Depths

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice NumberField IsDedekindDomain ProfileModel
open scoped Nat

namespace FontaineMazurTheory.Model

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ]

namespace Extension

variable {L : Type} [Field L] [NumberField L] {τ : K →+* L} {X : AdelicModel K} {Y : AdelicModel L}
  (e : Extension τ X Y) (S : X.M.Sub ι)

theorem app_smul (g : LocalPerm) : e.app (g • S) = g • e.app S := e.isEquivariant (.ofLocalPerm g) S

theorem app_rename (f : ℕ ↪ ℕ) :
    e.app ((rename X.toGaussianModel f).app S) = (rename Y.toGaussianModel f).app (e.app S) :=
  tendsto_nhds_unique (((e.continuous_app.tendsto _).comp (tendsto_rename _ f S)).congr (e.app_smul S))
    (tendsto_rename _ f _)

end Extension

structure TowerReading (T : Tower) (σ : K →+* AlgebraicClosure ℚ) (X : AdelicModel K) where
  app : ∀ k {ι : Type} [Fintype ι], X.M.Sub ι → (T.model k).M.Sub ι
  eventually : ∀ᶠ k in 𝒰, ∃ (τ : K →+* T.F k) (e : Extension τ X (T.model k)), (T.emb k).comp τ = σ ∧
    ∀ {ι : Type} [Fintype ι] (S : X.M.Sub ι), app k S = e.app S

theorem Tower.exists_isGood_towerReading (T : Tower) (σ : K →+* AlgebraicClosure ℚ) :
    ∃ X, IsGood X ∧ Nonempty (TowerReading T σ X) := by
  classical
  obtain ⟨X, good, h⟩ := T.exists_model σ
  exact ⟨X, good, ⟨fun k _ _ S =>
    if h : ∃ τ, (T.emb k).comp τ = σ ∧ Nonempty (Extension τ X (T.model k)) then h.choose_spec.2.some.app S else ⊥,
    (h.filter_mono Nat.hyperfilter_le_atTop).mono fun k h =>
      ⟨_, h.choose_spec.2.some, h.choose_spec.1, fun _ => dif_pos h⟩⟩⟩

namespace TowerReading

variable {T : Tower} {σ : K →+* AlgebraicClosure ℚ} {X : AdelicModel K} (R : TowerReading T σ X)
  (S S' : ℕ → X.M.Sub ι)

def lim : T.W.Sub ι := T.lim fun k => R.app k (S k)

@[simp] theorem lim_bot : R.lim (ι := ι) (fun _ => ⊥) = ⊥ :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by simp [h]).trans T.lim_bot

@[simp] theorem lim_top : R.lim (ι := ι) (fun _ => ⊤) = ⊤ :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by simp [h]).trans T.lim_top

open Classical in
theorem lim_sup : R.lim (fun k => S k ⊔ S' k) = R.lim S ⊔ R.lim S' :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simpa [h] using e.app_mapSup (S k) 1 (S' k)).trans (T.lim_sup _ _)

open Classical in
theorem lim_inf : R.lim (fun k => S k ⊓ S' k) = R.lim S ⊓ R.lim S' :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simpa [h] using e.app_infComap (S k) 1 (S' k)).trans (T.lim_inf _ _)

theorem lim_shifted (U : ι → ℕ → X.M.Sub Unit) (S : ℕ → X.M.Sub Unit) :
    R.lim (fun k => shifted (U · k) (S k)) = shifted (fun i => R.lim (U i)) (R.lim S) :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simp only [h, shifted, e.app_mapSup, e.app_box]; congr 1; ext; simp).trans (T.lim_shifted _ _)

theorem lim_smul (g : LocalPerm) : R.lim (g • S ·) = (T.perm g).app (R.lim S) :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by simp only [h, e.app_smul]).trans
    (T.perm_lim _ g).symm

theorem lim_rename (f) : R.lim (fun k => (rename X.toGaussianModel f).app (S k)) = (T.rename f).app (R.lim S) :=
  (T.lim_congr <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by simp only [h, e.app_rename]).trans
    (T.rename_lim _ f).symm

theorem tendsto_val : Tendsto (fun k => val (S k)) 𝒰 (𝓝 (val (R.lim S))) :=
  (T.tendsto_dim _).congr' <| R.eventually.mono fun k ⟨_, e, _, h⟩ => by
    simp only [h, e.dim_app, val_eq_dim]

theorem val_const (S : X.M.Sub ι) : val (R.lim fun _ => S) = val S :=
  tendsto_nhds_unique (R.tendsto_val _) tendsto_const_nhds

variable {S} in
theorem degGE {a C : ℝ}
    (h : ∀ᶠ k in 𝒰, S k ∈ X.definableSubspaces ι ∧ a * 2 ^ k + C ≤ X.degree.boxDeg 1 (S k)) :
    T.DegGE (R.lim S) a := by
  refine Tower.degGE_lim (u := fun k => a + C / 2 ^ k) (by simpa using (tendsto_div_scale C).const_add a) ?_
  filter_upwards [h, R.eventually] with k ⟨mem, le⟩ ⟨_, e, _, h⟩
  rw [Tower.degrees, h, add_div' _ _ _ (by positivity)]
  exact ⟨e.definable _ mem, div_le_div_of_nonneg_right (le.trans (e.le_boxDeg _ mem)) (by positivity)⟩

theorem degGE_const (S : X.M.Sub ι) : T.DegGE (R.lim fun _ => S) 0 := by
  have : Isometry fun S : X.M.Sub ι => R.lim fun _ => S := .of_dist_eq fun S S' => by
    simp only [MetricLattice.dist_eq, ← lim_sup, ← lim_inf, val_const]
  exact (X.isGenerated.dense ι).induction (P := fun S => T.DegGE (R.lim fun _ => S) 0)
    (fun S mem => R.degGE (C := X.degree.boxDeg 1 S) (.of_forall fun _ => ⟨mem, by simp⟩))
    ((Tower.isClosed_degGE 0).preimage this.continuous) S

theorem tendsto_vol (𝔭) (a : ι → ℝ) :
    Tendsto (fun k => 𝔭.normalizedLogNorm * volume (X.lattices 𝔭).toIntegralStructure (2 ^ k * a ·) (S k) / 2 ^ k)
      𝒰 (𝓝 (T.vol (a · • T.places.field σ 𝔭) (R.lim S))) := by
  classical
  obtain ⟨b, hb, eq⟩ := T.rep_field σ 𝔭
  refine Tendsto.congr_dist (Tower.sums_vol (fun i => T.rep_smul (a i) hb) _) <| squeeze_zero'
    (.of_forall fun _ => dist_nonneg) ?_ (tendsto_div_scale (2 * Fintype.card ι * 𝔭.normalizedLogNorm))
  filter_upwards [R.eventually, Nat.hyperfilter_le_atTop (eventually_ge_atTop 𝔭.residueChar)]
    with k ⟨τ, e, hτ, h⟩ (le : 𝔭.residueChar ≤ k)
  rw [dist_comm, Real.dist_eq, FieldTower.total, ← sub_div, abs_div, abs_pow, abs_two]
  refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (e.volume_eq 𝔭 (2 ^ k * a ·) (S k))) (by positivity)
  congr 2
  refine (Finset.sum_subset_zero_on_sdiff (fun 𝔓 mem => ?_) (fun 𝔓 mem => ?_) fun 𝔓 mem => ?_).symm
  · let := τ.toAlgebra
    obtain rfl := (mem_above τ).1 mem
    rwa [FieldTower.mem_primeSupport_factorial, ← HeightOneSpectrum.residueChar_under (K := K)]
  · have : below τ 𝔓 ≠ 𝔭 := by simpa using (Finset.mem_sdiff.1 mem).2
    simp [Tower.volumes, eq k τ hτ, this]
  · simp only [Tower.volumes, Pi.smul_apply, eq k τ hτ, if_pos ((mem_above τ).1 mem), h, smul_eq_mul]
    congr 2; ext; ring

end TowerReading

end FontaineMazurTheory.Model
