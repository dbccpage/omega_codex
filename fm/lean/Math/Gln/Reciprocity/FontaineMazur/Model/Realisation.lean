import Gln.Reciprocity.FontaineMazur.Model.Limit.Field
import Gln.Reciprocity.FontaineMazur.Model.Points.Main
import Gln.Reciprocity.FontaineMazur.Registers.Defs

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice NumberField RealFiltration

namespace FontaineMazurTheory.Model

variable {Λ : DepthSpace}

structure Realises (T : Tower) (G : Ground Λ) [G.Perms] (φ : DepthHom T.Λ Λ) where
  sub : T.W.Sub Unit → G.Sub
  sup : ∀ {S U}, S ∈ T.finite Unit → U ∈ T.finite Unit → sub (S ⊔ U) = sub S ⊔ sub U
  inf : ∀ {S U}, S ∈ T.finite Unit → U ∈ T.finite Unit → sub (S ⊓ U) = sub S ⊓ sub U
  val_eq : ∀ {S}, S ∈ T.finite Unit → val (sub S) = val S
  degGE : ∀ {S}, S ∈ T.finite Unit → (sub S).DegGE (T.deg S)
  rename : ∀ f {S}, S ∈ T.finite Unit → sub ((T.rename f).app S) = (G.rename f).sub (sub S)
  perm : ∀ g {S}, S ∈ T.finite Unit → sub ((T.perm g).app S) = (Ground.Perms.perm g).sub (sub S)
  vol_eq : ∀ {n} {δ : Fin (n + 1) → T.Λ} {U : Fin (n + 1) → T.W.Sub Unit} {S}, Antitone δ → Monotone U →
    U 0 = ⊥ → (∀ i, U i ∈ T.finite Unit) → S ∈ T.finite Unit →
    (Finset.univ.inf' Finset.univ_nonempty fun i =>
      (sub (U i)).cut (φ (δ 0) +ᵥ G.o) (φ (δ i) +ᵥ G.o)).vol (sub S) =
      T.vol δ (shifted U S) - T.vol δ (shifted U ⊥)

namespace Realises

variable {T : Tower} {G : Ground Λ} [G.Perms] {φ : DepthHom T.Λ Λ} (J : Realises T G φ) {S U : T.W.Sub Unit}

@[simp] theorem bot : J.sub ⊥ = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos
  ((J.val_eq (T.closed.bot _)).trans dim_bot).le

@[simp] theorem top : J.sub ⊤ = ⊤ := CompleteMetricLattice.eq_top_of_mass_le <| by
  rw [J.val_eq ⟨0, Tower.degGE_top⟩, val_top_unit]; exact G.dim_eq.le

theorem le_iff (hS : S ∈ T.finite Unit) (hU : U ∈ T.finite Unit) : J.sub S ≤ J.sub U ↔ S ≤ U := by
  rw [← relVal_eq_zero_iff, ← relVal_eq_zero_iff, relVal, relVal, ← J.inf hS hU, J.val_eq hS,
    J.val_eq (T.closed.inf hS hU)]

theorem degGE_sub {a} (h : T.DegGE S a) : (J.sub S).DegGE a :=
  ⟨(J.degGE ⟨a, h⟩).1, h.le_deg.trans (J.degGE ⟨a, h⟩).2⟩

variable {K : Type} [Field K] [NumberField K] {σ : K →+* AlgebraicClosure ℚ} {X : AdelicModel K}
  (R : TowerReading T σ X)

def families : ReceivesFamilies G.toBundle ((T.places.map φ).field σ) X where
  Lim S S' := R.lim S ∈ T.finite Unit ∧ J.sub (R.lim S) = S'
  bot := by simpa using T.closed.bot Unit
  top := by simpa using ⟨0, Tower.degGE_top⟩
  sup := by
    rintro S _ U _ ⟨hS, rfl⟩ ⟨hU, rfl⟩
    exact R.lim_sup S U ▸ ⟨T.closed.sup hS hU, J.sup hS hU⟩
  inf := by
    rintro S _ U _ ⟨hS, rfl⟩ ⟨hU, rfl⟩
    exact R.lim_inf S U ▸ ⟨T.closed.inf hS hU, J.inf hS hU⟩
  tendsto_val := by
    rintro S _ ⟨hS, rfl⟩
    exact J.val_eq hS ▸ R.tendsto_val S
  exists_lim {S a} h :=
    have := R.degGE (a := a) (C := -Real.log 2) <| h.mono fun k ⟨mem, le⟩ =>
      ⟨mem, by linarith [(X.degree.boxDeg_sub_deg_mem mem).1]⟩
    ⟨_, ⟨⟨a, this⟩, rfl⟩, J.degGE_sub this⟩
  tendsto_vol := by
    rintro 𝔭 n a U U' S _ anti mono bot hU ⟨hS, rfl⟩
    obtain rfl := funext fun i => (hU i).2
    have eq := J.vol_eq (δ := (a · • T.places.field σ 𝔭)) (U := fun i => R.lim (U i))
      (fun i j le => smul_le_smul_of_nonneg_right (anti le) (FieldDepths.nonneg _ 𝔭))
      (fun i j le => (J.le_iff (hU i).1 (hU j).1).1 (mono le))
      (le_bot_iff.1 <| (J.le_iff (hU 0).1 (T.closed.bot _)).1 (bot.trans_le bot_le)) (fun i => (hU i).1) hS
    have := (R.tendsto_vol (fun k => shifted (U · k) (S k)) 𝔭 a).sub
      (R.tendsto_vol (fun k => shifted (U · k) ⊥) 𝔭 a)
    rw [R.lim_shifted, R.lim_shifted, R.lim_bot, ← eq] at this
    simp only [_root_.map_smul, ← sub_div, ← mul_sub] at this
    exact this

theorem families_smul (g : LocalPerm) {S S'} (h : (J.families R).Lim S S') :
    (J.families R).Lim (g • S ·) ((Ground.Perms.perm g).sub S') := by
  obtain ⟨mem, rfl⟩ := h
  exact ⟨by simpa [R.lim_smul], by rw [R.lim_smul, J.perm g mem]⟩

theorem families_rename (f) {S S'} (h : (J.families R).Lim S S') :
    (J.families R).Lim (fun k => (Model.rename X.toGaussianModel f).app (S k)) ((G.rename f).sub S') := by
  obtain ⟨mem, rfl⟩ := h
  exact ⟨by simpa [R.lim_rename], by rw [R.lim_rename, J.rename f mem]⟩

theorem families_const (S : X.M.Sub Unit) : (J.families R).Lim (fun _ => S) (J.sub (R.lim fun _ => S)) :=
  ⟨⟨0, R.degGE_const S⟩, rfl⟩

def const : MetricLatticeHom (X.M.Sub Unit) G.Sub where
  toFun S := J.sub (R.lim fun _ => S)
  monotone' := .of_map_inf fun S U => ((J.families R).inf (J.families_const R S) (J.families_const R U)).2
  val_map S := (J.val_eq (J.families_const R S).1).trans (R.val_const S)
  map_top := by simp

@[reducible] def registers : Registers G where
  point x := (X.filtration x).map (J.const R)
  degGE_step _ _ := J.degGE_sub (R.degGE_const _)
  perm_step g x a := (J.families_smul R g (J.families_const R _)).2.symm.trans
    (congrArg (J.const R) (smul_step _ g x a))
  rename_step f ξ a := (J.families_rename R f (J.families_const R _)).2.symm.trans
    (congrArg (J.const R) (by simpa using Model.rename_step X.toGaussianModel f 1 ξ a))
  point_smul c x := by rw [X.filtration_nnreal_smul, RealFiltration.map_smul]
  point_add ξ η := by
    rw [X.filtration_ofCoeffs_add, RealFiltration.map_coneAdd]
    exact fun S U => ((J.families R).inf (J.families_const R S) (J.families_const R U)).2
  mean_point x := by rw [mean_map, mean_filtration]
  norm_point_sq := by rw [RealFiltration.norm_map, X.isVarianceNormalized.norm_sq_eq]
  tail_le x r := by rw [RealFiltration.norm_map, layerCakeIntegrand_val_map]; exact X.tail_le x r

end Realises

end FontaineMazurTheory.Model
