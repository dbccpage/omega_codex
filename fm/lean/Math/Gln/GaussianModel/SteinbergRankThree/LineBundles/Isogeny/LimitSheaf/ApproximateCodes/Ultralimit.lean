import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Ultralimit.PlaneSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Filter Function
open LinearMap (funLeft)
open Layers (plane size)
open scoped UpperHalfPlane
variable {I R S W ι : Type} [Ring R] [Algebra ℂ R] [HasDim R] [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup W] [Module S W] [Module ℂ W]
  [IsScalarTower ℂ S W] {τ : Bool → ℍ} {a : I → Near R ι τ} [Fintype ι] [DecidableEq ι] {e : Bool ↪ ι}

theorem compatible_of_layers {f f'} {s t : ι → ℤ} (h : Layers.Compatible f s f' t) : Compatible f s f' t ∧ s ≠ 0 ∧ t ≠ 0 := by
  unfold Layers.Compatible at h; unfold Compatible
  split_ifs at h ⊢
  · refine ⟨?_, h.ne_zero 0, h.ne_zero 1⟩
    by_contra! k
    exact h.ne_zero 0 (funext fun i => (LinearIndependent.pair_iff.1 h (-t i) (s i) (funext fun j => by simp [k i j, mul_comm])).2)
  · exact ⟨h, h.1, h.2.1⟩

namespace NearLimit
variable {𝒰 : Filter I} (Λ : NearLimit S W 𝒰 a) (h : Converges 𝒰 a e)

def sheaf : Layers.Sheaf S W ι τ where
  Γ := Λ.Γ
  flat f _ z := Λ.isFlat h z f
  scale _ := scale
  exists_plane {f s f' t} k c c' w :=
    let ⟨k, zs, zt⟩ := compatible_of_layers k
    let ⟨Φ, m, _, v⟩ := Λ.exists_plane (q := ⟨f, f', s, t⟩) h k zs zt c c' w
    ⟨Φ, m, v⟩
  diagonal {f s t c c' Ψ} k n := by
    obtain ⟨k, zs, zt⟩ := compatible_of_layers k
    obtain ⟨Φ, m, g, v⟩ := Λ.exists_plane (q := ⟨f, f, s, t⟩) h k zs zt c c' (Ψ 0 0)
    have ap : Apart (τ f) fun _ : Unit => 0 := Subsingleton.pairwise
    have := (Λ.isFlat h zs f).ext (m.1 0) (n.1 0) ap (by simp) fun _ => v
    obtain rfl : Φ = Ψ := funext fun y => (Λ.isFlat h zt f).ext (m.2 y) (n.2 y) ap (by simp) fun _ => congrFun this y
    exact g rfl

variable [FinMod S W] (one : size S W = 1)
include one

theorem violates : (Λ.sheaf h).Violates := by
  obtain ⟨T, b, l, v⟩ := h.bell
  let B : Layers.Bell τ := ⟨T.a, T.b, T.c, T.e, T.side, T.grid, T.apart, T.det, T.pos, T.lt_side⟩
  have ax f j : Λ.lim (fun i => (a i).F.axis (a i).M T e f j) = B.axis (Λ.sheaf h) e f j := by
    have l : T.degree f j ≤ T.side := by have := T.lt_side f; unfold Test.degree; split <;> omega
    simp only [Invariant.axis, Λ.lim_iInf, Λ.lim_comap]
    exact iInf_congr fun p => congrArg _ (code_eq h (by simp) (Fin.castLE l) ((T.apart f).comp (Fin.castLE_injective l)))
  have := Λ.excess_le (b := b) (v.mono fun i l => by rw [realDim_top]; exact l)
  rw [Λ.lim_sup, Λ.lim_inf, ax, ax, ax, ax, excess_eq_sup] at this
  exact ⟨e, B, by rw [one, mul_one]; exact this.trans_lt l⟩

theorem hasHeight : (Λ.sheaf h).HasHeight := fun r l => by
  rw [one] at l
  obtain ⟨d, p, u, ap, k⟩ := h.height ((1 - r) / 2) (by linarith)
  refine ⟨e true, d, d, 0, 0, ?_⟩
  set s : ι → ℤ := Pi.single (e true) 1
  have z : s ≠ 0 := by simp [s]
  set X := plane ((Λ.sheaf h).Γ true s d 0) ((Λ.sheaf h).Γ false s d 0)
  let ev : (ℂ → ℂ → W) →ₗ[S] Fin d × Fin d → W := ⟨⟨fun Φ p => Φ (u true p.1) (u false p.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : realDim (X.map ev) = realDim X := realDim_map_eq fun Φ m v => funext fun y => (Λ.isFlat h z _).eq_zero (m.2 y) (ap _) (by simp) fun j =>
    congrFun ((Λ.isFlat h z _).eq_zero (m.1 _) (ap _) (by simp) fun i => congrFun v (i, j)) y
  have near : excess ⊤ (⨅ Y, Λ.values ⟨true, false, s, s⟩ (u true) (u false) Y) ≤ (1 - r) / 2 * d ^ 2 :=
    Λ.excess_iInf Λ.values_antitone.directed_ge fun Y => by
      rw [← Λ.lim_top]
      exact Λ.excess_le ((k _ (Sum.elim (Sum.elim (u true) (u false)) ((↑) : Y → ℂ)) (.inl ∘ .inl) (.inl ∘ .inr) rfl rfl).mono fun i l => by rwa [realDim_top])
  have le : ⨅ Y, Λ.values ⟨true, false, s, s⟩ (u true) (u false) Y ≤ X.map ev := fun v m =>
    let ⟨Φ, m, _, q⟩ := Λ.extend_values (q := ⟨true, false, s, s⟩) h z z (ap _) (ap _) ((Submodule.mem_iInf _).1 m)
    ⟨Φ, m, funext q⟩
  rw [excess_of_ge le_top, realDim_top_fun, show realDim (⊤ : Submodule S W) = 1 from one, Nat.card_prod, Nat.card_fin] at near
  have p : (0 : ℝ) < d := by simpa using p
  push_cast at near
  nlinarith [realDim_mono le, mul_pos p p]

end NearLimit
open GaussianFoundations GaussianFoundations.Laurent in
theorem Converges.exists_sheaf {K : Lin} [Ranked K] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (h : Converges (𝒰 : Filter I) a e) (ρ : Realises K R) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L) (_ : HasCompl L), Derived K L ∧
      ∃ F : Layers.Sheaf (Op L)ᵐᵒᵖ (Op L) ι τ, F.Violates ∧ F.HasHeight := by
  obtain ⟨L, _, _, _, c, d, ⟨Λ⟩⟩ := exists_modLimit (M := fun i => (a i).M) ρ 𝒰 fun i => by simpa using (a i).pos
  have : FinMod (Op L)ᵐᵒᵖ (Op L) := EmbedsInFiniteFree.finMod
  exact ⟨L, _, _, _, c, d, NearLimit.sheaf ⟨Λ⟩ h, NearLimit.violates _ h realDim_top_op, NearLimit.hasHeight _ h realDim_top_op⟩
