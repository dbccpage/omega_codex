import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Operators
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Semicontinuity
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.Monomials

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Filter Topology Jets

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

local notation "at[" a "]" => onFactor (P := fun _ => Hs) a

theorem app_lift_error (J : Jets K (Fin 4 → Hs)) {A B C : σ → (Hs → Cl) → Hs → Cl} {g : σ → Hs → Cl} {n} {Ψ : Fin n → σ → _} (a : IsOper A)
    (b : IsOper B) (c : IsOper C) (m : IsMult g) (o : ∀ k, IsOper (Ψ k)) (eb : ∀ i f, B i (B i f) = B i f) (ec : ∀ i f, C i (C i f) = C i f) :
    ((J.app fun i => at[1] (B i)) * J.app fun i => at[2] (C i)) *
      (J.app fun i => lift fun f => at[0] (A i) fun z => g i (z 0) * at[1] (B i) (at[2] (C i) f) z - ∑ k, Ψ k i f z) =
        (J.app fun i => at[0] (A i)) * (J.app fun i => at[1] (B i)) * (J.app fun i => at[2] (C i)) *
          ((J.mul fun i z => g i (z 0)) - ∑ k, J.app fun i => lift (Ψ k i)) := by
  let X (k : Fin 4) (A : σ → (Hs → Cl) → Hs → Cl) := J.app fun i => at[k] (A i)
  have x (k : Fin 4) {A : σ → _} (h : IsOper A) := h.onFactor (P := fun _ => Hs) (a := k)
  have u : (J.mul fun i z => g i (z 0)) = X 0 fun i f => g i * f := congrArg J.app (funext₂ fun i f => (onFactor_mul (P := fun _ => Hs) 0 (g i) f).symm)
  have e : (J.app fun i => lift fun f => at[0] (A i) fun z => g i (z 0) * at[1] (B i) (at[2] (C i) f) z - ∑ k, Ψ k i f z) =
      X 0 A * (X 0 (fun i f => g i * f) * (X 1 B * X 2 C) - ∑ k, J.app fun i => lift (Ψ k i)) := by
    have p := (x 1 b).comp (x 2 c)
    have q := (x 0 m.isOper).comp p
    have r : IsOper fun i f => ∑ k, lift (Ψ k i) f := by simpa only [Finset.sum_fn] using IsOper.sum fun k _ => isOper_lift (o k)
    unfold X
    rw [← app_comp (x 1 b) (x 2 c), ← app_comp (x 0 m.isOper) p, ← app_sum fun k _ => isOper_lift (o k), ← app_sub q r]
    refine .trans (congrArg _ (funext₂ fun i f => ?_)) (app_comp (x 0 a) (q.sub r))
    have := lift_comp (at[1] (B i)) (at[2] (C i)) f
    rw [lift_onFactor, lift_onFactor] at this
    rw [lift_comp, lift_onFactor, onFactor_mul (P := fun _ => Hs), Finset.sum_fn]
    exact congrArg (fun v => at[0] (A i) fun z => g i (z 0) * v z - ∑ k, lift (Ψ k i) f z) this
  have k {i j A B} (a : IsOper A) (b : IsOper B) (n : i ≠ j := by decide) : Commute (X i A) (X j B) :=
    (app_comp (x i a) (x j b)).symm.trans ((app_congr ((x i a).comp (x j b)) ((x j b).comp (x i a))
      ((a.onFactor_comm (P := fun _ => Hs) b n).mono fun _ h => h ⊥)).trans (app_comp (x j b) (x i a)))
  have i (j) {A : σ → _} (a : IsOper A) (e : ∀ i f, A i (A i f) = A i f) : IsIdempotentElem (X j A) :=
    (app_comp (x j a) (x j a)).symm.trans (by simp only [onFactor_onFactor, e]; rfl)
  have l {A} (a : IsOper A) : Commute (X 1 B * X 2 C) (X 0 A) := (k b a).mul_left (k c a)
  rw [e, u]
  change X 1 B * X 2 C * _ = X 0 A * X 1 B * X 2 C * _
  rw [(l a).left_comm, mul_sub, (l m.isOper).left_comm, ((i 1 b eb).mul_of_commute (k b c) (i 2 c ec)).eq, ← (l m.isOper).eq, ← mul_sub]
  rfl

variable (K) in
theorem exists_nodes_realDim : ∃ C : ℕ, ∀ {s t τ η ε : ℝ}, 0 < s → 0 < t → t + 3 * s ≤ τ → 0 < η → η ≤ τ → 0 < ε → ∀ (p : Hs) (μ : σ → Var Hs →₀ ℕ),
    (∀ᶠ i in σ.𝒰, (μ i).degree = expo (t + 2 * s) i) → ∀ (T : DisjointFramings K (Fin 4)) {M N : T.label.Sub}, dim M ≠ ⊤ → dim N ≠ ⊤ →
      letI Θ := T.label.along 0 (fun _ => p) τ * T.label.along 1 (fun _ => p) s * T.label.along 2 (fun _ => p) t
      ∃ (n : ℕ) (δ : Fin n → Dˣ) (Φ : Fin n → T.label.End), n * η ^ 4 ≤ (τ / s) ^ C * τ ^ 4 ∧ (∀ b, T.IsNode p (δ b) η (Φ b)) ∧
        realModuleDim₂ ((M.map (Θ * T.label.mul fun i z => monomialAt p (μ i) (z 0))).map N.mkQ) ≤ ∑ b, realModuleDim₂ ((M.map (Θ * Φ b)).map N.mkQ) + ε := by
  obtain ⟨C, h⟩ := exists_nodes σ
  refine ⟨C, @fun s t τ η ε s₀ t₀ l η₀ l' ε₀ p μ deg T M N fM fN => ?_⟩
  obtain ⟨R, h⟩ := h s₀ t₀ l η₀ l' p μ deg
  choose n δ Ψ few node small using fun k : ℕ => h k (-k)
  set Θ := T.label.along 0 (fun _ => p) τ * T.label.along 1 (fun _ => p) s * T.label.along 2 (fun _ => p) t
  set U := T.label.mul fun i z => monomialAt p (μ i) (z 0)
  let Φ (k b) := T.label.app fun i => lift (Ψ k b i)
  have o (r) := isOper_taylorPoly (.expo (σ := σ) r) p
  have x {n} (a : Fin n) (r) := (o r).onFactor (P := fun _ => Hs) (a := a)
  have m := isMult_monomialAt_of_degree_eq deg p
  have lim (f) : Tendsto (fun k => (∑ b, Θ * Φ k b) f) atTop (𝓝 ((Θ * U) f)) := by
    have := (((continuous_app (x 1 s)).comp (continuous_app (x 2 t))).tendsto' 0 0 (by simp)).comp (tendsto_app_lift (fun k => (x 0 τ).comp
      ((((x 1 s).comp (x 2 t)).mul_left (m.comp (isFn_apply (𝕜 := ⊥) 0))).sub (.sum (s := .univ) fun b _ => (node k b).isOper))) small f)
    convert this.const_sub ((Θ * U) f) using 2 with k
    · refine .trans ?_ congr((Θ * U) f - $(app_lift_error T.label.toJets (o τ) (o s) (o t) m (fun b => (node k b).isOper) (by simp) (by simp)) f).symm
      change _ = _ - (Θ * (U - ∑ b, Φ k b)) f
      simp
    · simp
  by_contra! c
  replace c (k) := lt_sub_iff_add_lt.2 (c _ _ (Φ k) (few k) fun b => (node k b).acts T)
  have := dim_quot_le_of_tendsto (M := M) (Φ := Θ * U) (Ψ := fun k => ∑ b, Θ * Φ k b) fN (fun f _ z => ((continuous_eval z).tendsto _).comp (lim f))
    fun k => le_trans ?_ (ENNReal.ofReal_le_ofReal (c k).le)
  · exact (sub_lt_self _ ε₀).not_ge (ENNReal.toReal_le_of_le_ofReal ((Finset.sum_nonneg fun _ _ => realModuleDim_nonneg₂ _).trans (c 0).le) this)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => realModuleDim_nonneg₂ _]
  simp only [ofReal_realModuleDim (dim_map_ne_top (dim_map_ne_top fM _) _)]
  refine (dim_mono ?_).trans (dim_iSup_le _)
  rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
  rw [LinearMap.sum_apply, map_sum]
  exact Submodule.sum_mem_iSup fun b => ⟨_, ⟨f, m, rfl⟩, rfl⟩

end SteinbergRankThree.Rotations
