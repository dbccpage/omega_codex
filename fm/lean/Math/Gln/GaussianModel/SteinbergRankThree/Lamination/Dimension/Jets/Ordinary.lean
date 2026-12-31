import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Exponent
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section

namespace SteinbergRankThree.Lam.Dim

open GaussianFoundations Maass RankTwoForms Half Filter Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] (J : Jets K P) {𝕜 : Coef} {z : P} {R : ℕ}
  {f : P → Cl}

theorem exists_series (z : P) : ∃ φ : (P → Cl) →ₗ[Cl] MvPowerSeries (Var P) Cl, ∀ 𝕜 f, IsFn 𝕜 f → φ f = taylor z f := by
  let V : Submodule Cl (P → Cl) :=
    { carrier := {f | ∀ᶠ 𝕜 in atTop, IsFn 𝕜 f}
      zero_mem' := .of_forall fun _ => isFn_const (zero_mem _)
      add_mem' a b := (a.and b).mono fun _ h => h.1.add h.2
      smul_mem' c _ a := ((Coef.eventually_mem c).and a).mono fun _ h => (isFn_const h.1).mul h.2 }
  obtain ⟨φ, e⟩ := LinearMap.exists_extend (p := V)
    { toFun f := taylor z f
      map_add' f g := (Eventually.and f.2 g.2).exists.elim fun _ h => h.1.taylor_add h.2 z
      map_smul' c f := (Eventually.exists f.2).elim fun _ h => IsFn.taylor_smul h c z }
  exact ⟨φ, fun 𝕜 f h => congr($e ⟨f, (eventually_ge_atTop 𝕜).mono fun _ => h.mono⟩)⟩

def series (z : P) : (P → Cl) →ₗ[Cl] MvPowerSeries (Var P) Cl := (exists_series z).choose

theorem series_eq (h : IsFn 𝕜 f) (z) : series z f = taylor z f := (exists_series z).choose_spec 𝕜 f h

@[irreducible] def jet (i : σ) (z : P) : (P → Cl) →ₗ[Cl] J.Idx i → Cl := .pi fun u => MvPowerSeries.coeff (J.deg i u) ∘ₗ series z

theorem jet_eq (h : IsFn 𝕜 f) (i z) : J.jet i z f = jet J i z f := by ext; simp [jet, Jets.jet, series_eq h]

def jets (S : Finset P) (i : σ) : (P → Cl) →ₗ[Cl] S × J.Idx i → Cl := .pi fun w => .proj w.2 ∘ₗ jet J i w.1

theorem jets_apply (S i f w) : jets J S i f w = jet J i w.1 f w.2 := rfl

theorem jet_mem (h : IsFn 𝕜 f) (k : 𝕜.Has z) (i u) : jet J i z f u ∈ 𝕜 := jet_eq J h i z ▸ h.coeff_mem k _

theorem jet_le (m : z ∈ region P R) {t i} (h : f ∈ Sec 𝕜 (region P R) fun _ => size t i) (u) :
    ‖jet J i z f u‖₊ ≤ size (t + ((R + 1) * Fintype.card (Var P) : ℕ)) i := by
  have p := ell_pos
  have r : ((ℓ : ℝ≥0) ^ (R + 1))⁻¹ * height z < 1 :=
    (inv_mul_lt_one₀ (by positivity)).2 ((mem_region_iff_height.1 m).trans_lt (pow_lt_pow_right₀ one_lt_ell R.lt_succ_self))
  have c := (h.1.cauchy r).1 (fun y k => h.2 y (by rwa [mem_region_iff_height, height_eq_of_mem_disc r k, ← mem_region_iff_height])) (J.deg i u)
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_mul] at c
  rw [← jet_eq J h.1, size_add, size_natCast, mul_assoc]
  refine c.trans ?_
  gcongr
  · exact one_lt_ell.le
  · simpa [Finsupp.degree_eq_sum] using Finset.sum_le_card_nsmul .univ _ _ fun v _ => (J.deg_lt i u v).le

theorem exists_jet_le (R t) : ∃ C : ℝ, ∀ i, ∀ y ∈ region P R, ∀ f ∈ Sec 𝕜 (region P R) fun _ => size t i,
    ∀ u, ‖jet J i y f u‖ ≤ Real.exp (C * σ.N i) :=
  ⟨_, fun i _ m _ h u => (NNReal.coe_le_coe.2 (jet_le J m h u)).trans_eq (size_eq_exp _ i)⟩

theorem exists_points (m : z ∈ region P R) (k : 𝕜.Has z) (t t' : ℝ) : ∃ (S : Finset P) (c : ℕ), (∀ y ∈ S, y ∈ region P R ∧ 𝕜.Has y) ∧
    ∀ i : σ, ∀ f ∈ Sec 𝕜 (region P (R + 1)) fun _ => size t' i, (∀ w, ‖jets J S i f w‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (c * σ.N i)) →
      f ∈ Sec 𝕜 (region P R) fun _ => size t i := by
  have p := ell_pos
  obtain ⟨a, ha⟩ := exists_nat_ge t'
  obtain ⟨b, hb⟩ := exists_nat_ge (-t)
  obtain ⟨δ, d, S, s, h⟩ := exists_small_of_jets m (a + b)
  obtain ⟨c, l⟩ := exists_pow_lt_of_lt_one d (inv_lt_one_of_one_lt₀ one_lt_ell)
  refine ⟨S, c, fun y o => ⟨(s y o).1, (s y o).2 𝕜 k⟩, fun i f o j => ⟨o.1, fun y r => ?_⟩⟩
  have g : IsFn 𝕜 ((ℓ : Cl) ^ (a * σ.N i) • f) := (isFn_const (pow_mem (natCast_mem 𝕜 ℓ) _)).mul o.1
  have n (x : Cl) : ‖(ℓ : Cl) ^ (a * σ.N i) • x‖₊ = (size a i)⁻¹ * ‖x‖₊ := by simp [size_natCast]
  have := h 𝕜 (σ.N i) _ ⟨g, fun y r => ?_⟩ (fun y r α e => ?_) y r
  · rw [Pi.smul_apply, n, add_mul, pow_add, inv_pow, inv_pow, ← size_natCast, ← size_natCast, mul_le_mul_iff_right₀ (by simp), ← size_neg] at this
    exact this.trans (size_mono (by linarith))
  · rw [Pi.smul_apply, n]; exact inv_mul_le_one_of_le₀ ((o.2 y r).trans (size_mono ha)) zero_le
  · obtain ⟨u, rfl⟩ := J.exists_deg i e
    change ‖J.jet i y _ u‖₊ ≤ _
    rw [jet_eq J g, map_smul, Pi.smul_apply, n]
    exact mul_le_of_le_one_of_le (inv_le_one_of_one_le₀ (by simp)) ((j (⟨y, r⟩, u)).trans (by rw [pow_mul]; gcongr))

def jetMat (g : ∀ i, J.Idx i → P → Cl) (z : P) (i : σ) : Matrix (J.Idx i) (J.Idx i) Cl := .of fun u v => jet J i z (g i v) u

theorem jetMat_mulVec (g z i x) : jetMat J g z i *ᵥ x = jet J i z (∑ v, x v • g i v) := by
  ext; simp [jetMat, mulVec, dotProduct, mul_comm]

theorem ordinary_jetMat {g : ∀ i, J.Idx i → P → Cl} (h : ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ v, g i v ∈ Sec 𝕜 (region P R) fun _ => size t i) (z) :
    Ordinary (jetMat J g z) := by
  obtain ⟨R, m⟩ := exists_region z
  obtain ⟨t, h⟩ := h R
  obtain ⟨C, c⟩ := exists_jet_le (𝕜 := 𝕜) J R t
  obtain ⟨𝕜', k, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
  exact ⟨⟨C, h.mono fun i h u v => c i z m _ (h v) u⟩, 𝕜', h.mono fun i h u v => jet_mem J ((h v).1.mono l) k i u⟩

end SteinbergRankThree.Lam.Dim
