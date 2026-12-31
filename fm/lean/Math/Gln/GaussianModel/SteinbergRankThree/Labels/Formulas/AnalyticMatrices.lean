import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree
open Maass Half Filter Matrix
open scoped Kronecker

variable [Datum] {σ : Scale} {ι ι' κ κ' : σ → Type} {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {m m' : P → ∀ i, Matrix (ι i) (ι' i) Cl} {o : σ → ℕ}

abbrev IsFnMat (m : P → ∀ i, Matrix (ι i) (ι' i) Cl) : Prop := ∃ 𝕜, ∀ i u v, IsFn 𝕜 fun z => m z i u v

namespace IsFnMat

theorem sub : IsFnMat m → IsFnMat m' → IsFnMat fun z i => m z i - m' z i
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, fun i u v => ((h i u v).mono le_sup_left).sub ((k i u v).mono le_sup_right)⟩

theorem add : IsFnMat m → IsFnMat m' → IsFnMat fun z i => m z i + m' z i
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, fun i u v => ((h i u v).mono le_sup_left).add ((k i u v).mono le_sup_right)⟩

theorem mul [∀ i, Fintype (ι' i)] {a : P → ∀ i, Matrix (ι' i) (κ i) Cl} : IsFnMat m → IsFnMat a → IsFnMat fun z i => m z i * a z i
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, fun i u v => .sum fun w _ => ((h i u w).mono le_sup_left).mul ((k i w v).mono le_sup_right)⟩

theorem kronecker {a : P → ∀ i, Matrix (κ i) (κ' i) Cl} : IsFnMat m → IsFnMat a → IsFnMat fun z i => m z i ⊗ₖ a z i
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, fun i u v => ((h i u.1 v.1).mono le_sup_left).mul ((k i u.2 v.2).mono le_sup_right)⟩

theorem comp {φ : Q → P} : IsFnMat m → IsFn 𝕜 φ → IsFnMat fun z => m (φ z)
  | ⟨_, h⟩, k => ⟨_, fun i u v => ((h i u v).mono le_sup_left).comp (k.mono le_sup_right)⟩

end IsFnMat

namespace IsAnalytic

theorem fnMat (h : IsAnalytic m) : IsFnMat m := h.isFn

theorem const {a : ∀ i, Matrix (ι i) (ι' i) Cl} (b : Adic.Bounded a) (h : ∀ i u v, a i u v ∈ 𝕜) : IsAnalytic fun _ : P => a :=
  ⟨⟨𝕜, fun i u v => isFn_const (h i u v)⟩, fun _ => b.imp fun _ h => h.mono fun _ h _ _ => h⟩

theorem zero : IsAnalytic fun (_ : P) i => (0 : Matrix (ι i) (ι' i) Cl) := const (𝕜 := ⊥) .zero (by simp)

theorem one [∀ i, DecidableEq (ι i)] : IsAnalytic fun (_ : P) i => (1 : Matrix (ι i) (ι i) Cl) :=
  const (𝕜 := ⊥) .one fun i u v => by rw [Matrix.one_apply]; split <;> simp

theorem of_entries₂ {α β : σ → Type} {a : P → ∀ i, Matrix (κ i) (κ' i) Cl} {b : P → ∀ i, Matrix (α i) (β i) Cl} (h : IsAnalytic m) (k : IsAnalytic a)
    (e : ∀ i (p : (P → Cl) → Prop), p 0 → (∀ u v, p (m · i u v)) → (∀ u v, p (a · i u v)) → ∀ u v, p (b · i u v)) : IsAnalytic b := by
  obtain ⟨⟨⟨𝕜, f⟩, h⟩, ⟨𝕜', g⟩, k⟩ := And.intro h k
  refine ⟨⟨𝕜 ⊔ 𝕜', fun i => e i (IsFn _) isFn_zero (fun u v => (f i u v).mono le_sup_left) fun u v => (g i u v).mono le_sup_right⟩, fun ρ => ?_⟩
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro (h ρ) (k ρ)
  refine ⟨C ⊔ D, ?_⟩
  filter_upwards [h, k] with i h k z m
  exact e i (‖· z‖ ≤ _) (by simp [Real.exp_nonneg]) (fun u v => (h z m u v).trans (by gcongr; simp)) fun u v => (k z m u v).trans (by gcongr; simp)

theorem of_entries {a : P → ∀ i, Matrix (κ i) (κ' i) Cl} (h : IsAnalytic m)
    (e : ∀ i u v, (∀ z, a z i u v = 0) ∨ ∃ u' v', ∀ z, a z i u v = m z i u' v') : IsAnalytic a := h.of_entries₂ h fun i p o k _ u v => by
  obtain e | ⟨_, _, e⟩ := e i u v <;> simp only [e]; exacts [o, k ..]

theorem submatrix (h : IsAnalytic m) (e : ∀ i, κ i → ι i) (e' : ∀ i, κ' i → ι' i) : IsAnalytic fun z i => (m z i).submatrix (e i) (e' i) :=
  h.of_entries fun _ _ _ => .inr ⟨_, _, fun _ => rfl⟩

theorem add (h : IsAnalytic m) (k : IsAnalytic m') : IsAnalytic fun z i => m z i + m' z i := by
  refine ⟨h.fnMat.add k.fnMat, fun ρ => ?_⟩
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro (h.2 ρ) (k.2 ρ)
  refine ⟨C ⊔ D, ?_⟩
  filter_upwards [h, k] with i h k z m u v
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((h z m u v).trans (by gcongr; simp)) ((k z m u v).trans (by gcongr; simp)))

theorem neg (h : IsAnalytic m) : IsAnalytic fun z i => -m z i := ⟨h.1.imp fun _ h i u v => (h i u v).neg, by simpa using h.2⟩

theorem sub (h : IsAnalytic m) (k : IsAnalytic m') : IsAnalytic fun z i => m z i - m' z i := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul [∀ i, Fintype (ι' i)] {a : P → ∀ i, Matrix (ι' i) (κ i) Cl} (h : IsAnalytic m) (k : IsAnalytic a) : IsAnalytic fun z i => m z i * a z i := by
  refine ⟨h.fnMat.mul k.fnMat, fun ρ => ?_⟩
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro (h.2 ρ) (k.2 ρ)
  refine ⟨C + D, ?_⟩
  filter_upwards [h, k] with i h k z m u v
  rw [add_mul, Real.exp_add]; exact Adic.norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (h z m u) (k z m · v)

theorem kronecker {a : P → ∀ i, Matrix (κ i) (κ' i) Cl} (h : IsAnalytic m) (k : IsAnalytic a) : IsAnalytic fun z i => m z i ⊗ₖ a z i := by
  refine ⟨h.fnMat.kronecker k.fnMat, fun ρ => ?_⟩
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro (h.2 ρ) (k.2 ρ)
  refine ⟨C + D, ?_⟩
  filter_upwards [h, k] with i h k z m u v
  grw [kroneckerMap_apply, norm_mul, h z m, k z m, add_mul, Real.exp_add]

theorem fromRows {a : P → ∀ i, Matrix (κ i) (ι' i) Cl} (h : IsAnalytic m) (k : IsAnalytic a) : IsAnalytic fun z i => fromRows (m z i) (a z i) :=
  h.of_entries₂ k fun _ _ _ a b => Sum.rec a b

theorem fromCols {a : P → ∀ i, Matrix (ι i) (κ i) Cl} (h : IsAnalytic m) (k : IsAnalytic a) : IsAnalytic fun z i => fromCols (m z i) (a z i) :=
  h.of_entries₂ k fun _ _ _ a b u => Sum.rec (a u) (b u)

theorem fromBlocks {b : P → ∀ i, Matrix (ι i) (κ' i) Cl} {c : P → ∀ i, Matrix (κ i) (ι' i) Cl} {d} (h : IsAnalytic m) (hb : IsAnalytic b)
    (hc : IsAnalytic c) (hd : IsAnalytic d) : IsAnalytic fun z i => fromBlocks (m z i) (b z i) (c z i) (d z i) := by
  simpa using (h.fromCols hb).fromRows (hc.fromCols hd)

theorem comp {φ : Q → P} (h : IsAnalytic m) (k : IsFn 𝕜 φ) : IsAnalytic fun z => m (φ z) :=
  ⟨h.fnMat.comp k, fun ρ => let ⟨r, l⟩ := exists_mapsTo_region k ρ; (h.2 r).imp fun _ h => h.mono fun _ h z m => h _ (l z m)⟩

theorem ordinary (h : IsAnalytic m) (z) : Ordinary (m z) := by
  obtain ⟨⟨ρ, r⟩, 𝕜, f⟩ := And.intro (exists_region z) h.1
  obtain ⟨k, a, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
  exact ⟨(h.2 ρ).imp fun _ h => h.mono fun _ h => h z r, k, .of_forall fun i u v => ((f i u v).mono l).apply_mem a⟩

theorem value (h : IsAnalytic m) (z) : IsAnalytic fun _ : Q => m z := let ⟨_, k⟩ := Jet.exists_has z; h.comp (isFn_point k)

theorem exists_norm_jets_le (h : IsAnalytic m) (ρ) : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ (o : σ → ℕ) u v,
    ‖actOn (fun i => jetMul (o i) z) m i u v‖ ≤ Real.exp (C * σ.N i) * ℓ ^ ((ρ + 1) * o i) :=
  let ⟨_, f⟩ := h.1
  (h.2 ρ).imp fun _ h => h.mono fun i h _ m _ _ _ => norm_jetMul_le (f i _ _) (fun y m => h y m ..) m ..

theorem ordinary_jets [IsOrder o] (h : IsAnalytic m) (z) : Ordinary (actOn (fun i => jetMul (o i) z) m) := by
  obtain ⟨⟨ρ, r⟩, 𝕜, f⟩ := And.intro (exists_region z) h.1
  obtain ⟨k, a, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
  obtain ⟨⟨C, c⟩, D, d⟩ := And.intro (h.exists_norm_jets_le ρ) (IsOrder.exists_pow_le o (ρ + 1))
  refine ⟨⟨C + D, ?_⟩, k, .of_forall fun i u v => jetMul_mem ((f i _ _).mono l) a ..⟩
  filter_upwards [c, d] with i c d u v
  grw [c z r, d, add_mul, Real.exp_add]

theorem ordinary_onJets (h : IsAnalytic m) (η z) : Ordinary (onJets η z m) := h.ordinary_jets z

end IsAnalytic

variable {z : P} {i : σ}

theorem actOn_jets_const (a : ∀ i, Matrix (ι i) (ι' i) Cl) : actOn (fun i => jetMul (o i) z) (fun _ => a) i = 1 ⊗ₖ a i := by
  ext; simp [actOn, mul_comm]

theorem actOn_jets_add (h : IsFnMat m) (k : IsFnMat m') : actOn (fun i => jetMul (o i) z) (fun y i => m y i + m' y i) i =
    actOn (fun i => jetMul (o i) z) m i + actOn (fun i => jetMul (o i) z) m' i := by
  obtain ⟨⟨_, h⟩, _, k⟩ := And.intro h k
  ext; simp [actOn, jetMul_add (h _ _ _) (k _ _ _)]

theorem actOn_jets_sub (h : IsFnMat m) (k : IsFnMat m') : actOn (fun i => jetMul (o i) z) (fun y i => m y i - m' y i) i =
    actOn (fun i => jetMul (o i) z) m i - actOn (fun i => jetMul (o i) z) m' i := by
  obtain ⟨⟨_, h⟩, _, k⟩ := And.intro h k
  ext; simp [actOn, jetMul_sub (h _ _ _) (k _ _ _)]

theorem actOn_jets_mul [∀ i, Fintype (ι' i)] {a : P → ∀ i, Matrix (ι' i) (κ i) Cl} (h : IsFnMat m) (k : IsFnMat a) :
    actOn (fun i => jetMul (o i) z) (fun y i => m y i * a y i) i = actOn (fun i => jetMul (o i) z) m i * actOn (fun i => jetMul (o i) z) a i := by
  obtain ⟨⟨_, h⟩, _, k⟩ := And.intro h k
  ext u v
  simp only [actOn, of_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  rw [jetMul_sum fun w _ => ((h i u.2 w).mono le_sup_left).mul ((k i w v.2).mono le_sup_right)]
  simp only [Matrix.sum_apply, jetMul_mul (h _ _ _) (k _ _ _), Matrix.mul_apply]

theorem intertwine_actOn {V W : σ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι i)]
    [∀ i, DecidableEq (ι' i)] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ν : ∀ i, (Q → Cl) → Matrix (W i) (W i) Cl}
    {a : Q → ∀ i, Matrix (ι i) (ι' i) Cl} {p : Matrix (W i) (V i) Cl} (h : ∀ u v, p * μ i (m · i u v) = ν i (a · i u v) * p) :
    p ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) * actOn (V := V) μ m i = actOn (V := W) ν a i * p ⊗ₖ (1 : Matrix (ι' i) (ι' i) Cl) := by
  ext u v; simpa [actOn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using congrFun₂ (h u.2 v.2) u.1 v.1

theorem jetPull_actOn [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)] {φ : Q → P} (k : IsFn 𝕜 φ)
    (h : IsFnMat m) (z) : jetPull (o i) φ z ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) * actOn (fun i => jetMul (o i) (φ z)) m i =
      actOn (fun i => jetMul (o i) z) (fun y => m (φ y)) i * jetPull (o i) φ z ⊗ₖ (1 : Matrix (ι' i) (ι' i) Cl) :=
  let ⟨_, h⟩ := h
  intertwine_actOn (m := m) (a := fun y => m (φ y)) (μ := fun i => jetMul (o i) (φ z)) (ν := fun i => jetMul (o i) z)
    fun u v => jetPull_mul_jetMul k (h i u v)

end SteinbergRankThree
