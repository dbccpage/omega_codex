import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Function Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {𝕜 : Coef}
  {γ : GL (Fin 3) ℚ_[ℓ]} {y : Hs}

namespace IsGraph

variable (n : a ≠ b) (R : IsGraph 𝕜 a fun _ : ι → Hs => y) (Q : IsGraph 𝕜 b fun _ : ι → Hs => γ • y) (P : IsGraph 𝕜 b fun z : ι → Hs => γ • z a)
  {f : Fn 𝕜 (ι → Hs)} {c d : ℕ}
include n

theorem tay_point_mul {φ : (ι → Hs) → Hs} (h : IsGraph 𝕜 b φ) (t v f) : h.tay t (R.eqn v * f) = R.eqn v * h.tay t f := h.tay_mul (by simp [eqn, n]) ..

theorem tay_tay_eq_zero {φ : (ι → Hs) → Hs} (h : IsGraph 𝕜 b φ) (m : f ∈ R.ideal ^ c ⊔ h.ideal ^ d) : R.tay c (h.tay d f) = 0 := by
  obtain ⟨f, p, g, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, h.tay_eq_zero.2 q, add_zero, tay_eq_zero]
  simpa using R.map_mem_mul _ (R.tay_point_mul n h d) (I := ⊤) (J := ⊤) (n := c) (f := f) (by simp) (by simpa)

omit n in
theorem sup_eq : R.ideal ⊔ P.ideal = R.ideal ⊔ Q.ideal := by
  have m (v) : Q.eqn v - P.eqn v ∈ R.ideal := R.mem_ideal (by simp [eqn])
  refine le_antisymm ?_ ?_ <;> refine sup_le le_sup_left (Ideal.span_le.2 (Set.range_subset_iff.2 fun v => ?_))
  · simpa using sub_mem (Ideal.mem_sup_right (Q.eqn_mem v)) (Ideal.mem_sup_left (m v))
  · simpa using add_mem (Ideal.mem_sup_right (P.eqn_mem v)) (Ideal.mem_sup_left (m v))

theorem box_eq_zero (m : f ∈ (R.ideal ⊔ P.ideal) ^ (c + d)) : R.tay c (Q.tay d f) = 0 :=
  R.tay_tay_eq_zero n Q (Ideal.sup_pow_add_le_pow_sup_pow (R.sup_eq Q P ▸ m))

theorem sub_tay_mem_sup (m : f ∈ R.ideal ^ c) : f - P.tay d f ∈ (R.ideal ⊔ P.ideal) ^ (c + d) := by
  rw [pow_add]
  exact Ideal.mul_mono (Ideal.pow_right_mono le_sup_left c) (Ideal.pow_right_mono le_sup_right d) (R.map_mem_mul (.id _ - P.tay d)
    (by simp [R.tay_point_mul n, mul_sub]) (I := ⊤) (fun f _ => P.sub_tay_mem d f) (by simpa))

theorem tay_mem_sup (m : f ∈ (R.ideal ⊔ P.ideal) ^ c) : P.tay d f ∈ (R.ideal ⊔ P.ideal) ^ c := by
  rw [← Ideal.add_eq_sup, add_pow] at m ⊢
  refine Finset.sum_induction _ (fun I : Ideal _ => ∀ f ∈ I, P.tay d f ∈ I) (fun I J i j f m => ?_) (by simp) (fun k l f m => ?_) f m
  · obtain ⟨f, p, g, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]; exact Submodule.add_mem_sup (i f p) (j g q)
  rw [Ideal.natCast_eq_top (Nat.choose_ne_zero (by grind)), Ideal.mul_top] at m ⊢
  exact R.map_mem_mul _ (R.tay_point_mul n P d) (fun _ m => P.tay_mem m d) m

end IsGraph

namespace Cuts

variable (L : Cuts K (ι → Hs) (ι → G))

variable (𝕜) in
def Realises (Φ : L.End) (A : σ → Fn 𝕜 (ι → Hs) → Fn 𝕜 (ι → Hs)) : Prop := ∃ B, IsOper B ∧ L.app B = Φ ∧ ∀ i f, B i f.1 = (A i f).1

namespace Realises

variable {L} {Φ Ψ : L.End} {A B : σ → Fn 𝕜 (ι → Hs) → Fn 𝕜 (ι → Hs)}

theorem one : L.Realises 𝕜 1 fun _ f => f := ⟨_, .id, Jets.app_id, fun _ _ => rfl⟩

theorem along {φ : (ι → Hs) → Hs} (h : IsGraph 𝕜 a φ) (t) : L.Realises 𝕜 (L.along a φ t) fun i => h.tay (expo t i) :=
  ⟨_, isOper_taylorAlong (.expo t) h.isFn, rfl, fun _ _ => rfl⟩

theorem mul : L.Realises 𝕜 Φ A → L.Realises 𝕜 Ψ B → L.Realises 𝕜 (Φ * Ψ) fun i f => A i (B i f) := by
  rintro ⟨_, h, rfl, p⟩ ⟨_, k, rfl, q⟩; exact ⟨_, h.comp k, Jets.app_comp h k, by simp [p, q]⟩

theorem sub : L.Realises 𝕜 Φ A → L.Realises 𝕜 Ψ B → L.Realises 𝕜 (Φ - Ψ) fun i f => A i f - B i f := by
  rintro ⟨_, h, rfl, p⟩ ⟨_, k, rfl, q⟩; exact ⟨_, h.sub k, Jets.app_sub h k, fun i f => by rw [p, q]; rfl⟩

theorem eq : L.Realises 𝕜 Φ A → L.Realises 𝕜 Ψ B → (∀ᶠ i in σ.𝒰, ∀ f, A i f - B i f = 0) → Φ = Ψ := by
  rintro ⟨_, h, rfl, p⟩ ⟨_, k, rfl, q⟩ e
  refine Jets.app_congr h k (e.mono fun i e f m => ?_)
  lift f to Fn 𝕜 (ι → Hs) using mem_Fn.2 (m.mono bot_le)
  rw [p, q, sub_eq_zero.1 (e f)]

end Realises

variable {L} (n : a ≠ b) {s : L.Fun} {c d r t : ℝ}

local notation "R" => L.along a fun _ => y
local notation "Q" => L.along b fun _ => γ • y
local notation "P" => L.along b fun z => γ • z a

theorem along_of_nonpos (h : t ≤ 0) (a φ) : L.along a φ t = 0 := by
  unfold along taylorAlong; simp only [exponent_eq_zero_of_nonpos h, taylorPoly_zero]; exact Jets.app_zero

include n

variable (γ y) in
theorem exists_graphs : ∃ 𝕜, IsGraph 𝕜 a (fun _ : ι → Hs => y) ∧ IsGraph 𝕜 b (fun _ : ι → Hs => γ • y) ∧ IsGraph 𝕜 b fun z : ι → Hs => γ • z a :=
  ((Coef.eventually_has y).and (Coef.eventually_has (γ • y))).exists.imp fun _ h => ⟨isGraph_const h.1 a, isGraph_const h.2 b, isGraph_smul n ..⟩

theorem box_mul_point : R c * Q d = R c * Q d * R c := by
  obtain ⟨𝕜, u, v, -⟩ := exists_graphs γ y n
  have k := (Realises.along (L := L) u c).mul (.along v d)
  refine k.eq (k.mul (.along u c)) (.of_forall fun i f => ?_)
  simp only [← map_sub]; exact u.tay_tay_eq_zero n v (Ideal.mem_sup_left (u.sub_tay_mem ..))

theorem box_mul_graph (c₀ : 0 ≤ c) (d₀ : 0 ≤ d) (r₀ : 0 ≤ r) (t₀ : 0 ≤ t) (e : c + d = r + t) : R c * Q d * (1 - R r) = R c * Q d * P t * (1 - R r) := by
  obtain ⟨𝕜, u, v, w⟩ := exists_graphs γ y n
  have k := (Realises.along (L := L) u c).mul (.along v d)
  refine (k.mul (.sub .one (.along u r))).eq ((k.mul (.along w t)).mul (.sub .one (.along u r))) ?_
  filter_upwards [scaledExponent_add c₀ d₀, scaledExponent_add r₀ t₀] with i p q f
  rw [← map_sub, ← map_sub]; refine u.box_eq_zero n v w ?_
  rw [← p, e, q]; exact u.sub_tay_mem_sup n w (u.sub_tay_mem ..)

theorem box_graph_mul_point (c₀ : 0 ≤ c) (d₀ : 0 ≤ d) : R c * Q d * P t = R c * Q d * P t * Q (c + d) := by
  obtain ⟨𝕜, u, v, w⟩ := exists_graphs γ y n
  have k := ((Realises.along (L := L) u c).mul (.along v d)).mul (.along w t)
  refine k.eq (k.mul (.along v _)) ((scaledExponent_add c₀ d₀).mono fun i p f => ?_)
  simp only [← map_sub, p]
  exact u.box_eq_zero n v w (u.tay_mem_sup n w (Ideal.pow_right_mono (le_sup_right.trans (u.sup_eq v w).ge) _ (v.sub_tay_mem ..)))

theorem graph_mul_box (c₀ : 0 ≤ c) (t₀ : 0 ≤ t) : R c * P t = R c * P t * (R c * Q (c + t)) := by
  obtain ⟨𝕜, u, v, w⟩ := exists_graphs γ y n
  have k := (Realises.along (L := L) u c).mul (.along w t)
  refine k.eq (k.mul (.mul (.along u _) (.along v _))) ((scaledExponent_add c₀ t₀).mono fun i p f => ?_)
  simp only [← map_sub, p]
  refine u.tay_tay_eq_zero n w (sub_add_sub_cancel f (v.tay (expo c i + expo t i) f) _ ▸ add_mem ?_ (Ideal.mem_sup_left (u.sub_tay_mem ..)))
  exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono (le_sup_right.trans (u.sup_eq v w).ge) _ (v.sub_tay_mem ..))

end Cuts

end SteinbergRankThree.Lam
