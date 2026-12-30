import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Invariants

open TensorProduct Module Matrix Filter
open FontaineMazurTheory.Checks.DeRhamExamples

noncomputable section

namespace FontaineMazurTheory.Checks.HodgeTateExamples

variable {Q B I V W : Type*} [Field Q] [AddCommGroup V] [Module Q V] [AddCommGroup W] [Module Q W]

section Ring

variable [CommRing B] [Algebra Q B] {N N' : Submodule Q B} {d : B ⊗[Q] V}

variable (V) in
def part (N : Submodule Q B) : Submodule Q (B ⊗[Q] V) := LinearMap.range (N.subtype.rTensor V)

theorem tmul_mem_part {b : B} (hb : b ∈ N) (v : V) : b ⊗ₜ[Q] v ∈ part V N := ⟨⟨b, hb⟩ ⊗ₜ v, rfl⟩

theorem mem_part_iff_sum : d ∈ part V N ↔
    ∃ (n : ℕ) (b : Fin n → B) (v : Fin n → V), (∀ i, b i ∈ N) ∧ d = ∑ i, b i ⊗ₜ v i := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, b, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
    exact ⟨n, fun i => b i, v, fun i => (b i).2, by simp⟩
  · rintro ⟨n, b, v, hb, rfl⟩
    exact sum_mem fun i _ => tmul_mem_part (hb i) _

theorem smul_mem_part {c : B} (h : ∀ b ∈ N, c * b ∈ N') (hd : d ∈ part V N) : c • d ∈ part V N' := by
  obtain ⟨n, b, v, hb, rfl⟩ := mem_part_iff_sum.1 hd
  rw [Finset.smul_sum]
  exact sum_mem fun i _ => tmul_mem_part (h _ (hb i)) _

theorem part_mono (h : N ≤ N') : part V N ≤ part V N' := fun d hd => by
  simpa using smul_mem_part (c := 1) (N' := N') (fun b hb => by simpa using h hb) hd

theorem lTensor_mem_part (f : V →ₗ[Q] W) (hd : d ∈ part V N) : f.lTensor B d ∈ part W N := by
  obtain ⟨n, b, v, hb, rfl⟩ := mem_part_iff_sum.1 hd
  rw [map_sum]
  exact sum_mem fun i _ => tmul_mem_part (hb i) _

theorem mem_part_iff_repr {ι : Type*} (β : Basis ι Q V) :
    d ∈ part V N ↔ ∀ k, (β.baseChange B).repr d k ∈ N := by
  refine ⟨fun hd k => ?_, fun h => ?_⟩
  · obtain ⟨n, b, v, hb, rfl⟩ := mem_part_iff_sum.1 hd
    rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun i _ => ?_
    rw [Basis.baseChange_repr_tmul]
    exact N.smul_mem _ (hb i)
  · rw [← (β.baseChange B).linearCombination_repr d, Finsupp.linearCombination_apply]
    refine sum_mem fun k _ => ?_
    simpa [smul_tmul'] using tmul_mem_part (h k) (β k)

variable {a : I → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V} {τ' : I → W →ₗ[Q] W}

theorem lTensor_mem_invariants (f : V →ₗ[Q] W) (hf : ∀ i v, τ' i (f v) = f (τ i v))
    (hd : d ∈ invariants a τ) : f.lTensor B d ∈ invariants a τ' := fun i => by
  conv_rhs => rw [← hd i]
  clear hd
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp [hf]
  | add x y hx hy => simp only [map_add, hx, hy]

def Within (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V) (N N' : Submodule Q B) : Prop :=
  ∀ d ∈ invariants a τ, d ∈ part V N → d ∈ part V N'

theorem Within.summand {ι : Type*} (h : Within a τ N N') (f : ι → W →ₗ[Q] V) (g : ι → V →ₗ[Q] W)
    (hf : ∀ k i v, τ i (f k v) = f k (τ' i v))
    (hg : ∀ v, ∀ᶠ s : Finset ι in atTop, ∑ k ∈ s, g k (f k v) = v) : Within a τ' N N' := by
  intro d hd hN
  have : ∀ᶠ s : Finset ι in atTop, ∑ k ∈ s, (g k).lTensor B ((f k).lTensor B d) = d := by
    clear hd hN
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul x v => exact (hg v).mono fun s hs => by simp [← tmul_sum, hs]
    | add x y hx hy =>
      filter_upwards [hx, hy] with s hx hy
      simp only [map_add, Finset.sum_add_distrib, hx, hy]
  obtain ⟨s, hs⟩ := this.exists
  rw [← hs]
  exact sum_mem fun k _ =>
    lTensor_mem_part _ (h _ (lTensor_mem_invariants _ (hf k) hd) (lTensor_mem_part _ hN))

theorem within_map_iff {E L : Type*} [Field E] [Field L] [Algebra Q E] [Algebra Q L] (j : E →ₐ[Q] L)
    {r : ℕ} (M : I → Matrix (Fin r) (Fin r) E) :
    Within a (fun i => ((M i).map j).mulVecLin.restrictScalars Q) N N' ↔
      Within a (fun i => (M i).mulVecLin.restrictScalars Q) N N' := by
  letI := j.toRingHom.toAlgebra
  have : IsScalarTower Q E L := .of_algebraMap_eq fun x => (j.commutes x).symm
  have hj (p : Dual E L) (x : E) (y : L) : p (j x * y) = x * p y := p.map_smul x y
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' L)
    refine h.summand (fun _ : Unit => j.toLinearMap.compLeft (Fin r))
      (fun _ => (p.restrictScalars Q).compLeft (Fin r))
      (fun _ i v => by ext n; simp [mulVec, dotProduct]) fun v => ?_
    filter_upwards [eventually_ge_atTop Finset.univ] with s hs
    obtain rfl : s = Finset.univ := Finset.univ_subset_iff.1 hs
    ext n
    simpa [hp] using hj p (v n) 1
  · let β := Module.Free.chooseBasis E L
    refine h.summand (fun k => ((β.coord k).restrictScalars Q).compLeft (Fin r))
      (fun k => (LinearMap.mulRight Q (β k) ∘ₗ j.toLinearMap).compLeft (Fin r))
      (fun k i v => by ext n; simp [mulVec, dotProduct, hj, -Basis.coord_apply]) fun v => ?_
    filter_upwards [eventually_all.2 fun n => eventually_ge_atTop (β.repr (v n)).support] with s hs
    ext n
    conv_rhs => rw [← β.linearCombination_repr (v n), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (hs n) _ (by simp)]
    rw [Finset.sum_apply]
    rfl

theorem repr_map_of_diagonal {ι : Type*} (β : Basis ι Q V) (φ : B →ₐ[Q] B) {f : V →ₗ[Q] V} (c : ι → Q)
    (hf : ∀ k, f (β k) = c k • β k) (d : B ⊗[Q] V) (k : ι) :
    (β.baseChange B).repr (TensorProduct.map φ.toLinearMap f d) k =
      algebraMap Q B (c k) * φ ((β.baseChange B).repr d k) := by
  have : β.coord k ∘ₗ f = c k • β.coord k := β.ext fun n => by
    by_cases h : n = k <;> simp [hf, h]
  have this (v : V) : β.repr (f v) k = c k * β.repr v k := DFunLike.congr_fun this v
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp [this, Algebra.smul_def, mul_assoc]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]

end Ring

variable [Field B] [Algebra Q B] {a : I → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V} {N : Submodule Q B}

theorem span_part_iff (hN : ∀ c, (∀ i, a i c = c) → ∀ b ∈ N, c * b ∈ N) :
    Submodule.span B ((part V N : Set (B ⊗[Q] V)) ∩ invariants a τ) = ⊤ ↔
      Spanned a τ ∧ invariants a τ ⊆ part V N := by
  refine ⟨fun h => ⟨top_unique (h.ge.trans (Submodule.span_mono Set.inter_subset_right)), fun d hd => ?_⟩,
    fun h => by rw [Set.inter_eq_right.2 h.2]; exact h.1⟩
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent B ((part V N : Set (B ⊗[Q] V)) ∩ invariants a τ)
  rw [h, ← Subtype.range_coe (s := s)] at hspan
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.eq_top_iff'.1 hspan d)
  refine Submodule.sum_mem _ fun x hx => smul_mem_part (hN _ fun i => ?_) (hs x.2).1
  have h2 := hd i
  simp only [Finsupp.sum, map_sum, DeRhamExamples.map_smul_left, fun y : s => (hs y.2).2 i] at h2
  exact linearIndependent_iff'ₛ.1 hli _ _ _ h2 x hx

theorem map_period_tmul (φ : B →ₐ[Q] B) {c : Q} (hc : c ≠ 0) {t : B} (ht : φ t = algebraMap Q B c * t)
    {k : ℤ} {f : V →ₗ[Q] V} {v : V} (hf : f v = c ^ k • v) :
    TensorProduct.map φ.toLinearMap f ((t ^ (-k)) ⊗ₜ v) = (t ^ (-k)) ⊗ₜ v := by
  rw [map_tmul, hf, ← smul_tmul, AlgHom.toLinearMap_apply, map_zpow₀, ht, mul_zpow, ← map_zpow₀,
    ← Algebra.smul_def, _root_.zpow_neg c, smul_inv_smul₀ (zpow_ne_zero _ hc)]

section Valuation

open WithZero

variable (v : Valuation B ℤᵐ⁰) (hv : ∀ c : Q, v (algebraMap Q B c) ≤ 1)

def orderAtLeast (i : ℤ) : Submodule Q B where
  carrier := {x | v x ≤ exp (-i)}
  zero_mem' := by simp
  add_mem' := v.map_add_le
  smul_mem' c x hx := by
    rw [Set.mem_setOf_eq, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (hv c)).trans hx

theorem mem_orderAtLeast {i : ℤ} {x : B} : x ∈ orderAtLeast v hv i ↔ v x ≤ exp (-i) := Iff.rfl

theorem exists_order {d : B ⊗[Q] V} (hd : d ≠ 0) : ∃ m : ℤ, ∀ i, d ∈ part V (orderAtLeast v hv i) ↔ i ≤ m := by
  let β := Module.Free.chooseBasis Q V
  obtain ⟨k, hk, hmax⟩ := ((β.baseChange B).repr d).support.exists_max_image
    (fun k => v ((β.baseChange B).repr d k)) (by simpa using hd)
  have h0 : v ((β.baseChange B).repr d k) ≠ 0 := by simpa using hk
  refine ⟨-log (v ((β.baseChange B).repr d k)), fun i => ?_⟩
  rw [mem_part_iff_repr β, le_neg, log_le_iff_le_exp h0]
  refine ⟨fun h => h k, fun h n => ?_⟩
  by_cases hn : (β.baseChange B).repr d n = 0
  · simp [hn]
  · exact (hmax n (by simpa using hn)).trans h

theorem smul_mem_part_iff {c : B} {k : ℤ} (hc : v c = exp k) (d : B ⊗[Q] V) (i : ℤ) :
    c • d ∈ part V (orderAtLeast v hv i) ↔ d ∈ part V (orderAtLeast v hv (i + k)) := by
  simp only [mem_part_iff_repr (Module.Free.chooseBasis Q V), mem_orderAtLeast, map_smul,
    Finsupp.smul_apply, smul_eq_mul, map_mul, hc]
  refine forall_congr' fun n => ?_
  rw [← le_div_iff₀' exp_pos, ← exp_sub, neg_add']

end Valuation

end FontaineMazurTheory.Checks.HodgeTateExamples
