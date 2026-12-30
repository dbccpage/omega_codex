import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Defs

noncomputable section
namespace QuaternionForms
open Function Filter Topology PowerSeries

variable {B M N : Type} [Ring B] [AddCommGroup M] [AddCommGroup N] {T : M →+ M}

namespace Contracts

theorem eq_zero (h : Contracts T) {q : ℕ → M} (e : ∀ n, q n = T (q (n + 1))) (n) : q n = 0 :=
  congrFun ((h 0).unique (y₂ := 0) (by simpa using e) (by simp)) n

theorem intro (ex : ∀ f : ℕ → M, ∃ q : ℕ → M, ∀ n, q n = f n + T (q (n + 1))) (z : ∀ q : ℕ → M, (∀ n, q n = T (q (n + 1))) → q 0 = 0) : Contracts T :=
  fun f => existsUnique_of_exists_of_unique (ex f) fun q r h k => funext fun n => sub_eq_zero.1 <| z (fun i => q (n + i) - r (n + i)) fun i => by
    rw [h, k]; simp [add_assoc]

theorem eq_iterate {q : ℕ → M} (e : ∀ n, q n = T (q (n + 1))) (n) : q 0 = T^[n] (q n) := by
  induction n with | zero => rfl | succ n i => rw [i, e n]; rfl

variable (T) in
def partialSum (f : ℕ → M) : ℕ → ℕ → M
  | 0, _ => 0
  | k + 1, n => f n + T (partialSum f k (n + 1))

theorem partialSum_sub (f) {k i j} (a : k ≤ i) (b : k ≤ j) (n) : ∃ m, partialSum T f i n - partialSum T f j n = T^[k] m := by
  induction k generalizing i j n with
  | zero => exact ⟨_, rfl⟩
  | succ k h =>
    obtain _ | i := i; · omega
    obtain _ | j := j; · omega
    exact (@h i j (by omega) (by omega) (n + 1)).imp fun m e => by rw [iterate_succ_apply', ← e]; simp [partialSum]

theorem of_chain (G : ℕ → AddSubgroup M) (sep : ∀ m, (∀ n, m ∈ G n) → m = 0)
    (lim : ∀ a : ℕ → M, (∀ n, a (n + 1) - a n ∈ G n) → ∃ b, ∀ n, b - a n ∈ G n) (mem : ∀ n, ∀ m ∈ G n, T m ∈ G n)
    (small : ∀ n, ∃ k, ∀ m, T^[k] m ∈ G n) : Contracts T := by
  choose k s using small
  refine intro (fun f => ?_) fun q e => sep _ fun n => eq_iterate e (k n) ▸ s ..
  obtain ⟨K, o, l⟩ : ∃ K : ℕ → ℕ, Monotone K ∧ ∀ n, k n ≤ K n := ⟨_, (partialSups k).mono, le_partialSups k⟩
  have c {n i j} (a : k n ≤ i) (b : k n ≤ j) (t) : partialSum T f i t - partialSum T f j t ∈ G n := let ⟨m, e⟩ := partialSum_sub f a b t; e ▸ s n m
  choose q m using fun t => lim (fun n => partialSum T f (K n) t) fun n => c ((l n).trans (o n.le_succ)) (l n) t
  refine ⟨q, fun t => sub_eq_zero.1 (sep _ fun n => ?_)⟩
  convert sub_mem (add_mem (m t n) (c (l n) (l n).step t)) (mem n _ (m (t + 1) n)) using 1
  simp [partialSum]; abel

theorem of_triangular {α : Type} [Preorder α] [WellFoundedLT α] (c : M ≃+ (α → N)) {D : N →+ N} (d : Contracts D)
    (h : ∀ m a, (∀ b < a, c m b = 0) → c (T m) a = D (c m a)) : Contracts T := by
  classical
  refine intro (fun f => ?_) fun q e => c.injective (funext fun a => ?_)
  · choose S s _ using d
    obtain ⟨q, e⟩ : ∃ q : α → ℕ → N, ∀ a, q a = S fun n => c (f n + T (c.symm fun b => if _ : b < a then q b (n + 1) else 0)) a :=
      ⟨_, wellFounded_lt.fix_eq fun a q => S fun n => c (f n + T (c.symm fun b => if l : b < a then q b l (n + 1) else 0)) a⟩
    refine ⟨fun n => c.symm (q · n), fun n => c.injective (funext fun a => ?_)⟩
    have k := h (c.symm (q · (n + 1)) - c.symm fun b => if _ : b < a then q b (n + 1) else 0) a (by simp +contextual)
    simp only [AddEquiv.apply_symm_apply]; rw [e, s, ← e]
    simp [sub_eq_iff_eq_add'] at k; simp [k, add_assoc]
  suffices ∀ n, c (q n) a = 0 by simpa using this 0
  induction a using WellFoundedLT.induction with | ind a i
  exact d.eq_zero fun n => by rw [e, h _ _ fun b l => i b l _]

theorem series {σ κ : Type} [Fintype κ] {A : Matrix κ κ (MvPowerSeries σ B)} (h : Contracts (A.map MvPowerSeries.constantCoeff).mulVec) : Contracts A.mulVec := by
  classical
  refine of_triangular (T := .mk' _ A.mulVec_add) (D := .mk' _ (Matrix.mulVec_add _)) (α := σ →₀ ℕ)
    ⟨⟨fun m a i => MvPowerSeries.coeff a (m i), fun m i a => m a i, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩ h fun m a z => funext fun i => ?_
  change MvPowerSeries.coeff a (∑ j, A i j * m j) = ∑ j, MvPowerSeries.coeff 0 (A i j) * MvPowerSeries.coeff a (m j)
  simp only [map_sum, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_eq_single_of_mem (0, a) (by simp) fun ⟨p, q⟩ e n => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 e
  exact mul_eq_zero_of_right _ (congrFun (z q (lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simpa using n)))) j)

end Contracts

theorem contracts_X : Contracts (AddMonoidHom.mulLeft (X : B⟦X⟧)) :=
  .of_triangular (D := 0) ⟨⟨fun f n => coeff n f, mk, fun _ => by ext; simp, fun _ => by simp⟩, fun _ _ => rfl⟩ (fun f => by simp [← funext_iff])
    (by rintro f (_ | n) z; exacts [coeff_zero_X_mul f, (coeff_succ_X_mul n f).trans (z n (by simp))])

theorem contracts_of_nilpotent {n : ℕ} (h : ∀ m, T^[n] m = 0) : Contracts T :=
  .of_chain ⊥ (by simp) (fun a e => ⟨a 0, fun n => by induction n <;> simp_all [sub_eq_zero]⟩) (by simp) fun _ => ⟨n, h⟩

open Contracts in
theorem contracts_of_tendsto [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M] [T2Space M] (c : Continuous T)
    (h : ∀ U ∈ 𝓝 (0 : M), ∃ n, ∀ m, T^[n] m ∈ U) : Contracts T := by
  refine intro (fun f => ?_) fun q e => by_contra fun n => let ⟨k, m⟩ := h _ (compl_singleton_mem_nhds (Ne.symm n)); m _ (eq_iterate e k).symm
  choose q l using fun t => cauchySeq_tendsto_of_complete (u := (partialSum T f · t)) <| by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact fun U u => let ⟨k, m⟩ := h U u; (eventually_ge_atTop (k, k)).mono fun i l => let ⟨x, e⟩ := partialSum_sub (T := T) f l.2 l.1 t; by simpa [e] using m x
  exact ⟨q, fun t => tendsto_nhds_unique ((l t).comp (tendsto_add_atTop_nat 1)) (((c.tendsto _).comp (l (t + 1))).const_add (f t))⟩

def Series.tail (n : ℕ) (f : B⟦X⟧) : B⟦X⟧ := mk fun i => coeff (n + i) f

@[simp] theorem Series.tail_zero (f : B⟦X⟧) : tail 0 f = f := by ext; simp [tail]
theorem Series.tail_eq (n) (f : B⟦X⟧) : tail n f = C (coeff n f) + X * tail (n + 1) f := by ext (_ | i) <;> simp [tail, add_assoc, add_comm 1]

theorem Contracts.eval_ext (h : Contracts T) (F G : B⟦X⟧ →+ M) (c : ∀ b, F (C b) = G (C b)) (p : ∀ f, F (X * f) = T (F f)) (q : ∀ f, G (X * f) = T (G f))
    (f) : F f = G f := by
  simpa [sub_eq_zero] using h.eq_zero (q := fun n => F (Series.tail n f) - G (Series.tail n f)) (fun n => by rw [Series.tail_eq n]; simp [c, p, q]) 0

theorem Contracts.existsUnique_eval (h : Contracts T) (j : B →+ M) : ∃! ev : B⟦X⟧ →+ M, (∀ b, ev (C b) = j b) ∧ ∀ f, ev (X * f) = T (ev f) := by
  refine existsUnique_of_exists_of_unique ?_ fun F G p q => AddMonoidHom.ext (h.eval_ext F G (by simp [p.1, q.1]) p.2 q.2)
  choose S s u using fun f : B⟦X⟧ => h fun n => j (coeff n f)
  refine ⟨.mk' (S · 0) fun f g => (congrFun (u (f + g) (S f + S g) fun n => ?_) 0).symm, fun b => ?_, fun f => (s _ 0).trans ?_⟩
  · simp only [Pi.add_apply, map_add]; rw [s f n, s g n, add_add_add_comm]
  · exact (congrFun (u (C b) (fun n => if n = 0 then j b else 0) (by rintro (_ | n) <;> simp)) 0).symm
  · simpa using congrArg (T <| · 0) (u f (fun n => S (X * f) (n + 1)) fun n => (s _ _).trans (by simp))

theorem Contracts.exists_ideal [Module Bᵐᵒᵖ M] {T : M →ₗ[Bᵐᵒᵖ] M} (h : Contracts T) (m : M) :
    ∃ (ev : B⟦X⟧ →+ M) (I : RIdeal B⟦X⟧), ev 1 = m ∧ (∀ f b, ev (f * C b) = MulOpposite.op b • ev f) ∧ (∀ f, ev (X * f) = T (ev f)) ∧
      RIdeal.HasSums I ∧ ∀ f, f ∈ I ↔ ev f = 0 := by
  replace h : Contracts T.toAddMonoidHom := h
  obtain ⟨ev, ⟨c, x⟩, -⟩ := h.existsUnique_eval (.mk' (fun b : B => MulOpposite.op b • m) (by simp [add_smul]))
  have y (f g) : ev (f * (X * g)) = T (ev (f * g)) := (commute_X f).left_comm g ▸ x _
  have lin (f b) : ev (f * C b) = MulOpposite.op b • ev f := h.eval_ext (ev.comp (.mulRight (C b))) ((DistribSMul.toAddMonoidHom M (MulOpposite.op b)).comp ev)
    (fun a => by simpa [mul_smul, c] using c (a * b)) (by simp [mul_assoc, x]) (by simp [x]) f
  exact ⟨ev, .mk' {f | ev f = 0} (by simp) (by simp +contextual) fun f (z : _ = _) => h.eval_ext (ev.comp (.mulLeft f)) 0 (by simp [lin, z]) (y f) (by simp),
    by simpa using c 1, lin, x, fun q (e : ∀ n, ev (q n - X * q (n + 1)) = 0) => h.eq_zero (q := fun n => ev (q n)) (by simpa [x, sub_eq_zero] using e) 0, fun _ => .rfl⟩

theorem hasSums_img (a : B⟦X⟧) : RIdeal.HasSums (img a) := fun q m => by
  choose c e using fun n => mem_img.1 (m n)
  obtain ⟨d, k, -⟩ := contracts_X c
  exact mem_img.2 ⟨d 0, congrFun ((contracts_X (a * c ·)).unique (y₁ := q) (y₂ := (a * d ·)) (by simp [← e])
    fun n => by rw [k n]; simp [mul_add, (commute_X a).left_comm]) 0⟩

end QuaternionForms
