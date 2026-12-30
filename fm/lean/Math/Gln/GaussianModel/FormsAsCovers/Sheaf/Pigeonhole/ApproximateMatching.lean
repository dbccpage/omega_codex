import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Polynomial Filter Topology

variable {A A' B β I : Type} [OpField A] [OpField A'] [Ring B] [Fintype β] {R Z z₀ : ℕ} {ε ε' η η' r : ℝ} {T : Bool → Finset ℕ}

structure Near (φ : B →+* A) (R Z : ℕ) (ε η : ℝ) (T : Bool → Finset ℕ) (z₀ : ℕ) (d : β → B[X]) (Λ : Bool → B) (σ : Bool → B[X]) : Prop where
  index : Disjoint (T true) (T false) ∧ (∀ b, T b ⊆ .Icc 1 R) ∧ z₀ < Z
  root (b) : ‖φ ((∏ t ∈ T b, (X - (t : ℤ[X]))).aeval (Λ b))‖ ≤ η
  comm (b i k) : ‖φ (Λ b * (d i).coeff k - (d i).coeff k * Λ b)‖ ≤ η
  onto (b) : 1 - ε - ‖φ ((σ b).eval (z₀ : B))‖ ≤ η
  rank (z : Fin Z) : Mx.rk (.of fun b (i : Option β) => φ ((i.elim 1 d).eval (Λ b * z.1) * (σ b).eval (z.1 : B))) - (1 + ε) ≤ η

variable {φ : B →+* A} {d : β → B[X]} {Λ : Bool → B} {σ : Bool → B[X]}

theorem Near.mono (h : Near φ R Z ε η T z₀ d Λ σ) (l : η ≤ η') : Near φ R Z ε η' T z₀ d Λ σ :=
  ⟨h.index, fun b => (h.root b).trans l, fun b i k => (h.comm b i k).trans l, fun b => (h.onto b).trans l, fun z => (h.rank z).trans l⟩

theorem near_map : Near (.id A) R Z ε η T z₀ (fun i => (d i).map φ) (φ <| Λ ·) (fun b => (σ b).map φ) ↔ Near φ R Z ε η T z₀ d Λ σ := by
  have a b (p : ℤ[X]) : p.aeval (φ (Λ b)) = φ (p.aeval (Λ b)) := aeval_algHom_apply φ.toIntAlgHom ..
  have e b (z : ℕ) (i : Option β) : (i.elim 1 fun i => (d i).map φ).eval (φ (Λ b) * z) = φ ((i.elim 1 d).eval (Λ b * z)) := by
    rw [← map_natCast φ, ← map_mul]; cases i <;> simp [-map_mul]
  constructor <;> refine fun ⟨i, p, q, r, s⟩ => ⟨i, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, e, RingHom.id_apply, coeff_map, eval_natCast_map, map_mul, map_sub] at p q r s ⊢ <;> assumption

theorem near_limit {l : Filter I} [l.NeBot] {ψ : I → B →+* A'} (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → B),
    Tendsto (fun u => Mx.rk (.of fun i j => ψ u (a i j))) l (𝓝 (Mx.rk (.of fun i j => φ (a i j))))) :
    Near φ R Z ε 0 T z₀ d Λ σ ↔ ∀ η > 0, ∀ᶠ u in l, Near (ψ u) R Z ε η T z₀ d Λ σ := by
  have n a : Tendsto (fun u => ‖ψ u a‖) l (𝓝 ‖φ a‖) := by simpa [Mx.rk_unit] using h fun _ _ : Unit => a
  refine ⟨fun m η p => ?_, fun m => ?_⟩
  · have small {f : I → ℝ} {x} (t : Tendsto f l (𝓝 x)) (z : x ≤ 0) := t.eventually_le_const (z.trans_lt p)
    filter_upwards [eventually_all.2 fun b => small (n _) (m.root b), eventually_all.2 fun b => small ((n _).const_sub _) (m.onto b),
      eventually_all.2 fun z => small ((h _).sub_const _) (m.rank z),
      eventually_all.2 fun b => eventually_all.2 fun i => (d i).support.eventually_all.2 fun k _ => small (n _) (m.comm b i k)] with u a b c e
    refine ⟨m.index, a, fun b i k => ?_, b, c⟩
    by_cases z : (d i).coeff k = 0
    exacts [by simp [z, p.le], e b i k (by simpa)]
  have zero {f : I → ℝ} {x} (t : Tendsto f l (𝓝 x)) (k : ∀ η u, Near (ψ u) R Z ε η T z₀ d Λ σ → f u ≤ η) : x ≤ 0 :=
    le_of_forall_gt_imp_ge_of_dense fun η p => le_of_tendsto t ((m η p).mono (k η))
  exact ⟨(m 1 one_pos).exists.choose_spec.index, fun b => zero (n _) fun _ _ m => m.root b, fun b i k => zero (n _) fun _ _ m => m.comm b i k,
    fun b => zero ((n _).const_sub _) fun _ _ m => m.onto b, fun z => zero ((h _).sub_const _) fun _ _ m => m.rank z⟩

section
variable {d : β → A[X]} {Λ : Bool → A} {σ σ' : Bool → A[X]}

theorem Near.map (h : Near (.id A) R Z ε η T z₀ d Λ σ) (φ : A →+* A') : Near (.id A') R Z ε η T z₀ (fun i => (d i).map φ) (φ <| Λ ·) fun b => (σ b).map φ :=
  near_map.2 ⟨h.index, fun b => (rank_ringHom φ _).trans_le (h.root b), fun b i k => (rank_ringHom φ _).trans_le (h.comm b i k),
    fun b => by rw [rank_ringHom]; exact h.onto b, fun z => le_trans (sub_le_sub_right (Mx.rk_map_le φ (.of _)) _) (h.rank z)⟩

def Near.matching (h : Near (.id A) R Z ε 0 T z₀ d Λ σ) {Z'} (l : Z' ≤ Z) : Matching R ε Z' d :=
  ⟨⟨Λ, T, h.index.1, h.index.2.1, fun b => norm_le_zero_iff.1 (h.root b)⟩, σ, fun b i k => sub_eq_zero.1 (norm_le_zero_iff.1 (h.comm b i k)),
    ⟨z₀, fun b => sub_nonpos.1 (h.onto b)⟩, fun k => sub_nonpos.1 (h.rank ⟨_, k.trans_le l⟩)⟩

theorem Near.move (h : Near (.id A) R Z ε η T z₀ d Λ σ) {τ y : A} (u : 1 - ‖τ‖ ≤ r) (v : ‖y‖ ≤ r) (k : ∀ b j, y ∣ (σ b).coeff j * τ - (σ' b).coeff j)
    (l : ε + 2 * ((Fintype.card β + 1) * r) ≤ ε') : Near (.id A) R Z ε' η T z₀ d Λ σ' := by
  have near b (z : ℕ) : ‖(σ b).eval (z : A) * τ - (σ' b).eval (z : A)‖ ≤ ‖y‖ := by
    rw [← eval_mul_C_of_commute (Nat.cast_commute z τ).symm, ← eval_sub, eval_eq_sum_range]
    obtain ⟨c, e⟩ : y ∣ _ := Finset.dvd_sum fun j (_ : j ∈ Finset.range ((σ b * C τ - σ' b).natDegree + 1)) => (k b j).mul_right ((z : A) ^ j)
    simpa [e] using rank_mul_le_left y c
  refine ⟨h.index, h.root, h.comm, fun b => ?_, fun z => ?_⟩
  · have := h.onto b
    simp only [RingHom.id_apply] at this ⊢
    linarith [(norm_sub_norm_le ..).trans (near b z₀), rank_sylvester ((σ b).eval (z₀ : A)) τ, mul_nonneg (Fintype.card β).cast_nonneg ((norm_nonneg y).trans v)]
  let M (σ : Bool → A[X]) : Matrix Bool (Option β) A := .of fun b i => (i.elim 1 d).eval (Λ b * z.1) * (σ b).eval (z.1 : A)
  classical
  let D : Matrix (Option β) (Option β) A := .diagonal fun _ => τ
  have a : Mx.rk (M σ' - M σ * D) ≤ 2 * ((Fintype.card β + 1) * r) := (Mx.rk_le_sum _).trans <|
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum (g := fun _ => r) fun i _ => by
      simpa [M, D, mul_assoc, mul_sub] using (rank_mul_le_right ((i.elim 1 d).eval (Λ b * z.1)) _).trans ((norm_sub_rev ..).trans_le ((near b z).trans v))).trans (by simp)
  have b := Mx.rk_add_le (M σ' - M σ * D) (M σ * D)
  have c : Mx.rk (M σ) - _ ≤ _ := h.rank z
  rw [sub_add_cancel] at b
  show Mx.rk (M σ') - _ ≤ _
  linarith [Mx.rk_mul_le_left (M σ) D]
end

variable [Algebra ℚ A] {a b : A}

theorem norm_aeval_mul (a : A) {f g : ℚ[X]} (h : IsCoprime f g) : 1 + ‖(f * g).aeval a‖ ≤ ‖f.aeval a‖ + ‖g.aeval a‖ := by
  obtain ⟨p, q, e⟩ := h
  have : Matrix.diagonal ![1, f * g] = !![1, 1; -q * g, p * f] * .diagonal ![f, g] * !![p, -g; q, f] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> grind
  replace := congrArg (fun m => Mx.rk ((aeval a).toRingHom.mapMatrix m)) this
  simp only [map_mul (RingHom.mapMatrix _)] at this
  simpa using this.trans_le ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))

theorem eventually_corank (a : A) (p : 0 < η) : ∀ᶠ t : ℚ in cofinite, 1 - ‖a + t • 1‖ < η := by
  refine (summable_of_sum_le (c := 1) (fun _ => sub_nonneg.2 (rank_le_one _)) fun s => ?_).tendsto_cofinite_zero.eventually_lt_const p
  refine le_trans (b := 1 - ‖(∏ t ∈ s, (X - C (-t))).aeval a‖) ?_ (sub_le_self _ (norm_nonneg _))
  induction s using Finset.induction with
  | empty => simp
  | insert t s n ih =>
    have := norm_aeval_mul a (IsCoprime.prod_right fun u (m : u ∈ s) => pairwise_coprime_X_sub_C (neg_injective (G := ℚ)) (ne_of_mem_of_not_mem m n).symm)
    rw [show aeval a (X - C (-t) : ℚ[X]) = a + t • 1 by simp [Algebra.algebraMap_eq_smul_one]] at this
    rw [Finset.sum_insert n, Finset.prod_insert n]; linarith

theorem eventually_norm_left (b : A) (h : r < ‖a‖) : ∀ᶠ t : ℚ in cofinite, r < ‖t • a + b‖ := by
  obtain ⟨c, e⟩ := OpField.regular a
  filter_upwards [eventually_corank (c * b) (sub_pos.2 h)] with t l
  have := rank_mul_le_right (a * c) (t • a + b)
  rw [show a * c * (t • a + b) = a * (c * b + t • 1) by simp [mul_add, e, ← mul_assoc, add_comm]] at this
  linarith [rank_sylvester a (c * b + t • 1)]

theorem eventually_norm_right (a : A) (h : r < ‖b‖) : ∀ᶠ t : ℚ in cofinite, r < ‖t • a + b‖ := by
  filter_upwards [inv_injective.tendsto_cofinite.eventually (eventually_norm_left a h), eventually_cofinite_ne 0] with t l n
  exact l.trans_le ((congrArg norm (by rw [smul_one_mul]; simp [n, add_comm])).trans_le (rank_mul_le_right (t⁻¹ • 1) (t • a + b)))

end FormsAsCovers.Sheaf.Pigeon
