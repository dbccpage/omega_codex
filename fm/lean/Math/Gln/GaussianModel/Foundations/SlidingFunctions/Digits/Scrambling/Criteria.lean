import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.ErdosTuranFejer
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Registers

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Motives Filter Topology MeasureTheory ProbabilityTheory Set Function
variable {ℓ n N : ℕ} {I B B' : Type} {k : (I → Fin ℓ) → B} {ε ε' : ℝ} {S : Set I} {δ : (I → Fin ℓ) → UnitAddCircle}

theorem NearUniform.nonneg (h : NearUniform ε k) : 0 ≤ ε := by simpa using h.le ∅
theorem NearUniform.mono (h : NearUniform ε k) (l : ε ≤ ε') : NearUniform ε' k := ⟨h.1, fun A => by grw [h.le, l]⟩

theorem NearUniform.equiv (h : NearUniform ε k) (e : B ≃ B') : NearUniform ε fun x => e (k x) :=
  ⟨h.1.map _, fun A => by simpa [Nat.card_congr e] using h.le (A.map e.symm)⟩

theorem NearUniform.scrambles (h : NearUniform ε fun x => lead (ℓ ^ N) (δ x)) (f : Finitary δ) : Scrambles N ε δ :=
  ⟨f, 0, N, zero_add _, by have := h.nonneg; push_cast; positivity, by simpa⟩

variable [l : Fact (1 < ℓ)]

theorem NearUniform.of_le [Finite B] (f : Finitary k) (p : 0 ≤ ε) (h : ∀ b, unif.real {x | k x = b} ≤ (1 + ε) / Nat.card B) : NearUniform ε k := by
  refine ⟨f, fun A => ?_⟩
  have : (A.card : ℝ) / Nat.card B ≤ 1 := div_le_one_of_le₀ (by simpa using ncard_le_card (A : Set B)) (by simp)
  grw [show {x | k x ∈ A} = ⋃ b ∈ A, {x | k x = b} by ext; simp, measureReal_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ fun b _ => h b]
  linear_combination ε * this

theorem scrambles_offset (K : Control ℓ I) (h : N ≤ K.digits.card) (p : 0 ≤ ε) : Scrambles N ε K.offset := by
  have f : Finitary K.offset := ⟨_, K.dependsOn_offset⟩
  obtain ⟨m, e⟩ := exists_add_of_le h
  have r := reads_of_gates (m := N) (reads_const ()) (f.map (lead (ℓ ^ N))) (by simp) fun v =>
    (K.exists_add (h := fun _ => (v.val * ℓ ^ m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)).imp fun γ h x => ⟨rfl, by
      rw [h.2.2, ← lead_add_toAddCircle, ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply, e]
      congr 3; simp [-ZMod.natCast_val, pow_add, field, NeZero.ne]⟩
  refine ((NearUniform.of_le (f.map _) le_rfl fun b => ?_).mono p).scrambles f
  rw [(r.congr (k' := fun x => lead (ℓ ^ N) (K.offset x)) (by simp)).law (by simp)]; simp

theorem exists_matching {Ω : Type} [Finite Ω] (f g : Ω → B) : ∃ σ : Equiv.Perm Ω, ∀ z w, f z ≠ g (σ z) → f z = g (σ w) → f w = g (σ w) := by
  classical
  obtain ⟨σ, h⟩ := Finite.exists_min fun σ : Equiv.Perm Ω => {z | f z ≠ g (σ z)}.ncard
  refine ⟨σ, fun z w a b => by_contra fun c => (h (σ * Equiv.swap z w)).not_gt (ncard_lt_ncard ⟨fun u => ?_, fun s => s a (by simpa)⟩)⟩
  simp only [mem_ofPred_eq, Equiv.Perm.mul_apply]; grind

theorem NearUniform.exists_reads (h : NearUniform ε k) (e : ε < 1 / 2) (c : Nat.card B = ℓ ^ n) (s : DependsOn k S) :
    ∃ k' : _ → B, Reads k' n ∧ DependsOn k' S ∧ unif.real {x | k x ≠ k' x} ≤ ε := by
  classical
  have : Finite B := Nat.finite_of_card_ne_zero (c ▸ NeZero.ne _)
  obtain ⟨T, u, d⟩ := h.1.exists_subset s
  let f z := k (updateFinset 0 T z)
  have back {k : (I → Fin ℓ) → B} (d : DependsOn k T) (x : I → Fin ℓ) : k (updateFinset 0 T (T.restrict x)) = k x := d (restrict_eq_iff_eqOn.1 (by simp))
  have le : n ≤ T.card := by
    by_contra! q
    have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
    have b := h.le (Finset.univ.image f)
    simp only [show ∀ x, k x ∈ Finset.univ.image f from fun x => back d x ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)] at b
    grw [Finset.card_image_le, c] at b
    have : (ℓ : ℝ) ^ T.card / ℓ ^ n ≤ 1 / 2 := by
      grw [div_le_div_iff₀ (by positivity) two_pos, two, ← pow_succ, one_mul]; exact pow_le_pow_right₀ (by linarith) q
    simp at b; linarith
  obtain ⟨U, v, rfl⟩ := T.exists_subset_card_eq le
  obtain ⟨K, rfl⟩ := exists_register_on U c
  have d' : DependsOn K.read T := fun x y e => (K.read_eq _ _).2 fun i m => e i (v m)
  obtain ⟨σ, best⟩ := exists_matching f fun z => K.read (updateFinset 0 T z)
  let k' x := K.read ((Gate.ofPerm T σ).1 x)
  have r : Reads k' _ := K.reads.gate _
  refine ⟨k', r, ((Gate.ofPerm_on σ).dependsOn d').mono u, ?_⟩
  let A := (k '' {x | k x ≠ k' x}).toFinite.toFinset
  have same y (m : k' y ∈ A) : k y = k' y := by
    obtain ⟨x, m⟩ := (Finite.mem_toFinset _).1 m
    have := best (T.restrict x) (T.restrict y)
    simp only [f, ← Gate.restrict_ofPerm, back d, back d'] at this; exact this m.1 m.2
  have b := (measureReal_mono (s₁ := {x | k x ≠ k' x} ∪ {x | k' x ∈ A}) (s₂ := {x | k x ∈ A}) (μ := unif)
    (union_subset (fun x m => show k x ∈ A from (Finite.mem_toFinset _).2 ⟨x, m, rfl⟩) fun y m => show k y ∈ A from same y m ▸ m)).trans (h.le A)
  have a : unif.real {x | k' x ∈ A} = A.card / Nat.card B := (unif_real_comp_gate (K.finitary.map (· ∈ A)) _).trans (by simpa using K.unif_mem A)
  rw [measureReal_union (s₁ := {x | k x ≠ k' x}) (s₂ := {x | k' x ∈ A}) (disjoint_right.2 fun y m n => n (same y m))
    (r.1.map (· ∈ A)).measurableSet] at b; linarith

theorem bias (f : Finitary δ) (K : Control ℓ I) {α : UnitAddCircle} (d : DependsOn (fun x => δ x - K.u x • α) (↑K.digits)ᶜ) :
    ‖∫ x, wave (δ x) ∂unif‖ * ‖α‖ ≤ K.U⁻¹ := by
  have m := ((f.pair K.reads_u.1).map fun a => wave (a.1 - a.2 • α)).measurable
  have m' := (K.reads_u.1.map fun u => wave (u • α)).measurable
  have i : IndepFun (fun x => wave (δ x - K.u x • α)) (fun x => wave (K.u x • α)) unif :=
    indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ => (ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)).1 <| by
      obtain ⟨T, u, d⟩ := ((f.pair K.reads_u.1).map fun a => a.1 - a.2 • α).exists_subset d
      rw [ENNReal.toReal_mul]
      exact unif_and (dependsOn_map d (wave · ∈ s)) (dependsOn_map K.dependsOn_u fun u => wave (u • α) ∈ t) (Finset.disjoint_left.2 u)
  let u x : Fin (ℓ ^ K.digits.card) := ⟨_, K.u_lt x⟩
  have r : Reads u _ := K.reads_u.congr (by simp [u])
  have e : ∫ x, wave (K.u x • α) ∂unif = K.U⁻¹ • dirichlet (ℓ ^ K.digits.card) α := by
    rw [← integral_map (φ := u) (f := fun u => wave (u.1 • α)) r.1.measurable.aemeasurable .of_discrete, integral_fintype .of_finite, dirichlet,
      Finset.smul_sum]
    congr! 2 with j
    exact (map_measureReal_apply r.1.measurable .of_discrete).trans ((r.law (by simp) j).trans (by simp [Control.U]))
  have p := i.integral_fun_mul_eq_mul_integral m.aestronglyMeasurable m'.aestronglyMeasurable
  simp only [← wave_add, sub_add_cancel] at p
  grw [p, e, norm_mul, norm_integral_le_of_norm_le_const (C := 1) (by simp), norm_smul, mul_assoc, mul_assoc ‖_‖, norm_dirichlet_mul]
  simp [abs_of_pos K.U_pos]

theorem dist_centre (Q : ℕ) [NeZero Q] (t : UnitAddCircle) : dist t ((lead Q t).toAddCircle + ↑(2 * Q : ℝ)⁻¹) ≤ (2 * Q : ℝ)⁻¹ := by
  induction t using QuotientAddGroup.induction_on with | _ t
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos _
  grw [Motives.Digit.lead_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_add, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm]
  refine abs_le.2 ⟨?_, ?_⟩ <;> field_simp <;> linarith [Int.floor_le (Q * t), Int.lt_floor_add_one (Q * t), mul_comm t Q ▸ Int.lt_floor_add_one (Q * t)]

theorem relation (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I : Type} (δ : ι → (I → Fin ℓ) → UnitAddCircle), (∀ i, Finitary (δ i)) →
    NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (δ i x)) ∨ ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧
      ∀ (K : Control ℓ I) (α : UnitAddCircle), DependsOn (fun x => ∑ i, h i • δ i x - K.u x • α) (↑K.digits)ᶜ → ‖α‖ ≤ (ℓ : ℝ) ^ (A * N) / K.U := by
  classical
  obtain ⟨A, H⟩ := erdos_turan ι
  refine ⟨A, fun N p I δ f => or_iff_not_imp_right.2 fun no => ?_⟩
  have := NeZero.pos ℓ
  have F : Finitary fun x i => δ i x := by
    choose T d using f
    exact ⟨Finset.univ.biUnion T, fun x y e => funext fun i => d i fun a m => e a (by simp; exact ⟨i, m⟩)⟩
  refine .of_le (F.map fun t i => lead (ℓ ^ N) (t i)) (by positivity) fun b => le_trans ?_ <|
    (H (ℓ ^ N) (Nat.one_lt_pow p.ne' l.out) unif δ (fun i => (f i).measurable) (fun h n b => ?_)
      fun i => (b i).toAddCircle + ↑(2 * (ℓ ^ N : ℕ) : ℝ)⁻¹).trans_eq (by simp)
  · exact measureReal_mono fun x e i => e ▸ dist_centre ..
  · contrapose! no
    refine ⟨h, n, by simpa [pow_mul'] using b, fun K α d => ?_⟩
    have := bias (F.map fun t => ∑ i, h i • t i) K d
    grw [← no.le, inv_mul_le_iff₀ (by positivity)] at this; simpa [pow_mul', div_eq_mul_inv] using this

theorem relation_linear (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I J : Type} [Fintype J] (K : J → Control ℓ I) (α : J → ι → UnitAddCircle),
    Pairwise (Disjoint on fun j => (K j).digits) → NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (∑ j, (K j).u x • α j i)) ∨
      ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧ ∀ j, ‖∑ i, h i • α j i‖ ≤ (ℓ : ℝ) ^ (A * N) / (K j).U := by
  classical
  refine (relation (ℓ := ℓ) ι).imp fun A H N p I J _ K α d => (H N p (fun i x => ∑ j, (K j).u x • α j i) fun i => ?_).imp_right
    fun ⟨h, n, b, e⟩ => ⟨h, n, b, fun j => e _ _ fun x y e => ?_⟩
  · exact ⟨Finset.univ.biUnion fun j => (K j).digits, fun x y e => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) ((K j).dependsOn_u fun a m => e a (by simp; exact ⟨j, m⟩))⟩
  · have s x : ∑ i, h i • ∑ j, (K j).u x • α j i = ∑ j, (K j).u x • ∑ i, h i • α j i := by
      simp only [Finset.smul_sum, smul_comm (h _)]; exact Finset.sum_comm
    simp only [s]; simp only [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j' m =>
      congrArg (· • ∑ i, h i • α j' i) ((K j').dependsOn_u fun a q => e a (Finset.disjoint_left.1 (d (Finset.ne_of_mem_erase m)) q))

theorem card_le_of_near {s : Finset B} (g : B → ℤ) {D : ℝ} (p : 0 ≤ D) (i : InjOn g s) (h : ∀ a ∈ s, ∀ b ∈ s, g a - g b ≤ D) : s.card ≤ D + 1 := by
  obtain rfl | n := s.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨b, m, least⟩ := s.exists_min_image g n
  have := Finset.card_le_card_of_injOn (t := .Icc (g b) (g b + ⌊D⌋)) g
    (fun a k => Finset.mem_Icc.2 ⟨least a k, sub_le_iff_le_add'.1 (Int.le_floor.2 (mod_cast h a k b m))⟩) i
  rw [Int.card_Icc] at this
  grw [← Int.floor_le D]; have := Int.floor_nonneg.2 p; norm_cast; omega

open Finset in
theorem card_floor_le (U Q : ℕ) [NeZero Q] {t : ℝ} (n : t ≠ 0) (j : ZMod Q) :
    #{u : Fin U | (⌊t * u.1⌋ : ZMod Q) = j} ≤ ((|t| * U + 1) / Q + 1) * (|t|⁻¹ + 1) := by
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos _
  rw [card_eq_sum_card_image fun u : Fin U => ⌊t * u.1⌋, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (|t|⁻¹ + 1) fun v _ => card_le_of_near (fun u : Fin U => u.1) (by positivity) (fun _ _ _ _ e => by grind)
    fun a m b k => ?_).trans ?_
  · have := (Int.abs_sub_lt_one_of_floor_eq_floor ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm)).le
    rw [← mul_sub, abs_mul, ← le_div_iff₀' (by positivity)] at this; simpa using le_of_abs_le this
  rw [nsmul_eq_mul]; gcongr
  have e {v : ℤ} (h : (v : ZMod Q) = j) : v = Q * (v / Q) + j.val := by rw [← h, ZMod.val_intCast, Int.mul_ediv_add_emod]
  refine card_le_of_near (· / (Q : ℤ)) (by positivity) ?_ ?_ <;> simp only [InjOn, mem_coe, Finset.forall_mem_image, mem_filter_univ] <;> intro a m b k
  · intro q; rw [e m, q, ← e k]
  · have x := congrArg (Int.cast (R := ℝ)) (e m); have y := congrArg (Int.cast (R := ℝ)) (e k)
    have : t * (a.1 - b.1) ≤ |t| * U := by
      grw [le_abs_self (_ * _), abs_mul]; gcongr; exact abs_sub_le_of_nonneg_of_le (by simp) (by simp) (by simp) (by simp)
    push_cast at x y
    rw [le_div_iff₀ p]; linarith [Int.floor_le (t * a.1), Int.lt_floor_add_one (t * b.1)]

theorem scrambles_mul (a₁ a₀ : ℝ) (p : 0 < a₀) (ε : ℝ) (e : 0 < ε) : ∀ᶠ N in atTop, ∀ {I : Type} (K : Control ℓ I) (a : ℝ),
    2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ → Scrambles N ε fun x => ↑(a * (K.u x / K.U)) := by
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  have lim (c : ℝ) := ((tendsto_const_nhds (x := c)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt o)).const_add 1
  obtain ⟨m, small⟩ := (((lim (2 / a₀)).mul (lim a₁)).eventually_le_const (u := 1 + ε) (by simpa)).exists
  filter_upwards [eventually_ge_atTop m, (tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop (m : ℝ)] with N h h' I K a fine ⟨lo, hi⟩
  obtain ⟨r, rfl⟩ := exists_add_of_le h
  have f := K.reads_u.1.map fun u : ℕ => (↑(a * (u / K.U)) : UnitAddCircle)
  refine ⟨f, m, r, rfl, h', .of_le (f.map fun t => lead (ℓ ^ r) (ℓ ^ m • t)) e.le fun j => ?_⟩
  have U := K.U_pos
  have a0 := p.trans_le lo
  let t := ℓ ^ (m + r) * a / K.U
  have abs : |t| = ℓ ^ (m + r) * |a| / K.U := by simp [t, abs_div, abs_of_pos U]
  let u x : Fin (ℓ ^ K.digits.card) := ⟨_, K.u_lt x⟩
  have R : Reads u _ := K.reads_u.congr (by simp [u])
  refine le_trans (measureReal_mono fun x e => ?_) (((NearUniform.of_le R.1 le_rfl fun b => by rw [R.law (by simp)]; simp).le
    {u | (⌊t * u.1⌋ : ZMod (ℓ ^ r)) = j}).trans ?_)
  · rw [mem_ofPred_eq, Finset.mem_filter_univ, ← e, ← AddCircle.coe_nsmul, Motives.Digit.lead_coe]; congr 2; simp [t, u]; ring
  have b : |t| ≤ a₁ / ℓ ^ m := by
    rw [abs, div_le_div_iff₀ U (by positivity), mul_comm _ |a|, mul_assoc, ← pow_add]
    exact mul_le_mul hi (pow_le_pow_right₀ o.le (by omega)) (by positivity) (by linarith)
  have b' : (1 + 1 / ℓ ^ r) / |a| ≤ 2 / a₀ := by gcongr; grw [← one_le_pow₀ o.le]; norm_num
  grw [card_floor_le _ _ (abs_pos.1 (by rw [abs]; positivity)), ← small, ← b, ← b', abs]
  apply le_of_eq; simp [Control.U]; field_simp; ring

instance : ErdosTuran ℓ := ⟨relation, relation_linear, NearUniform.exists_reads, scrambles_mul⟩

end GaussianFoundations.SlidingFunctions.BesselInequality
