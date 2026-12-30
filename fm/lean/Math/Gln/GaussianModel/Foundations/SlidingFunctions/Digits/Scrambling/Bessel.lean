import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Criteria
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Carries

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function Real
variable {L : Lin} [World L] {ℓ n m r N : ℕ} [l : Fact (1 < ℓ)] {R : Digits L ℓ} (c : Lead R) {I B ι : Type} [Fintype ι] {C ε : ℝ} {Λ : L.SubspaceFlag → ℝ}

theorem nonneg_of_isPairing (R : Digits L ℓ) (h : IsPairing C Λ) : 0 ≤ C := by
  have a := h.lipschitz (R.neutral_q (ones {.inr 0})) (R.neutral_q 0)
  have b := h.lipschitz (R.neutral_q 0) (R.neutral_q (ones {.inr 0}))
  rw [d2_comm] at b; rw [R.d2_q, sub_zero, R.norm_ones] at a b; simp at a b; linarith

structure Free (k : ι → State ℓ → ZMod (ℓ ^ r)) : Prop where
  finitary (i) : Finitary (k i)
  gate (i v) : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k i (γ.1 ω) = k i ω + v ∧ ∀ j ≠ i, k j (γ.1 ω) = k j ω

namespace Free
variable {k : ι → State ℓ → ZMod (ℓ ^ r)} (f : Free k)
include f

theorem reads (i) : Reads (k i) r := by
  simpa using (reads_of_gates (m := r) (reads_const ()) (f.1 i) (by simp) fun v => (f.2 i v).imp fun _ h ω => ⟨rfl, (h ω).1⟩).congr (by simp)

theorem bessel (R : Digits L ℓ) (h : IsPairing C Λ) {t : ℝ} (p : 0 ≤ t) : ∑ i, Λ (t • R.flag (k i)) ≤ C * (t * √(Fintype.card ι * r)) := by
  classical
  have key (s : Finset ι) : Reads (fun ω (i : s) => k i ω) (s.card * r) ∧ ∑ i ∈ s, Λ (t • R.flag (k i)) ≤ Λ (t • R.flag fun ω (i : s) => k i ω) := by
    induction s using Finset.induction with
    | empty =>
      rw [R.flag_congr (k' := fun _ => ()) (by simp [funext_iff])]
      exact ⟨by simpa using (reads_const ()).congr (by simp [funext_iff]), by simp [h.zero]⟩
    | insert i s n ih =>
      have q := reads_of_gates (m := r) ih.1 (f.1 i) (by simp) fun v => (f.2 i v).imp fun _ h ω =>
        ⟨funext fun j => (h ω).2 j (ne_of_mem_of_not_mem j.2 n), (h ω).1⟩
      rw [Finset.card_insert_of_notMem n, add_one_mul, Finset.sum_insert n, add_comm (Λ _)]
      refine ⟨q.congr (by simp [funext_iff, and_comm]), ?_⟩
      grw [ih.2, h.le_add ((R.neutral_flag ih.1).smul (isLat_class _) t) ((R.neutral_flag (f.reads i)).smul (isLat_class _) t), ← Flag.smul_add _ _ p,
        ← (R.flag_indep ih.1 (f.reads i) q).1]
      exact (congrArg (fun y => Λ (t • y)) (R.flag_congr (by simp [funext_iff, and_comm]))).le
  obtain ⟨q, b⟩ := key .univ
  refine b.trans ?_
  simpa [h.zero, Flag.norm_smul _ p, R.norm_flag q] using h.lipschitz ((R.neutral_flag q).smul (isLat_class _) t) (R.neutral_q 0)

end Free

theorem lead_add_lead (m r : ℕ) (s t : UnitAddCircle) : let b : ZMod (ℓ ^ r) := (lead (ℓ ^ (m + r)) (s + t)).cast
    lead (ℓ ^ r) (ℓ ^ m • s) + lead (ℓ ^ r) (ℓ ^ m • t) ∈ ({b, b - 1} : Finset _) := by
  induction s using QuotientAddGroup.induction_on with | _ s
  induction t using QuotientAddGroup.induction_on with | _ t
  have e (t : ℝ) : (ℓ ^ r : ℕ) * ℓ ^ m • t = (ℓ ^ (m + r) : ℕ) * t := by simp; ring
  simp only [← AddCircle.coe_nsmul, ← AddCircle.coe_add, Motives.Digit.lead_coe, e, mul_add, ZMod.cast_intCast (pow_dvd_pow ℓ (r.le_add_left m))]
  generalize _ * s = s, _ * t = t
  obtain e | e : ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ ∨ ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ + 1 := by have := Int.le_floor_add s t; have := Int.le_floor_add_floor s t; omega
  all_goals simp [e]

theorem sum_le_of_free {x e : ι → State ℓ → UnitAddCircle} {ρ : ι → State ℓ → ZMod (ℓ ^ r)} (h : IsPairing C Λ) (N' : m + r = N) (few : m ≤ ε * N)
    (v : ∀ i, IsVariable N (x i + e i)) (f : Free fun i ω => lead (ℓ ^ r) (ℓ ^ m • x i ω) + ρ i ω)
    (rare : ∀ i, unif.real {ω | lead (ℓ ^ r) (ℓ ^ m • e i ω) ≠ ρ i ω} ≤ ε) :
    ∑ i, Λ (c.flag N (x i + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  have C0 := nonneg_of_isPairing R h
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have le : r ≤ N := by omega
  have near i : d2 (c.flag N (x i + e i)) ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ r) (ℓ ^ m • x i ω) + ρ i ω) ≤ slack c N ε := by
    have p : 0 ≤ ε := measureReal_nonneg.trans (rare i)
    have := (v i).pos
    have b := R.d2_flag_le_of_list (m := ℓ) (ε := ε) (f.reads i) (v i).reads_lead (fun b => {b.cast, b.cast - 1}) (by linarith)
      (fun _ => le_trans (mod_cast Finset.card_le_two) two) <| by
        refine le_trans ?_ (rare i); refine measureReal_mono fun ω n q => n ?_
        subst N'; rw [← q]; exact lead_add_lead ..
    rw [d2_comm, logb_self_eq_one (by linarith), show N - r = m by omega] at b
    have s : √(1 + 1 + ε * r + m) ≤ 2 + 2 * (√ε * √N) := by
      grw [sqrt_le_left (by positivity), few, le, ← sqrt_mul p]
      nlinarith [sq_sqrt (by positivity : 0 ≤ ε * N), sqrt_nonneg (ε * N)]
    grw [c.d2_le_of_lead (v i) b, s]; apply le_of_eq; unfold slack; field_simp; ring
  have b i := (h.lipschitz (c.neutral N (x i + e i)) ((R.neutral_flag (f.reads i)).smul (isLat_class _) (√N)⁻¹)).trans
    (mul_le_mul_of_nonneg_left (near i) C0)
  have s := f.bessel R h (t := (√N)⁻¹) (by positivity)
  have : (√N)⁻¹ * √(Fintype.card ι * r) ≤ √(Fintype.card ι) :=
    inv_mul_le_of_le_mul₀ (by positivity) (by positivity) (by grw [le, mul_comm, sqrt_mul (by positivity)])
  grw [this] at s
  have := Finset.sum_le_sum (s := .univ) fun i _ => b i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; linarith

theorem sum_le_trivial (h : IsPairing C Λ) (x : ι → _) (large : 1 / 2 ≤ ε) :
    ∑ i, Λ (c.flag N (x i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  have C0 := nonneg_of_isPairing R h
  have := c.C_pos
  have s : 1 ≤ slack c N ε := le_add_of_nonneg_of_le (by positivity) (by linarith [le_sqrt_of_sq_le (x := 1 / 2) (y := ε) (by linarith)])
  have b i : Λ (c.flag N (x i)) ≤ C * 1 := by grw [← c.norm_le N (x i)]; simpa [h.zero] using h.lipschitz (c.neutral N (x i)) (R.neutral_q 0)
  grw [← s, ← sqrt_nonneg, Finset.sum_le_sum fun i _ => b i]; simp [mul_comm]

theorem exists_gate_add [AddGroup B] [Finite B] {k : (I → Fin ℓ) → B} {S : Set I} (h : Reads k n) (card : Nat.card B = ℓ ^ n) (d : DependsOn k S) (v) :
    ∃ γ : Gate I (Fin ℓ), GateOn S γ.1 ∧ ∀ x, k (γ.1 x) = k x + v := by
  obtain ⟨T, u, d⟩ := h.1.exists_subset d
  exact (exists_gate_of_law_eq d (dependsOn_map d (· + v)) (by simp [← eq_sub_iff_add_eq, h.law (by simpa using card)])).imp fun _ h => ⟨h.1.mono u, h.2⟩

theorem NearUniform.omit {δ : (I → Fin ℓ) → UnitAddCircle} (h : NearUniform ε fun x => lead (ℓ ^ (m + r)) (δ x)) :
    NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • δ x) := by
  let f := ZMod.castHom (pow_dvd_pow ℓ (r.le_add_left m)) (ZMod (ℓ ^ r))
  have e (t : UnitAddCircle) : lead (ℓ ^ r) (ℓ ^ m • t) = f (lead _ t) := by
    induction t using QuotientAddGroup.induction_on
    simp only [← AddCircle.coe_nsmul, Motives.Digit.lead_coe, map_intCast]; congr 2; simp; ring
  have card (A : Finset _) : Finset.card {b | f b ∈ A} = A.card * Finset.card {b | f b = 0} := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat fun b _ => AddMonoidHom.card_fiber_eq_of_mem_range f (ZMod.castHom_surjective _ b) ⟨0, f.map_zero⟩
  simp only [e]
  refine ⟨h.1.map f, fun A => le_trans (by simp) ((h.le {b | f b ∈ A}).trans ?_)⟩
  have u := card .univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_eq_nat_card] at u
  rw [card, u, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨0, by simp⟩))]

theorem Scrambles.common {e : ι → (I → Fin ℓ) → UnitAddCircle} [Nonempty ι] (h : ∀ i, Scrambles N ε (e i)) :
    ∃ m r : ℕ, m + r = N ∧ m ≤ ε * N ∧ ∀ i, NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • e i x) := by
  choose m r s few u using fun i => (h i).2
  obtain ⟨j, max⟩ := Finite.exists_max m
  refine ⟨_, _, s j, few j, fun i => ?_⟩
  obtain ⟨a, q⟩ := exists_add_of_le (max i)
  have := u i; rw [show r i = a + r j by grind] at this
  simpa only [smul_smul, ← pow_add, q, add_comm] using this.omit

variable {x : State ℓ → UnitAddCircle}

theorem sum_le {e : ι → State ℓ → UnitAddCircle} {S : ι → Set Digit} (h : IsPairing C Λ) (v : IsVariable N x) (apart : Pairwise (Disjoint on S))
    (d : ∀ i, DependsOn x (S i)ᶜ) (d' : ∀ i, DependsOn (e i) (S i)) (s : ∀ i, Scrambles N ε (e i)) :
    ∑ i, Λ (c.flag N (x + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  cases isEmpty_or_nonempty ι
  · simp
  refine (le_or_gt (1 / 2) ε).elim (sum_le_trivial c h _) fun small => ?_
  obtain ⟨m, r, N', few, u⟩ := Scrambles.common s
  choose ρ reads dep rare using fun i => (u i).exists_reads (n := r) small (by simp) (dependsOn_map (d' i) fun t => lead _ (ℓ ^ m • t))
  refine sum_le_of_free c h N' few (fun i => ((v.apart (.const _) (fun _ _ _ => rfl) (d i) (k' := e i) (by simpa using d' i)).add (s i).1
    fun _ _ => congrArg Prod.fst).isVariable) ⟨fun i => (v.2.pair (reads i).1).map fun a => lead _ (ℓ ^ m • a.1) + a.2, fun i w => ?_⟩ rare
  obtain ⟨γ, g, q⟩ := exists_gate_add (reads i) (by simp) (dep i) w
  exact ⟨γ, fun ω => by simpa [g.fix (d i) disjoint_compl_left, q, add_assoc] using fun j n => g.fix (dep j) (apart n) ω⟩

theorem exists_copies {e : (I → Fin ℓ) → B} {S : Set I} (f : Finitary e) (d : DependsOn e S) (inf : S.Infinite) :
    ∃ (γ : ℕ → Gate I (Fin ℓ)) (U : ℕ → Set I), Pairwise (Disjoint on U) ∧ ∀ i, GateOn S (γ i).1 ∧ U i ⊆ S ∧ DependsOn (fun x => e (pull (γ i) x)) (U i) := by
  obtain ⟨T, u, d⟩ := f.exists_subset d
  obtain ⟨j⟩ := nonempty_embedding_nat (ℕ × T)
  let g := j.trans (inf.sdiff T.finite_toSet).natEmbedding
  let U (i : ℕ) : Finset I := .map ⟨fun t => g (i, t), fun _ _ e => by simpa using g.injective (Subtype.ext e)⟩ .univ
  have sub i : ↑(U i) ⊆ S \ T := fun a m => let ⟨_, _, e⟩ := Finset.mem_map.1 m; e ▸ (g _).2
  obtain ⟨K, k⟩ := exists_register_on (ℓ := ℓ) (V := Fin (ℓ ^ T.card)) T (by simp)
  choose K' k' using fun i => exists_register_on (ℓ := ℓ) (V := Fin (ℓ ^ T.card)) (U i) (by simp [U])
  choose γ gate swap using fun i => K.exists_swap (K' := K' i) (by rw [k, k']; exact Finset.disjoint_right.2 fun _ m => (sub i m).2)
  refine ⟨γ, (U ·), fun a b n => ?_, fun i => ⟨(gate i).mono ?_, fun _ m => (sub i m).1, fun x y q => d ?_⟩⟩
  · exact Finset.disjoint_coe.2 <| Finset.disjoint_iff_ne.2 <| Finset.forall_mem_map.2 fun _ _ => Finset.forall_mem_map.2 fun _ _ e =>
      n (congrArg Prod.fst (g.injective (Subtype.ext e)))
  · rw [k, k']; exact union_subset u fun _ m => (sub i m).1
  · have := (K.read_eq (pull (γ i) x) (pull (γ i) y)).1 (by simp only [swap, (K' i).read_eq, k']; exact q)
    rwa [k] at this

theorem hides {e : State ℓ → UnitAddCircle} {S : Set Digit} (h : IsPairing C Λ) (inf : S.Infinite)
    (ignores : ∀ γ : Gate Digit (Fin ℓ), GateOn S γ.1 → ∀ y, Λ (R.gate γ • y) = Λ y) (v : IsVariable N x) (d : DependsOn x Sᶜ) (d' : DependsOn e S)
    (s : Scrambles N ε e) : Λ (c.flag N (x + e)) ≤ C * slack c N ε := by
  obtain ⟨γ, U, apart, g⟩ := exists_copies s.1 d' inf
  have same i : Λ (c.flag N (x + fun ω => e (pull (γ i) ω))) = Λ (c.flag N (x + e)) := by
    rw [← ignores _ (g i).1 (c.flag N (x + e)), c.digits_lemma1]
    congr 2; ext ω; exact congrArg (· + _) ((g i).1.inv.fix d disjoint_compl_left ω).symm
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat C).add_const (C * slack c N ε)) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have := sum_le c (ι := Fin (n ^ 2)) (S := (U ·)) (ε := ε) h v (apart.comp_of_injective Fin.val_injective)
    (fun i => d.mono (compl_subset_compl.2 (g i).2.1)) (fun i => (g i).2.2) fun i => ⟨s.1.gate _, s.2.imp fun m => .imp fun r ⟨a, b, u⟩ =>
      ⟨a, b, u.1.gate (γ i)⁻¹, fun A => (unif_real_comp_gate (u.1.map (· ∈ A)) (γ i)⁻¹).trans_le (u.2 A)⟩⟩
  simp [same] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by field_simp)) (by positivity)

end GaussianFoundations.SlidingFunctions.BesselInequality
