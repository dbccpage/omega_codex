import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.GenericPoints
import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.FactorEntropy

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Finset MulOpposite
open scoped Pointwise

variable {K F Ω α ι κ : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] [Fintype ι] [Fintype κ] {T : Set F} {n s : ℕ} {ε δ : ℝ}

theorem Steady.mono {f : α → ℝ} (h : Steady n δ f) (l : δ ≤ ε) : Steady n ε f := fun r A B a b k => h r A B a b fun u m => by linarith [k u m]

theorem steady_rk [Countable α] {p : α → F →ₒ Ω} (h : ∀ g ∈ values p T, Steady n δ (‖g ·‖)) {g : ι → κ → α → Ω} (m : ∀ i j, g i j ∈ values p T) :
    Steady n ((Fintype.card ι + Fintype.card κ + 1) * δ) fun v => Mx.rk (.of (g · · v)) := by
  classical
  obtain ⟨E, e, -, norm⟩ := exists_matrix_units Ω (Option (ι ⊕ κ))
  obtain ⟨σ, o⟩ := exists_apart_copy E g
  replace o i j : σ • E i j ⫫ g := (o.apply i).apply j
  let P {β} (f : β ↪ ι ⊕ κ) : Mx.Packing (σ • E none none) β := by
    refine ⟨fun i => σ • E (f i) none, fun i => σ • E none (f i), ?_, ?_, ?_, ?_⟩ <;> simp +contextual [← smul_mul', e]
  have mem : (fun v => Mx.pack (P .inl) (P .inr) (.of (g · · v))) ∈ values p T := by
    convert sum_mem (t := univ) fun i _ => sum_mem (t := univ) fun j _ => Submodule.smul_mem _ (op ((P .inl).inj i * (P .inr).proj j)) (m i j) using 1
    ext v
    simp only [Mx.pack, Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, ← mul_assoc]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· * _) ((((o _ _).symm.apply i).apply j).apply v).commute.eq.symm
  have rank v : ‖Mx.pack (P .inl) (P .inr) (.of (g · · v))‖ = Mx.rk (.of (g · · v)) / (Fintype.card ι + Fintype.card κ + 1) :=
    (Mx.rk_pack _ _ ((o _ _).symm.of fun _ e => by ext i j; exact congr($e i j v)).symm).trans (by simp [norm, inv_mul_eq_div])
  refine fun r A B a b hA hB => h _ mem (r / (Fintype.card ι + Fintype.card κ + 1)) A B a b (fun u m => ?_) fun v m => ?_ <;> simp only [rank]
  · exact le_trans (le_of_eq (by field_simp)) (div_le_div_of_nonneg_right (hA u m) (by positivity))
  · exact div_le_div_of_nonneg_right (hB v m) (by positivity)

theorem Steady.sum_le {f : ℕ ⊕ ℕ → ℝ} {r c : ℝ} (h : Steady n δ f) (pos : 0 ≤ δ) (e : ∀ v, f (.inr v) = r) (b : ∀ v, |r - f v| ≤ c) (B : Finset ℕ) :
    ∑ v ∈ B, |r - f (.inl v)| ≤ #B * δ + 2 * n * c := by
  have z := (abs_nonneg _).trans (b (.inl 0))
  have up : #{v ∈ B | r + δ ≤ f (.inl v)} ≤ n := le_of_not_ge fun l =>
    h r (.map .inl {v ∈ B | r + δ ≤ f (.inl v)}) ((range n).map .inr) (by simpa) (by simp) (forall_mem_map.2 fun _ m => (mem_filter.1 m).2) (by simp [e])
  have down : #{v ∈ B | f (.inl v) ≤ r - δ} ≤ n := le_of_not_ge fun l =>
    h (r - δ) ((range n).map .inr) (.map .inl {v ∈ B | f (.inl v) ≤ r - δ}) (by simp) (by simpa) (by simp [e]) (forall_mem_map.2 fun _ m => (mem_filter.1 m).2)
  refine (sum_le_sum (g := fun v => δ + ((if r + δ ≤ f (.inl v) then 1 else 0) + if f (.inl v) ≤ r - δ then 1 else 0) * c) fun v _ => ?_).trans ?_
  · have := abs_le.1 (b (.inl v))
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, sum_boole, sum_boole, sum_const, nsmul_eq_mul, two_mul]
  gcongr

namespace Points
variable (P : Points K F)

theorem exists_values {x} (m : x ∈ P.span T) : ∃ G ∈ values P.q T, ∀ v, ∃ y : P.I → P.I → K, Rep (fun ω => y ω ω) (x.2 v) ∧
    Rep (fun ω : P.I × P.I => y ω.1 ω.1) (G (.inl v)) ∧ Rep (fun ω : P.I × P.I => y ω.1 ω.2) (G (.inr v)) ∧ ∀ ω, Rep (y ω) (P.p v (x.1 ω)) := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨t, m, b, a, r, rfl⟩ := m
    obtain ⟨c, k⟩ : ∃ c : Power K (P.W.bind fun ω => P.W.map (ω, ·)), Rep (fun ω => b ω.1) c :=
      ⟨_, r.1.of fun _ e => funext fun ω => congrFun e ω.1, rfl⟩
    exact ⟨_, Submodule.smul_mem _ (op c) (mem_values m), fun v => ⟨fun ω ω' => P.val v ω' t * b ω, (P.rep v t).mul r, (P.rep_inl v t).mul k,
      (P.rep_inr v t).mul k, fun ω => by simpa [P.generic.const] using (P.rep v t).mul (.const (b ω))⟩⟩
  | zero => exact ⟨0, zero_mem _, fun v => ⟨fun _ _ => 0, .zero, .zero, .zero, fun _ => by simpa using Rep.zero⟩⟩
  | add _ _ _ _ h k =>
    obtain ⟨G, m, h⟩ := h; obtain ⟨G', m', k⟩ := k
    refine ⟨_, add_mem m m', fun v => ?_⟩
    obtain ⟨y, a, b, c, d⟩ := h v; obtain ⟨y', a', b', c', d'⟩ := k v
    exact ⟨fun ω ω' => y ω ω' + y' ω ω', a.add a', b.add b', c.add c', fun ω => by simpa using (d ω).add (d' ω)⟩
  | neg _ _ h =>
    obtain ⟨G, m, h⟩ := h
    refine ⟨_, neg_mem m, fun v => ?_⟩
    obtain ⟨y, a, b, c, d⟩ := h v
    exact ⟨fun ω ω' => -y ω ω', by simpa using Rep.zero.sub a, by simpa using Rep.zero.sub b, by simpa using Rep.zero.sub c,
      fun ω => by simpa using Rep.zero.sub (d ω)⟩

theorem sees (h : ∀ g ∈ values P.q T, Steady n δ (‖g ·‖)) (pos : 0 ≤ δ) {N : ℝ} (z : 0 < N) (l : (s + 1) * δ + 2 * n * s / N < ε) : P.Sees T s N ε := by
  intro ι κ _ _ f g B size m many
  choose G mem y a b c d using fun i j => P.exists_values (m i j)
  have old v : Mx.rk (.of (g · · v)) = Mx.rk (.of (G · · (.inl v))) :=
    tendsto_nhds_unique (Rep.tendsto_rk (a · · v)) fun S m => Eventually.mono (f := (P.W : Filter P.I)) (Rep.tendsto_rk (b · · v) m) fun _ k =>
      (Eventually.exists (f := (P.W : Filter P.I)) k).choose_spec
  have new v : Tendsto (fun ω => Mx.rk (.of (f · · ω))) P.W (𝓝 (Mx.rk (.of (G · · (.inr v))))) :=
    (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨m, cl⟩ => Eventually.mono (f := (P.W : Filter P.I)) (Rep.tendsto_rk (c · · v) m) fun ω k => by
      rw [← Mx.rk_map (φ := P.p v) (by simp)]; exact cl.mem_of_tendsto (Rep.tendsto_rk (d · · v ω)) k
  have le v : Mx.rk (.of (G · · v)) ≤ s := (Mx.rk_le_rows _).trans (mod_cast by omega)
  have sum := ((steady_rk h mem).mono (ε := (s + 1) * δ) (by gcongr; exact mod_cast size)).sum_le (by positivity)
    (fun v => tendsto_nhds_unique (new v) (new 0)) (fun v => abs_sub_le_of_nonneg_of_le (Mx.rk_nonneg _) (le _) (Mx.rk_nonneg _) (le v)) B
  have card := z.trans_le many
  refine ((new 0).sub_const _).abs.eventually_le_const (lt_of_le_of_lt ?_ l)
  replace sum := (abs_sum_le_sum_abs ..).trans sum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at sum
  simp only [old]
  rw [sub_div' card.ne', abs_div, abs_of_pos card, mul_comm]
  grw [sum]
  rw [add_div, mul_div_cancel_left₀ _ card.ne']; gcongr

end Points

theorem exists_sees (s : ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ c : ℕ, ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] (P : Points K F)
    (T : ℕ → Set F) (L k : ℕ) (μ : ℝ), 0 < μ → c * (L + 1) ≤ k → (∀ j < k, (T j).Finite ∧ 1 ∈ T j) →
    (∀ j < k, ∀ i < j, ∀ a ∈ T i, ∀ b ∈ T j, a ⫫ b) → 3 / 4 ≤ excess K μ (T 0) ∅ → excess K (2 ^ L * μ) ((List.range k).map T).prod ∅ ≤ 1 / 4 →
    ∃ j < k, P.Sees (T j) s (c * 2 ^ L * (μ + 1)) ε := by
  obtain ⟨δ, q, rfl⟩ : ∃ δ > 0, ε = 3 * (s + 1) * δ := ⟨ε / (3 * (s + 1)), by positivity, by field_simp⟩
  obtain ⟨c, hc⟩ := exists_nat_gt (24 / δ)
  rw [div_lt_iff₀ q] at hc
  refine ⟨c + 1, fun {K F} _ _ _ P T L k μ z long fin ap rich few => ?_⟩
  obtain _ | k := k
  · simp at long
  have a : (c * (L + 1) : ℝ) ≤ k := mod_cast by nlinarith
  have b : (0 : ℝ) ≤ L := L.cast_nonneg
  simp only [Nat.lt_succ_iff] at fin ap ⊢
  obtain ⟨j, l, n, le, h⟩ := exists_steady P.generic_q T q z (by nlinarith) fin ap rich few
  refine ⟨j, l, P.sees h q.le (by positivity) ?_⟩
  have : 2 * n * s / ((c + 1 : ℕ) * 2 ^ L * (μ + 1)) ≤ s * δ := by
    rw [div_le_iff₀ (by positivity)]; grw [le]
    have := mul_le_mul_of_nonneg_right (show 16 ≤ (c + 1) * δ by linarith) (show 0 ≤ s * 2 ^ L * (μ + 1) by positivity)
    push_cast; linarith
  linarith [show 0 ≤ s * δ by positivity]

end FormsAsCovers.Sheaf.Zero
