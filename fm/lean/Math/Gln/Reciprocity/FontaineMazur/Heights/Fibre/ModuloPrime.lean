import Gln.Reciprocity.FontaineMazur.Heights.Fibre.Reading
import Gln.Reciprocity.FontaineMazur.Heights.Pade.Forms
import Gln.Reciprocity.FontaineMazur.Heights.Basic
import Gln.Reciprocity.FontaineMazur.Heights.GapFunction

open Function Set Discrete CatZeroCone EuclideanCone ParabolicBundle ModP MetricLattice
open DigitProfile FiltrationCone CenteredFamily JetFlag SpectralMeasure
open scoped NNReal RealInnerProductSpace Topology Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

namespace FibreDescentReading

open PadicInt (toZModPow)

variable {𝕜 : Type} [Field 𝕜] {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝕜} [W.IsModP p]
  (S : SpectralMeasure W p) {n K : ℕ}

def form (n : ℕ) (m : Fin (K + 1) → ℤ_[p]) : (Fin (K + 1) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
  .mk' (fun Y => ∑ k, toZModPow n (m k) * Y k) fun _ _ => by simp [mul_add, Finset.sum_add_distrib]

theorem form_smul (a : ℤ_[p]) (m : Fin (K + 1) → ℤ_[p]) (Y) :
    form n (a • m) Y = toZModPow n a * form n m Y := by simp [form, Finset.mul_sum, mul_assoc]

theorem form_sum {ι : Type} [Fintype ι] (m : ι → Fin (K + 1) → ℤ_[p]) (Y) :
    form n (∑ i, m i) Y = ∑ i, form n (m i) Y := by
  simpa [form, Finset.sum_mul] using Finset.sum_comm

def readable (x : CenteredFamily W.M.Filtration (Fin (K + 1) → ZMod (p ^ n))) (U : MSet) (τ : ℝ≥0)
    (e : ℕ) : Submodule ℤ_[p] (Fin (K + 1) → ℤ_[p]) where
  carrier := {m | Reads S x U τ fun Y => (p : ZMod (p ^ n)) ^ e * form n m Y}
  zero_mem' := LeAlong.zero.congr fun _ => by simp [form]
  add_mem' h h' := (LeAlong.add h h').congr fun _ => by
    simp [form, add_mul, mul_add, Finset.sum_add_distrib]
  smul_mem' a m h := (LeAlong.zsmul h (toZModPow n a).val).congr fun _ => by
    simp [form_smul, mul_left_comm]

theorem mem_readable {x : CenteredFamily W.M.Filtration (Fin (K + 1) → ZMod (p ^ n))} {U : MSet} {τ : ℝ≥0}
    {e : ℕ} {α : DigitProfile} {m} (h : LeAlong (form n m) (S.filtration n α) x)
    (le : ∀ j, j + e < n → ∀ μ ∈ U.1, τ ≤ α j μ) : m ∈ readable S x U τ e := by
  refine LeAlong.trans (g := .mulLeft ((p : ZMod (p ^ n)) ^ e))
    (S.filtration_leAlong_pow_mul fun j lt μ => ?_) h
  show flat U τ _ μ ≤ α j μ
  rw [flat_apply]
  split_ifs with mem
  exacts [le j lt μ mem, zero_le]

variable [NeZero n] {I : ℤ_[p]} {ν : Fin 4 ↪ OnePoint 𝕜}
  (nodes : ∀ v, ν v = pointModP 𝕜 (.some (toZModPow n (fourthRoot I v))))
  {α : Fin (K + 1) → DigitProfile} {r : ℝ} (pos : 0 < r)
include nodes pos

theorem reads_near {x : Fin 4 → CenteredFamily W.M.Filtration (Fin (K + 1) → ZMod (p ^ n))}
    [∀ v, (x v).IsSelfAbsorbing]
    (hx : ∀ v b, LeAlong (form n (jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1) (K + 1) b))
      (S.filtration n (α b)) (x v))
    {T : Set ℝ} (meas : MeasurableSet T) (range : T ⊆ Ioc (1 / S.scale : ℝ) (p / S.scale)) {a c e D : ℕ}
    (sum : a + c + e = n)
    (hα : ∀ μ ∈ T, ∀ b j, (j < a → r * K ≤ α b j μ) ∧ (j < a + c → r * (K - b.1) ≤ α b j μ))
    {μ : ℝ} (hμ : 0 < μ) {M : Matrix (Fin (D + 1)) (Fin (K + 1)) ℤ_[p]} (hM : PadeSections.HasFlags I (r / μ) c M)
    {θ : ℝ≥0} (hθ : 0 < θ) (lt : θ + (D + 4 * K + 5 + 4 * n) * μ / p < 4 * r * K) :
    ∃ N ∈ 𝓝 μ, ReadsOn S (hnS S ν x 0) θ (form n ((p : ℤ_[p]) ^ e • M 0)) (T ∩ N) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos _)
  obtain ⟨h, hh, eq⟩ : ∃ h > 0, μ = (D + 2) * h := ⟨μ / (D + 2), by positivity, by field_simp⟩
  obtain ⟨μ₁, h₁⟩ : ∃ μ₁ : ℝ≥0, (μ₁ : ℝ) = (D + 1) * h := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨μ₂, h₂⟩ : ∃ μ₂ : ℝ≥0, (μ₂ : ℝ) = (D + 3) * h := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = r * K - (K + 1) * μ / p := ⟨⟨_, by
    have : 0 ≤ θ + (D + 1 + 4 * n) * μ / p := by positivity
    linear_combination (lt + this) / 4⟩, rfl⟩
  let U : MSet := ⟨T ∩ Icc μ₁ μ₂, meas.inter measurableSet_Icc⟩
  refine ⟨Icc μ₁ μ₂, Icc_mem_nhds (by linarith) (by linarith), U, subset_rfl, (reads_iff S hθ _).1 ?_⟩
  refine lemma7 S (τ := τ) (U := U) ν _ nodes x (μ₁ := μ₁) (μ₂ := μ₂)
    (by rw [← NNReal.coe_pos, h₁]; positivity) inter_subset_right (inter_subset_left.trans range)
    (AddMonoidHom.pi fun q : Unit × Fin (D + 1) => form n ((p : ℤ_[p]) ^ e • M q.2)) (fun v i => ?_) hθ ?_
  · obtain ⟨z, hz, w, jet⟩ := hM v i
    have low : z ∈ readable S (x v) U (τ - (i : ℕ) * μ₁ / p) e := by
      refine Submodule.span_le.2 ?_ hz
      rintro _ ⟨b, hb : (_ : ℝ) ≤ _, rfl⟩
      refine mem_readable S (hx v b) fun j lt μ' mem => ?_
      rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
      push_cast
      have hi : (i.1 : ℝ) ≤ D + 2 := by exact_mod_cast (by omega)
      have : r * b.1 ≤ (i.1 * μ₁ + (K + 1) * μ) / p := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hμ] at hb
        rw [le_div_iff₀ hp, h₁]
        subst eq
        linarith [mul_le_mul_of_nonneg_right hi hh.le]
      linear_combination (hα μ' mem.1 b j).2 (by omega) + hτ + this
    have high : w ∈ readable S (x v) U (τ - (i : ℕ) * μ₁ / p) (e + c) := by
      obtain ⟨y, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2
        (isUnit_jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1)) w
      beta_reduce
      rw [Matrix.vecMul_eq_sum]
      refine sum_mem fun b _ => Submodule.smul_mem _ _ (mem_readable S (hx v b) fun j lt μ' mem => ?_)
      refine tsub_le_self.trans (NNReal.coe_le_coe.1 ?_)
      linarith [(hα μ' mem.1 b j).1 (by omega), (by positivity : 0 ≤ (K + 1) * μ / p)]
    have high' : (p : ℤ_[p]) ^ c • w ∈ readable S (x v) U (τ - (i : ℕ) * μ₁ / p) e :=
      LeAlong.congr high fun Y => by simp [form_smul, pow_add, mul_assoc]
    refine LeAlong.congr (add_mem low high') fun Y => ?_
    rw [← jet, form_sum, jet_coe_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidHom.pi_apply, form_smul, form_smul, jetMatrix_coe_apply]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [← NNReal.coe_lt_coe, Fintype.card_fin]
    push_cast
    rw [hτ, h₁, h₂]
    subst eq
    linear_combination lt + (by positivity : 0 ≤ (2 + 4 * n) * h / p)

variable (sq : I ^ 2 = -1) {N lo hi ε : ℝ} (low : 0 < lo) (hK : 0 < K) {a c : ℝ → ℕ} (ha : IsCount N lo hi a)
  (hc : IsCount N lo hi c) {η : Fin (K + 1) → DigitProfile}
  (hα : ∀ μ b j, (j < a μ → r * K ≤ α b j μ) ∧ (j < a μ + c μ → r * (K - b.1) ≤ α b j μ)) (hε : 0 < ε)
  (hη : ∀ l j μ, η l j μ ≠ 0 → η l j μ + ε ≤ r * K * gain r K a c l j μ)
  (range : Ioc lo hi ⊆ Ioc (1 / S.scale : ℝ) (p / S.scale)) (deep : 2 * N ≤ n) (ltK : K < p)
  (large : 2 * (r / lo) + 5 < p) (small : (15 * K + 5 + 4 * n) * hi / p < ε)
include sq low hK ha hc hα hε hη range deep ltK large small

theorem leAlong_jet {x : Fin 4 → CenteredFamily W.M.Filtration (Fin (K + 1) → ZMod (p ^ n))}
    [∀ v, (x v).IsSelfAbsorbing]
    (hx : ∀ v b, LeAlong (form n (jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1) (K + 1) b))
      (S.filtration n (α b)) (x v)) (l : Fin (K + 1)) :
    LeAlong (form n (jetMatrix (.some I) (K + 1) (K + 1) l)) (S.filtration n (η l)) (hnS S ν x 0) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos _)
  refine leAlong_of_readsOn S _ _ fun θ hθ j hj => ?_
  obtain ⟨m, hm⟩ : ∃ m : Fin (K + 1) → ℤ_[p], m = jetMatrix (.some I) (K + 1) (K + 1) l := ⟨_, rfl⟩
  rw [← hm, show (nsmulAddMonoidHom (p ^ (n - 1 - j))).comp (form n m) =
    form n ((p : ℤ_[p]) ^ (n - 1 - j) • m) from AddMonoidHom.ext fun _ => by simp [form_smul]]
  let T (q : ℕ × ℕ) := Ioc lo hi ∩ (fun μ => (a μ, c μ)) ⁻¹' {q}
  let Z (q : ℕ × ℕ) := Icc lo hi ∩ {μ | θ + ε ≤ r * K * gain r K (fun _ => q.1) (fun _ => q.2) l j μ}
  let Q := (Finset.Iic (n, n)).filter fun q => j < q.1 + q.2 ∧ q.1 + q.2 ≤ n
  refine ReadsOn.mono (E := Q.sup fun q => T q ∩ Z q)
    (Finset.sup_induction .empty (fun _ h _ => h.union) ?_) fun μ (le : θ ≤ _) => ?_
  swap
  · have bound := hη l j μ (hθ.trans_le le).ne'
    have lt : j < a μ + c μ := by
      by_contra h
      rw [gain, if_neg (by omega), if_neg h] at bound
      linarith [(η l j μ).coe_nonneg]
    have mem : μ ∈ Ioc lo hi := (by omega : a μ ≠ 0 ∨ c μ ≠ 0).elim (ha.support μ) (hc.support μ)
    have sum : a μ + c μ ≤ n := by exact_mod_cast (by linarith [ha.le μ, hc.le μ] : (a μ + c μ : ℝ) ≤ n)
    exact Finset.le_sup (f := fun q => T q ∩ Z q) (b := (a μ, c μ)) (by simp [Q]; omega)
      ⟨⟨mem, rfl⟩, Ioc_subset_Icc_self mem, (add_le_add_left (NNReal.coe_le_coe.2 le) ε).trans bound⟩
  rintro ⟨a₀, c₀⟩ mem
  obtain ⟨lt, sum⟩ : j < a₀ + c₀ ∧ a₀ + c₀ ≤ n := (Finset.mem_filter.1 mem).2
  have compact : IsCompact (Z (a₀, c₀)) := isCompact_Icc.inter_right (isClosed_le continuous_const (by
    have : Continuous (gap r) := continuous_gap.comp (.prodMk_right r)
    simp only [gain]
    split_ifs <;> fun_prop))
  refine compact.induction_on (p := fun E => ReadsOn S _ θ _ (T (a₀, c₀) ∩ E))
    (ReadsOn.empty.mono inter_subset_right) (fun _ _ le h => h.mono (inter_subset_inter_right _ le))
    (fun _ _ h h' => inter_union_distrib_left .. ▸ h.union h') ?_
  rintro μ ⟨⟨lower, upper⟩, bound : (_ : ℝ) ≤ _⟩
  have hμ := low.trans_le lower
  obtain ⟨D, M, flags, deg, value⟩ : ∃ (D : ℕ) (M : Matrix (Fin (D + 1)) (Fin (K + 1)) ℤ_[p]),
      PadeSections.HasFlags I (r / μ) c₀ M ∧ θ + ε + D * (μ / p) ≤ 4 * r * K + 11 * K * (μ / p) ∧
      M 0 = (p : ℤ_[p]) ^ (a₀ + c₀ - 1 - j) • m := by
    simp only [gain, if_pos lt] at bound
    split_ifs at bound with h
    · refine ⟨0, fun _ => (p : ℤ_[p]) ^ (a₀ + c₀ - 1 - j) • m,
        fun v i => ⟨0, zero_mem _, (p : ℤ_[p]) ^ (a₀ - 1 - j) • m, ?_⟩, ?_, rfl⟩
      · simp [jetMatrix_coe_apply, smul_smul, ← pow_add, show c₀ + (a₀ - 1 - j) = a₀ + c₀ - 1 - j by omega]
      · rw [Nat.cast_zero]
        linarith [(by positivity : 0 ≤ 11 * K * (μ / p))]
    obtain ⟨D, M, flags, deg, value⟩ := PadeSections.exists_forms sq (x := r / μ) (by positivity)
      (lt_of_le_of_lt (by gcongr) large) ltK l (j := j - a₀) (c := c₀) (by omega)
    refine ⟨D, M, flags, ?_, by rw [value, hm]; congr 2; omega⟩
    refine (add_le_add bound (mul_le_mul_of_nonneg_right deg (by positivity))).trans_eq ?_
    rw [gap, if_pos hμ, descentCoefficient]
    field_simp
    ring
  obtain ⟨V, mem, reads⟩ := reads_near S nodes pos hx (T := T (a₀, c₀))
    (measurableSet_Ioc.inter (ha.measurable.prodMk hc.measurable (measurableSet_singleton _)))
    (inter_subset_left.trans range) (Nat.add_sub_cancel' sum)
    (by rintro μ ⟨-, ⟨⟩⟩; exact hα μ) hμ flags hθ (by
      have : (15 * K + 5 + 4 * n) * μ / p < ε := lt_of_le_of_lt (by gcongr) small
      linear_combination deg + this)
  rw [value, smul_smul, ← pow_add, show n - (a₀ + c₀) + (a₀ + c₀ - 1 - j) = n - 1 - j by omega] at reads
  exact ⟨V, mem_nhdsWithin_of_mem_nhds mem, reads⟩

theorem leAlong_jets {Θ : Type} [Fintype Θ] [Nonempty Θ] {z : Fin 4 → CenteredFamily W.M.Filtration Θ}
    {Y : Θ → Fin (K + 1) → ZMod (p ^ n)}
    (hz : ∀ v, LeAlong (fun o b => form n (jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1) (K + 1) b) (Y o))
      (S.piFiltration n α) (z v)) :
    LeAlong (fun o l => form n (jetMatrix (.some I) (K + 1) (K + 1) l) (Y o)) (S.piFiltration n η)
      (hnS S ν z 0) := by
  let g (v) := AddMonoidHom.pi fun b => form n (jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1) (K + 1) b)
  have balanced (v) : IsBalanced (g v) := .of_surjective_addMonoidHom _
    (Matrix.mulVec_surjective_iff_isUnit.2
      ((isUnit_jetMatrix (fourMarkedPoints ℤ_[p] v) (K + 1)).map (toZModPow n).mapMatrix))
  have : (S.piFiltration n α).IsSelfAbsorbing := ⟨pi_le_pi fun _ => IsSelfAbsorbing.le_self,
    (exists_le_smul_one α).imp fun _ le => piFiltration_le_smul_one _ le⟩
  refine LeAlong.pi_left fun l => LeAlong.trans (leAlong_jet S nodes pos sq low hK ha hc hα hε hη range deep
    ltK large small (x := fun v => (S.piFiltration n α).comap (g v) (balanced v)) (fun v b => ?_) l)
    (hnS_mono S ν 0 fun v => (hz v).comap_left (F := Y) (g v) _ rfl)
  exact (LeAlong.pi_right (s := b) (f := id) (y := fun b => S.filtration n (α b))
    IsSelfAbsorbing.le_self).comap_right (balanced v)

end FibreDescentReading

end FontaineMazurTheory.Heights
