import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {x y e e' m u : E} {s s' ε : ℝ} {g : 𝔖}

variable (E) in
abbrev Lat := Submodule (𝒪 E)ᵐᵒᵖ E

def lat (x : E) : Lat E := (𝒪 E)ᵐᵒᵖ ∙ x

def space (x : E) : Lat E := (img x).restrictScalars _

variable (E) in
def ball (s : ℝ) : Lat E := ⟨⟨⟨{x | (-s : ℝ) ≤ v x}, le_v_add⟩, by simp⟩, fun c x h => le_trans h (v_le_mul_right c.unop.v_nonneg x)⟩

variable {U U' : Lat E} {L : ℕ → Lat E}

theorem mem_lat : y ∈ lat x ↔ x ∣ᵥ y := Levels.mem_span_field
theorem mem_space : y ∈ space x ↔ x ∣ y := mem_img
theorem mem_ball : x ∈ ball E s ↔ (-s : ℝ) ≤ v x := .rfl
@[simp] theorem lat_le : lat x ≤ U ↔ x ∈ U := Submodule.span_singleton_le_iff_mem ..
@[simp] theorem self_mem_lat (x : E) : x ∈ lat x := lat_le.1 le_rfl
theorem mem_lat_one : x ∈ lat 1 ↔ 0 ≤ v x := by simp [mem_lat, Divides]
theorem mul_mem_lat (h : x ∈ U) (i : 0 ≤ v y) : x * y ∈ U := U.smul_mem (.op (.mk y i)) h
@[simp] theorem smul_lat (u x : E) : u • lat x = lat (u * x) := by simp [lat, Submodule.smul_span]
theorem mem_smul : y ∈ u • U ↔ ∃ x ∈ U, u * x = y := .rfl

theorem lat_row (r : IsRow x y m) : lat x ⊔ lat y = lat m :=
  let ⟨_, _, a, b, e⟩ := r.span
  le_antisymm (by simp [mem_lat, r.left, r.right]) (lat_le.2 (e ▸ Submodule.add_mem_sup (mul_mem_lat (by simp) a) (mul_mem_lat (by simp) b)))

theorem rank_le_of_dvd : x ∣ y → ‖y‖ ≤ ‖x‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..
theorem dvd_of_rank (d : x ∣ y) (l : ‖x‖ ≤ ‖y‖) : y ∣ x := by obtain ⟨c, rfl⟩ := d; exact mul_dvd_of_rank l

theorem share_lat (x : E) (U : Lat E) : share (lat x) U = share ⊤ (U.comap (Levels.gen x)) := by rw [lat, ← Levels.map_gen_top, share_map_left]

theorem share_le_rank (h : y ∈ U) (x : E) : share (lat x) U ≤ .ofReal ‖x - y‖ := by
  obtain ⟨b, q, r, -, i⟩ := exists_quasi_int (x - y)
  have o := le_v_sub v_one.ge i
  have j : b * (x - y) * (b * (x - y)) = b * (x - y) := by rw [← mul_assoc, r]
  have : img (.mk _ o) ≤ U.comap (Levels.gen x) := img_le.2 <| by
    change x * (1 - b * (x - y)) ∈ U
    convert mul_mem_lat h o using 1; linear_combination (norm := noncomm_ring) -q
  grw [share_lat, ← this, share_top_img, 𝒪.coe_mk, rks_idem (IsIdempotentElem.one_sub j) le_rfl, rank_one_sub j, rank_quasi_mul q, sub_sub_cancel]

def Fills (L : ℕ → Lat E) (e : E) : Prop := ∀ x, e ∣ x → ∀ ε > 0, ∃ n, share (lat x) (L n) ≤ .ofReal ε

def core (U : Lat E) : RIdeal E := .mk' {x | ∀ y, x * y ∈ closure (U : Set E)} (by simpa using subset_closure U.zero_mem)
  (fun _ h _ k y => add_mul _ _ y ▸ U.toAddSubmonoid.topologicalClosure.add_mem (h y) (k y)) fun _ h b y => mul_assoc _ b y ▸ h _

theorem mem_core : x ∈ core U ↔ ∀ y, x * y ∈ closure (U : Set E) := .rfl
theorem mem_closure : x ∈ closure (U : Set E) ↔ ∀ ε > 0, ∃ y ∈ U, ‖x - y‖ < ε := by simp [Metric.mem_closure_iff, dist_eq_norm]

theorem fills_iff (h : Monotone L) : Fills L e ↔ e ∈ core (⨆ n, L n) := by
  simp only [mem_core, mem_closure, Submodule.mem_iSup_of_directed _ h.directed_le]
  refine ⟨fun f y ε p => ?_, fun f x ⟨y, d⟩ ε p => let ⟨_, ⟨n, m⟩, l⟩ := f y ε p; ⟨n, by grw [share_le_rank m, d, l]⟩⟩
  obtain ⟨τ, w⟩ := exists_within E (lt_add_one 1)
  obtain ⟨n, l⟩ := f (e * y * Ring.inverse τ) ((dvd_mul_right ..).mul_right _) _ (half_pos p)
  have := (Levels.lev_le_share (Y := (L n).comap (Levels.gen (e * y * Ring.inverse τ))) (le_refl ⊤) 1).trans_lt (c := .ofReal ε)
    (by grw [← share_lat, l]; simpa [p])
  simp only [Levels.lev, Len_top, iInf_lt_iff, Submodule.mem_sup, mem_mulϖ_top] at this
  obtain ⟨_, ⟨c, i, d, m, rfl⟩, k⟩ := this
  have k := (ENNReal.ofReal_lt_ofReal_iff p).1 ((lenTo_le_len 1 _).trans_lt k)
  rw [add_comm, 𝒪.coe_add, Valued.LengthLaw.lenTo_add_of_le_v i] at k
  obtain ⟨b, t⟩ := exists_splits 1 (d : E)
  refine ⟨e * y * Ring.inverse τ * d * (b * τ), ⟨n, mul_mem_lat m (le_v_mul_of_le (r := 0) t.inv w.le (by simp))⟩, ?_⟩
  rw [show e * y - e * y * Ring.inverse τ * d * (b * τ) = e * y * Ring.inverse τ * (1 - d * b) * τ by
    simp [mul_sub, sub_mul, mul_assoc, Ring.inverse_mul_cancel _ w.unit]]
  grw [rank_mul_le_mid, rank_one_sub t.idem_left, t.rank_left]
  linarith [mul_le_lenTo 1 (d : E)]

theorem map_mem_core (h : ∀ x ∈ U, u * g • x ∈ U') (m : x ∈ core U) : u * g • x ∈ core U' := fun y => by
  simpa [mul_assoc] using map_mem_closure (f := fun x => u * g • x) (by fun_prop) (m (g⁻¹ • y)) h

theorem mul_mem_core (h : u • U ≤ U') (m : x ∈ core U) : u * x ∈ core U' := by
  simpa using map_mem_core (g := 1) (fun x m => h ⟨x, m, by simp⟩) m

theorem core_mono (h : U ≤ U') : core U ≤ core U' := fun _ m y => closure_mono h (m y)

theorem core_sup_space (h : e ∈ core U) : core (U ⊔ space e) ≤ core U := fun _ m y =>
  closure_minimal (fun _ k => by
    obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 k
    obtain ⟨b, rfl⟩ := mem_space.1 j
    exact U.toAddSubmonoid.topologicalClosure.add_mem (subset_closure i) (h b)) isClosed_closure (m y)

theorem rank_le_of_core (m : x ∈ core U) (h : ∀ y ∈ U, rks s y ≤ ε) : ‖x‖ ≤ ε := by
  obtain ⟨_, -, i, -, ⟨b, rfl⟩, r⟩ := exists_idem_image x
  obtain ⟨τ, w⟩ := exists_within E (sub_one_lt s)
  rw [← r, ← rks_idem i (sub_self s).ge]
  exact (w.le_rks_mul_right ..).trans (closure_minimal h (isClosed_le (continuous_rks s) continuous_const) (mul_assoc x b τ ▸ m _))

def IsSummand (U : Lat E) (s : ℝ) (e : E) : Prop := ∃ m b, U = lat m ∧ Splits (-s) m b ∧ e = m * b

def rkAt (U : Lat E) (s : ℝ) : ℝ := ⨆ x : U, rks (-s) x.1

theorem le_rkAt (h : x ∈ U) : rks (-s) x ≤ rkAt U s := le_ciSup (f := fun x : U => rks (-s) x.1) ⟨1, forall_mem_range.2 (by simp)⟩ ⟨x, h⟩
theorem rkAt_nonneg : 0 ≤ rkAt U s := (rks_nonneg ..).trans (le_rkAt U.zero_mem)
theorem rkAt_le_one : rkAt U s ≤ 1 := ciSup_le (by simp)

theorem rkAt_mono (h : U' ≤ U) (l : s ≤ s') : rkAt U' s' ≤ rkAt U s := ciSup_le fun x => (rks_mono _ (neg_le_neg l)).trans (le_rkAt (h x.2))

theorem exists_summand (h : ∃ m, U = lat m) (s : ℝ) : ∃ e, IsSummand U s e := let ⟨m, e⟩ := h; let ⟨b, t⟩ := exists_splits (-s) m; ⟨_, m, b, e, t, rfl⟩

namespace IsSummand
variable (h : IsSummand U s e)
include h

theorem idem : e * e = e := by obtain ⟨m, b, -, t, rfl⟩ := h; exact t.idem_left
theorem int : 0 ≤ v e := by obtain ⟨m, b, -, t, rfl⟩ := h; exact t.left

theorem rank : ‖e‖ = rkAt U s := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  exact t.rank_left.trans ((le_rkAt (by simp)).antisymm (ciSup_le fun x => (mem_lat.1 x.2).rks_le _))

theorem inclusions : e • ball E s ≤ U ∧ U ≤ space e ⊔ ball E s := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  refine ⟨fun _ k => ?_, lat_le.2 (Submodule.mem_sup.2 ⟨m * b * m, mem_space.2 ⟨_, rfl⟩, _, t.rest, by simp⟩)⟩
  obtain ⟨y, l, rfl⟩ := mem_smul.1 k
  exact mem_lat.2 ⟨_, le_v_mul_of_le (r := 0) t.inv l (by simp), mul_assoc ..⟩

theorem near (k : IsSummand U' s' e') (l : U' ≤ U) : (s' - s : ℝ) ≤ v ((1 - e) * e') := le_v_of_forall_lt fun r p => by
  obtain ⟨τ, w⟩ := exists_within E (show -s' < -s - r by linarith)
  obtain ⟨_, a, y, b, f⟩ := Submodule.mem_sup.1 (h.inclusions.2 (l (k.inclusions.1 (mem_smul.2 ⟨τ, w.le, rfl⟩))))
  obtain ⟨x, rfl⟩ := mem_space.1 a
  rw [← Ring.mul_inverse_cancel_right τ e' w.unit, ← f, ← mul_assoc, mul_add, ← mul_assoc, sub_mul 1 e e, h.idem, one_mul, sub_self, zero_mul, zero_add]
  exact le_v_mul_of_le (le_trans b (v_le_mul_left (le_v_sub v_one.ge h.int) y)) w.inv (by linarith)

end IsSummand

end QuaternionForms.Text.Parts
