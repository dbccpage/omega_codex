import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.Basic

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset Filter Topology
open scoped NNReal

structure Place where
  v : Valuation ℂ ℝ≥0
  h : ℕ
  unit : v h = 1

theorem val_nat (v : Valuation ℂ ℝ≥0) (n : ℕ) : v n ≤ 1 := natCast_mem v.integer n

theorem val_int (v : Valuation ℂ ℝ≥0) (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n

theorem val_of_pow (v : Valuation ℂ ℝ≥0) {ζ : ℂ} {m : ℕ} (hm : m ≠ 0) (e : ζ ^ m = 1) : v ζ = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le hm).1 (by rw [← map_pow, e, map_one])

namespace Place
variable (P : Place) {F G : Ser} {r s : ℝ≥0} {α β : ℚ} {c : ℂ}

theorem h_ne : P.h ≠ 0 := fun e => by simpa [e] using P.unit

theorem unit_of_dvd {m : ℕ} (d : m ∣ P.h) : P.v m = 1 := by
  obtain ⟨k, e⟩ := d
  exact eq_one_of_one_le_mul_left (val_nat _ _) (val_nat P.v k) (by rw [← map_mul, ← Nat.cast_mul, ← e, P.unit])

structure GaussNormLe₂ (r : ℝ≥0) (F : Ser) : Prop where
  mem : F ∈ grid P.h
  le (α : ℚ) : P.v (F.coeff α) ≤ r

theorem le_C (c : ℂ) : P.GaussNormLe₂ (P.v c) (C c) := ⟨C_mem_grid, fun α => by by_cases e : α = 0 <;> simp [e]⟩

theorem le_zero : P.GaussNormLe₂ r 0 := ⟨zero_mem _, by simp⟩

theorem le_one : P.GaussNormLe₂ 1 1 := by simpa using P.le_C 1

variable {P}

theorem GaussNormLe₂.mono (h : P.GaussNormLe₂ r F) (l : r ≤ s) : P.GaussNormLe₂ s F := ⟨h.mem, fun α => (h.le α).trans l⟩

theorem GaussNormLe₂.add (h : P.GaussNormLe₂ r F) (k : P.GaussNormLe₂ r G) : P.GaussNormLe₂ r (F + G) := ⟨add_mem h.mem k.mem, fun α => P.v.map_add_le (h.le α) (k.le α)⟩

theorem GaussNormLe₂.neg (h : P.GaussNormLe₂ r F) : P.GaussNormLe₂ r (-F) := ⟨neg_mem h.mem, by simpa using h.le⟩

theorem GaussNormLe₂.sub (h : P.GaussNormLe₂ r F) (k : P.GaussNormLe₂ r G) : P.GaussNormLe₂ r (F - G) := sub_eq_add_neg F G ▸ h.add k.neg

theorem GaussNormLe₂.sum {ι : Type*} {t : Finset ι} {F : ι → Ser} (h : ∀ i ∈ t, P.GaussNormLe₂ r (F i)) : P.GaussNormLe₂ r (∑ i ∈ t, F i) :=
  sum_induction _ _ (fun _ _ => .add) P.le_zero h

theorem GaussNormLe₂.mul (h : P.GaussNormLe₂ r F) (k : P.GaussNormLe₂ s G) : P.GaussNormLe₂ (r * s) (F * G) := ⟨mul_mem h.mem k.mem, fun α => by
  rw [coeff_mul]; exact P.v.map_sum_le fun x _ => by rw [map_mul]; exact mul_le_mul' (h.le _) (k.le _)⟩

theorem GaussNormLe₂.smul (h : P.GaussNormLe₂ 1 F) (k : P.GaussNormLe₂ s G) : P.GaussNormLe₂ s (F * G) := one_mul s ▸ h.mul k

variable (P)

def int : Subring Ser where
  carrier := {F | P.GaussNormLe₂ 1 F}
  zero_mem' := P.le_zero
  one_mem' := P.le_one
  add_mem' := GaussNormLe₂.add
  neg_mem' := GaussNormLe₂.neg
  mul_mem' := GaussNormLe₂.smul

def bdd : Subring Ser where
  carrier := {F | ∃ r, P.GaussNormLe₂ r F}
  zero_mem' := ⟨0, P.le_zero⟩
  one_mem' := ⟨_, P.le_one⟩
  add_mem' := fun ⟨r, h⟩ ⟨s, k⟩ => ⟨r ⊔ s, (h.mono le_sup_left).add (k.mono le_sup_right)⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

theorem C_mem (c : ℂ) : C c ∈ P.bdd := ⟨_, P.le_C c⟩

def norm (F : Ser) : ℝ≥0 := ⨆ α, P.v (F.coeff α)

variable {P}

theorem GaussNormLe₂.norm_le (h : P.GaussNormLe₂ r F) : P.norm F ≤ r := ciSup_le h.le

theorem le_norm (h : F ∈ P.bdd) : P.GaussNormLe₂ (P.norm F) F :=
  let ⟨r, h⟩ := h; ⟨h.mem, le_ciSup ⟨r, Set.forall_mem_range.2 h.le⟩⟩

theorem norm_pos (h : F ∈ P.bdd) (n : F ≠ 0) : 0 < P.norm F :=
  (P.v.pos_iff.2 (mt coeff_order_eq_zero.1 n)).trans_le ((le_norm h).le _)

theorem exists_first (h : P.GaussNormLe₂ r F) (n : F.coeff α ≠ 0) {t : ℝ} (ht : 0 < t) {u : ℚ → ℝ} (hu : ∀ α, u α = P.v (F.coeff α) * Real.exp (-(t * α))) :
    ∃ α, F.coeff α ≠ 0 ∧ 0 < u α ∧ ∀ β, u β ≤ u α ∧ (β < α → u β < u α) := by
  have p : 0 < u α := hu α ▸ mul_pos (P.v.pos_iff.2 n) (Real.exp_pos _)
  have : Tendsto (fun β : ℚ => r * Real.exp (-(t * β))) atTop (𝓝 (r * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_ratCast_atTop_iff.2 tendsto_id).const_mul_atTop ht)).const_mul _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (this.eventually_lt_const (by simpa using p))
  have ne (β) (l : u α ≤ u β) : F.coeff β ≠ 0 := fun e => p.not_ge (by simpa [hu β, e] using l)
  obtain ⟨γ, l, m⟩ := Set.exists_max_image {β | u α ≤ u β} (fun β => toLex (u β, -β)) ((grid_finite P.h_ne h.mem M).subset fun β l =>
    ⟨ne β l, le_of_not_ge fun k => (hM β k).not_ge (le_trans l (by rw [hu]; gcongr; exact h.le β))⟩) ⟨α, le_refl (u α)⟩
  refine ⟨γ, ne γ l, p.trans_le l, fun β => ?_⟩
  obtain k | k := lt_or_ge (u β) (u γ)
  · exact ⟨k.le, fun _ => k⟩
  obtain e | e := Prod.Lex.toLex_le_toLex.1 (m β (le_trans l k))
  exacts [absurd e k.not_gt, ⟨e.1.le, fun l => absurd l (neg_le_neg_iff.1 e.2).not_gt⟩]

theorem norm_mul (h : F ∈ P.bdd) (k : G ∈ P.bdd) : P.norm (F * G) = P.norm F * P.norm G := by
  refine ((le_norm h).mul (le_norm k)).norm_le.antisymm (NNReal.iSup_mul_iSup_le fun α β => ?_)
  by_cases a : F.coeff α = 0; · simp [a]
  by_cases b : G.coeff β = 0; · simp [b]
  have lim (c x : ℝ) : Tendsto (fun t => c * Real.exp (-(t * x))) (𝓝[>] 0) (𝓝 c) :=
    (Continuous.tendsto' (by fun_prop) 0 c (by simp)).mono_left nhdsWithin_le_nhds
  refine NNReal.coe_le_coe.1 <| le_of_tendsto_of_tendsto ((lim (P.v (F.coeff α)) α).mul (lim (P.v (G.coeff β)) β)) (lim _ (F.order + G.order))
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
  let u (F : Ser) (α : ℚ) : ℝ := P.v (F.coeff α) * Real.exp (-(t * α))
  have e (α β) : u F α * u G β = P.v (F.coeff α * G.coeff β) * Real.exp (-(t * (α + β : ℚ))) := by
    simp only [u, map_mul, Rat.cast_add, mul_add, neg_add, Real.exp_add, NNReal.coe_mul]; ring
  obtain ⟨γ, a, pa, ma⟩ := exists_first (le_norm h) a ht (u := u F) fun _ => rfl
  obtain ⟨δ, b, pb, mb⟩ := exists_first (le_norm k) b ht (u := u G) fun _ => rfl
  have : P.v ((F * G).coeff (γ + δ)) = P.v (F.coeff γ * G.coeff δ) := by
    rw [coeff_mul]
    refine P.v.map_sum_eq_of_lt (j := (γ, δ)) (Finset.mem_antidiagonal.2 ⟨a, b, rfl⟩) fun x hx => ?_
    replace hx := (mem_sdiff.1 hx).imp Finset.mem_antidiagonal.1 notMem_singleton.1
    have : u F x.1 * u G x.2 < u F γ * u G δ := by
      obtain l | l : x.1 < γ ∨ x.2 < δ := by grind
      · exact mul_lt_mul ((ma _).2 l) (mb _).1 (mul_pos (P.v.pos_iff.2 hx.1.2.1) (Real.exp_pos _)) pa.le
      · exact mul_lt_mul' (ma _).1 ((mb _).2 l) (by positivity) pa
    rw [e, e, hx.1.2.2] at this
    exact NNReal.coe_lt_coe.1 (lt_of_mul_lt_mul_right this (Real.exp_pos _).le)
  refine (mul_le_mul (ma α).1 (mb β).1 (by positivity) pa.le).trans ?_
  rw [e, ← this, Rat.cast_add]
  beta_reduce
  gcongr
  exacts [(le_norm (mul_mem h k)).le _, order_le_of_coeff_ne_zero a, order_le_of_coeff_ne_zero b]

theorem norm_C : P.norm (C c) = P.v c := (P.le_C c).norm_le.antisymm (by simpa using (le_norm (P.C_mem c)).le 0)

variable (P) in
def val : Valuation P.bdd ℝ≥0 where
  toFun F := P.norm F
  map_zero' := by simp [norm]
  map_one' := by simpa using norm_C (P := P) (c := 1)
  map_mul' F G := norm_mul F.2 G.2
  map_add_le_max' F G := (((le_norm F.2).mono le_sup_left).add ((le_norm G.2).mono le_sup_right)).norm_le

theorem attained_of_mul (h : F ∈ P.bdd) (k : G ∈ P.bdd) (n : F * G ≠ 0) (e : P.GaussNormLe₂ (P.v ((F * G).coeff α)) (F * G)) :
    ∃ β, P.GaussNormLe₂ (P.v (F.coeff β)) F := by
  by_contra! w
  refine e.norm_le.not_gt ?_
  rw [coeff_mul]
  refine P.v.map_sum_lt (norm_pos (mul_mem h k) n).ne' fun x _ => ?_
  rw [map_mul, norm_mul h k]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_of_not_ge fun l => w _ ((le_norm h).mono l)) ((le_norm k).le _) zero_le
    (norm_pos k (right_ne_zero_of_mul n))

theorem le_of_pow {B : Ser} {a b : ℂ} {m : ℕ} (g : F ∈ grid P.h) (hF : Lead F α a) (hB : Lead B β b) (ha : P.v a = 1) (hb : P.v b = 1)
    (hm : P.v m = 1) (h : P.GaussNormLe₂ 1 B) (k : P.GaussNormLe₂ 1 (B * F ^ m)) : P.GaussNormLe₂ 1 F := by
  have e : P.v (b * (m * a ^ (m - 1))) = 1 := by simp [*]
  exact ⟨g, mem_within_of_pow (S := P.v.integer) hF hB ha.le
    ⟨_, show P.v _ ≤ 1 by rw [map_inv₀, e, inv_one], mul_inv_cancel₀ (P.v.ne_zero_iff.1 (e ▸ one_ne_zero))⟩ h.le k.le⟩

theorem _root_.QuaternionForms.Modular.Lead.inv (l : Lead F α c) (n : c ≠ 0) : Lead F⁻¹ (-α) c⁻¹ := by
  have := l.mul (lead_order F⁻¹)
  rw [mul_inv_cancel₀ (l.ne_zero n)] at this
  obtain ⟨a, b⟩ := this.unique (lead_single 0 1) (by simpa [n] using l.ne_zero n) one_ne_zero
  rw [neg_eq_of_add_eq_zero_right a, inv_eq_of_mul_eq_one_right b]
  exact lead_order _

theorem GaussNormLe₂.inv (h : P.GaussNormLe₂ 1 F) (l : Lead F α c) (u : P.v c = 1) : P.GaussNormLe₂ 1 F⁻¹ :=
  have n : c ≠ 0 := P.v.ne_zero_iff.1 (u ▸ one_ne_zero)
  le_of_pow (m := 1) (inv_mem h.mem) (l.inv n) l (by simp [u]) u (by simp) h (by simpa [l.ne_zero n] using P.le_one)

theorem val_exponent (g : F ∈ grid P.h) (n : F.coeff α ≠ 0) : P.v α ≤ 1 := by
  obtain ⟨n, e⟩ := mem_grid.1 g α n
  have e : (α : ℂ) * P.h = n := mod_cast e
  simpa [← e, P.unit] using val_int P.v n

theorem GaussNormLe₂.tw (h : P.GaussNormLe₂ r F) {φ : ℚ → ℂ} (k : ∀ α, F.coeff α ≠ 0 → P.v (φ α) ≤ 1) : P.GaussNormLe₂ r (tw φ F) := ⟨tw_mem_grid h.mem _, fun α => by
  by_cases e : F.coeff α = 0; · simp [e]
  rw [coeff_tw, map_mul]; exact mul_le_of_le_one_of_le (k α e) (h.le α)⟩

theorem GaussNormLe₂.der (h : P.GaussNormLe₂ r F) : P.GaussNormLe₂ r (der F) := h.tw fun _ => val_exponent h.mem

end Place
end QuaternionForms.Modular
