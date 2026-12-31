import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.Foundations.RiemannRoch.Stage.LargeNumbers

noncomputable section
namespace Maass.Descent.Systems
open GaussianFoundations Lin.Sub Finset Filter Topology Equiv

section
variable {L : Lin} [Tensor L] {S U : Set Site} {g : ℕ → Perm Site} {d : Finset ℕ} {V C D V' W E F W' : L.Sub Unit}

theorem corank_pos (h : V ≠ ⊤) : 0 < 1 - rk V := by simpa using rk_strictMono h.lt_top

def power (g : ℕ → Perm Site) (d : Finset ℕ) (V : L.Sub Unit) : L.Sub Unit := d.sup fun j => perm (g j) V

def source (g : ℕ → Perm Site) (d : Finset ℕ) (C : L.Sub Unit) : L.Sub Unit := d.inf fun j => perm (g j) C

theorem on_power (o : On S V) (h : ∀ j ∈ d, g j '' S ⊆ U) : On U (power g d V) := Class.finsetSup _ fun j m => On.mono (On.image o _) (h j m)
theorem on_source (o : On S C) (h : ∀ j ∈ d, g j '' S ⊆ U) : On U (source g d C) := Class.finsetInf _ fun j m => On.mono (On.image o _) (h j m)
theorem power_insert (i) : power g (insert i d) V = perm (g i) V ⊔ power g d V := sup_insert
theorem source_insert (i) : source g (insert i d) C = perm (g i) C ⊓ source g d C := inf_insert

theorem copies_off (c : Copies ∅ S g) {i} (n : i ∉ d) : ∀ j ∈ d, g j '' S ⊆ (g i '' S)ᶜ :=
  fun _ m => (c.pairwise (ne_of_mem_of_not_mem m n)).subset_compl_right

theorem corank_sup (i : Indep V W) : 1 - rk (V ⊔ W) = (1 - rk V) * (1 - rk W) := by simp [i.rk_sup]

theorem corank_power (c : Copies ∅ S g) (o : On S V) : 1 - rk (power g d V) = (1 - rk V) ^ #d := by
  simp [power, rk_finsetSup_indep ((c.indep o o).set_pairwise _)]

theorem sup_inf_le (v : On U V) (c : On U C) (w : On Uᶜ W) (e : On Uᶜ E) : (V ⊔ W) ⊓ (C ⊓ E) ≤ V ⊓ C ⊔ W ⊓ E := by
  have k {X Y Q : L.Sub Unit} (i : Indep X Q) (j : Indep Y Q) : X ⊓ Y ⊔ Q = (X ⊔ Q) ⊓ (Y ⊔ Q) := by simpa using inf_sup_pow i j
  rw [sup_comm (V ⊓ C), k (by indep) (by indep), sup_comm W, k (by indep) (by indep), ← inf_assoc]
  gcongr <;> exact le_sup_left

structure Subsystem (V C D V' : L.Sub Unit) : Prop where
  inf_le : V ⊓ C ≤ V'
  le : D ≤ V'
  disjoint : D ⊓ C ≤ ⊥
  corank : 1 - rk D = rk C
  rk_eq : rk V' = rk V

namespace Subsystem

theorem refl (V : L.Sub Unit) : Subsystem V ⊤ ⊥ V := by constructor <;> simp

theorem copy (h : Subsystem V C D V') (g) : Subsystem (perm g V) (perm g C) (perm g D) (perm g V') :=
  ⟨by simpa using (perm g).mono h.inf_le, by simpa using h.le, by simpa using (perm g).mono h.disjoint, by simpa using h.corank,
    by simpa using h.rk_eq⟩

theorem mul (h : Subsystem V C D V') (k : Subsystem W E F W') (o : On U V ∧ On U C ∧ On U D ∧ On U V')
    (o' : On Uᶜ W ∧ On Uᶜ E ∧ On Uᶜ F ∧ On Uᶜ W') : Subsystem (V ⊔ W) (C ⊓ E) (D ⊔ F) (V' ⊔ W') := by
  obtain ⟨v, c, d, v'⟩ := o; obtain ⟨w, e, f, w'⟩ := o'
  refine ⟨(sup_inf_le v c w e).trans (sup_le_sup h.inf_le k.inf_le), sup_le_sup h.le k.le,
    (sup_inf_le d c f e).trans (sup_le h.disjoint k.disjoint), ?_, ?_⟩
  · rw [corank_sup ⟨U, d, f⟩, Indep.rk_inf ⟨U, c, e⟩, h.corank, k.corank]
  · rw [Indep.rk_sup ⟨U, v', w'⟩, Indep.rk_sup ⟨U, v, w⟩, h.rk_eq, k.rk_eq]

theorem pow (h : Subsystem V C D V') (c : Copies ∅ S g) (o : On S V ∧ On S C ∧ On S D ∧ On S V') (d) :
    Subsystem (power g d V) (source g d C) (power g d D) (power g d V') := by
  induction d using Finset.induction with
  | empty => exact refl ⊥
  | insert i d n ih =>
    have s := copies_off c n
    simp only [power_insert, source_insert]
    exact (h.copy _).mul (U := g i '' S) ih (by simpa using o) ⟨on_power o.1 s, on_source o.2.1 s, on_power o.2.2.1 s, on_power o.2.2.2 s⟩

end Subsystem
end

variable {Ω : Lin} [World Ω] {S : Set Site} {g : ℕ → Perm Site} {d : Finset ℕ} {E : Ω.Sub Unit}

theorem degree_nonneg (b : Bdl E) : 0 ≤ degree E := div_nonneg (ht_nonneg b) (sub_nonneg.2 (rk_le_one _))
theorem degree_perm (b : Bdl E) (g) : degree (perm g E) = degree E := by simp [degree, ht_perm g b]
theorem ht_eq_degree (n : E ≠ ⊤) : ht E = degree E * (1 - rk E) := (div_mul_cancel₀ _ (corank_pos n).ne').symm

theorem ht_power (c : Copies ∅ S g) (o : On S E) (b : Bdl E) (n : E ≠ ⊤) : ht (power g d E) = #d * degree E * (1 - rk E) ^ #d := by
  rw [power, ht_finsetSup_copies (by simp [b]) ((c.indep o o).set_pairwise _) (r := rk E) (by simp) fun _ _ => ht_perm _ b, ht_eq_degree n]
  cases #d <;> simp; ring

theorem exists_h0_le (b : Bdl E) (n : E ≠ ⊤) {m : ℝ} (l : m < degree E) :
    ∃ a : ℝ, ∀ {S g d t} {X : Ω.Sub Unit}, Copies ∅ S g → On S E → Bdl X → X ≠ ⊤ → Indep X (power g d E) → #d * m ≤ t →
      h0 (X ⊔ power g d E) ⊤ (-t) ≤ (degree X + a + #d * (degree E - m)) * (1 - rk (X ⊔ power g d E)) := by
  have : Tendsto (fun β : ℝ => m / (1 - β)) (𝓝 0) (𝓝 (m / (1 - 0))) := ContinuousAt.tendsto (by fun_prop (disch := simp))
  obtain ⟨β, β0, lt, β1⟩ := ((this.eventually_lt_const (u := degree E) (by simpa)).and (eventually_lt_nhds one_pos)).exists_gt
  obtain ⟨τ, small, τ0⟩ := ((((tendsto_h0 (isSubbundlePair_top b)).comp tendsto_neg_atTop_atBot).eventually_le_const
    (mul_pos (sub_pos.2 lt) (corank_pos n))).and (eventually_gt_atTop 0)).exists
  refine ⟨τ / β, fun {S g d t X} c o x x' i le => ?_⟩
  have low := RiemannRochFamily.h1_power_le (m := m / (1 - β)) b (c.indep o o) d τ0 β0 β1.le fun Y y l => by
    have := le_h0 (isSubbundlePair_top b) y l le_top (-τ)
    rw [ht_eq_degree n] at this; simp only [Function.comp] at small; linarith
  rw [mul_assoc, mul_div_cancel₀ _ (sub_pos.2 β1).ne', ← power] at low
  have p : Bdl (power g d E) := Class.finsetSup _ (by simp [b])
  have euler := h0_sub_h1 (power g d E) ⊤ (-(#d * m))
  have add := (adds_quot_quot x p i).h0_le_add 0 (-t)
  simp only [neg_zero, h0_top x le_rfl, zero_add, zero_mul, add_zero, rk_top, Nat.card_unique, Nat.cast_one, corank_power c o, ht_top,
    ht_power c o b n, ht_eq_degree x', corank_sup i] at add euler ⊢
  have k : h0 (power g d E) ⊤ (-t) ≤ (τ / β + #d * (degree E - m)) * (1 - rk E) ^ #d := by linarith [h0_mono (isSubbundlePair_top p) (neg_le_neg le)]
  linarith [mul_le_mul_of_nonneg_left k (corank_pos x').le]

end Maass.Descent.Systems
