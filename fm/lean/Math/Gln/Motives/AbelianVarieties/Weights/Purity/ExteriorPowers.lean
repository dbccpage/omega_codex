import Gln.Motives.AbelianVarieties.Weights.Purity.EigenvalueMultisets

noncomputable section
set_option linter.unusedSectionVars false
namespace Weights.Purity

variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] {m m' a : G → Multiset k} {b c : ℤ}

open Polynomial in
theorem esymm_add (s t : Multiset k) (n : ℕ) :
    (s + t).esymm n = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, s.esymm i.1 * t.esymm i.2 := by
  have (s : Multiset k) (n : ℕ) : s.esymm n = ((s.map fun a => 1 + C a * X).prod).coeff n := by
    induction s using Multiset.induction generalizing n with
    | empty => cases n <;> simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
    | cons a s ih =>
      cases n <;> simp [add_mul, mul_assoc, ← ih, Multiset.esymm, Multiset.sum_map_mul_left]
  simp only [this, Multiset.map_add, Multiset.prod_add, coeff_mul]

variable (k G) in
structure Gauge where
  Le : ℤ → G → k → Prop
  one (σ) : Le 0 σ 1
  mul {a b σ x y} : Le a σ x → Le b σ y → Le (a + b) σ (x * y)
  mono {a b σ x} : Le a σ x → a ≤ b → Le b σ x

namespace Gauge
variable (H : Gauge k G)

def Bd (b : ℤ) (m : G → Multiset k) : Prop := ∀ σ, ∀ z ∈ m σ, H.Le b σ z

def Pure (w : ℤ) (σ : G) (z : k) : Prop := z ≠ 0 ∧ H.Le w σ z ∧ H.Le (-w) σ z⁻¹

def Low (b : ℤ) (f : G → k) : Prop := ∀ X, IsSpec X → H.Bd (-b) X → Misses (f * tr X)

def HasTop (m : G → Multiset k) : Prop := ∃ w, H.Bd w m ∧ ¬ H.Low w (tr m)

theorem prod {σ : G} {s : Multiset k} (h : ∀ z ∈ s, H.Le b σ z) : H.Le (s.card * b) σ s.prod := by
  induction s using Multiset.induction with
  | empty => simpa using H.one σ
  | cons x s ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.prod_cons, Multiset.card_cons]
    exact H.mono (H.mul h.1 (ih h.2)) (by push_cast; linarith)

variable {H}

theorem Bd.tensor (h : H.Bd b m) (h' : H.Bd c m') : H.Bd (b + c) (tensor m m') := fun σ =>
  Multiset.forall_mem_map_iff.2 fun _ hx => H.mul (h σ _ (Multiset.mem_product.1 hx).1) (h' σ _ (Multiset.mem_product.1 hx).2)

theorem Bd.wedge (h : H.Bd b m) (n : ℕ) : H.Bd (n * b) (wedge n m) := fun σ =>
  Multiset.forall_mem_map_iff.2 fun t ht => by
    obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 ht
    exact H.prod fun z hz => h σ z (Multiset.mem_of_le le hz)

theorem Bd.mono (h : H.Bd b m) (le : b ≤ c) : H.Bd c m := fun σ z hz => H.mono (h σ z hz) le

theorem bd_add : H.Bd b (m + m') ↔ H.Bd b m ∧ H.Bd b m' := by simp [Bd, or_imp, forall_and]

theorem Bd.prod_inv (h : H.Bd b (dual m)) {σ t} (ht : t ≤ m σ) : H.Le (t.card * b) σ t.prod⁻¹ := by
  simpa [Multiset.prod_map_inv'] using
    H.prod (s := t.map (·⁻¹)) fun z hz => h σ z (Multiset.mem_of_le (Multiset.map_le_map ht) hz)

theorem Low.mono {f : G → k} (h : H.Low b f) (le : b ≤ c) : H.Low c f :=
  fun X sX hX => h X sX (hX.mono (neg_le_neg le))

theorem Low.mul {f : G → k} (h : H.Low b f) (hm : IsSpec m) (bd : H.Bd c m) : H.Low (b + c) (f * tr m) :=
  fun X sX hX => by simpa [mul_assoc] using h _ (hm.tensor sX) ((bd.tensor hX).mono (by omega))

theorem Low.wedge (h : H.Low b (tr m)) (hm : IsSpec m) (bd : H.Bd b m) (n : ℕ) :
    H.Low (b + n * b) (tr (wedge (n + 1) m)) := fun X sX hX => by
  obtain ⟨m', sm', e⟩ := hm.wedge_succ n
  have := h.mul (hm.wedge n) (bd.wedge n) X sX hX
  rw [← tr_tensor (m := m), e, tr_add, add_mul, ← tr_tensor, ← tr_tensor] at this
  simpa using this.of_add ((hm.wedge _).tensor sX) (sm'.tensor sX)

theorem step {d : ℕ} {s b₀ : ℤ} {l : Multiset (G → Multiset k)} (hm : IsSpec m) (hd : ∀ σ, (m σ).card = d)
    (hs : ∀ σ, H.Le s σ (m σ).prod ∧ H.Le (-s) σ (m σ).prod⁻¹) (up : H.Bd (-b₀) (dual m))
    (hl : ∀ a ∈ l, IsIrr a) (down : H.Bd b₀ l.sum) (top : H.HasTop (wedge (d + 1) (m + l.sum))) :
    ∃ b ≤ b₀, H.Bd b l.sum ∧ ∃ a ∈ l, H.Bd (-b) (dual a) := by
  obtain ⟨w, hw, top⟩ := top
  have h1 : H.Bd (w + -s) l.sum := fun σ z hz => by
    have ne : (m σ).prod ≠ 0 := Multiset.prod_ne_zero fun h => hm.ne_zero h rfl
    have := hw σ _ (Multiset.mem_map_of_mem _ (a := m σ + {z}) (Multiset.mem_powersetCard.2
      ⟨add_le_add le_rfl (Multiset.singleton_le.2 hz), by simp [hd]⟩))
    convert H.mul this (hs σ).2 using 1
    rw [Multiset.prod_add, Multiset.prod_singleton]; field_simp
  obtain ⟨b, le, le', bd⟩ : ∃ b ≤ b₀, b ≤ w + -s ∧ H.Bd b l.sum :=
    (le_total b₀ (w + -s)).elim (fun h => ⟨_, le_rfl, h, down⟩) fun h => ⟨_, h, le_rfl, h1⟩
  refine ⟨b, le, bd, by_contra fun n => top fun X sX hX => ?_⟩
  have low : H.Low b (tr l.sum) := fun X sX hX => Misses.sum fun a ha => by_contra fun h =>
    n ⟨a, ha, fun σ => Multiset.forall_mem_map_iff.2 fun z hz => hX σ _ ((hl a ha).inv_mem sX h hz)⟩
  have bdm (i : ℕ) : H.Bd (s + (i - d) * b) (wedge i m) := fun σ => Multiset.forall_mem_map_iff.2 fun t ht => by
    obtain ⟨sub, rfl⟩ := Multiset.mem_powersetCard.1 ht
    obtain ⟨u, e⟩ := Multiset.le_iff_exists_add.1 sub
    have hu : u ≤ m σ := e ▸ Multiset.le_add_left _ _
    have ne : u.prod ≠ 0 := Multiset.prod_ne_zero fun h => hm.ne_zero (Multiset.mem_of_le hu h) rfl
    convert H.mul (hs σ).1 ((up.mono (neg_le_neg le)).prod_inv hu) using 1
    · rw [← hd σ, e, Multiset.card_add]; push_cast; ring
    · rw [e, Multiset.prod_add]; field_simp
  have e : tr (wedge (d + 1) (m + l.sum)) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal d, tr (wedge (i.2 + 1) l.sum) * tr (wedge i.1 m) := by
    ext σ
    refine (esymm_add _ _ _).trans ?_
    rw [Finset.Nat.sum_antidiagonal_succ', Multiset.esymm_of_card_lt (by simp [hd]), zero_mul, zero_add,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, Finset.sum_mul]
  refine Finset.sum_induction _ Misses (fun _ _ => Misses.add) Misses.zero fun i hi => ?_
  refine ((low.wedge (.sum fun a ha => (hl a ha).isSpec) bd i.2).mul (hm.wedge _) (bdm i.1)).mono ?_ X sX hX
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hi]; push_cast; linarith

theorem mixed (hm : IsSpec m) (top : ∀ n, 0 < n → n ≤ (m 1).card → H.HasTop (wedge n m)) (bd : H.Bd b m) :
    Mixed H.Pure m := by
  suffices key : ∀ (l : Multiset (G → Multiset k)) (m' s b), m = m' + l.sum → (∀ a ∈ l, IsIrr a) → IsSpec m' →
      (∀ σ, H.Le s σ (m' σ).prod ∧ H.Le (-s) σ (m' σ).prod⁻¹) → H.Bd (-b) (dual m') → H.Bd b l.sum →
      Mixed H.Pure l.sum by
    obtain ⟨l, rfl, hl⟩ := hm.exists_sum
    exact key l 0 0 b (by simp) hl .zero (fun σ => by simpa using H.one σ) (by simp [Bd, dual]) bd
  intro l
  induction l using Multiset.strongInductionOn with | _ l ih
  rintro m' s b₀ rfl hl hm' hs up down
  rcases l.empty_or_exists_mem with rfl | ⟨a₀, h₀⟩
  · exact .zero
  obtain ⟨d, hd⟩ := hm'.card
  obtain ⟨b, le, bd, a, ha, inv⟩ := step hm' hd hs up hl down (top _ d.succ_pos (by
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h₀
    have := Multiset.card_pos.2 ((hl a₀ h₀).ne_zero 1)
    simp only [Multiset.sum_cons, Pi.add_apply, Multiset.card_add, hd]; omega))
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have sa := (hl a ha).isSpec
  obtain ⟨e, he⟩ := sa.card
  rw [Multiset.sum_cons] at bd ⊢
  rw [bd_add] at bd
  refine .cons (ih t (Multiset.lt_cons_self _ _) (m' + a) (s + e * b) b (by simp [add_assoc])
    (Multiset.forall_mem_cons.1 hl).2 (hm'.add sa) (fun σ => ?_) ?_ bd.2) sa (w := b)
    fun σ z hz => ⟨sa.ne_zero hz, bd.1 σ z hz, inv σ _ (Multiset.mem_map_of_mem _ hz)⟩
  · rw [Pi.add_apply, Multiset.prod_add, mul_inv, ← he σ]
    exact ⟨H.mul (hs σ).1 (H.prod (bd.1 σ)), H.mono (H.mul (hs σ).2 (inv.prod_inv le_rfl)) (by linarith)⟩
  · rw [dual_add, bd_add]
    exact ⟨up.mono (neg_le_neg le), inv⟩

end Gauge
end Weights.Purity
