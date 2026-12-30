import Mathlib
section

noncomputable section
namespace DeRhamReciprocity.F.FreeRightAction
open Classical

variable {Γ X : Type*} [Group Γ]

structure IsFreeRightAction (act : X → Γ → X) : Prop where
  one : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g * h) = act (act x g) h
  free : ∀ x g h, act x g = act x h → g = h

def Rel (act : X → Γ → X) (W : Subgroup Γ) (x y : X) : Prop := ∃ w ∈ W, y = act x w

def rp (act : X → Γ → X) (W : Subgroup Γ) (x : X) : X := @Classical.epsilon X ⟨x⟩ fun y => Rel act W y x

section
variable {act : X → Γ → X} (ha : IsFreeRightAction act) (W : Subgroup Γ)
include ha

theorem rel_refl (x : X) : Rel act W x x := ⟨1, W.one_mem, (ha.one x).symm⟩

theorem rel_symm {x y : X} (h : Rel act W x y) : Rel act W y x := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w⁻¹, W.inv_mem hw, by rw [← ha.mul, mul_inv_cancel, ha.one]⟩

theorem rel_trans {x y z : X} (h : Rel act W x y) (h' : Rel act W y z) : Rel act W x z := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w * w', W.mul_mem hw hw', by rw [ha.mul]⟩

theorem rel_rp_self (x : X) : Rel act W (rp act W x) x :=
  @Classical.epsilon_spec X (fun y => Rel act W y x) ⟨x, rel_refl ha W x⟩

theorem rp_eq_of_rel {x y : X} (h : Rel act W x y) : rp act W y = rp act W x := by
  unfold rp
  have e : (fun z => Rel act W z y) = (fun z => Rel act W z x) := by
    funext z
    exact propext ⟨fun hz => rel_trans ha W hz (rel_symm ha W h), fun hz => rel_trans ha W hz h⟩
  rw [e]

theorem ex_wf (x : X) : ∃ w ∈ W, x = act (rp act W x) w := rel_rp_self ha W x

end

def wf (act : X → Γ → X) (W : Subgroup Γ) (x : X) : Γ :=
  if h : ∃ w ∈ W, x = act (rp act W x) w then h.choose else 1

section
variable {act : X → Γ → X} (ha : IsFreeRightAction act) (W : Subgroup Γ)
include ha

theorem wf_mem (x : X) : wf act W x ∈ W := by
  have h := ex_wf ha W x
  unfold wf; rw [dif_pos h]; exact h.choose_spec.1

theorem wf_spec (x : X) : x = act (rp act W x) (wf act W x) := by
  have h := ex_wf ha W x
  unfold wf; rw [dif_pos h]; exact h.choose_spec.2

theorem rp_act_of_mem (x : X) {g : Γ} (hg : g ∈ W) : rp act W (act x g) = rp act W x :=
  rp_eq_of_rel ha W ⟨g, hg, rfl⟩

theorem wf_act (x : X) {g : Γ} (hg : g ∈ W) : wf act W (act x g) = wf act W x * g := by
  apply ha.free (rp act W x)
  rw [ha.mul, ← wf_spec ha W x, ← rp_act_of_mem ha W x hg, ← wf_spec ha W]

end

end DeRhamReciprocity.F.FreeRightAction
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.CosetEnumeration
open Classical DeRhamReciprocity.F.FreeRightAction

variable {Γ : Type*} [Group Γ]

structure Dat {m : ℕ} (W HL H : Subgroup Γ) (c : Γ) (σ : Fin m → Γ) : Prop where
  hle : H ≤ HL
  lw : HL ≤ W
  cw : c ∈ W
  cn : c ∉ HL
  cc : c * c = 1
  nHL : ∀ h ∈ HL, c * h * c ∈ HL
  nH : ∀ h ∈ H, c * h * c ∈ H
  two : ∀ g ∈ W, g ∉ HL → c * g ∈ HL
  mem : ∀ i, σ i ∈ HL
  uniq : ∀ g ∈ HL, ∃! i, (σ i)⁻¹ * g ∈ H

def ix {m : ℕ} [NeZero m] (H : Subgroup Γ) (σ : Fin m → Γ) (g : Γ) : Fin m :=
  if h : ∃ i, (σ i)⁻¹ * g ∈ H then h.choose else 0

section
variable {m : ℕ} [NeZero m] {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ} (d : Dat W HL H c σ)
include d

theorem inv_ix_mul_mem {g : Γ} (hg : g ∈ HL) : (σ (ix H σ g))⁻¹ * g ∈ H := by
  have h : ∃ i, (σ i)⁻¹ * g ∈ H := (d.uniq g hg).exists
  unfold ix; rw [dif_pos h]; exact h.choose_spec

theorem ix_eq_of_inv_mul_mem {g : Γ} (hg : g ∈ HL) {i : Fin m} (hi : (σ i)⁻¹ * g ∈ H) : ix H σ g = i :=
  (d.uniq g hg).unique (inv_ix_mul_mem d hg) hi

theorem ix_mul_of_mem {g h : Γ} (hg : g ∈ HL) (hh : h ∈ H) : ix H σ (g * h) = ix H σ g := by
  apply ix_eq_of_inv_mul_mem d (HL.mul_mem hg (d.hle hh))
  rw [← mul_assoc]; exact H.mul_mem (inv_ix_mul_mem d hg) hh

theorem ix_injective₂ (u : Fin m → Γ) (hu : ∀ i, u i ∈ HL) (hH : ∀ i j, (u i)⁻¹ * u j ∈ H → i = j) :
    Function.Injective fun i => ix H σ (u i) := by
  intro i j hij
  apply hH
  have h1 := inv_ix_mul_mem d (hu i)
  have h2 := inv_ix_mul_mem d (hu j)
  simp only at hij
  rw [hij] at h1
  have := H.mul_mem (H.inv_mem h1) h2
  simpa [mul_assoc] using this

theorem sig_inj {i j : Fin m} (h : (σ i)⁻¹ * σ j ∈ H) : i = j := by
  have h1 : (σ j)⁻¹ * σ j ∈ H := by simp
  exact ((d.uniq (σ j) (d.mem j)).unique h h1)

theorem involution_inv_eq_self : c⁻¹ = c := by
  have := d.cc; exact inv_eq_of_mul_eq_one_left this

end

theorem univ_map_inj {m : ℕ} (e : Fin m → Fin m) (he : Function.Injective e) :
    (Finset.univ : Finset (Fin m)).val.map e = Finset.univ.val := by
  have : Finset.univ.map ⟨e, he⟩ = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  have h := congrArg Finset.val this
  rw [Finset.map_val] at h
  exact h

theorem enum {m : ℕ} (s : Multiset ℤ) (hs : Multiset.card s = m) :
    ∃ v : Fin m → ℤ, (Finset.univ : Finset (Fin m)).val.map v = s := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = m at hs
  subst hs
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

end DeRhamReciprocity.F.CosetEnumeration
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.FibreFunction
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration

variable {Γ X : Type*} [Group Γ]

def phi {m : ℕ} [NeZero m] (act : X → Γ → X) (W HL H : Subgroup Γ) (c : Γ) (σ : Fin m → Γ) (v : X → Fin m → ℤ)
    (f : ℤ) (x : X) : ℤ :=
  if wf act W x ∈ HL then v (rp act W x) (ix H σ (wf act W x))
  else f - v (rp act W x) (ix H σ (wf act W x * c))

section
variable {m : ℕ} [NeZero m] {act : X → Γ → X} {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ}

theorem mul_mem_of_mem_of_notMem (d : Dat W HL H c σ) {w : Γ} (hw : w ∈ W) (hn : w ∉ HL) : w * c ∈ HL := by
  have h := d.nHL (c * w) (d.two w hw hn)
  have e : c * (c * w) * c = w * c := by rw [← mul_assoc, d.cc, one_mul]
  rwa [e] at h

theorem phi_H (ha : IsFreeRightAction act) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X) {h : Γ}
    (hh : h ∈ H) : phi act W HL H c σ v f (act x h) = phi act W HL H c σ v f x := by
  have hw : h ∈ W := d.lw (d.hle hh)
  unfold phi
  rw [rp_act_of_mem ha W x hw, wf_act ha W x hw]
  by_cases hx : wf act W x ∈ HL
  · rw [if_pos (HL.mul_mem hx (d.hle hh)), if_pos hx, ix_mul_of_mem d hx hh]
  · have hn : wf act W x * h ∉ HL := fun h' => hx (by
      have := HL.mul_mem h' (HL.inv_mem (d.hle hh)); simpa using this)
    rw [if_neg hn, if_neg hx]
    have e : wf act W x * h * c = wf act W x * c * (c * h * c) := by
      simp only [mul_assoc]; rw [← mul_assoc c c, d.cc, one_mul]
    rw [e, ix_mul_of_mem d (mul_mem_of_mem_of_notMem d (wf_mem ha W x) hx) (d.nH h hh)]

theorem phi_c (ha : IsFreeRightAction act) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X) :
    phi act W HL H c σ v f (act x c) = f - phi act W HL H c σ v f x := by
  unfold phi
  rw [rp_act_of_mem ha W x d.cw, wf_act ha W x d.cw]
  by_cases hx : wf act W x ∈ HL
  · have hn : wf act W x * c ∉ HL := fun h' => d.cn (by
      have := HL.mul_mem (HL.inv_mem hx) h'; simpa using this)
    rw [if_neg hn, if_pos hx, mul_assoc, d.cc, mul_one]
  · rw [if_pos (mul_mem_of_mem_of_notMem d (wf_mem ha W x) hx), if_neg hx]
    ring

end

section
variable {m : ℕ} [NeZero m] {act : X → Γ → X} {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ}

theorem cXc (d : Dat W HL H c σ) (y : Γ) : c * (c * y * c) * c = y := by
  simp only [mul_assoc]; rw [d.cc, mul_one, ← mul_assoc c c, d.cc, one_mul]

theorem phi_fib (ha : IsFreeRightAction act) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X) :
    (Finset.univ : Finset (Fin m)).val.map (fun i => phi act W HL H c σ v f (act x (σ i))) =
      if wf act W x ∈ HL then Finset.univ.val.map (v (rp act W x))
      else (Finset.univ.val.map (v (rp act W x))).map (f - ·) := by
  have hs : ∀ i, σ i ∈ W := fun i => d.lw (d.mem i)
  by_cases hx : wf act W x ∈ HL
  · rw [if_pos hx]
    have e : (fun i => phi act W HL H c σ v f (act x (σ i))) =
        v (rp act W x) ∘ (fun i => ix H σ (wf act W x * σ i)) := by
      funext i; unfold phi
      rw [rp_act_of_mem ha W x (hs i), wf_act ha W x (hs i), if_pos (HL.mul_mem hx (d.mem i))]; rfl
    rw [e, ← Multiset.map_map, univ_map_inj _ (ix_injective₂ d _ (fun i => HL.mul_mem hx (d.mem i)) ?_)]
    intro i j hij; apply sig_inj d
    have e2 : (wf act W x * σ i)⁻¹ * (wf act W x * σ j) = (σ i)⁻¹ * σ j := by group
    rwa [e2] at hij
  · rw [if_neg hx]
    have hn : ∀ i, wf act W x * σ i ∉ HL := fun i h => hx (by
      have := HL.mul_mem h (HL.inv_mem (d.mem i)); simpa using this)
    have e : (fun i => phi act W HL H c σ v f (act x (σ i))) =
        (fun y => f - y) ∘ v (rp act W x) ∘ (fun i => ix H σ (wf act W x * σ i * c)) := by
      funext i; unfold phi
      rw [rp_act_of_mem ha W x (hs i), wf_act ha W x (hs i), if_neg (hn i)]; rfl
    have hu : ∀ i, wf act W x * σ i * c ∈ HL := by
      intro i
      have h1 := HL.mul_mem (mul_mem_of_mem_of_notMem d (wf_mem ha W x) hx) (d.nHL _ (d.mem i))
      have e2 : wf act W x * c * (c * σ i * c) = wf act W x * σ i * c := by
        simp only [mul_assoc]; rw [← mul_assoc c c, d.cc, one_mul]
      rwa [e2] at h1
    rw [e, ← Multiset.map_map, ← Multiset.map_map, univ_map_inj _ (ix_injective₂ d _ hu ?_)]
    intro i j hij; apply sig_inj d
    have e3 : (wf act W x * σ i * c)⁻¹ * (wf act W x * σ j * c) = c⁻¹ * ((σ i)⁻¹ * σ j) * c := by group
    rw [e3, involution_inv_eq_self d] at hij
    have := d.nH _ hij
    rwa [cXc d] at this

theorem gl (ha : IsFreeRightAction act) (d : Dat W HL H c σ) (tgt : X → Multiset ℤ) (ht : ∀ x, Multiset.card (tgt x) = m)
    (f : ℤ) : ∃ Φ : X → ℤ, (∀ x, ∀ h ∈ H, Φ (act x h) = Φ x) ∧ (∀ x, Φ (act x c) = f - Φ x) ∧
      ∀ x, (Finset.univ : Finset (Fin m)).val.map (fun i => Φ (act x (σ i))) =
        if wf act W x ∈ HL then tgt (rp act W x) else (tgt (rp act W x)).map (f - ·) := by
  choose v hv using fun x => enum (tgt x) (ht x)
  refine ⟨phi act W HL H c σ v f, fun x h hh => phi_H ha d v f x hh, phi_c ha d v f, fun x => ?_⟩
  rw [phi_fib ha d v f x, hv]

end

end DeRhamReciprocity.F.FibreFunction
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.DigitSumMultiset
open Classical

def sm (s t : Multiset ℤ) : Multiset ℤ := s.bind fun a => t.map (a + ·)

theorem sm_zero_left₂ (t : Multiset ℤ) : sm 0 t = 0 := by simp [sm]

theorem sm_cons_left (a : ℤ) (s t : Multiset ℤ) : sm (a ::ₘ s) t = t.map (a + ·) + sm s t := by
  simp [sm]

theorem sm_add_left₂ (s s' t : Multiset ℤ) : sm (s + s') t = sm s t + sm s' t := by simp [sm]

theorem sumset_map_add_left (k : ℤ) (s t : Multiset ℤ) : sm (s.map (k + ·)) t = (sm s t).map (k + ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [sm]
  | cons a s ih =>
    rw [Multiset.map_cons, sm_cons_left, sm_cons_left, ih, Multiset.map_add, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro x _; simp [add_assoc]

theorem multisetSumset_assoc₂ (a b c : Multiset ℤ) : sm (sm a b) c = sm a (sm b c) := by
  induction a using Multiset.induction_on with
  | empty => simp [sm]
  | cons x a ih =>
    rw [sm_cons_left, sm_add_left₂, ih, sm_cons_left, sumset_map_add_left]

theorem card_sumset₃ (s t : Multiset ℤ) : Multiset.card (sm s t) = Multiset.card s * Multiset.card t := by
  induction s using Multiset.induction_on with
  | empty => simp [sm]
  | cons a s ih => rw [sm_cons_left, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]; ring

theorem sm_map_sub (e D : ℤ) (s t : Multiset ℤ) :
    sm (s.map (e - ·)) (t.map (D - ·)) = (sm s t).map (e + D - ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [sm]
  | cons a s ih =>
    rw [Multiset.map_cons, sm_cons_left, sm_cons_left, ih, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; simp; ring

theorem mem_multisetSumset {s t : Multiset ℤ} {z : ℤ} : z ∈ sm s t ↔ ∃ a ∈ s, ∃ b ∈ t, z = a + b := by
  simp only [sm, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem nodup_sumset {s t : Multiset ℤ} (hs : s.Nodup) (ht : t.Nodup)
    (h : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, ∀ b' ∈ t, a + b = a' + b' → a = a') : (sm s t).Nodup := by
  unfold sm
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => ht.map (add_right_injective a), ?_⟩
  refine Multiset.Nodup.pairwise (fun a ha a' ha' hne => ?_) hs
  rw [Function.onFun, Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨b', hb', e⟩ := Multiset.mem_map.1 hz'
  exact hne (h a ha a' ha' b hb b' hb' e.symm)

theorem univ_equiv {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℤ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = Finset.univ.val.map f := by
  rw [← Multiset.map_map]
  congr 1
  have h := congrArg Finset.val (Finset.map_univ_equiv e)
  rwa [Finset.map_val] at h

theorem dbound (β : ℤ) (hβ : 1 < β) : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ t, 0 ≤ f t ∧ f t < β) →
    0 ≤ ∑ t, f t * β ^ (t : ℕ) ∧ ∑ t, f t * β ^ (t : ℕ) < β ^ k := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    rw [Fin.sum_univ_succ]
    obtain ⟨h1, h2⟩ := ih (fun t => f t.succ) (fun t => hf t.succ)
    have e : ∑ t : Fin k, f t.succ * β ^ (t.succ : ℕ) = β * ∑ t : Fin k, f t.succ * β ^ (t : ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; simp [pow_succ]; ring
    rw [e]
    have := hf 0
    simp only [Fin.val_zero, pow_zero, mul_one]
    constructor
    · nlinarith
    · rw [pow_succ]; nlinarith

theorem base_digits_injective (β : ℤ) (hβ : 1 < β) : ∀ (k : ℕ) (f g : Fin k → ℤ), (∀ t, 0 ≤ f t ∧ f t < β) →
    (∀ t, 0 ≤ g t ∧ g t < β) → ∑ t, f t * β ^ (t : ℕ) = ∑ t, g t * β ^ (t : ℕ) → f = g := by
  intro k
  induction k with
  | zero => intro f g _ _ _; funext t; exact t.elim0
  | succ k ih =>
    intro f g hf hg h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have e : ∀ u : Fin (k + 1) → ℤ, ∑ t : Fin k, u t.succ * β ^ (t.succ : ℕ) =
        β * ∑ t : Fin k, u t.succ * β ^ (t : ℕ) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; simp [pow_succ]; ring
    rw [e f, e g] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have h0 : f 0 = g 0 := by
      have hd : β ∣ f 0 - g 0 := ⟨∑ t : Fin k, g t.succ * β ^ (t : ℕ) - ∑ t : Fin k, f t.succ * β ^ (t : ℕ),
        by linarith [mul_sub β (∑ t : Fin k, g t.succ * β ^ (t : ℕ)) (∑ t : Fin k, f t.succ * β ^ (t : ℕ))]⟩
      have ha : |f 0 - g 0| < β := by
        rw [abs_lt]; have := hf 0; have := hg 0; constructor <;> linarith
      linarith [Int.eq_zero_of_abs_lt_dvd hd ha]
    have hr : ∑ t : Fin k, f t.succ * β ^ (t : ℕ) = ∑ t : Fin k, g t.succ * β ^ (t : ℕ) := by
      have : β * ∑ t : Fin k, f t.succ * β ^ (t : ℕ) = β * ∑ t : Fin k, g t.succ * β ^ (t : ℕ) := by linarith
      exact mul_left_cancel₀ (by linarith) this
    have := ih _ _ (fun t => hf t.succ) (fun t => hg t.succ) hr
    funext t
    refine Fin.cases h0 (fun t => ?_) t
    exact congrFun this t

end DeRhamReciprocity.F.DigitSumMultiset
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.ProductWeightShape
open Classical DeRhamReciprocity.F.DigitSumMultiset

variable (n Bd : ℕ) (q : ℤ)

def bet : ℤ := 2 * Bd + 2 * n + 3
def sT (t : Fin (n - 1)) : ℤ := bet n Bd ^ (t.val + 1)
def aT (t : Fin (n - 1)) : ℤ := (1 - sT n Bd t) / 2
def cC : ℤ := ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * aT n Bd t
def WeightedIndexSum (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) : ℤ := ∑ t, ((x t : ℕ) : ℤ) * sT n Bd t
def WeightSumMultiset₂ : Multiset ℤ := (Finset.univ : Finset (∀ t : Fin (n - 1), Fin (t.val + 1 + 1))).val.map (WeightedIndexSum n Bd)
def SetMax : ℤ := ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) * sT n Bd t
def DeltaSum : ℤ := q + 2 * cC n Bd
def DeltaDifference₂ : ℤ := bet n Bd ^ n * (if Even (DeltaSum n Bd q) then 2 else 1)
def d0 : ℤ := (DeltaSum n Bd q - DeltaDifference₂ n Bd q) / 2
def dl (b : Fin 2) : ℤ := d0 n Bd q + (b.val : ℤ) * DeltaDifference₂ n Bd q
def OffsetPairMultiset : Multiset ℤ := (Finset.univ : Finset (Fin 2)).val.map (dl n Bd q)

theorem odd_bet : Odd (bet n Bd) := ⟨Bd + n + 1, by unfold bet; ring⟩

theorem one_lt_bet : 1 < bet n Bd := by unfold bet; omega

theorem two_aT (t : Fin (n - 1)) : 2 * aT n Bd t = 1 - sT n Bd t := by
  unfold aT
  have ho : Odd (sT n Bd t) := (odd_bet n Bd).pow
  obtain ⟨k, hk⟩ := ho
  rw [hk]; omega

theorem oddBase_pow_le_deltaDifference : bet n Bd ^ n ≤ DeltaDifference₂ n Bd q := by
  unfold DeltaDifference₂
  have : 0 < bet n Bd ^ n := pow_pos (by linarith [one_lt_bet n Bd]) n
  split_ifs <;> linarith

theorem two_d0 : 2 * d0 n Bd q = DeltaSum n Bd q - DeltaDifference₂ n Bd q := by
  unfold d0
  have ho : Odd (bet n Bd ^ n) := (odd_bet n Bd).pow
  obtain ⟨k, hk⟩ := ho
  unfold DeltaDifference₂; rw [hk]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h; rw [hj]; omega
  · rw [Int.not_even_iff_odd] at h; obtain ⟨j, hj⟩ := h; rw [hj]; omega

theorem Dm_map_sub_eq_self : (OffsetPairMultiset n Bd q).map (DeltaSum n Bd q - ·) = OffsetPairMultiset n Bd q := by
  unfold OffsetPairMultiset
  rw [Multiset.map_map]
  have e : (fun y => DeltaSum n Bd q - y) ∘ dl n Bd q = dl n Bd q ∘ (Fin.revPerm : Equiv.Perm (Fin 2)) := by
    funext b
    have := two_d0 n Bd q
    fin_cases b <;> simp [dl, Fin.revPerm] <;> linarith
  rw [e, univ_equiv]

theorem rev_val (t : Fin (n - 1)) (i : Fin (t.val + 1 + 1)) :
    ((Fin.rev i : ℕ) : ℤ) = ((t.val + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ) := by
  have h := Fin.val_rev i; have := i.isLt; push_cast; omega

theorem Sm_map_setMax_sub_eq_self : (WeightSumMultiset₂ n Bd).map (SetMax n Bd - ·) = WeightSumMultiset₂ n Bd := by
  unfold WeightSumMultiset₂
  rw [Multiset.map_map]
  let e : (∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) ≃ (∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) :=
    Equiv.piCongrRight fun t => Fin.revPerm
  have h : (fun y => SetMax n Bd - y) ∘ WeightedIndexSum n Bd = WeightedIndexSum n Bd ∘ e := by
    funext x
    simp only [Function.comp, WeightedIndexSum, SetMax, e, Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [rev_val]; ring
  rw [h, univ_equiv]

theorem prod_two : ∀ k : ℕ, ∏ t : Fin k, (t.val + 1 + 1) = Nat.factorial (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ (k + 1)]; ring

theorem card_Sm_eq_factorial (hn : 1 ≤ n) : Multiset.card (WeightSumMultiset₂ n Bd) = Nat.factorial n := by
  unfold WeightSumMultiset₂
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_two]; congr 1; omega

theorem card_Dm_eq_two : Multiset.card (OffsetPairMultiset n Bd q) = 2 := by simp [OffsetPairMultiset]

theorem symmetricProduct_weight_shape (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) :
    ∑ t : Fin (n - 1), ((((t.val + 1 : ℕ) : ℤ) - ((x t : ℕ) : ℤ)) * aT n Bd t + ((x t : ℕ) : ℤ) * (1 - aT n Bd t)) =
      cC n Bd + WeightedIndexSum n Bd x := by
  unfold cC WeightedIndexSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  have := two_aT n Bd t
  have e : sT n Bd t = 1 - 2 * aT n Bd t := by linarith
  rw [e]; ring

theorem setMax_eq : SetMax n Bd = ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ) - 2 * cC n Bd := by
  unfold SetMax cC
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  have := two_aT n Bd t
  have e : sT n Bd t = 1 - 2 * aT n Bd t := by linarith
  rw [e]; ring

end DeRhamReciprocity.F.ProductWeightShape
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.DigitSumNodup
open Classical DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape

variable (n Bd : ℕ) (q : ℤ)

def dg (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) (t : Fin (n - 1)) : ℤ := ((x t : ℕ) : ℤ)

theorem dg_nonneg_and_lt_bet (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) (t : Fin (n - 1)) : 0 ≤ dg n x t ∧ dg n x t < bet n Bd := by
  unfold dg bet; have := (x t).isLt; have := t.isLt; omega

theorem SS_eq_mul_sum (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) :
    WeightedIndexSum n Bd x = bet n Bd * ∑ t, dg n x t * bet n Bd ^ (t : ℕ) := by
  unfold WeightedIndexSum sT dg; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring

theorem SS_nonneg_and_lt_pow (hn : 1 ≤ n) (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) :
    0 ≤ WeightedIndexSum n Bd x ∧ WeightedIndexSum n Bd x < bet n Bd ^ n := by
  obtain ⟨h1, h2⟩ := dbound (bet n Bd) (one_lt_bet n Bd) (n - 1) (dg n x) (dg_nonneg_and_lt_bet n Bd x)
  have hb := one_lt_bet n Bd
  rw [SS_eq_mul_sum]
  have e : bet n Bd ^ n = bet n Bd * bet n Bd ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  constructor
  · positivity
  · exact mul_lt_mul_of_pos_left h2 (by linarith)

theorem eq_of_SS_eq {x x' : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)} (h : WeightedIndexSum n Bd x = WeightedIndexSum n Bd x') : x = x' := by
  rw [SS_eq_mul_sum, SS_eq_mul_sum] at h
  have hb := one_lt_bet n Bd
  have h' := mul_left_cancel₀ (by linarith : bet n Bd ≠ 0) h
  have := base_digits_injective (bet n Bd) hb (n - 1) _ _ (dg_nonneg_and_lt_bet n Bd x) (dg_nonneg_and_lt_bet n Bd x') h'
  funext t
  have := congrFun this t
  unfold dg at this
  exact Fin.ext (by exact_mod_cast this)

theorem val_inj (hn : 1 ≤ n) {b b' : Fin 2} {x x' : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)}
    (h : dl n Bd q b + WeightedIndexSum n Bd x = dl n Bd q b' + WeightedIndexSum n Bd x') : b = b' ∧ x = x' := by
  have hD := oddBase_pow_le_deltaDifference n Bd q
  obtain ⟨a1, a2⟩ := SS_nonneg_and_lt_pow n Bd hn x
  obtain ⟨c1, c2⟩ := SS_nonneg_and_lt_pow n Bd hn x'
  have hbb : b = b' := by
    unfold dl at h
    fin_cases b <;> fin_cases b' <;> simp at h ⊢ <;> linarith
  subst hbb
  exact ⟨rfl, eq_of_SS_eq n Bd (by linarith)⟩

theorem val_dvd (hn : 1 ≤ n) (b : Fin 2) (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) :
    bet n Bd ∣ dl n Bd q b + WeightedIndexSum n Bd x - d0 n Bd q := by
  have e : bet n Bd ^ n = bet n Bd * bet n Bd ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold dl DeltaDifference₂
  rw [SS_eq_mul_sum, e]
  exact ⟨(b.val : ℤ) * (bet n Bd ^ (n - 1) * (if Even (DeltaSum n Bd q) then 2 else 1)) +
    ∑ t, dg n x t * bet n Bd ^ (t : ℕ), by ring⟩

theorem exists_eq_dl_add_SS_of_mem {z : ℤ} (hz : z ∈ sm (OffsetPairMultiset n Bd q) (WeightSumMultiset₂ n Bd)) :
    ∃ b x, z = dl n Bd q b + WeightedIndexSum n Bd x := by
  obtain ⟨a, ha, s, hs, rfl⟩ := mem_multisetSumset.1 hz
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hs
  exact ⟨b, x, rfl⟩

theorem nodup_sm_Dm_Sm (hn : 1 ≤ n) : (sm (OffsetPairMultiset n Bd q) (WeightSumMultiset₂ n Bd)).Nodup := by
  apply nodup_sumset
  · refine (Finset.univ.nodup).map (fun b b' h => ?_)
    have := val_inj n Bd q hn (b := b) (b' := b') (x := fun t => 0) (x' := fun t => 0) (by rw [h])
    exact this.1
  · refine (Finset.univ.nodup).map (fun x x' h => eq_of_SS_eq n Bd h)
  · intro a ha a' ha' s hs s' hs' h
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨b', -, rfl⟩ := Multiset.mem_map.1 ha'
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hs
    obtain ⟨x', -, rfl⟩ := Multiset.mem_map.1 hs'
    rw [(val_inj n Bd q hn h).1]

theorem tot_nodup (hn : 1 ≤ n) (μ : Multiset ℤ) (hμ : μ.Nodup) (hb : ∀ m ∈ μ, |m| ≤ Bd) :
    (sm μ (sm (OffsetPairMultiset n Bd q) (WeightSumMultiset₂ n Bd))).Nodup := by
  apply nodup_sumset hμ (nodup_sm_Dm_Sm n Bd q hn)
  intro a ha a' ha' v hv v' hv' h
  obtain ⟨b, x, rfl⟩ := exists_eq_dl_add_SS_of_mem n Bd q hv
  obtain ⟨b', x', rfl⟩ := exists_eq_dl_add_SS_of_mem n Bd q hv'
  have d1 := val_dvd n Bd q hn b x
  have d2 := val_dvd n Bd q hn b' x'
  have hd : bet n Bd ∣ a - a' := by
    have := dvd_sub d2 d1
    have e : dl n Bd q b' + WeightedIndexSum n Bd x' - d0 n Bd q - (dl n Bd q b + WeightedIndexSum n Bd x - d0 n Bd q) = a - a' := by linarith
    rwa [e] at this
  have h1 := hb a ha
  have h2 := hb a' ha'
  have hab : |a - a'| < bet n Bd := by
    rw [abs_le] at h1 h2; rw [abs_lt]; unfold bet; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hab]

end DeRhamReciprocity.F.DigitSumNodup
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.BoundedWeights
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup

def Bd (e : ℤ) (μ : Multiset ℤ) : ℕ := (μ.map fun m => m.natAbs + (e - m).natAbs).sum

theorem Bd_neg (e : ℤ) (μ : Multiset ℤ) : Bd e (μ.map (e - ·)) = Bd e μ := by
  unfold Bd; rw [Multiset.map_map]; congr 1; apply Multiset.map_congr rfl; intro m _
  simp only [Function.comp, sub_sub_cancel]; ring

theorem Bd_le (e : ℤ) {μ : Multiset ℤ} {m : ℤ} (hm : m ∈ μ) : |m| ≤ (Bd e μ : ℤ) := by
  have h1 : m.natAbs + (e - m).natAbs ≤ Bd e μ :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun m => m.natAbs + (e - m).natAbs) hm)
  rw [Int.abs_eq_natAbs]; omega

variable {Γ X : Type*} [Group Γ]

theorem weight_multiset_eq {act : X → Γ → X} (ha : IsFreeRightAction act) {W HL H H' : Subgroup Γ} {c : Γ} {n m m' : ℕ} [NeZero m] [NeZero m']
    {σ : Fin m → Γ} {σ' : Fin m' → Γ} (dM : Dat W HL H c σ) (dM' : Dat W HL H' c σ')
    (hm : m = 2 * n) (hm' : m' = 2 * Nat.factorial n) (hn : 1 ≤ n) (μ : X → Multiset ℤ) (e wθ f' : ℤ)
    (hf' : f' = wθ - e + ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ))
    (h1 : ∀ x, ∀ w ∈ HL, μ (act x w) = μ x) (h2 : ∀ x, ∀ w ∈ W, w ∉ HL → μ (act x w) = (μ x).map (e - ·))
    (h3 : ∀ x, (μ x).Nodup ∧ Multiset.card (μ x) = n) :
    ∃ aθ a' : X → ℤ, (∀ x, ∀ h ∈ H, aθ (act x h) = aθ x) ∧ (∀ x, aθ (act x c) = wθ - aθ x) ∧
      (∀ x, ∀ h ∈ H', a' (act x h) = a' x) ∧ (∀ x, a' (act x c) = f' - a' x) ∧
      ∀ x, sm (μ x) ((Finset.univ : Finset (Fin m')).val.map fun i => a' (act x (σ' i))) =
          sm ((Finset.univ : Finset (Fin m)).val.map fun i => aθ (act x (σ i)) + cC n (Bd e (μ x)))
            (WeightSumMultiset₂ n (Bd e (μ x))) ∧
        (sm (μ x) ((Finset.univ : Finset (Fin m')).val.map fun i => a' (act x (σ' i)))).Nodup := by
  set q := wθ - e
  have hrp : ∀ x, (wf act W x ∈ HL → μ x = μ (rp act W x)) ∧
      (wf act W x ∉ HL → μ x = (μ (rp act W x)).map (e - ·)) := by
    intro x
    have hx := wf_spec ha W x
    constructor
    · intro h; conv_lhs => rw [hx]
      rw [h1 _ _ h]
    · intro h; conv_lhs => rw [hx]
      rw [h2 _ _ (wf_mem ha W x) h]
  have hB : ∀ x, Bd e (μ (rp act W x)) = Bd e (μ x) := by
    intro x
    by_cases h : wf act W x ∈ HL
    · rw [← (hrp x).1 h]
    · rw [(hrp x).2 h, Bd_neg]
  let tM : X → Multiset ℤ := fun r => (sm (μ r) (OffsetPairMultiset n (Bd e (μ r)) q)).map (fun z => z + -cC n (Bd e (μ r)))
  let tW : X → Multiset ℤ := fun r => sm (OffsetPairMultiset n (Bd e (μ r)) q) (WeightSumMultiset₂ n (Bd e (μ r)))
  have cM : ∀ r, Multiset.card (tM r) = m := by
    intro r; simp only [tM]; rw [Multiset.card_map, card_sumset₃, card_Dm_eq_two, (h3 r).2, hm]; ring
  have cW : ∀ r, Multiset.card (tW r) = m' := by
    intro r; simp only [tW]; rw [card_sumset₃, card_Dm_eq_two, card_Sm_eq_factorial _ _ hn, hm']
  obtain ⟨aθ, aH, ac, afib⟩ := gl ha dM tM cM wθ
  obtain ⟨a', bH, bc, bfib⟩ := gl ha dM' tW cW f'
  refine ⟨aθ, a', aH, ac, bH, bc, fun x => ?_⟩
  set r := rp act W x
  set B := Bd e (μ x)
  have hBr : Bd e (μ r) = B := hB x
  have fW : ((Finset.univ : Finset (Fin m')).val.map fun i => a' (act x (σ' i))) = sm (OffsetPairMultiset n B q) (WeightSumMultiset₂ n B) := by
    rw [bfib x]
    simp only [tW]; rw [hBr]
    split_ifs
    · rfl
    · have e1 : f' = DeltaSum n B q + SetMax n B := by rw [hf', DeltaSum, setMax_eq]; ring
      rw [e1, ← sm_map_sub, Dm_map_sub_eq_self, Sm_map_setMax_sub_eq_self]
  have fM : ((Finset.univ : Finset (Fin m)).val.map fun i => aθ (act x (σ i)) + cC n B) = sm (μ x) (OffsetPairMultiset n B q) := by
    have e0 : ((Finset.univ : Finset (Fin m)).val.map fun i => aθ (act x (σ i)) + cC n B) =
        (((Finset.univ : Finset (Fin m)).val.map fun i => aθ (act x (σ i)))).map (· + cC n B) := by
      rw [Multiset.map_map]; rfl
    rw [e0, afib x]
    simp only [tM]; rw [hBr]
    split_ifs with h
    · rw [Multiset.map_map, ← (hrp x).1 h]
      conv_rhs => rw [← Multiset.map_id (sm (μ x) (OffsetPairMultiset n B q))]
      apply Multiset.map_congr rfl; intro z _; simp
    · rw [Multiset.map_map, Multiset.map_map, (hrp x).2 h]
      conv_rhs => rw [← Dm_map_sub_eq_self n B q, sm_map_sub]
      apply Multiset.map_congr rfl; intro z _
      simp only [Function.comp, DeltaSum]; ring
  rw [fW, fM, multisetSumset_assoc₂]
  refine ⟨rfl, tot_nodup n B q hn (μ x) (h3 x).1 (fun m hm => Bd_le e hm)⟩

end DeRhamReciprocity.F.BoundedWeights
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.SectionAntiInvariant
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction

variable {Γ X : Type*} [Group Γ]

structure Sec (act : X → Γ → X) (W : Subgroup Γ) (sec : X → X) : Prop where
  rel : ∀ x, Rel act W (sec x) x
  eq : ∀ x y, Rel act W x y → sec y = sec x

def ws (act : X → Γ → X) (W : Subgroup Γ) (sec : X → X) (x : X) : Γ :=
  if h : ∃ w ∈ W, x = act (sec x) w then h.choose else 1

section
variable {act : X → Γ → X} (ha : IsFreeRightAction act) {W : Subgroup Γ} {sec : X → X} (hs : Sec act W sec)
include ha hs

theorem ws_mem_subgroup (x : X) : ws act W sec x ∈ W := by
  have h : ∃ w ∈ W, x = act (sec x) w := hs.rel x
  unfold ws; rw [dif_pos h]; exact h.choose_spec.1

theorem eq_act_section_ws (x : X) : x = act (sec x) (ws act W sec x) := by
  have h : ∃ w ∈ W, x = act (sec x) w := hs.rel x
  unfold ws; rw [dif_pos h]; exact h.choose_spec.2

theorem sec_act (x : X) {g : Γ} (hg : g ∈ W) : sec (act x g) = sec x :=
  hs.eq x _ ⟨g, hg, rfl⟩

theorem ws_act_eq_mul (x : X) {g : Γ} (hg : g ∈ W) : ws act W sec (act x g) = ws act W sec x * g := by
  apply ha.free (sec x)
  rw [ha.mul, ← eq_act_section_ws ha hs x, ← sec_act ha hs x hg, ← eq_act_section_ws ha hs]

theorem ws_eq_of_eq_act {x : X} {w : Γ} (h : x = act (sec x) w) : ws act W sec x = w :=
  ha.free (sec x) _ _ (by rw [← eq_act_section_ws ha hs x, ← h])

end

def antiInvariantFunction {m : ℕ} [NeZero m] (act : X → Γ → X) (W HL H : Subgroup Γ) (c : Γ) (σ : Fin m → Γ) (sec : X → X)
    (v : X → Fin m → ℤ) (f : ℤ) (x : X) : ℤ :=
  if ws act W sec x ∈ HL then v (sec x) (ix H σ (ws act W sec x))
  else f - v (sec x) (ix H σ (ws act W sec x * c))

section
variable {m : ℕ} [NeZero m] {act : X → Γ → X} {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ} {sec : X → X}

theorem sectionValue_act_of_mem (ha : IsFreeRightAction act) (hs : Sec act W sec) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X)
    {h : Γ} (hh : h ∈ H) : antiInvariantFunction act W HL H c σ sec v f (act x h) = antiInvariantFunction act W HL H c σ sec v f x := by
  have hw : h ∈ W := d.lw (d.hle hh)
  unfold antiInvariantFunction
  rw [sec_act ha hs x hw, ws_act_eq_mul ha hs x hw]
  by_cases hx : ws act W sec x ∈ HL
  · rw [if_pos (HL.mul_mem hx (d.hle hh)), if_pos hx, ix_mul_of_mem d hx hh]
  · have hn : ws act W sec x * h ∉ HL := fun h' => hx (by
      have := HL.mul_mem h' (HL.inv_mem (d.hle hh)); simpa using this)
    rw [if_neg hn, if_neg hx]
    have e : ws act W sec x * h * c = ws act W sec x * c * (c * h * c) := by
      simp only [mul_assoc]; rw [← mul_assoc c c, d.cc, one_mul]
    rw [e, ix_mul_of_mem d (mul_mem_of_mem_of_notMem d (ws_mem_subgroup ha hs x) hx) (d.nH h hh)]

theorem sectionValue_act_conj (ha : IsFreeRightAction act) (hs : Sec act W sec) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X) :
    antiInvariantFunction act W HL H c σ sec v f (act x c) = f - antiInvariantFunction act W HL H c σ sec v f x := by
  unfold antiInvariantFunction
  rw [sec_act ha hs x d.cw, ws_act_eq_mul ha hs x d.cw]
  by_cases hx : ws act W sec x ∈ HL
  · have hn : ws act W sec x * c ∉ HL := fun h' => d.cn (by
      have := HL.mul_mem (HL.inv_mem hx) h'; simpa using this)
    rw [if_neg hn, if_pos hx, mul_assoc, d.cc, mul_one]
  · rw [if_pos (mul_mem_of_mem_of_notMem d (ws_mem_subgroup ha hs x) hx), if_neg hx]
    ring

theorem phs_act_eq_ite (ha : IsFreeRightAction act) (hs : Sec act W sec) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X)
    (i : Fin m) : antiInvariantFunction act W HL H c σ sec v f (act x (σ i)) =
      if ws act W sec x ∈ HL then v (sec x) (ix H σ (ws act W sec x * σ i))
      else f - v (sec x) (ix H σ (ws act W sec x * σ i * c)) := by
  have hs' : σ i ∈ W := d.lw (d.mem i)
  unfold antiInvariantFunction
  rw [sec_act ha hs x hs', ws_act_eq_mul ha hs x hs']
  by_cases hx : ws act W sec x ∈ HL
  · rw [if_pos (HL.mul_mem hx (d.mem i)), if_pos hx]
  · have hn : ws act W sec x * σ i ∉ HL := fun h => hx (by
      have := HL.mul_mem h (HL.inv_mem (d.mem i)); simpa using this)
    rw [if_neg hn, if_neg hx]

end

end DeRhamReciprocity.F.SectionAntiInvariant
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.SumsetOverProduct
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.SectionAntiInvariant

variable {Γ X : Type*} [Group Γ]

section
variable {m : ℕ} [NeZero m] {act : X → Γ → X} {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ} {sec : X → X}

theorem map_phs_act_eq_ite (ha : IsFreeRightAction act) (hs : Sec act W sec) (d : Dat W HL H c σ) (v : X → Fin m → ℤ) (f : ℤ) (x : X) :
    (Finset.univ : Finset (Fin m)).val.map (fun i => antiInvariantFunction act W HL H c σ sec v f (act x (σ i))) =
      if ws act W sec x ∈ HL then Finset.univ.val.map (v (sec x))
      else (Finset.univ.val.map (v (sec x))).map (f - ·) := by
  have hσW : ∀ i, σ i ∈ W := fun i => d.lw (d.mem i)
  by_cases hx : ws act W sec x ∈ HL
  · rw [if_pos hx]
    have e : (fun i => antiInvariantFunction act W HL H c σ sec v f (act x (σ i))) =
        v (sec x) ∘ (fun i => ix H σ (ws act W sec x * σ i)) := by
      funext i; unfold antiInvariantFunction
      rw [sec_act ha hs x (hσW i), ws_act_eq_mul ha hs x (hσW i), if_pos (HL.mul_mem hx (d.mem i))]; rfl
    rw [e, ← Multiset.map_map, univ_map_inj _ (ix_injective₂ d _ (fun i => HL.mul_mem hx (d.mem i)) ?_)]
    intro i j hij; apply sig_inj d
    have e2 : (ws act W sec x * σ i)⁻¹ * (ws act W sec x * σ j) = (σ i)⁻¹ * σ j := by group
    rwa [e2] at hij
  · rw [if_neg hx]
    have hn : ∀ i, ws act W sec x * σ i ∉ HL := fun i h => hx (by
      have := HL.mul_mem h (HL.inv_mem (d.mem i)); simpa using this)
    have e : (fun i => antiInvariantFunction act W HL H c σ sec v f (act x (σ i))) =
        (fun y => f - y) ∘ v (sec x) ∘ (fun i => ix H σ (ws act W sec x * σ i * c)) := by
      funext i; unfold antiInvariantFunction
      rw [sec_act ha hs x (hσW i), ws_act_eq_mul ha hs x (hσW i), if_neg (hn i)]; rfl
    have hu : ∀ i, ws act W sec x * σ i * c ∈ HL := by
      intro i
      have h1 := HL.mul_mem (mul_mem_of_mem_of_notMem d (ws_mem_subgroup ha hs x) hx) (d.nHL _ (d.mem i))
      have e2 : ws act W sec x * c * (c * σ i * c) = ws act W sec x * σ i * c := by
        simp only [mul_assoc]; rw [← mul_assoc c c, d.cc, one_mul]
      rwa [e2] at h1
    rw [e, ← Multiset.map_map, ← Multiset.map_map, univ_map_inj _ (ix_injective₂ d _ hu ?_)]
    intro i j hij; apply sig_inj d
    have e3 : (ws act W sec x * σ i * c)⁻¹ * (ws act W sec x * σ j * c) = c⁻¹ * ((σ i)⁻¹ * σ j) * c := by group
    rw [e3, involution_inv_eq_self d] at hij
    have := d.nH _ hij
    rwa [cXc d] at this


end

theorem univ_equiv2 {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℤ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map]
  congr 1
  have h := congrArg Finset.val (Finset.map_univ_equiv e)
  rwa [Finset.map_val] at h

theorem sumset_univ_map_eq_prod_map {α β : Type*} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    sm ((Finset.univ : Finset α).val.map f) ((Finset.univ : Finset β).val.map g) =
      (Finset.univ : Finset (α × β)).val.map (fun y => f y.1 + g y.2) := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  unfold sm
  simp only [SProd.sprod, Multiset.product, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  rfl

end DeRhamReciprocity.F.SumsetOverProduct
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.CosetIndexInjection
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup
open DeRhamReciprocity.F.BoundedWeights DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.SumsetOverProduct

def eM (n : ℕ) : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv

theorem card_pi (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) = Nat.factorial n := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]; rw [prod_two]; congr 1; omega

def eW (n : ℕ) (hn : 1 ≤ n) : Fin 2 × (∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) ≃ Fin (2 * Nat.factorial n) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (card_pi n hn))).trans finProdFinEquiv

theorem dl_add_dl_succ (n B : ℕ) (q : ℤ) (b : Fin 2) : dl n B q b + dl n B q (b + 1) = DeltaSum n B q := by
  have := two_d0 n B q
  fin_cases b <;> simp [dl] <;> linarith

theorem SS_nonneg_and_le_setMax (n B : ℕ) (x : ∀ t : Fin (n - 1), Fin (t.val + 1 + 1)) : 0 ≤ WeightedIndexSum n B x ∧ WeightedIndexSum n B x ≤ SetMax n B := by
  unfold WeightedIndexSum SetMax
  have hs : ∀ t, 0 ≤ sT n B t := fun t => pow_nonneg (by linarith [one_lt_bet n B]) _
  constructor
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hs t)
  · apply Finset.sum_le_sum; intro t _
    apply mul_le_mul_of_nonneg_right _ (hs t)
    have := (x t).isLt; push_cast; omega

section
variable {Γ X : Type*} [Group Γ]

theorem inj1 {m : ℕ} [NeZero m] {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ} (d : Dat W HL H c σ) {w : Γ}
    (hw : w ∈ HL) : Function.Injective fun i => ix H σ (w * σ i) := by
  apply ix_injective₂ d _ (fun i => HL.mul_mem hw (d.mem i))
  intro i j hij; apply sig_inj d
  have e2 : (w * σ i)⁻¹ * (w * σ j) = (σ i)⁻¹ * σ j := by group
  rwa [e2] at hij

theorem mul_mem_and_ix_injective {m : ℕ} [NeZero m] {W HL H : Subgroup Γ} {c : Γ} {σ : Fin m → Γ} (d : Dat W HL H c σ) {w : Γ}
    (hw : w ∈ W) (hn : w ∉ HL) : (∀ i, w * σ i * c ∈ HL) ∧ Function.Injective fun i => ix H σ (w * σ i * c) := by
  have hu : ∀ i, w * σ i * c ∈ HL := by
    intro i
    have h1 := HL.mul_mem (mul_mem_of_mem_of_notMem d hw hn) (d.nHL _ (d.mem i))
    have e2 : w * c * (c * σ i * c) = w * σ i * c := by
      simp only [mul_assoc]; rw [← mul_assoc c c, d.cc, one_mul]
    rwa [e2] at h1
  refine ⟨hu, ix_injective₂ d _ hu ?_⟩
  intro i j hij; apply sig_inj d
  have e3 : (w * σ i * c)⁻¹ * (w * σ j * c) = c⁻¹ * ((σ i)⁻¹ * σ j) * c := by group
  rw [e3, involution_inv_eq_self d] at hij
  have := d.nH _ hij
  rwa [cXc d] at this

end

end DeRhamReciprocity.F.CosetIndexInjection
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.FibreValueVectors
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup
open DeRhamReciprocity.F.BoundedWeights DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.SumsetOverProduct DeRhamReciprocity.F.CosetIndexInjection

variable {X : Type*} (n : ℕ) (q : ℤ) (μ : X → Multiset ℤ) (μl : X → Fin n → ℤ) (ε : X → Fin 2) (Bf : X → ℕ)

def vM (r : X) (k : Fin (2 * n)) : ℤ :=
  μl r ((eM n).symm k).2 + dl n (Bf r) q (((eM n).symm k).1 + ε r) + -cC n (Bf r)

def vW (hn : 1 ≤ n) (r : X) (k : Fin (2 * Nat.factorial n)) : ℤ :=
  dl n (Bf r) q (((eW n hn).symm k).1 + ε r) + WeightedIndexSum n (Bf r) ((eW n hn).symm k).2

theorem univ_map_vM_eq_sumset (r : X) (hμl : (Finset.univ : Finset (Fin n)).val.map (μl r) = μ r) :
    (Finset.univ : Finset (Fin (2 * n))).val.map (vM n q μl ε Bf r) =
      (sm (μ r) (OffsetPairMultiset n (Bf r) q)).map (· + -cC n (Bf r)) := by
  have h1 : sm (μ r) (OffsetPairMultiset n (Bf r) q) =
      sm ((Finset.univ : Finset (Fin n)).val.map (μl r)) (OffsetPairMultiset n (Bf r) q) := by rw [hμl]
  rw [h1, ← univ_equiv2 (eM n) (vM n q μl ε Bf r)]
  unfold OffsetPairMultiset
  rw [← univ_equiv (Equiv.addRight (ε r)) (dl n (Bf r) q), sumset_univ_map_eq_prod_map, Multiset.map_map,
    ← univ_equiv2 (Equiv.prodComm (Fin 2) (Fin n))]
  apply Multiset.map_congr rfl; intro y _
  simp [vM, Function.comp]

theorem univ_map_vW_eq_sumset (hn : 1 ≤ n) (r : X) :
    (Finset.univ : Finset (Fin (2 * Nat.factorial n))).val.map (vW n q ε Bf hn r) =
      sm (OffsetPairMultiset n (Bf r) q) (ProductWeightShape.WeightSumMultiset₂ n (Bf r)) := by
  rw [← univ_equiv2 (eW n hn) (vW n q ε Bf hn r)]
  unfold OffsetPairMultiset ProductWeightShape.WeightSumMultiset₂
  rw [← univ_equiv (Equiv.addRight (ε r)) (dl n (Bf r) q), sumset_univ_map_eq_prod_map]
  apply Multiset.map_congr rfl; intro y _
  simp [vW, Function.comp]

end DeRhamReciprocity.F.FibreValueVectors
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.ClusterLabels
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup
open DeRhamReciprocity.F.BoundedWeights DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.SumsetOverProduct DeRhamReciprocity.F.CosetIndexInjection DeRhamReciprocity.F.FibreValueVectors

variable {Γ X : Type*} [Group Γ]

def clM {n : ℕ} [NeZero (2 * n)] (act : X → Γ → X) (W HL H : Subgroup Γ) (c : Γ) (σ : Fin (2 * n) → Γ)
    (sec : X → X) (ε : X → Fin 2) (x : X) (i : Fin (2 * n)) : Fin 2 :=
  if ws act W sec x ∈ HL then ((eM n).symm (ix H σ (ws act W sec x * σ i))).1 + ε (sec x)
  else ((eM n).symm (ix H σ (ws act W sec x * σ i * c))).1 + ε (sec x) + 1

def clW {n : ℕ} (hn : 1 ≤ n) [NeZero (2 * Nat.factorial n)] (act : X → Γ → X) (W HL H : Subgroup Γ) (c : Γ)
    (σ : Fin (2 * Nat.factorial n) → Γ) (sec : X → X) (ε : X → Fin 2) (x : X) (i : Fin (2 * Nat.factorial n)) :
    Fin 2 :=
  if ws act W sec x ∈ HL then ((eW n hn).symm (ix H σ (ws act W sec x * σ i))).1 + ε (sec x)
  else ((eW n hn).symm (ix H σ (ws act W sec x * σ i * c))).1 + ε (sec x) + 1

end DeRhamReciprocity.F.ClusterLabels
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.AntiInvariantWeights₂
open Classical DeRhamReciprocity.F.FreeRightAction DeRhamReciprocity.F.CosetEnumeration DeRhamReciprocity.F.FibreFunction DeRhamReciprocity.F.DigitSumMultiset DeRhamReciprocity.F.ProductWeightShape DeRhamReciprocity.F.DigitSumNodup
open DeRhamReciprocity.F.BoundedWeights DeRhamReciprocity.F.SectionAntiInvariant DeRhamReciprocity.F.SumsetOverProduct DeRhamReciprocity.F.CosetIndexInjection DeRhamReciprocity.F.FibreValueVectors DeRhamReciprocity.F.ClusterLabels

variable {Γ X : Type*} [Group Γ]

theorem exists_antiInvariant_weights {act : X → Γ → X} (ha : IsFreeRightAction act) {W HL H H' : Subgroup Γ} {c : Γ} {n : ℕ} [NeZero (2 * n)]
    [NeZero (2 * Nat.factorial n)] {σ : Fin (2 * n) → Γ} {σ' : Fin (2 * Nat.factorial n) → Γ} {sec : X → X}
    (hs : Sec act W sec) (dM : Dat W HL H c σ) (dM' : Dat W HL H' c σ') (hn : 1 ≤ n) (μ : X → Multiset ℤ)
    (e wθ f' : ℤ) (hf' : f' = wθ - e + ∑ t : Fin (n - 1), ((t.val + 1 : ℕ) : ℤ))
    (h1 : ∀ x, ∀ w ∈ HL, μ (act x w) = μ x) (h2 : ∀ x, ∀ w ∈ W, w ∉ HL → μ (act x w) = (μ x).map (e - ·))
    (h3 : ∀ x, (μ x).Nodup ∧ Multiset.card (μ x) = n) (ε : X → Fin 2) (Bf : X → ℕ)
    (hBs : ∀ x, Bf (sec x) = Bf x) (hBm : ∀ x, ∀ m ∈ μ x, |m| ≤ (Bf x : ℤ)) :
    ∃ aθ a' : X → ℤ, (∀ x, ∀ h ∈ H, aθ (act x h) = aθ x) ∧ (∀ x, aθ (act x c) = wθ - aθ x) ∧
      (∀ x, ∀ h ∈ H', a' (act x h) = a' x) ∧ (∀ x, a' (act x c) = f' - a' x) ∧
      (∀ x, sm (μ x) ((Finset.univ : Finset (Fin (2 * Nat.factorial n))).val.map fun i => a' (act x (σ' i))) =
          sm ((Finset.univ : Finset (Fin (2 * n))).val.map fun i => aθ (act x (σ i)) + cC n (Bf x))
            (ProductWeightShape.WeightSumMultiset₂ n (Bf x)) ∧
        (sm (μ x) ((Finset.univ : Finset (Fin (2 * Nat.factorial n))).val.map fun i => a' (act x (σ' i)))).Nodup) ∧
      (∀ x i, ∃ a ∈ μ x, aθ (act x (σ i)) + cC n (Bf x) =
        a + dl n (Bf x) (wθ - e) (clM act W HL H c σ sec ε x i)) ∧
      (∀ x i, ∃ s, 0 ≤ s ∧ s ≤ SetMax n (Bf x) ∧
        a' (act x (σ' i)) = dl n (Bf x) (wθ - e) (clW hn act W HL H' c σ' sec ε x i) + s) ∧
      (∀ x b, ∃ i, clM act W HL H c σ sec ε x i = b) ∧ (∀ x b, ∃ i, clW hn act W HL H' c σ' sec ε x i = b) := by
  set q := wθ - e
  have hrp : ∀ x, (ws act W sec x ∈ HL → μ x = μ (sec x)) ∧
      (ws act W sec x ∉ HL → μ x = (μ (sec x)).map (e - ·)) := by
    intro x
    have hx := eq_act_section_ws ha hs x
    constructor
    · intro h; conv_lhs => rw [hx]
      rw [h1 _ _ h]
    · intro h; conv_lhs => rw [hx]
      rw [h2 _ _ (ws_mem_subgroup ha hs x) h]
  have hB : ∀ x, Bf (sec x) = Bf x := hBs
  choose μl hμl using fun r => enum (μ r) ((h3 r).2)
  refine ⟨antiInvariantFunction act W HL H c σ sec (vM n q μl ε Bf) wθ, antiInvariantFunction act W HL H' c σ' sec (vW n q ε Bf hn) f',
    fun x h hh => sectionValue_act_of_mem ha hs dM _ _ x hh, sectionValue_act_conj ha hs dM _ _, fun x h hh => sectionValue_act_of_mem ha hs dM' _ _ x hh,
    sectionValue_act_conj ha hs dM' _ _, fun x => ?_, fun x i => ?_, fun x i => ?_, fun x b => ?_, fun x b => ?_⟩
  · set B := Bf x
    have fW : ((Finset.univ : Finset (Fin (2 * Nat.factorial n))).val.map fun i =>
        antiInvariantFunction act W HL H' c σ' sec (vW n q ε Bf hn) f' (act x (σ' i))) = sm (OffsetPairMultiset n B q) (ProductWeightShape.WeightSumMultiset₂ n B) := by
      rw [map_phs_act_eq_ite ha hs dM', univ_map_vW_eq_sumset, hB, show Bf x = B from rfl]
      split_ifs
      · rfl
      · have e1 : f' = DeltaSum n B q + SetMax n B := by rw [hf', DeltaSum, setMax_eq]; ring
        rw [e1, ← sm_map_sub, Dm_map_sub_eq_self, Sm_map_setMax_sub_eq_self]
    have fM : ((Finset.univ : Finset (Fin (2 * n))).val.map fun i =>
        antiInvariantFunction act W HL H c σ sec (vM n q μl ε Bf) wθ (act x (σ i)) + cC n B) = sm (μ x) (OffsetPairMultiset n B q) := by
      have e0 : ((Finset.univ : Finset (Fin (2 * n))).val.map fun i =>
          antiInvariantFunction act W HL H c σ sec (vM n q μl ε Bf) wθ (act x (σ i)) + cC n B) =
          (((Finset.univ : Finset (Fin (2 * n))).val.map fun i =>
            antiInvariantFunction act W HL H c σ sec (vM n q μl ε Bf) wθ (act x (σ i)))).map (· + cC n B) := by
        rw [Multiset.map_map]; rfl
      rw [e0, map_phs_act_eq_ite ha hs dM, univ_map_vM_eq_sumset n q μ μl ε Bf _ (hμl _), hB, show Bf x = B from rfl]
      split_ifs with h
      · rw [Multiset.map_map, ← (hrp x).1 h]
        conv_rhs => rw [← Multiset.map_id (sm (μ x) (OffsetPairMultiset n B q))]
        apply Multiset.map_congr rfl; intro z _; simp
      · rw [Multiset.map_map, Multiset.map_map, (hrp x).2 h]
        conv_rhs => rw [← Dm_map_sub_eq_self n B q, sm_map_sub]
        apply Multiset.map_congr rfl; intro z _
        simp only [Function.comp, DeltaSum]; ring
    rw [fW, fM, multisetSumset_assoc₂]
    exact ⟨rfl, tot_nodup n B q hn (μ x) (h3 x).1 (hBm x)⟩
  · have hq : q = wθ - e := rfl
    rw [phs_act_eq_ite ha hs dM]
    unfold clM
    split_ifs with hx
    · refine ⟨μl (sec x) ((eM n).symm (ix H σ (ws act W sec x * σ i))).2, ?_, ?_⟩
      · rw [(hrp x).1 hx, ← hμl (sec x)]; exact Multiset.mem_map.2 ⟨_, Finset.mem_univ_val _, rfl⟩
      · unfold vM; rw [hB]; ring
    · refine ⟨e - μl (sec x) ((eM n).symm (ix H σ (ws act W sec x * σ i * c))).2, ?_, ?_⟩
      · rw [(hrp x).2 hx, ← hμl (sec x)]
        exact Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨_, Finset.mem_univ_val _, rfl⟩, rfl⟩
      · unfold vM; rw [hB]
        have := dl_add_dl_succ n (Bf x) q (((eM n).symm (ix H σ (ws act W sec x * σ i * c))).1 + ε (sec x))
        unfold DeltaSum at this
        linarith
  · have hq : q = wθ - e := rfl
    rw [phs_act_eq_ite ha hs dM']
    unfold clW
    split_ifs with hx
    · refine ⟨WeightedIndexSum n (Bf x) ((eW n hn).symm (ix H' σ' (ws act W sec x * σ' i))).2, (SS_nonneg_and_le_setMax _ _ _).1,
        (SS_nonneg_and_le_setMax _ _ _).2, ?_⟩
      unfold vW; rw [hB]
    · have h0 := SS_nonneg_and_le_setMax n (Bf x) ((eW n hn).symm (ix H' σ' (ws act W sec x * σ' i * c))).2
      refine ⟨SetMax n (Bf x) - WeightedIndexSum n (Bf x) ((eW n hn).symm (ix H' σ' (ws act W sec x * σ' i * c))).2,
        by linarith [h0.2], by linarith [h0.1], ?_⟩
      unfold vW; rw [hB]
      have := dl_add_dl_succ n (Bf x) q (((eW n hn).symm (ix H' σ' (ws act W sec x * σ' i * c))).1 + ε (sec x))
      have e1 : f' = DeltaSum n (Bf x) q + SetMax n (Bf x) := by rw [hf', DeltaSum, setMax_eq]; ring
      linarith
  · unfold clM
    by_cases hx : ws act W sec x ∈ HL
    · obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 (inj1 dM hx)) ((eM n) (b - ε (sec x), ⟨0, by omega⟩))
      refine ⟨i, ?_⟩
      rw [if_pos hx]; simp only at hi; rw [hi, Equiv.symm_apply_apply]; simp
    · obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 (mul_mem_and_ix_injective dM (ws_mem_subgroup ha hs x) hx).2)
        ((eM n) (b - ε (sec x) - 1, ⟨0, by omega⟩))
      refine ⟨i, ?_⟩
      rw [if_neg hx]; simp only at hi; rw [hi, Equiv.symm_apply_apply]
      generalize ε (sec x) = u; fin_cases b <;> fin_cases u <;> rfl
  · unfold clW
    by_cases hx : ws act W sec x ∈ HL
    · obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 (inj1 dM' hx)) ((eW n hn) (b - ε (sec x), fun t => 0))
      refine ⟨i, ?_⟩
      rw [if_pos hx]; simp only at hi; rw [hi, Equiv.symm_apply_apply]; simp
    · obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 (mul_mem_and_ix_injective dM' (ws_mem_subgroup ha hs x) hx).2)
        ((eW n hn) (b - ε (sec x) - 1, fun t => 0))
      refine ⟨i, ?_⟩
      rw [if_neg hx]; simp only at hi; rw [hi, Equiv.symm_apply_apply]
      generalize ε (sec x) = u; fin_cases b <;> fin_cases u <;> rfl

end DeRhamReciprocity.F.AntiInvariantWeights₂
end
end
