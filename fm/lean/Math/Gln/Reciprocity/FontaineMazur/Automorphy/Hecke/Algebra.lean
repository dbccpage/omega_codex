import Mathlib

noncomputable section

open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.Hecke

variable {Γ Γ' Γ'' : Type} [Group Γ] [Group Γ'] [Group Γ'']

abbrev Alg (Γ : Type) [Group Γ] := MonoidAlgebra ℂ Γ

def point : Γ →* Alg Γ := MonoidAlgebra.of ℂ Γ

def act : Alg Γ →ₐ[ℂ] Module.End ℂ (Γ → ℂ) := MonoidAlgebra.lift ℂ _ Γ
  { toFun r := LinearMap.funLeft ℂ ℂ (· * r)
    map_one' := by ext; simp [LinearMap.funLeft]
    map_mul' _ _ := by ext; simp [LinearMap.funLeft, mul_assoc] }

def push (j : Γ →* Γ') : Alg Γ →ₐ[ℂ] Alg Γ' := MonoidAlgebra.lift ℂ _ Γ (point.comp j)

@[elab_as_elim] theorem induction {P : Alg Γ → Prop} (t : Alg Γ) (point : ∀ r, P (point r))
    (add : ∀ s t, P s → P t → P (s + t)) (smul : ∀ (c : ℂ) t, P t → P (c • t)) : P t :=
  MonoidAlgebra.induction_on t point add smul

@[simp] theorem act_point (r : Γ) (F : Γ → ℂ) (g : Γ) : act (point r) F g = F (g * r) := by
  rw [act, point, MonoidAlgebra.lift_of]; rfl

@[simp] theorem push_point (j : Γ →* Γ') (r : Γ) : push j (point r) = point (j r) := MonoidAlgebra.lift_of _ _

theorem push_push (i : Γ' →* Γ'') (j : Γ →* Γ') (t : Alg Γ) : push i (push j t) = push (i.comp j) t := by
  induction t using induction <;> simp [*]

@[simp] theorem push_id (t : Alg Γ) : push (.id Γ) t = t := by
  induction t using induction <;> simp [*]

theorem act_push_mul (j : Γ →* Γ') (t : Alg Γ) (F : Γ' → ℂ) (g : Γ') (x : Γ) :
    act (push j t) F (g * j x) = act t (fun y => F (g * j y)) x := by
  induction t using induction <;> simp [*, mul_assoc]

theorem act_push (j : Γ →* Γ') (t : Alg Γ) (F : Γ' → ℂ) (g : Γ') :
    act (push j t) F g = act t (fun y => F (g * j y)) 1 := by
  simpa using act_push_mul j t F g 1

theorem act_push_apply (j : Γ →* Γ') (t : Alg Γ) (F : Γ' → ℂ) (x : Γ) :
    act (push j t) F (j x) = act t (fun y => F (j y)) x := by
  simpa using act_push_mul j t F 1 x

theorem act_left (t : Alg Γ) (F : Γ → ℂ) (x g : Γ) : act t F (x * g) = act t (fun y => F (x * y)) g := by
  simpa using act_push_mul (.id Γ) t F x g

theorem act_const_mul (t : Alg Γ) (c : ℂ) (F : Γ → ℂ) (g : Γ) : act t (fun y => c * F y) g = c * act t F g :=
  congrFun (map_smul (act t) c F) g

theorem act_mul_const (t : Alg Γ) (c : ℂ) (F : Γ → ℂ) (g : Γ) : act t (fun y => F y * c) g = act t F g * c := by
  simp only [mul_comm _ c, act_const_mul]

@[simp] theorem act_fun_zero (t : Alg Γ) (g : Γ) : act t (fun _ => 0) g = 0 := congrFun (map_zero (act t)) g

theorem act_fun_add (t : Alg Γ) (F F' : Γ → ℂ) (g : Γ) : act t (fun y => F y + F' y) g = act t F g + act t F' g :=
  congrFun (map_add (act t) F F') g

theorem act_fun_sub (t : Alg Γ) (F F' : Γ → ℂ) (g : Γ) : act t (fun y => F y - F' y) g = act t F g - act t F' g :=
  congrFun (map_sub (act t) F F') g

theorem act_fun_sum {ι : Type*} (t : Alg Γ) (s : Finset ι) (F : ι → Γ → ℂ) (g : Γ) :
    act t (fun y => ∑ i ∈ s, F i y) g = ∑ i ∈ s, act t (F i) g := by
  rw [← Finset.sum_fn, map_sum, Finset.sum_apply]

theorem act_left_of_eq (t : Alg Γ) {F : Γ → ℂ} {x : Γ} {c : ℂ} (h : ∀ y, F (x * y) = c * F y) (g : Γ) :
    act t F (x * g) = c * act t F g := by
  simp only [act_left, h, act_const_mul]

theorem act_swap (t : Alg Γ) (t' : Alg Γ') (f : Γ → Γ' → ℂ) (g : Γ) (h : Γ') :
    act t (fun x => act t' (f x) h) g = act t' (fun y => act t (f · y) g) h := by
  induction t using induction <;> simp [*, act_fun_add, act_const_mul]

theorem commute_push_point {j : Γ →* Γ'} {x : Γ'} (h : ∀ r, Commute (j r) x) (t : Alg Γ) :
    Commute (push j t) (point x) := by
  induction t using induction with
  | point r => simpa using (h r).map point
  | add s t hs ht => simpa using hs.add_left ht
  | smul c t ht => simpa using ht.smul_left c

theorem commute_push {i : Γ →* Γ''} {j : Γ' →* Γ''} (h : ∀ r r', Commute (i r) (j r')) (t : Alg Γ) (t' : Alg Γ') :
    Commute (push i t) (push j t') := by
  induction t' using induction with
  | point r => simpa using commute_push_point (h · r) t
  | add s t hs ht => simpa using hs.add_right ht
  | smul c t ht => simpa using ht.smul_right c

theorem continuous_act [TopologicalSpace Γ] [ContinuousMul Γ] (t : Alg Γ) {F : Γ → ℂ} (hF : Continuous F) :
    Continuous (act t F) := by
  induction t using induction with
  | point r => exact (hF.comp (continuous_id.mul continuous_const)).congr fun g => (act_point r F g).symm
  | add s t hs ht => rw [map_add]; exact hs.add ht
  | smul c t ht => rw [map_smul]; exact ht.const_smul c

def HasMass (s : Set Γ) (M : ℝ) (t : Alg Γ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (r : ι → Γ), (∀ i, r i ∈ s) ∧ ∑ i, ‖c i‖ ≤ M ∧ t = ∑ i, c i • point (r i)

namespace HasMass

variable {s s' : Set Γ} {M M' : ℝ} {t t' : Alg Γ} {F F' : Γ → ℂ} {g : Γ}

theorem nonneg (h : HasMass s M t) : 0 ≤ M :=
  let ⟨_, _, _, _, _, le, _⟩ := h
  le_trans (by positivity) le

theorem mono (h : HasMass s M t) (hs : s ⊆ s') (hM : M ≤ M') : HasMass s' M' t :=
  let ⟨ι, _, c, r, mem, le, eq⟩ := h
  ⟨ι, _, c, r, fun i => hs (mem i), le.trans hM, eq⟩

theorem zero (hM : 0 ≤ M) : HasMass s M (0 : Alg Γ) := ⟨Empty, inferInstance, 0, 1, nofun, by simpa, by simp⟩

protected theorem point (h : g ∈ s) : HasMass s 1 (point g) :=
  ⟨Unit, inferInstance, 1, fun _ => g, fun _ => h, by simp, by simp⟩

theorem one (h : 1 ∈ s) : HasMass s 1 (1 : Alg Γ) := by simpa using HasMass.point h

theorem add (h : HasMass s M t) (h' : HasMass s M' t') : HasMass s (M + M') (t + t') := by
  obtain ⟨ι, _, c, r, mem, le, rfl⟩ := h
  obtain ⟨ι', _, c', r', mem', le', rfl⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim r r', by simp [*], by simpa using add_le_add le le', by simp⟩

theorem smul (h : HasMass s M t) {a : ℂ} {A : ℝ} (ha : ‖a‖ ≤ A) : HasMass s (A * M) (a • t) := by
  obtain ⟨ι, _, c, r, mem, le, rfl⟩ := h
  refine ⟨ι, ‹_›, fun i => a * c i, r, mem, ?_, by simp [Finset.smul_sum, mul_smul]⟩
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul ha le (by positivity) ((norm_nonneg _).trans ha)

theorem smul_le (h : HasMass s M t) {a : ℂ} (ha : ‖a‖ ≤ 1) : HasMass s M (a • t) := by simpa using h.smul ha

theorem mul (h : HasMass s M t) (h' : HasMass s' M' t') {u : Set Γ} (hu : ∀ r ∈ s, ∀ r' ∈ s', r * r' ∈ u) :
    HasMass u (M * M') (t * t') := by
  have pos := h.nonneg
  obtain ⟨ι, _, c, r, mem, le, rfl⟩ := h
  obtain ⟨ι', _, c', r', mem', le', rfl⟩ := h'
  refine ⟨ι × ι', inferInstance, fun i => c i.1 * c' i.2, fun i => r i.1 * r' i.2, fun i => hu _ (mem _) _ (mem' _), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.sum_mul_sum]; gcongr
  · simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm, map_mul]

theorem sum {ι : Type*} {I : Finset ι} {t : ι → Alg Γ} (h : ∀ i ∈ I, HasMass s M (t i)) :
    HasMass s (I.card * M) (∑ i ∈ I, t i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero (by simp)
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.card_cons]
    exact (h.1.add (ih h.2)).mono le_rfl (by push_cast; linarith)

protected theorem push (h : HasMass s M t) (j : Γ →* Γ') {u : Set Γ'} (hu : ∀ r ∈ s, j r ∈ u) : HasMass u M (push j t) := by
  obtain ⟨ι, _, c, r, mem, le, rfl⟩ := h
  exact ⟨ι, _, c, fun i => j (r i), fun i => hu _ (mem i), le, by simp⟩

theorem norm_act_le (h : HasMass s M t) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ r ∈ s, ‖F (g * r)‖ ≤ B) : ‖act t F g‖ ≤ M * B := by
  obtain ⟨ι, _, c, r, mem, le, rfl⟩ := h
  grw [← le, Finset.sum_mul, map_sum, LinearMap.sum_apply, Finset.sum_apply, norm_sum_le]
  gcongr with i
  simpa using mul_le_mul_of_nonneg_left (hF _ (mem i)) (norm_nonneg (c i))

theorem act_congr (h : HasMass s M t) {g' : Γ} (hF : ∀ r ∈ s, F (g * r) = F' (g' * r)) : act t F g = act t F' g' := by
  obtain ⟨ι, _, c, r, mem, -, rfl⟩ := h
  simp [hF _ (mem _)]

theorem act_eq_zero (h : HasMass s M t) (hF : ∀ r ∈ s, F (g * r) = 0) : act t F g = 0 :=
  (h.act_congr (F' := fun _ => 0) hF).trans (act_fun_zero t g)

theorem exists_ne_zero (h : HasMass s M t) (hF : act t F g ≠ 0) : ∃ r ∈ s, F (g * r) ≠ 0 := by
  contrapose! hF; exact h.act_eq_zero hF

end HasMass

def Fixed (H : Subgroup Γ) (F : Γ → ℂ) : Prop := ∀ k ∈ H, ∀ g, F (g * k) = F g

variable {H : Subgroup Γ} {F : Γ → ℂ}

theorem Fixed.left (h : Fixed H F) (x : Γ) : Fixed H fun y => F (x * y) := fun k hk g => by
  simp only [← mul_assoc, h k hk]

theorem Fixed.eq (h : Fixed H F) {x y : Γ} (e : (x : Γ ⧸ H) = y) : F x = F y := by
  simpa using (h _ (QuotientGroup.eq.1 e) x).symm

def keeping (H : Subgroup Γ) : Subalgebra ℂ (Alg Γ) where
  carrier := {t | ∀ F, Fixed H F → Fixed H (act t F)}
  mul_mem' hs ht F h := by rw [map_mul]; exact hs _ (ht F h)
  add_mem' hs ht F h k hk g := by simp [hs F h k hk, ht F h k hk]
  algebraMap_mem' c F h k hk g := by rw [AlgHom.commutes]; simp [h k hk]

open Classical in
def rep (c : Γ ⧸ H) : Γ := if c = (1 : Γ) then 1 else c.out

@[simp] theorem mk_rep (c : Γ ⧸ H) : ((rep c : Γ) : Γ ⧸ H) = c := by
  unfold rep; split_ifs <;> simp [*]

theorem rep_of_mem {k : Γ} (h : k ∈ H) : rep (k : Γ ⧸ H) = 1 := if_pos (QuotientGroup.eq.2 (by simpa))

theorem exists_rep_eq (g : Γ) : ∃ k ∈ H, rep (g : Γ ⧸ H) = g * k :=
  ⟨_, QuotientGroup.eq.1 (mk_rep (g : Γ ⧸ H)).symm, by simp⟩

theorem sum_mem_keeping {s : Finset (Γ ⧸ H)} (hs : ∀ k ∈ H, ∀ c ∈ s, k • c ∈ s) {r : Γ ⧸ H → Γ} (hr : ∀ c, (r c : Γ ⧸ H) = c) :
    ∑ c ∈ s, point (r c) ∈ keeping H := fun F h k hk g => by
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, act_point, mul_assoc]
  refine Finset.sum_nbij' (k • ·) (k⁻¹ • ·) (hs k hk) (hs _ (inv_mem hk)) (by simp) (by simp) fun c _ => (h.left g).eq ?_
  rw [hr, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr]

theorem push_mem_keeping {j : Γ →* Γ} (hj : ∀ k ∈ H, j k ∈ H) (inv : Function.Involutive j) {t : Alg Γ}
    (ht : t ∈ keeping H) : push j t ∈ keeping H := fun F h k hk g => by
  have := ht (fun y => F (g * j y)) (fun k hk y => by simp only [map_mul, ← mul_assoc, h _ (hj k hk)]) _ (hj k hk) 1
  rwa [← act_push, ← act_push_mul, one_mul, inv] at this

end FontaineMazurTheory.Automorphy.Hecke
