import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

variable {V α : Type} [AddCommGroup V] [Finite V]

def logIndex (C : AddSubgroup V) : ℝ := log C.index

theorem isUniform_mk (C : AddSubgroup V) : IsUniform (QuotientAddGroup.mk : V → V ⧸ C) :=
  isUniform_addMonoidHom (QuotientAddGroup.mk' C)

omit [Finite V] in
theorem logRange_mk (C : AddSubgroup V) : logRange (QuotientAddGroup.mk : V → V ⧸ C) = logIndex C :=
  logRange_of_surjective QuotientAddGroup.mk_surjective

omit [Finite V] in
theorem mk_factorsThrough {C D : AddSubgroup V} (le : C ≤ D) :
    FactorsThrough (QuotientAddGroup.mk : V → V ⧸ D) (QuotientAddGroup.mk : V → V ⧸ C) :=
  fun _ _ e => QuotientAddGroup.eq.2 (le (QuotientAddGroup.eq.1 e))

theorem logIndex_eq (C : AddSubgroup V) : logIndex C = log (Nat.card V) - log (Nat.card C) := by
  rw [← C.index_mul_card, Nat.cast_mul, log_mul (mod_cast C.index_ne_zero_of_finite)
    (mod_cast Nat.card_pos.ne'), add_sub_cancel_right, logIndex]

theorem logIndex_sub_le {A A' : AddSubgroup V} {ℓ : ℕ} {g : V} (h : ∀ x ∈ A, ∃ m < ℓ, x - m • g ∈ A') :
    logIndex A' - logIndex A ≤ log ℓ := by
  choose m lt mem using h
  have pos : 0 < ℓ := (lt 0 A.zero_mem).pos
  have le := Nat.card_le_card_of_injective
    (fun x : A => ((⟨_, lt x x.2⟩, ⟨_, mem x x.2⟩) : Fin ℓ × A')) fun x y e => by
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at e
      simpa [e.1] using e.2
  have := log_le_log (mod_cast Nat.card_pos) (Nat.cast_le (α := ℝ) |>.2 le)
  rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul, log_mul (by positivity) (mod_cast Nat.card_pos.ne')] at this
  linarith [logIndex_eq A, logIndex_eq A']

namespace Points

variable (P : Points) (C D : AddSubgroup V)

def infoMod : P.Point V := P.info (QuotientAddGroup.mk : V → V ⧸ C)

theorem norm_infoMod_sq : ‖P.infoMod C‖ ^ 2 = logIndex C :=
  (P.norm_info_sq (isUniform_mk C)).trans (logRange_mk C)

@[simp] theorem mass_infoMod : P.mass (P.infoMod C) = logIndex C :=
  (P.mass_info (isUniform_mk C)).trans (logRange_mk C)

theorem infoMod_coneAdd : P.infoMod C ∔ P.infoMod D = P.infoMod (C ⊓ D) ∔ P.infoMod (C ⊔ D) ∧
    ⟪P.infoMod C, P.infoMod D⟫ = logIndex (C ⊔ D) := by
  have same (x y : V) : (x : V ⧸ C ⊓ D) = y ↔ ((x : V ⧸ C), (x : V ⧸ D)) = ((y : V ⧸ C), (y : V ⧸ D)) := by
    simp [QuotientAddGroup.eq]
  simp only [infoMod]
  rw [P.info_congr same, ← logRange_mk]
  refine P.info_coneAdd_info (isUniform_mk D) (isUniform_mk _) ((isUniform_mk _).congr same)
    (mk_factorsThrough le_sup_left) (mk_factorsThrough le_sup_right) fun x y e => ?_
  obtain ⟨c, hc, d, hd, eq⟩ := AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 e)
  obtain rfl := eq_neg_add_iff_add_eq.1 eq
  exact ⟨x + c, by simpa, by simpa⟩

end Points

namespace Model

variable (M : Model) {s : Finset ℕ} {B w b X : ℝ} {A A' : AddSubgroup V}
  {C : ∀ p, M.Place p → AddSubgroup V}

theorem norm_sq_le_of_inf_eq (le : A' ≤ A) {J : ∀ p, M.Place p → Prop} [∀ p v, Decidable (J p v)]
    (h : ∀ p v, C p v ⊓ A = if J p v then A' else A) {η η' : M.Point V}
    (hη : M.IsBarycentre s B (fun p v => M.infoMod (C p v)) η)
    (hη' : M.IsBarycentre s B (fun p v => M.infoMod (C p v ⊔ A)) η') :
    ‖η‖ ^ 2 ≤ ‖η'‖ ^ 2 +
      (M.integral s fun p v => if J p v then 1 else 0) ^ 2 * (logIndex A' - logIndex A) := by
  obtain ⟨D, indep, same⟩ := (isUniform_mk A').exists_complement (isUniform_mk A) (mk_factorsThrough le)
  obtain ⟨n, e, he, he'⟩ := indep.exists_equiv
  have top : M.infoMod A = M.relabel e (M.sum (M.sum (M.whole _) 0) 0) := by
    rw [← M.info_fst, ← M.info_comp_fst]
    exact (M.relabel_info_eq e fun x y => by rw [he, he, Subtype.val_inj]).symm
  have bottom : M.infoMod A' = M.relabel e (M.sum (M.sum (M.whole _) (M.whole _)) 0) := by
    rw [M.sum_whole]
    exact M.info_eq e fun x y => by simp only [same, he, he', Subtype.val_inj, Prod.ext_iff]
  have first (p v) : ∃ a, M.infoMod (C p v ⊔ A) = M.relabel e (M.sum (M.sum a 0) 0) := by
    obtain ⟨g, hg⟩ := exists_eq_comp (mk_factorsThrough (le_sup_right : A ≤ C p v ⊔ A))
    refine ⟨M.info fun a => g a.1, ?_⟩
    rw [← M.info_comp_fst, ← M.info_comp_fst, Points.infoMod, hg]
    exact (M.relabel_info_eq e fun x y => by simp only [he]).symm
  choose a ha using first
  obtain ⟨ξ, hξ⟩ := M.exists_isBarycentre hη.prime hη.pos a
  obtain rfl := hη'.unique ((hξ.sum_zero.sum_zero.relabel e).congr fun p _ v => (ha p v).symm)
  have second := (M.isBarycentre_zero hη.prime hη.pos).coneAdd_smul (M.height_whole (Set.range D))
    (M.height_neg _) (M.isOpposite _) (fun _ _ _ => M.splits _) fun p v => if J p v then 1 else 0
  have key := hη.norm_le_dist (u := M.infoMod A) (fun _ _ _ => M.height_info _) (M.height_info _)
    (((hξ.coneAdd_whole.sum second).sum_zero.relabel e).congr fun p _ v => by
      rw [(M.infoMod_coneAdd _ _).1, ha, h, coneAdd_comm (a p v)]
      split_ifs <;>
        simp [top, bottom, ← Points.relabel_coneAdd, Points.sum_coneAdd_sum, EuclideanCone.zero_smul])
  have nonneg : 0 ≤ M.integral s fun p v => if J p v then 1 else 0 :=
    M.integral_nonneg fun _ _ _ => by positivity
  refine (pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) key 2).trans_eq ?_
  rw [← M.norm_infoMod_sq A, ← M.norm_infoMod_sq A', top, bottom]
  simp [← Points.relabel_smul, Points.smul_sum, Points.dist_sum_sq, dist_coneAdd_self,
    ← EuclideanCone.norm_def, EuclideanCone.norm_smul, Points.norm_sum_sq, mul_pow,
    apply_ite NNReal.toReal, nonneg]

def energy (C : ∀ p, M.Place p → AddSubgroup V) (w b X t : ℝ) (A : AddSubgroup V) : ℝ :=
  ‖M.barycentre (fun p v => M.infoMod (C p v ⊔ A)) w b X‖ ^ 2 -
    2 * t * (M.integral (window w X) fun p v => logIndex (C p v ⊔ A)) + t ^ 2 * logIndex A

structure IsPiece (ℓ : ℕ) (C : ∀ p, M.Place p → AddSubgroup V) (J : ∀ p, M.Place p → Prop)
    (A' A : AddSubgroup V) : Prop where
  le : A' ≤ A
  small : ∃ g, ∀ x ∈ A, ∃ m < ℓ, x - m • g ∈ A'
  avoids : ∀ p v, J p v → ∀ x ∈ A, x ∈ C p v → x ∈ A'
  covers : ∀ p v, ¬J p v → ∀ x ∈ A, ∃ y ∈ C p v, x - y ∈ A'

variable (hb : 0 < b) (hX : 0 < X)
include hb hX

theorem energy_le_of_le (le : ∀ p v, C p v ≤ A) (t : ℝ) :
    M.energy C w b X t A ≤ (weight (window w X) - t) ^ 2 * logIndex A := by
  have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _)
    ((M.isBarycentre (fun _ _ => M.infoMod A) w hb hX).norm_le fun _ _ _ => le_rfl) 2
  rw [mul_pow, M.norm_infoMod_sq] at this
  simp only [energy, sup_of_le_right (le _ _), integral_const]
  linarith

theorem energy_le_of_isPiece {ℓ : ℕ} {J : ∀ p, M.Place p → Prop} [∀ p v, Decidable (J p v)]
    (h : M.IsPiece ℓ C J A' A) (t : ℝ) : M.energy C w b X t A' ≤ M.energy C w b X t A +
      ((M.integral (window w X) fun p v => if J p v then 1 else 0) - t) ^ 2 * log ℓ := by
  have sup (p v) : C p v ⊔ A' ⊔ A = C p v ⊔ A := by rw [sup_assoc, sup_of_le_right h.le]
  have inf (p v) : (C p v ⊔ A') ⊓ A = if J p v then A' else A := by
    split_ifs with j
    · rw [sup_comm, sup_inf_assoc_of_le _ h.le]
      exact sup_of_le_left fun x hx => h.avoids p v j x hx.2 hx.1
    · refine inf_of_le_right fun x hx => ?_
      obtain ⟨y, hy, mem⟩ := h.covers p v j x hx
      simpa using AddSubgroup.add_mem_sup hy mem
  have mass (p v) : logIndex (C p v ⊔ A') =
      logIndex (C p v ⊔ A) + (if J p v then 1 else 0) * (logIndex A' - logIndex A) := by
    have := congrArg M.mass (M.infoMod_coneAdd (C p v ⊔ A') A).1
    simp only [Points.mass_coneAdd, Points.mass_infoMod, sup, inf] at this
    split_ifs at this ⊢ <;> linarith
  have := M.norm_sq_le_of_inf_eq h.le inf (M.isBarycentre _ w hb hX) (M.isBarycentre _ w hb hX)
  obtain ⟨g, hg⟩ := h.small
  grw [← logIndex_sub_le hg]
  simp only [energy, sup, mass, integral_add, integral_mul_const] at this ⊢
  linarith

theorem energy_le {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ a c : ℕ} (le : a ≤ c)
    (A : ℕ → Finset ι → AddSubgroup V) (next : ∀ j, A j univ = A (j + 1) ∅)
    (J : ι → ∀ p, M.Place p → Prop) [∀ i p v, Decidable (J i p v)]
    (h : ∀ j, a ≤ j → j < c → ∀ s, ∀ i ∉ s, M.IsPiece ℓ C (J i) (A j (insert i s)) (A j s)) (t : ℝ) :
    M.energy C w b X t (A c ∅) ≤ M.energy C w b X t (A a ∅) +
      (∑ i, ((M.integral (window w X) fun p v => if J i p v then 1 else 0) - t) ^ 2) *
        ((c - a) * log ℓ) := by
  induction c, le using Nat.le_induction with
  | base => simp
  | succ c le ih =>
    have level (s : Finset ι) : M.energy C w b X t (A c s) ≤ M.energy C w b X t (A c ∅) +
        (∑ i ∈ s, ((M.integral (window w X) fun p v => if J i p v then 1 else 0) - t) ^ 2) * log ℓ := by
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [sum_insert hi]
        linarith [M.energy_le_of_isPiece (w := w) hb hX (h c le c.lt_succ_self s i hi) t]
    rw [← next, Nat.cast_succ]
    linarith [level univ, ih fun j h₁ h₂ => h j h₁ (by omega)]

theorem norm_sq_le_of_coneAdd {z : ∀ p, M.Place p → M.Point V} (hz : ∀ p v, M.HeightLE (z p v) 0)
    (eq : ∀ p v, z p v ∔ M.infoMod A = M.infoMod (C p v)) :
    ‖M.barycentre z w b X‖ ^ 2 ≤ ‖M.barycentre (fun p v => M.infoMod (C p v)) w b X‖ ^ 2 -
      2 * weight (window w X) * (M.integral (window w X) fun p v => logIndex (C p v ⊔ A)) +
      weight (window w X) ^ 2 * logIndex A := by
  have h := M.isBarycentre (fun p v => M.infoMod (C p v)) w hb hX
  have nonneg : 0 ≤ weight (window w X) := by unfold weight; positivity
  have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) ((M.isBarycentre z w hb hX).norm_le_dist
    (u := M.infoMod A) (fun p _ => hz p) (M.height_info _) (h.congr fun p _ v => (eq p v).symm)) 2
  have test := h.test (u := M.infoMod A) (M.height_info _)
  simp only [EuclideanCone.inner_comm (M.infoMod A), (M.infoMod_coneAdd _ _).2] at test
  rw [dist_sq_eq, EuclideanCone.inner_smul_right, EuclideanCone.norm_smul, mul_pow,
    M.norm_infoMod_sq, coe_toNNReal _ nonneg] at this
  linarith [mul_le_mul_of_nonneg_left test nonneg]

end Model

section Figures

variable {ι : Type} [DecidableEq ι] {ℓ n j : ℕ} {s : Finset ι} {z : ι → ZMod (ℓ ^ n)} {i : ι}

def divisible (ℓ n j : ℕ) (s : Finset ι) : AddSubgroup (ι → ZMod (ℓ ^ n)) where
  carrier := {z | (∀ i, (ℓ : ZMod (ℓ ^ n)) ^ j ∣ z i) ∧ ∀ i ∈ s, (ℓ : ZMod (ℓ ^ n)) ^ (j + 1) ∣ z i}
  zero_mem' := by simp
  add_mem' h h' := ⟨fun i => (h.1 i).add (h'.1 i), fun i hi => (h.2 i hi).add (h'.2 i hi)⟩
  neg_mem' := by simp

omit [DecidableEq ι] in
theorem mem_divisible_empty : z ∈ divisible ℓ n j ∅ ↔ ∀ i, (ℓ : ZMod (ℓ ^ n)) ^ j ∣ z i := by
  simp [divisible]

theorem mem_divisible_insert : z ∈ divisible ℓ n j (insert i s) ↔
    z ∈ divisible ℓ n j s ∧ (ℓ : ZMod (ℓ ^ n)) ^ (j + 1) ∣ z i := by
  simp only [divisible, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, forall_mem_insert]
  tauto

omit [DecidableEq ι] in
theorem mem_divisible_of_dvd (h : ∀ i, (ℓ : ZMod (ℓ ^ n)) ^ (j + 1) ∣ z i) : z ∈ divisible ℓ n j s :=
  ⟨fun i => (pow_dvd_pow _ j.le_succ).trans (h i), fun i _ => h i⟩

omit [DecidableEq ι] in
theorem divisible_univ [Fintype ι] : divisible ℓ n j (univ : Finset ι) = divisible ℓ n (j + 1) ∅ :=
  AddSubgroup.ext fun _ => ⟨fun h => mem_divisible_empty.2 fun i => h.2 i (mem_univ i),
    fun h => mem_divisible_of_dvd h.1⟩

theorem sub_single_mem_divisible (h : z ∈ divisible ℓ n j s) {c : ZMod (ℓ ^ n)}
    (hc : (ℓ : ZMod (ℓ ^ n)) ^ (j + 1) ∣ z i - c) : z - Pi.single i c ∈ divisible ℓ n j (insert i s) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩ <;> obtain rfl | ne := eq_or_ne k i
  · simpa using (pow_dvd_pow _ j.le_succ).trans hc
  · simpa [ne] using h.1 k
  · simpa using hc
  · simpa [ne] using h.2 k (mem_of_mem_insert_of_ne hk ne)

theorem exists_figure [NeZero ℓ] (h : z ∈ divisible ℓ n j s) (i : ι) :
    ∃ m < ℓ, z - m • Pi.single i ((ℓ : ZMod (ℓ ^ n)) ^ j) ∈ divisible ℓ n j (insert i s) := by
  obtain ⟨c, hc⟩ := h.1 i
  obtain ⟨c, rfl⟩ := ZMod.natCast_zmod_surjective c
  refine ⟨c % ℓ, Nat.mod_lt _ (NeZero.pos ℓ), ?_⟩
  rw [← Pi.single_smul]
  refine sub_single_mem_divisible h ⟨(c / ℓ : ℕ), ?_⟩
  have := congrArg (Nat.cast (R := ZMod (ℓ ^ n))) (Nat.div_add_mod c ℓ)
  rw [hc, ← this]
  push_cast
  ring

end Figures

end FontaineMazurTheory.Traces
