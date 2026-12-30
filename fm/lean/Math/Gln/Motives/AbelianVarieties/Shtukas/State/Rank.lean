import Gln.Motives.AbelianVarieties.Shtukas.State.TameFlags
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
open AbelianMotives.Flags.U (cadd dil size pair len)

variable {I : Index} {S : I → System} {φ : Fibre I S}

section Flags
variable {Ω Ω' Γ : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Γ i)] [∀ i, Nonempty (Γ i)]
  {a b : K φ Ω} {a' b' : K φ Γ}

structure IsApproximableOfLengthZero (a : K φ Ω) : Prop where
  ok : IsApproximable a
  mean : len a = 0

theorem IsApproximableOfLengthZero.zero : IsApproximableOfLengthZero (0 : K φ Ω) := ⟨.zero, U.len_zero⟩
theorem IsApproximableOfLengthZero.add (h : IsApproximableOfLengthZero a) (k : IsApproximableOfLengthZero b) : IsApproximableOfLengthZero (cadd a b) := ⟨h.ok.add k.ok, by simp [h.mean, k.mean]⟩
theorem IsApproximableOfLengthZero.smul (h : IsApproximableOfLengthZero a) {c : ℝ} (hc : 0 ≤ c) : IsApproximableOfLengthZero (dil c a) := ⟨h.ok.smul c, by simp [U.len_dil hc, h.mean]⟩
theorem IsApproximableOfLengthZero.move (h : IsApproximableOfLengthZero a) (e : ∀ i, Ω i ≃ Ω' i) : IsApproximableOfLengthZero (mv e a) := ⟨h.ok.move e, by simp [h.mean]⟩
theorem IsApproximableOfLengthZero.oplus (h : IsApproximableOfLengthZero a) (k : IsApproximableOfLengthZero a') : IsApproximableOfLengthZero (op a a') := ⟨h.ok.oplus k.ok, by simp [h.mean, k.mean]⟩

theorem IsApproximableOfLengthZero.pair_op (ha : IsApproximableOfLengthZero a) (ha' : IsApproximable a') (hb : IsApproximableOfLengthZero b) (hb' : IsApproximable b') :
    pair (op a a') (op b b') = pair a b + pair a' b' := by
  simp [State.pair_op ha.ok ha' hb.ok hb', ha.mean, hb.mean]

theorem op_inj (ha : IsApproximableOfLengthZero a) (ha' : IsApproximable a') (hb : IsApproximableOfLengthZero b) (hb' : IsApproximable b') : op a a' = op b b' ↔ a = b ∧ a' = b' := by
  have : dist (op a a') (op b b') ^ 2 = dist a b ^ 2 + dist a' b' ^ 2 := by
    simp only [U.dist_sq_eq, ← U.pair_self, ha.pair_op ha' ha ha', ha.pair_op ha' hb hb', hb.pair_op hb' hb hb']; ring
  rw [← dist_eq_zero, ← sq_eq_zero_iff, this, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

theorem mv_ext {e f : ∀ i, Ω i ≃ Ω' i} (h : ∀ i x, e i x = f i x) (a : K φ Ω) : mv e a = mv f a :=
  congrArg (mv · a) (funext fun i => Equiv.ext (h i))

theorem mv_symm (e : ∀ i, Ω i ≃ Ω' i) (a : K φ Ω) : mv (fun i => (e i).symm) (mv e a) = a := by
  simp only [mv_mv, Equiv.self_trans_symm, mv_refl]

theorem fix_conj (e : ∀ i, Ω i ≃ Ω' i) {f : ∀ i, Ω i ≃ Ω i} {g : ∀ i, Ω' i ≃ Ω' i} (h : ∀ i x, g i (e i x) = e i (f i x)) :
    mv g (mv e a) = mv e a ↔ mv f a = a := by
  rw [mv_mv, mv_ext (f := fun i => (f i).trans (e i)) (by exact h), ← mv_mv]
  exact (Function.LeftInverse.injective (mv_symm e)).eq_iff

end Flags

variable {X X' X'' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)]

def wh (φ : Fibre I S) (X : I → Type) (t : ℝ) : K φ X := pt φ fun i => (S i).whole (X i) t

def qt (φ : Fibre I S) (D : ∀ i, AddSubgroup (X i)) : K φ X := pt φ fun i => (S i).quot (D i)

def IsShearInvariantPair (a : K φ X) (b : K φ X') (f : ∀ i, X i →+ X' i) : Prop := mv (fun i => shear (f i)) (op a b) = op a b

def rank (a : K φ X) (D : ∀ i, AddSubgroup (X i)) : ℝ := -pair a (qt φ D)

def idx (D : ∀ i, AddSubgroup (X i)) : ℝ := I.lim fun i => Real.log (D i).index / I.U i

structure IsStateFlag (a : K φ X) : Prop where
  fl : IsApproximableOfLengthZero a
  sample : I.Sample X
  self : IsShearInvariantPair a a fun _ => .id _
  zero : IsShearInvariantPair 0 a fun _ => .id _
  whole : ∃ t > 0, IsShearInvariantPair a (wh φ X (-t)) fun _ => .id _
  cancel : pair a (wh φ X 1) + pair a (wh φ X (-1)) = 0

variable [∀ i, Finite (X i)] [∀ i, Finite (X' i)] [∀ i, Finite (X'' i)] {a a₁ : K φ X} {b b₁ : K φ X'} {c : K φ X''}
  {f f' : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i} {A D : ∀ i, AddSubgroup (X i)} {B : ∀ i, AddSubgroup (X' i)} {s t : ℝ}

@[simp] theorem parameterFlag_zero : wh φ X 0 = 0 := by simp [wh]
@[simp] theorem qt_const_top : qt φ (X := X) (fun _ => ⊤) = 0 := by simp [qt]
@[simp] theorem qt_const_bot_eq_wh_one : qt φ (fun _ => ⊥) = wh φ X 1 := by simp [qt, wh]

section
variable (h : I.Sample X)
include h

theorem fl_wh_holds (t) : IsApproximableOfLengthZero (wh φ X t) := ⟨approximable_pt_of_tame (tame_whole h t), (centred_iff (tame_whole h t).normed).1 (by simp [Index.Centred])⟩

theorem fl_qt_holds (D) : IsApproximableOfLengthZero (qt φ (X := X) D) :=
  ⟨approximable_pt_of_tame (tame_quot h D), (centred_iff (tame_quot h D).normed).1 (by simp [Index.Centred])⟩

theorem dilate_parameterFlag (hs : 0 ≤ s) (t) : dil s (wh φ X t) = wh φ X (s * t) := by
  simp only [wh, ← pt_dil (tame_whole h t).normed hs, System.dil_whole _ _ hs]

theorem transport_parameterFlag (e : ∀ i, X i ≃ Z i) (t) : mv e (wh φ X t) = wh φ Z t := by
  simp only [wh, ← pt_move e (tame_whole h t).normed, System.move_whole]

theorem oplus_parameterFlag (h' : I.Sample X') (t) : op (wh φ X t) (wh φ X' t) = wh φ _ t := by
  simp only [wh, ← pt_oplus (tame_whole h t).normed (tame_whole h' t).normed, System.oplus_whole]

theorem oplus_quotientFlag (h' : I.Sample X') (A B) : op (qt φ (X := X) A) (qt φ (X := X') B) = qt φ fun i => (A i).prod (B i) := by
  simp only [qt, ← pt_oplus (tame_quot h A).normed (tame_quot h' B).normed, System.oplus_quot]

theorem transport_quotientFlag (e : ∀ i, X i ≃+ Z i) (B : ∀ i, AddSubgroup (Z i)) :
    mv (fun i => (e i).toEquiv) (qt φ fun i => (B i).comap (e i).toAddMonoidHom) = qt φ B := by
  rw [qt, ← pt_move _ (tame_quot h _).normed]
  exact congrArg _ (funext fun i => by rw [System.move_quot, AddSubgroup.map_comap_eq_self_of_surjective (e i).surjective])

theorem cadd_wh_wh_eq_wh_add (s t) : cadd (wh φ X s) (wh φ X t) = wh φ X (s + t) :=
  (pt_sum (.of_red fun _ _ => by simp [System.whole_add_whole₂]) (tame_whole h s).normed (tame_whole h t).normed).symm

theorem pair_quotientFlag_parameterFlag (D t) : pair (qt φ D) (wh φ X t) = t * idx D := by
  rw [qt, wh, pair_pt (tame_quot h D).normed (tame_whole h t).normed,
    Fibre.pairing_eq_lim (a := fun i => t * Real.log (D i).index) (by simp [System.pair_quot_whole])]
  simp only [mul_div_assoc]
  exact (bounded_index h D).lim_const_mul t

theorem pair_quotientFlag (A D) : pair (qt φ (X := X) A) (qt φ D) = idx fun i => A i ⊔ D i := by
  rw [qt, qt, pair_pt (tame_quot h A).normed (tame_quot h D).normed]
  exact Fibre.pairing_eq_lim (by simp [System.pair_quot])

theorem size_quotientFlag (D) : size (qt φ (X := X) D) ^ 2 = idx D := by simpa using pair_quotientFlag (φ := φ) h D D

theorem cadd_qt_left (A D) : cadd (qt φ (X := X) A) (qt φ D) = cadd (qt φ fun i => A i ⊓ D i) (qt φ fun i => A i ⊔ D i) := by
  have (A D : ∀ i, AddSubgroup (X i)) : cadd (qt φ A) (qt φ D) = pt φ fun i => (((S i).quot (A i)) + ((S i).quot (D i))) :=
    (pt_sum (.of_red fun _ _ => (System.Hom.flag_add₂ _ (by simp [System.pair_quot])).symm)
      (tame_quot h A).normed (tame_quot h D).normed).symm
  rw [this, this]; exact congrArg _ (funext fun i => System.quot_add_quot₂ ..)

end

theorem flag_add_add_cancel {C : Type*} [Cone C] {y z z' : C} (o : cadd z z' = 0) (h : pair y z + pair y z' = 0) :
    cadd (cadd y z) z' = y := by
  have l := U.pair_coneAdd_left z z'
  have r := U.pair_coneAdd_right z z'
  have u := U.pair_coneAdd₂ z z' (cadd y z)
  rw [o, U.pair_zero_left] at l r u
  rw [U.pair_comm z, U.pair_comm z', U.pair_coneAdd_right] at u
  refine (U.eq_coneAdd ?_).symm
  rw [U.size_sq_coneAdd, U.pair_coneAdd_left, U.pair_comm z' y]
  linarith

theorem pair_cadd_eq_pair_add_pair {C : Type*} [Cone C] {y z z' w : C} (o : cadd z z' = 0) (h : pair y z + pair y z' = 0)
    (k : pair w z + pair w z' = 0) : pair w (cadd y z) = pair w y + pair w z := by
  have u := U.pair_coneAdd₂ (cadd y z) z' w
  have v := U.pair_coneAdd₂ y z w
  rw [flag_add_add_cancel o h] at u
  simp only [U.pair_comm w] at *
  linarith

theorem IsShearInvariantPair.ext (m : IsShearInvariantPair a b f) (h : ∀ i x, f i x = f' i x) : IsShearInvariantPair a b f' :=
  (funext fun i => AddMonoidHom.ext (h i) : f = f') ▸ m

theorem IsShearInvariantPair.add (m : IsShearInvariantPair a b f) (m' : IsShearInvariantPair a b f') : IsShearInvariantPair a b fun i => f i + f' i := by
  refine Eq.trans ?_ ((congrArg (mv fun i => shear (f' i)) m).trans m')
  rw [mv_mv]; exact mv_ext (by simp [add_assoc]) _

theorem IsShearInvariantPair.neg (m : IsShearInvariantPair a b f) : IsShearInvariantPair a b fun i => -f i :=
  Eq.trans (by rw [m]; exact mv_ext (by simp [sub_eq_add_neg]) _) (mv_symm (fun i => shear (f i)) (op a b))

theorem IsShearInvariantPair.smul (m : IsShearInvariantPair a b f) (t : ℝ) : IsShearInvariantPair (dil t a) (dil t b) f := by rw [IsShearInvariantPair, ← dil_op, mv_dil, m]

theorem IsShearInvariantPair.sum (m : IsShearInvariantPair a b f) (m₁ : IsShearInvariantPair a₁ b₁ f) (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (ha₁ : IsApproximableOfLengthZero a₁) (hb₁ : IsApproximableOfLengthZero b₁) :
    IsShearInvariantPair (cadd a a₁) (cadd b b₁) f := by rw [IsShearInvariantPair, ← cadd_op_op_comm ha.ok hb.ok ha₁.ok hb₁.ok, mv_cadd_distrib, m, m₁]

theorem isShearInvariantPair_zero_zero (f : ∀ i, X i →+ X' i) : IsShearInvariantPair (0 : K φ X) 0 f := by simp [IsShearInvariantPair]

theorem IsShearInvariantPair.source (m : IsShearInvariantPair a b f) (e : ∀ i, X i ≃ Z i) (g : ∀ i, Z i →+ X' i) (h : ∀ i x, g i (e i x) = f i x) :
    IsShearInvariantPair (mv e a) b g := by
  rw [IsShearInvariantPair, ← mv_refl b, op_mv]
  exact (fix_conj _ (by simp [h])).2 m

theorem IsShearInvariantPair.target (m : IsShearInvariantPair a b f) (e : ∀ i, X' i ≃+ Z i) :
    IsShearInvariantPair a (mv (fun i => (e i).toEquiv) b) fun i => (e i).toAddMonoidHom.comp (f i) := by
  rw [IsShearInvariantPair, ← mv_refl a, op_mv]
  exact (fix_conj _ (by simp)).2 m

theorem snd_iff (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) : (IsShearInvariantPair (op a b) c fun i => (g i).comp (.snd _ _)) ↔ IsShearInvariantPair b c g := by
  rw [IsShearInvariantPair, ← fix_conj (fun _ => .prodAssoc _ _ _) (g := fun i => (Equiv.refl _).prodCongr (shear (g i))) (by intros; rfl),
    op_assoc ha.ok hb.ok hc.ok, ← op_mv, mv_refl, op_inj ha ((hb.oplus hc).ok.move _) ha (hb.oplus hc).ok]
  exact and_iff_right rfl

theorem fst_iff (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) : (IsShearInvariantPair (op b a) c fun i => (g i).comp (.fst _ _)) ↔ IsShearInvariantPair b c g := by
  rw [← snd_iff ha hb hc]
  constructor <;> intro m <;> rw [← op_comm] <;> exact m.source _ _ fun _ _ => rfl

theorem IsShearInvariantPair.inl (m : IsShearInvariantPair a b f) (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) :
    IsShearInvariantPair a (op b c) fun i => (AddMonoidHom.inl _ _).comp (f i) := by
  rw [IsShearInvariantPair, ← op_assoc ha.ok hb.ok hc.ok, fix_conj _ (f := fun i => (shear (f i)).prodCongr (.refl _)) (by simp), ← op_mv,
    mv_refl, m]

theorem IsShearInvariantPair.inr (m : IsShearInvariantPair a b f) (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) :
    IsShearInvariantPair a (op c b) fun i => (AddMonoidHom.inr _ _).comp (f i) := by
  rw [← op_comm]; exact (m.inl ha hb hc).target fun _ => .prodComm

theorem IsShearInvariantPair.comp (k : IsShearInvariantPair b c g) (m : IsShearInvariantPair a b f) (ha : IsApproximableOfLengthZero a) (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) : IsShearInvariantPair a c fun i => (g i).comp (f i) := by
  have p := (snd_iff ha hb hc).2 k
  have q := p.source (fun i => shear (f i)) (fun i => (g i).comp (.snd _ _ - (f i).comp (.fst _ _))) (by simp)
  rw [m] at q
  exact (fst_iff hb ha hc).1 ((p.add q.neg).ext (by simp))

theorem IsShearInvariantPair.oplus [∀ i, Finite (Z i)] {d : K φ Z} {k : ∀ i, X'' i →+ Z i} (m : IsShearInvariantPair a b f) (n : IsShearInvariantPair c d k) (ha : IsApproximableOfLengthZero a)
    (hb : IsApproximableOfLengthZero b) (hc : IsApproximableOfLengthZero c) (hd : IsApproximableOfLengthZero d) : IsShearInvariantPair (op a c) (op b d) fun i => (f i).prodMap (k i) :=
  ((((fst_iff hc ha hb).2 m).inl (ha.oplus hc) hb hd).add (((snd_iff ha hc hd).2 n).inr (ha.oplus hc) hd hb)).ext
    (by simp)

theorem mo_wh_wh_of_le (h : I.Sample X) (h' : I.Sample X') (le : t ≤ s) (f) : IsShearInvariantPair (wh φ X s) (wh φ X' t) f := by
  have p : IsShearInvariantPair (wh φ X t) (wh φ X' t) f := by rw [IsShearInvariantPair, oplus_parameterFlag h h', transport_parameterFlag (h.prod h')]
  have q : IsShearInvariantPair (wh φ X 1) 0 f := by
    rw [IsShearInvariantPair, ← qt_const_bot_eq_wh_one, ← qt_const_top, oplus_quotientFlag h h']
    exact transport_quotientFlag (h.prod h') (fun i => { shear (f i) with map_add' := by intros; simp; abel }) fun _ => .prod ⊥ ⊤
  have := p.sum (q.smul (s - t)) (fl_wh_holds h _) (fl_wh_holds h' _) ((fl_wh_holds h _).smul (by linarith)) (IsApproximableOfLengthZero.zero.smul (by linarith))
  simpa [dilate_parameterFlag h (sub_nonneg.2 le), cadd_wh_wh_eq_wh_add h] using this

theorem IsStateFlag.isShearInvariantPair_zero_left (h : IsStateFlag b) (f : ∀ i, X i →+ X' i) : IsShearInvariantPair 0 b f := h.zero.comp (isShearInvariantPair_zero_zero f) .zero .zero h.fl

theorem IsStateFlag.pair_parameterFlag (h : IsStateFlag a) (t) : pair a (wh φ X t) = t * pair a (wh φ X 1) := by
  rcases le_total 0 t with p | p
  · rw [← U.pair_dil_right p, dilate_parameterFlag h.sample p, mul_one]
  · have := U.pair_dil_right (neg_nonneg.2 p) a (wh φ X (-1))
    rw [dilate_parameterFlag h.sample (neg_nonneg.2 p), neg_mul_neg, mul_one] at this
    linear_combination this - t * h.cancel

theorem isStateFlag_parameterFlag (h : I.Sample X) (ht : 0 ≤ t) : IsStateFlag (wh φ X (-t)) := by
  refine ⟨fl_wh_holds h _, h, mo_wh_wh_of_le h h le_rfl _, parameterFlag_zero (φ := φ) (X := X) ▸ mo_wh_wh_of_le h h (by linarith) _,
    ⟨t + 1, by linarith, mo_wh_wh_of_le h h (by linarith) _⟩, ?_⟩
  have := U.pair_coneAdd_left (wh φ X (-1)) (wh φ X 1)
  rw [cadd_wh_wh_eq_wh_add h, neg_add_cancel, parameterFlag_zero, U.pair_zero_left] at this
  rw [← mul_neg_one t, ← dilate_parameterFlag h ht, U.pair_dil_left ht, U.pair_dil_left ht, U.pair_self]
  linear_combination -t * this

theorem st_zero (h : I.Sample X) : IsStateFlag (0 : K φ X) := by simpa using isStateFlag_parameterFlag (φ := φ) h le_rfl

theorem IsStateFlag.smul (h : IsStateFlag a) (ht : 0 ≤ t) : IsStateFlag (dil t a) := by
  rcases ht.eq_or_lt with rfl | p
  · simpa using st_zero h.sample
  obtain ⟨s, hs, m⟩ := h.whole
  exact ⟨h.fl.smul ht, h.sample, h.self.smul t, by simpa using h.zero.smul t,
    ⟨t * s, by positivity, by simpa [dilate_parameterFlag h.sample ht] using m.smul t⟩,
    by simp only [U.pair_dil_left ht, ← mul_add, h.cancel, mul_zero]⟩

theorem IsStateFlag.add (h : IsStateFlag a) (k : IsStateFlag a₁) : IsStateFlag (cadd a a₁) := by
  obtain ⟨⟨s, hs, m⟩, t, ht, n⟩ := And.intro h.whole k.whole
  refine ⟨h.fl.add k.fl, h.sample, h.self.sum k.self h.fl h.fl k.fl k.fl,
    by simpa using h.zero.sum k.zero .zero h.fl .zero k.fl, ⟨s + t, by linarith, ?_⟩, ?_⟩
  · rw [neg_add, ← cadd_wh_wh_eq_wh_add h.sample]; exact m.sum n h.fl (fl_wh_holds h.sample _) k.fl (fl_wh_holds h.sample _)
  have u := U.pair_coneAdd₂ (wh φ X 1) (wh φ X (-1)) (cadd a a₁)
  rw [cadd_wh_wh_eq_wh_add h.sample, add_neg_cancel, parameterFlag_zero, U.pair_zero_left, U.pair_comm, U.pair_comm (wh ..)] at u
  linarith [U.pair_coneAdd₂ a a₁ (wh φ X 1), U.pair_coneAdd₂ a a₁ (wh φ X (-1)), h.cancel, k.cancel]

theorem IsStateFlag.oplus (h : IsStateFlag a) (k : IsStateFlag b) : IsStateFlag (op a b) := by
  obtain ⟨⟨s, hs, m⟩, t, ht, n⟩ := And.intro h.whole k.whole
  have w := fl_wh_holds (φ := φ) h.sample
  have w' := fl_wh_holds (φ := φ) k.sample
  refine ⟨h.fl.oplus k.fl, h.sample.prod k.sample, h.self.oplus k.self h.fl h.fl k.fl k.fl, ?_, ⟨s + t, by linarith, ?_⟩, ?_⟩
  · rw [← op_zero]; exact h.zero.oplus k.zero .zero h.fl .zero k.fl
  · rw [← oplus_parameterFlag h.sample k.sample]
    exact ((mo_wh_wh_of_le h.sample h.sample (by linarith) fun _ => .id _).comp m h.fl (w _) (w _)).oplus
      ((mo_wh_wh_of_le k.sample k.sample (by linarith) fun _ => .id _).comp n k.fl (w' _) (w' _)) h.fl (w _) k.fl (w' _)
  · simp only [← oplus_parameterFlag h.sample k.sample, h.fl.pair_op k.fl.ok (w _) (w' _).ok]
    linarith [h.cancel, k.cancel]

theorem IsStateFlag.move (h : IsStateFlag a) (e : ∀ i, X i ≃+ X' i) : IsStateFlag (mv (fun i => (e i).toEquiv) a) := by
  have m {a a₁ : K φ X} (m : IsShearInvariantPair a a₁ fun _ => .id _) := (m.target e).source (fun i => (e i).toEquiv) (fun _ => .id _) fun _ _ => rfl
  have w := transport_parameterFlag (φ := φ) h.sample fun i => (e i).toEquiv
  exact ⟨h.fl.move _, h.sample.of_equiv fun i => (e i).toEquiv, m h.self, by simpa only [mv_zero] using m h.zero,
    h.whole.imp fun t p => ⟨p.1, w (-t) ▸ m p.2⟩, by simpa only [← w, pair_mv] using h.cancel⟩

theorem IsStateFlag.isShearInvariantPair_dilate_id_of_le (h : IsStateFlag a) (hs : 0 ≤ s) (le : s ≤ t) : IsShearInvariantPair (dil s a) (dil t a) fun _ => .id _ := by
  have p := sub_nonneg.2 le
  simpa [← U.dil_add hs p] using (h.smul hs).self.sum (h.smul p).zero (h.fl.smul hs) (h.fl.smul hs) .zero (h.fl.smul p)

theorem IsStateFlag.add_parameterFlag_cancel (h : IsStateFlag a) (t) : cadd (cadd a (wh φ X (-t))) (wh φ X t) = a :=
  flag_add_add_cancel (by simp [cadd_wh_wh_eq_wh_add h.sample]) (by rw [h.pair_parameterFlag, h.pair_parameterFlag t]; ring)

@[simp] theorem rank_top : rank a (fun _ => ⊤) = 0 := by simp [rank]
@[simp] theorem rank_zero : rank (0 : K φ X) D = 0 := by simp [rank]

theorem rank_dil (ht : 0 ≤ t) : rank (dil t a) D = t * rank a D := by simp [rank, U.pair_dil_left ht]

theorem rank_ext (h : ∀ i x, x ∈ A i ↔ x ∈ D i) : rank a A = rank a D :=
  congrArg _ (funext fun i => AddSubgroup.ext (h i))

theorem IsStateFlag.rank_op (h : IsStateFlag a) (k : IsStateFlag b) (A B) : rank a A + rank b B = rank (op a b) fun i => (A i).prod (B i) := by
  simp only [rank, ← oplus_quotientFlag h.sample k.sample, h.fl.pair_op k.fl.ok (fl_qt_holds h.sample _) (fl_qt_holds k.sample _).ok, neg_add]

theorem rank_mv (h : I.Sample X) (e : ∀ i, X i ≃+ Z i) (a : K φ X) (B) :
    rank (mv (fun i => (e i).toEquiv) a) B = rank a fun i => (B i).comap (e i).toAddMonoidHom := by
  rw [rank, ← transport_quotientFlag h e, pair_mv, rank]

def shearAdd {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (f : X →+ X') : X × X' ≃+ X × X' :=
  { shear f with map_add' := by intros; simp; abel }

@[simp] theorem shearAdd_apply {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (f : X →+ X') (x) :
    shearAdd f x = (x.1, x.2 + f x.1) := rfl

theorem IsStateFlag.triangle (h : IsStateFlag a) (k : IsStateFlag b) (Q : ∀ i, AddSubgroup (X i × X' i)) :
    (rank a fun i => (Q i).comap (.inl _ _)) + (rank b fun i => (Q i).map (.snd _ _)) ≤ rank (op a b) Q := by
  have u := U.pair_coneAdd₂ (qt φ Q) (qt φ fun _ => .prod ⊤ ⊥) (op a b)
  have e₁ (i) : Q i ⊓ .prod ⊤ ⊥ = ((Q i).comap (.inl _ _)).prod ⊥ := by
    ext ⟨x, y⟩; simp +contextual [AddSubgroup.mem_prod]
  have e₂ (i) : Q i ⊔ .prod ⊤ ⊥ = .prod ⊤ ((Q i).map (.snd _ _)) := by
    rw [AddSubgroup.top_prod, AddSubgroup.top_prod, AddSubgroup.comap_map_eq]; rfl
  have q := fl_qt_holds (φ := φ) h.sample
  have q' := fl_qt_holds (φ := φ) k.sample
  rw [cadd_qt_left (h.sample.prod k.sample)] at u
  simp only [e₁, e₂, ← oplus_quotientFlag h.sample k.sample, U.pair_comm _ (op a b)] at u
  rw [cadd_op_op_comm (q _).ok (q' _).ok (q _).ok (q' _).ok, h.fl.pair_op k.fl.ok (q _) (q' _).ok,
    h.fl.pair_op k.fl.ok ((q _).add (q _)) ((q' _).add (q' _)).ok, qt_const_top, qt_const_bot_eq_wh_one, U.coneAdd_zero₂, U.pair_zero_right, U.coneAdd_comm₂,
    pair_cadd_eq_pair_add_pair (z' := wh φ X' (-1)) (by simp [cadd_wh_wh_eq_wh_add k.sample]) (by simp [pair_quotientFlag_parameterFlag k.sample]) k.cancel] at u
  simp only [rank]
  linarith

theorem IsShearInvariantPair.rank_le' (m : IsShearInvariantPair a b f) (h : IsStateFlag a) (k : IsStateFlag b) (A B) :
    (rank a fun i => A i ⊓ (B i).comap (f i)) + (rank b fun i => B i ⊔ (A i).map (f i)) ≤ rank a A + rank b B := by
  have r := rank_mv (h.sample.prod k.sample) (fun i => shearAdd (f i)) (op a b) fun i => (A i).prod (B i)
  rw [show mv (fun i => (shearAdd (f i)).toEquiv) (op a b) = op a b from m] at r
  rw [h.rank_op k A B, r]
  refine le_of_eq_of_le (congrArg₂ _ (rank_ext ?_) (rank_ext fun i y => ?_)) (h.triangle k _)
  · simp [AddSubgroup.mem_prod]
  · rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨z, hz, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(-x, z + f i x), ⟨(A i).neg_mem hx, by simpa⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨y + f i x, hy, _, ⟨-x, neg_mem hx, rfl⟩, by simp⟩

theorem IsStateFlag.rank_anti (h : IsStateFlag a) (le : ∀ i, A i ≤ D i) : rank a D ≤ rank a A := by
  simpa [← AddMonoidHom.range_eq_map, sup_of_le_right (le _)] using (h.isShearInvariantPair_zero_left fun i => (D i).subtype).rank_le'
    (st_zero (h.sample.of_injective _ fun _ => Subtype.val_injective)) h (fun _ => ⊤) A

theorem IsStateFlag.rank_nonneg (h : IsStateFlag a) (D) : 0 ≤ rank a D := rank_top.ge.trans (h.rank_anti fun _ => le_top)

theorem IsShearInvariantPair.rank_le (m : IsShearInvariantPair a b f) (h : IsStateFlag a) (k : IsStateFlag b) (B) : (rank a fun i => (B i).comap (f i)) ≤ rank b B := by
  have := m.rank_le' h k (fun _ => ⊤) B
  simp only [top_inf_eq, rank_top] at this
  linarith [k.rank_nonneg fun i => B i ⊔ .map (f i) ⊤]

theorem IsStateFlag.rank_bot (h : IsStateFlag a) : rank a (fun _ => ⊥) = pair a (wh φ X (-1)) := by
  rw [rank, qt_const_bot_eq_wh_one]; linarith [h.cancel]

theorem IsStateFlag.rank_add_bot (h : IsStateFlag a) (k : IsStateFlag a₁) : rank (cadd a a₁) (fun _ => ⊥) = rank a (fun _ => ⊥) + rank a₁ fun _ => ⊥ := by
  simp only [rank, qt_const_bot_eq_wh_one]
  linarith [U.pair_coneAdd₂ a a₁ (wh φ X 1), U.pair_coneAdd₂ a a₁ (wh φ X (-1)), h.cancel, k.cancel, (h.add k).cancel]

theorem IsStateFlag.rank_add_parameterFlag (h : IsStateFlag a) (t D) : rank (cadd a (wh φ X (-t))) D = rank a D + t * idx D := by
  rw [rank, U.pair_comm, pair_cadd_eq_pair_add_pair (z' := wh φ X t) (by simp [cadd_wh_wh_eq_wh_add h.sample]) (by rw [h.pair_parameterFlag, h.pair_parameterFlag t]; ring)
    (by simp [pair_quotientFlag_parameterFlag h.sample]), pair_quotientFlag_parameterFlag h.sample, rank, U.pair_comm]
  ring

theorem IsStateFlag.isShearInvariantPair_iff_rank_le (h : IsStateFlag a) (k : IsStateFlag b) (f) :
    IsShearInvariantPair a b f ↔ (rank (op a b) fun i => ((f i).coprod (.id _)).ker) ≤ rank b fun _ => ⊥ := by
  have r : rank (mv (fun i => shear (f i)) (op a b)) (fun _ => .prod ⊤ ⊥) = rank (op a b) fun i => ((f i).coprod (.id _)).ker :=
    (rank_mv (h.sample.prod k.sample) (fun i => shearAdd (f i)) ..).trans (rank_ext (by simp [AddSubgroup.mem_prod, add_comm]))
  have r' := h.rank_op k (fun _ => ⊤) fun _ => ⊥
  rw [rank_top, zero_add] at r'
  rw [← r, r']
  refine ⟨fun m => by rw [m], fun le => ?_⟩
  obtain ⟨t, ht, m⟩ := h.whole
  have w := fl_wh_holds (φ := φ) k.sample
  have m₀ := (k.isShearInvariantPair_zero_left f).sum ((mo_wh_wh_of_le h.sample k.sample le_rfl f).comp m h.fl (fl_wh_holds h.sample _) (w _)) .zero k.fl h.fl (w _)
  rw [U.zero_coneAdd₂] at m₀
  have e : cadd (op a (cadd b (wh φ X' (-t)))) (dil t (qt φ fun _ => .prod ⊤ ⊥)) = op a b := by
    rw [← oplus_quotientFlag h.sample k.sample, qt_const_top, qt_const_bot_eq_wh_one, dil_op, U.dil_zero, dilate_parameterFlag k.sample ht.le, mul_one,
      cadd_op_op_comm h.fl.ok (k.fl.add (w _)).ok .zero (w _).ok, U.coneAdd_zero₂, k.add_parameterFlag_cancel]
  have p := pair_mv (op a (cadd b (wh φ X' (-t)))) (op a b) fun i => shear (f i)
  rw [m₀] at p
  have s := U.size_sq_coneAdd (op a (cadd b (wh φ X' (-t)))) (dil t (qt φ fun _ => .prod ⊤ ⊥))
  have l := U.pair_coneAdd_left (op a (cadd b (wh φ X' (-t)))) (dil t (qt φ fun _ => .prod ⊤ ⊥))
  have l' := U.pair_coneAdd_right (op a (cadd b (wh φ X' (-t)))) (dil t (qt φ fun _ => .prod ⊤ ⊥))
  rw [e] at s l l'
  refine (U.eq_coneAdd ?_).trans e
  rw [U.pair_dil_right ht.le (op a b)] at l'
  rw [U.pair_dil_left ht.le, U.pair_comm (qt ..), size_mv, p, U.pair_comm _ (op a b)]
  have := mul_le_mul_of_nonneg_left le ht.le
  simp only [rank] at this
  linarith

theorem IsShearInvariantPair.eq (m : IsShearInvariantPair a a₁ fun _ => .id _) (m' : IsShearInvariantPair a₁ a fun _ => .id _) (h : IsApproximableOfLengthZero a) (k : IsApproximableOfLengthZero a₁) : a = a₁ := by
  have e : mv (fun _ => shear (.id _)) (mv (fun _ => .prodComm _ _) (mv (fun _ => shear (-.id _))
      (mv (fun _ => .prodComm _ _) (mv (fun _ => shear (.id _)) (op a a₁))))) = op a a₁ := by
    rw [m, op_comm, m'.neg, op_comm, m]
  refine ((op_inj (k.move fun _ => .neg _) h.ok h k.ok).1 (Eq.trans ?_ e)).2
  conv_lhs => rw [← mv_refl a, op_mv, ← op_comm]
  simp only [mv_mv]
  exact mv_ext (by simp) _

structure IsFibreBox (a : K φ X) (D : ∀ i, AddSubgroup (X i)) : Prop where
  st : IsStateFlag a
  opp : cadd a (qt φ D) = 0

theorem IsFibreBox.rank_eq (h : IsFibreBox a D) : rank a D = idx D := by
  have := U.pair_coneAdd_right a (qt φ D)
  rw [h.opp, U.pair_zero_left, size_quotientFlag h.st.sample] at this
  rw [rank]; linarith

theorem IsFibreBox.size_eq (h : IsFibreBox a D) : size a ^ 2 = idx D := by
  have := U.pair_coneAdd_left a (qt φ D)
  rw [h.opp, U.pair_zero_left] at this
  rw [← h.rank_eq, rank]; linarith

theorem IsFibreBox.rank_bot (h : IsFibreBox a D) : rank a (fun _ => ⊥) = idx D := by
  refine le_antisymm ?_ (h.rank_eq.ge.trans (h.st.rank_anti fun _ => bot_le))
  have := U.pair_coneAdd₂ a (qt φ D) (wh φ X (-1))
  rw [h.opp, U.pair_zero_left, pair_quotientFlag_parameterFlag h.st.sample] at this
  rw [h.st.rank_bot]; linarith

theorem IsFibreBox.oplus (h : IsFibreBox a D) (k : IsFibreBox b B) : IsFibreBox (op a b) fun i => (D i).prod (B i) := ⟨h.st.oplus k.st, by
  rw [← oplus_quotientFlag h.st.sample k.st.sample, cadd_op_op_comm h.st.fl.ok k.st.fl.ok (fl_qt_holds h.st.sample _).ok (fl_qt_holds k.st.sample _).ok,
    h.opp, k.opp, op_zero]⟩

theorem bx_wh_neg_one_bot (h : I.Sample X) : IsFibreBox (wh φ X (-1)) fun _ => ⊥ := ⟨isStateFlag_parameterFlag h zero_le_one, by simp [cadd_wh_wh_eq_wh_add h]⟩

theorem IsFibreBox.rigid (h : IsFibreBox a D) (γ : ∀ i, X i ≃+ X i)
    (r : rank (cadd a (mv (fun i => (γ i).toEquiv) a)) (fun _ => ⊥) ≤ rank (cadd a (mv (fun i => (γ i).toEquiv) a)) D) :
    mv (fun i => (γ i).toEquiv) a = a := by
  rw [h.st.rank_add_bot (h.st.move γ), rank_mv h.st.sample, rank_ext (A := fun i => .comap _ ⊥) (D := fun _ => ⊥) (by simp),
    h.rank_bot, rank] at r
  have u := (sq_nonneg _).trans_eq (U.size_sq_coneAdd (cadd a (mv (fun i => (γ i).toEquiv) a)) (dil 2 (qt φ D)))
  rw [U.size_sq_coneAdd, size_mv, U.size_dil zero_le_two, mul_pow, size_quotientFlag h.st.sample, U.pair_dil_right zero_le_two, h.size_eq] at u
  rw [eq_comm, ← dist_eq_zero, ← sq_nonpos_iff, U.dist_sq_eq, size_mv, h.size_eq]
  linarith

theorem IsFibreBox.mo (h : IsFibreBox a D) (k : IsFibreBox b B) (hs : 0 < s) (ht : 0 < t) (m : IsShearInvariantPair (dil s a) (dil t b) f) : IsShearInvariantPair a b f := by
  obtain ⟨u, hu, m⟩ : ∃ u ≥ 1, IsShearInvariantPair a (dil u b) f := by
    have p : 0 ≤ s⁻¹ * t := by positivity
    have m := m.smul s⁻¹
    rw [U.inv_dil_dil hs, U.dil_dil (by positivity) ht.le] at m
    exact ⟨s⁻¹ * t + 1, by linarith, (k.st.isShearInvariantPair_dilate_id_of_le p (by linarith)).comp m h.st.fl (k.st.fl.smul p) (k.st.fl.smul (by linarith))⟩
  have p : 0 ≤ u := by linarith
  have z := h.oplus k
  have z' := z.st.smul p
  have m₁ := z.st.isShearInvariantPair_dilate_id_of_le zero_le_one hu
  rw [U.dil_one] at m₁
  have m₂ := ((fst_iff k.st.fl h.st.fl (k.st.fl.smul p)).2 m).inr z.st.fl (k.st.fl.smul p) (h.st.fl.smul p)
  rw [← dil_op] at m₂
  have m₃ := (m₁.add m₂).source (fun i => (shearAdd (f i)).toEquiv) (fun _ => .id _) (by simp)
  have γz := z.st.move fun i => shearAdd (f i)
  have r := (m₁.sum m₃ z.st.fl z'.fl γz.fl z'.fl).rank_le' (z.st.add γz) (z'.add z') (fun i => (D i).prod (B i)) fun _ => ⊥
  simp only [AddSubgroup.comap_id, AddSubgroup.map_id, inf_bot_eq, bot_sup_eq, U.coneAdd_self, rank_dil p,
    rank_dil zero_le_two, z.rank_eq, z.rank_bot] at r
  exact z.rigid (fun i => shearAdd (f i)) (by linarith)

end ShtukaTheory.State
