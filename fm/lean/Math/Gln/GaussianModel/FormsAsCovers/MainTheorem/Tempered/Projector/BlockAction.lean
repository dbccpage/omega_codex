import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.FixedPeriods

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix
open Finset hiding mk
open Capelli hiding Mat word Q
open Polynomial (aeval)

variable {n k : ℕ} {H : ℝ} {p : Fin n → ℂ} {x : Point n}

def frozen (p : Fin n → ℂ) (e : Bool) (q : Bool × Option (Fin n)) : FormOperator n :=
  cond q.1 (∑ i, tw e (wV q.2 p i) • (weyl e).ισ i) (∑ i, tw e (perp q.2 p i) • (weyl e).ι (.inl i))

theorem frozen_apply (e q) (X : Forms n) (x) : frozen p e q X x = clL false e (basic q p x) (X x) := by
  obtain ⟨_ | _, j⟩ := q
  · simp [frozen, basic, clL_apply, clAt]; rfl
  · simp [frozen, basic, clL_apply, clAt, weyl_ισ, contractOp_apply, dualFrame, cl, vecMul, dotProduct, smul_sum, sum_smul, smul_smul, gm]; exact sum_comm

theorem frozen_mem (e q) : frozen p e q ∈ ops n := by
  obtain ⟨_ | _, j⟩ := q <;> dsimp only [frozen, cond] <;> refine sum_mem fun i _ => Subalgebra.smul_mem _ ?_ _
  exacts [(within_ops e).ι i, (within_ops e).ισ i]

def fixing (p : Fin n → ℂ) : FormOperator n := form (weyl false).L p (tauCovector p) - ∑ i, (weyl false).L i i + (1 - (n : ℂ)⁻¹) • ∑ i, (weyl false).R i i

theorem exists_weight (e q) : ∃ m : ℤ, ∀ p : Fin n → ℂ, p ≠ 0 → br (fixing p) (frozen p e q) = (m : ℂ) • frozen p e q := by
  have s (c : ℂ) (x y : FormOperator n) : br x (c • y) = c • br x y := by simp [br, smul_sub]
  cases e
  swap
  · have l (i j) := central_L (n := n) (e := true) (e' := false) (by simp) i j
    have r (i j) := central_R (n := n) (e := true) (e' := false) (by simp) i j
    refine ⟨0, fun p _ => ?_⟩
    obtain ⟨_ | _, j⟩ := q <;> simp [fixing, frozen, form, add_bracket, sub_bracket, sum_bracket, smul_bracket₂, commutator_sum_right, s, Weyl.ισ, bracket_mul₃, (l _ _).z, (l _ _).ι, (r _ _).z, (r _ _).ι]
  obtain ⟨_ | _, j⟩ := q
  · refine ⟨wt j, fun p h => ?_⟩
    have this (i) : br (fixing p) ((weyl false).ι (.inl i)) = (weyl false).ι (.inl i) - tauCovector p i • frozen p false (false, none) := by
      simp [fixing, frozen, perp, form, add_bracket, sub_bracket, sum_bracket, smul_bracket₂, smul_sum, smul_smul, mul_comm, neg_add_eq_sub]
    have d : ∑ i, perp j p i * tauCovector p i = 1 - wt j := (dotProduct_comm ..).trans (by cases j <;> simp [perp, wt, tauCovector_dotProduct h])
    nth_rw 1 [frozen]; simp only [Bool.cond_false, commutator_sum_right, s, this, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, tw_false, d]
    cases j <;> simp [frozen, wt]
  refine ⟨-wt j, fun p h => ?_⟩
  have this (i) : br (fixing p) ((weyl false).ισ i) = p i • frozen p false (true, none) - (weyl false).ισ i := by
    have l (a b) : br ((weyl false).L a b) ((weyl false).ισ i) = if a = i then (weyl false).ισ b else 0 := by simp [Weyl.ισ, commutator_sum_right, bracket_mul₃]
    simp [fixing, frozen, wV, form, add_bracket, sub_bracket, sum_bracket, smul_bracket₂, smul_sum, smul_smul, l, (weyl false).mem_invariants.1 ((weyl false).within.ισ i)]
  have d : ∑ i, wV j p i * p i = 1 - wt j := j.rec ((tauCovector_dotProduct h).trans (by simp [wt])) fun i => (w_dot h i).trans (by simp [wt])
  nth_rw 1 [frozen]; simp only [Bool.cond_true, commutator_sum_right, s, this, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, tw_false, d]
  cases j <;> simp [frozen, wt]

theorem fixing_apply (X : Forms n) (m : x ∈ dom n) : fixing x.2.1 X x ∅ = leafOp X x ∅ := by
  have : leafField x = mk (vecMulVec x.2.1 (tauCovector x.2.1 ᵥ* gm x)) x.2.1 0 + -∑ i, leftVectorField i i x + (1 - (n : ℂ)⁻¹) • ∑ i, rightField i i x := by
    ext <;> simp [leafField, tauCovector_eq_tau, Prod.fst_sum, Prod.snd_sum, leftVectorField, leftField, rightField, mk, gm] <;> ring
  rw [leafOp_apply _ m, this]; simp only [wirtinger_add_right, wirtinger_neg_right, wirtinger_smul_right, wirtinger_sum_right]
  simp [fixing, form_L _ _ _ m, L_apply _ _ _ _ m, R_apply _ _ _ _ m, tauCovector_dotProduct m.1, clAt, cl, ExteriorFockSpace.wedge_apply, sub_eq_add_neg]

def Shows (p : Fin n → ℂ) (L : List (Bool × Bool × Option (Fin n))) (X Φ : Forms n) : Prop := ∀ x, x.2.1 = p → contr p x L (X x) = Φ x ∅

theorem Shows.cons {q L} {X Φ : Forms n} : Shows p (q :: L) X Φ ↔ Shows p L (frozen p q.1 q.2 X) Φ := by simp only [Shows, frozen_apply]; rfl

theorem Shows.wirtinger_derivative_eq₂ {X Φ : Forms n} (h : Shows x.2.1 [] X Φ) (m : x ∈ dom n) (v : Point n) (z : v.2.1 = 0) {e} : wirtingerDeriv e X x v ∅ = wirtingerDeriv e Φ x v ∅ := by
  rw [wirtinger_apply_empty _ m, wirtinger_apply_empty _ m]
  exact wirtinger_eq_of_eq_on_line (differentiableAt_pi.1 (X.smooth.diff m) ∅) (differentiableAt_pi.1 (Φ.smooth.diff m) ∅) (fun _ => h _ (by simp [z])) _

theorem Shows.of {L} {X Φ : Forms n} (h : ∀ x ∈ dom n, x.2.1 = p → contr p x L (X x) = Φ x ∅) : Shows p L X Φ := fun x =>
  (em _).elim (h x) fun m _ => by rw [show X x = 0 from X.2.2 x m, show Φ x = 0 from Φ.2.2 x m]; simp

variable (p) in
def shown (L : List (Bool × Bool × Option (Fin n))) (V : Submodule ℂ (Forms n)) : Subalgebra ℂ (FormOperator n × FormOperator n) where
  carrier := {A | ∀ ⦃X Φ⦄, X ∈ V ∧ Shows p L X Φ → A.1 X ∈ V ∧ Shows p L (A.1 X) (A.2 Φ)}
  mul_mem' a b _ _ h := a (b h)
  add_mem' a b _ _ h := ⟨V.add_mem (a h).1 (b h).1, fun x e => (map_add ..).trans congr($((a h).2 x e) + $((b h).2 x e))⟩
  algebraMap_mem' c _ _ h := ⟨V.smul_mem c h.1, fun x e => (map_smul _ c _).trans congr(c • $(h.2 x e))⟩

theorem Shows.right {L} {X Φ : Forms n} (h : Shows p L X Φ) (e i j) : Shows p L (rightD e i j X) (rightD e i j Φ) := by
  induction L generalizing X with
  | cons q L r => rw [cons, ← commute_apply (rightD_comm (ops_le_special (frozen_mem q.1 q.2)) e i j)]; exact r (cons.1 h)
  | nil =>
    refine (traceless_pair (S := shown p [] ⊤) (fun a b X Φ h => ⟨trivial, .of ?_⟩) i j ⟨trivial, h⟩).2
    rintro x m rfl
    simpa [contr, R_apply _ _ _ _ m, ExteriorFockSpace.wedge_apply] using h.2.wirtinger_derivative_eq₂ m (rightField b a x) rfl

theorem exists_shift (L) : ∃ m : ℤ, ∀ p : Fin n → ℂ, p ≠ 0 → ∀ X Φ, Shows p L X Φ → Shows p L (fixing p X) (leafOp Φ + (m : ℂ) • Φ) := by
  induction L with
  | nil =>
    refine ⟨0, fun p _ X Φ h => .of ?_⟩
    rintro x m rfl
    simpa [contr, fixing_apply _ m, leafOp_apply _ m] using h.wirtinger_derivative_eq₂ m (leafField x) (by simp [leafField])
  | cons q L r =>
    obtain ⟨⟨m, r⟩, w, e⟩ := And.intro r (exists_weight q.1 q.2)
    refine ⟨m - w, fun p ne X Φ h => Shows.cons.2 fun x o => ?_⟩
    have := congr(contr p x L ($(e p ne) X x))
    simp [br, r p ne _ _ (Shows.cons.1 h) x o, Shows.cons.1 h x o] at this ⊢
    linear_combination -this

theorem first_eq {A : Type*} [Ring A] [Algebra ℂ A] (a : Datum k H) (L : _ → _ → A) : between (cols a) (rows a)ᵀ (of L) 0 0 = form L a.x.2.1 (tau a.x) := rfl

theorem between_pair {A : Type*} [Ring A] [Algebra ℂ A] {S : Subalgebra ℂ (A × A)} {L : Matrix (Fin n) _ A} (h : ∀ i j, (L i j, L i j) ∈ S) (u v i j) :
    (between u v L i j, between u v L i j) ∈ S := by
  change ∑ a, ∑ b, (u i a * v b j) • L a b ∈ S.comap (.prod (.id ℂ A) (.id ℂ A))
  exact sum_mem fun a _ => sum_mem fun b _ => Subalgebra.smul_mem _ (by exact h a b) _

theorem exists_bridge (L) : ∃ m : ℤ, ∀ {H} (a : Datum k H) {X Φ} (q : Polynomial ℂ), X ∈ leafy _ → Shows a.x.2.1 L X Φ →
    contr a.x.2.1 a.x L (aeval (model a) q X a.x) = aeval (block (rgt a) (leafOp + algebraMap ℂ _ m)) q Φ a.x ∅ := by
  obtain ⟨m, shift⟩ := exists_shift L
  refine ⟨m + k, fun a X Φ q leaf h => (block_pair (S := shown a.x.2.1 L (leafy _)) (r := rgt a) (r' := rgt a) (t := lft a 0 0 + algebraMap ℂ _ k)
    (t' := leafOp + algebraMap ℂ _ (m + k : ℤ)) (fun i j => ?_) (fun X Φ h => ?_) q ⟨leaf, h⟩).2 _ rfl⟩
  · have this (i j) : (rightD false i j, rightD false i j) ∈ shown a.x.2.1 L (leafy _) := fun _ _ h => ⟨leafy_right _ _ _ h.1, h.2.right _ i j⟩
    exact between_pair this (lat a) (lat' a) i j
  have : lft a 0 0 X = fixing a.x.2.1 X := by
    have : (∑ i, (weyl false).L i i) X = (∑ i, (weyl false).R i i) X := sub_eq_zero.1 h.1.2
    rw [lft, leftFormDerivation, traceless, between_less (cols_rows a), less_apply, fixing, tauCovector_eq_tau, first_eq]
    simp only [ite_true, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, this]; module
  refine ⟨add_mem ?_ (Submodule.smul_mem _ _ h.1), fun x o => by simp [this, shift _ a.nat.mem.1 _ _ h.2 x o, h.2 x o, ← Nat.cast_smul_eq_nsmul ℂ, add_mul, add_assoc, -map_natCast, -map_intCast]⟩
  simp only [lft, between, of_apply, LinearMap.sum_apply]
  exact sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (leafy_left _ _ h.1)

end FormsAsCovers.Summit.Tempered.Leaf
