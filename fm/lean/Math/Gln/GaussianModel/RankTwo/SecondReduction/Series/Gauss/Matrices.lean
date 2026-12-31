import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedOperators

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations Maass Planes Filter Topology Matrix Function
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [RingClosed R] {L : Lin} {κ : Type} [Finite κ] {ι ι' : τ → Type}
  [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)]
set_option linter.unusedSectionVars false

theorem entries_diagonal {α : Type} [Nonempty α] (e : ∀ i, ι i → α) {w : τ → α → Qbar}
    (h : ∀ k : τ → α, (∀ᶠ i in τ.𝒰, k i ∈ Set.range (e i)) → R fun i => w i (k i)) : Entries R fun i => diagonal fun u => w i (e i u) := by
  have : Entries R fun i => Matrix.of fun (u _ : ι i) => w i (e i u) := .of_fun w _ (.of_forall fun i u _ => ⟨_, ⟨u, rfl⟩, rfl⟩) h
  exact this.of_entries <| .of_forall fun i u v => by by_cases e : u = v; exacts [.inr ⟨u, u, by simp [e]⟩, .inl (by simp [e])]

theorem entries_ite (p : ∀ i, ι' i → ι i → Prop) [∀ i u v, Decidable (p i u v)] : Entries R fun i => .of fun u v => if p i u v then 1 else 0 :=
  .of_zero_one fun i u v => by by_cases h : p i u v <;> simp [h]

theorem entries_indicator (p : ∀ i, ι i → Prop) [∀ i u, Decidable (p i u)] : Entries R fun i => diagonal fun u => if p i u then 1 else 0 :=
  .of_zero_one fun i u v => by rw [diagonal_apply]; split_ifs <;> simp

section
variable (𝒜 : Acts Q R L) (A : Space Q ι κ)

theorem op_comap (e : ∀ i, ι' i → ι i) (j) (a) : 𝒜.op (A.comap e j) (A.comap e j) a =
    𝒜.op A A fun i => (1 : Matrix (ι i) (ι i) Qbar).submatrix id (e i) * a i * (1 : Matrix (ι i) (ι i) Qbar).submatrix (e i) id := by
  have k (i) : (A.comap e j).mat i = A.mat i * (1 : Matrix (ι i) (ι i) Qbar).submatrix id (e i) := by
    ext; simp [Matrix.mul_apply, Matrix.one_apply]; rfl
  simp [Acts.op, k, Matrix.mul_assoc]

theorem ratio_indicator [Ranked L] (p : ∀ i, ι i → Prop) [∀ i u, Decidable (p i u)] :
    Q.Ratio (fun i => Fintype.card {u // p i u}) (rk (𝒜.op A A fun i => diagonal fun u => if p i u then 1 else 0).range) := by
  convert 𝒜.ratio_sub (A.comap (fun i (u : {u // p i u}) => u.1) (.of_forall fun _ => Subtype.val_injective)) using 2
  rw [Acts.sub_eq, op_comap]; simp only [Matrix.mul_one]
  refine congrArg (fun a => (𝒜.op A A a).range) <| funext fun i => Matrix.ext fun u v => .trans ?_ <|
    Finset.sum_subtype (Finset.univ.filter (p i)) (by simp) fun w => (1 : Matrix _ _ Qbar) u w * (1 : Matrix _ _ Qbar) w v
  by_cases e : u = v <;> simp [Matrix.one_apply, e]

theorem eq_one_of_rk [Ranked L] {f : L.Map κ κ} (h : f * f = f) (r : Nat.card κ ≤ rk f.range) : f = 1 :=
  Lin.Map.ext <| (f.surjective_iff.2 (eq_of_le_of_rk_le le_top (by simpa using r))).forall.2 fun x => congrArg (· x) h

@[simp] theorem op_monomials_one [Ranked L] : (𝒜.op (.monomials Q κ) (.monomials Q κ) fun _ => 1) = 1 :=
  eq_one_of_rk ((𝒜.op_comp _ _ _ .one .one).trans (by simp)) <| by
    rw [← Acts.sub_eq, 𝒜.rk_sub _ (t := Nat.card κ) (tendsto_const_nhds.congr fun i => by simp [(Q.pos i).ne'])]

end

variable {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L}

theorem IsJoint.op (h : IsJoint 𝒜 ℬ 𝒥) (A : Space Q ι κ) (B : Space Q' ι' Unit) {a b} (p : Entries R a) (q : Entries R b) :
    (𝒥.op (product A B) (product A B) fun i => a i ⊗ₖ b i) = 𝒜.op A A a * each κ (ℬ.op B B b) := by
  have := Fintype.ofFinite κ
  have e (k' k) : Space.part (product A B) (product A B) (fun i => a i ⊗ₖ b i) k' k =
      fun i => (A.part A a k' k i ⊗ₖ B.part B b () () i).submatrix (Q.split Q' i) (Q.split Q' i) := by
    ext i u v
    obtain ⟨u, rfl⟩ := (Q.split Q' i).symm.surjective u; obtain ⟨v, rfl⟩ := (Q.split Q' i).symm.surjective v
    simp only [Space.part, of_apply, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [ite_zero_mul_ite_zero]; congr 1; simp [Prod.ext_iff]; tauto
  ext x k
  simp [Acts.op_apply, e, h.kronecker (p.part A A _ _) (q.part B B _ _), each_apply]

variable (ℬ) in
def weight (w : τ → ℕ → Qbar) : L.Map Unit Unit := ℬ.act fun i => diagonal fun v => w i v

variable (ℬ) in
abbrev proj (p : τ → ℕ → Prop) [∀ i v, Decidable (p i v)] := weight ℬ fun i v => if p i v then 1 else 0

variable (R) in
def IsWeight (w : τ → ℕ → Qbar) : Prop := ∀ v : τ → ℕ, R fun i => w i (v i)

theorem zero_one (p : τ → Prop) [DecidablePred p] : R fun i => if p i then 1 else 0 :=
  SumClosed.ite (fun _ => RingClosed.one) fun _ => SumClosed.zero

theorem isWeight_ite (p : τ → ℕ → Prop) [∀ i v, Decidable (p i v)] : IsWeight R fun i v => if p i v then 1 else 0 := fun _ => zero_one _

theorem IsWeight.entries {w} (h : IsWeight R w) {n : τ → ℕ} : Entries R fun i => diagonal fun v : Fin (n i) => w i v :=
  entries_diagonal _ fun v _ => h v

theorem weight_mul {w w'} (h : IsWeight R w) (h' : IsWeight R w') : weight ℬ w * weight ℬ w' = weight ℬ fun i v => w i v * w' i v := by
  simp [weight, ← ℬ.act_mul h.entries h'.entries]

theorem weight_sum {α : Type} (s : Finset α) {w : α → τ → ℕ → Qbar} (h : ∀ k, IsWeight R (w k)) :
    ∑ k ∈ s, weight ℬ (w k) = weight ℬ fun i v => ∑ k ∈ s, w k i v := by
  simp only [weight, ← ℬ.act_sum fun k => (h k).entries]
  congr; ext i u v; by_cases e : u = v <;> simp [Matrix.sum_apply, e]

theorem weight_add {w w'} (h : IsWeight R w) (h' : IsWeight R w') : weight ℬ w + weight ℬ w' = weight ℬ fun i v => w i v + w' i v := by
  simp [weight, ← ℬ.act_add h.entries h'.entries]

@[simp] theorem weight_one : weight ℬ (fun _ _ => 1) = 1 := ℬ.act_one

@[simp] theorem weight_zero : weight ℬ (fun _ _ => 0) = 0 := by simp [weight]

theorem proj_mul (p p' : τ → ℕ → Prop) [∀ i v, Decidable (p i v)] [∀ i v, Decidable (p' i v)] :
    proj ℬ p * proj ℬ p' = proj ℬ fun i v => p i v ∧ p' i v := by
  simp only [weight_mul (isWeight_ite p) (isWeight_ite p'), ite_zero_mul_ite_zero, mul_one]

theorem ratio_periods {l k : τ → ℕ} {t : ℝ} (r : Q'.Ratio l 0) (p : ∀ᶠ i in τ.𝒰, 0 < l i) (h : Tendsto (fun i => (k i / l i : ℝ)) τ.𝒰 (𝓝 t)) (c : ℕ) :
    Q'.Ratio (fun i => (Q' i / l i + c) * k i) t := by
  have m : Q'.Ratio (fun i => Q' i % l i) 0 := squeeze_zero' (.of_forall fun _ => by positivity)
    (p.mono fun _ p => by gcongr; exact (Nat.mod_lt _ p).le) r
  refine (by simpa using ((m.const_sub 1).add (r.const_mul (c : ℝ))).mul h : Tendsto _ _ (𝓝 t)).congr'
    (f₁ := fun i => (1 - (Q' i % l i : ℕ) / Q' i + c * (l i / Q' i)) * (k i / l i : ℝ)) (p.mono fun i p => ?_)
  have e : (Q' i % l i : ℕ) = (Q' i - l i * (Q' i / l i : ℕ) : ℝ) := eq_sub_of_add_eq (mod_cast Nat.mod_add_div ..)
  have := Q'.pos i
  simp only [e, Nat.cast_mul, Nat.cast_add]; field_simp; ring

theorem rk_proj [Ranked L] {l k : τ → ℕ} {t : ℝ} (r : Q'.Ratio l 0) (p : ∀ i, 0 < l i) (le : ∀ i, k i ≤ l i)
    (h : Tendsto (fun i => (k i / l i : ℝ)) τ.𝒰 (𝓝 t)) : rk (proj ℬ fun i v => v % l i < k i).range = t := by
  have c (i n) : Nat.count (fun v => v % l i < k i) (n * l i) = n * k i := by
    induction n with
    | zero => simp
    | succ n e =>
      rw [add_one_mul, add_one_mul, Nat.count_add, e, Nat.count_eq_card_filter_range]; congr 1
      refine .trans (congrArg _ ?_) (Finset.card_range _)
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Nat.mul_add_mod_self_right]
      exact ⟨fun h => Nat.mod_eq_of_lt h.1 ▸ h.2, fun h => ⟨h.trans_le (le i), (Nat.mod_le ..).trans_lt h⟩⟩
  have e (i) : Fintype.card {v : Fin (Q' i) // v % l i < k i} = Nat.count (fun v => v % l i < k i) (Q' i) := by
    rw [Fintype.card_subtype, Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter, Finset.sum_range]
  have s := ratio_indicator ℬ (.block Q') fun i v => v % l i < k i
  rw [Acts.op_block] at s
  refine tendsto_nhds_unique s <| tendsto_of_tendsto_of_tendsto_of_le_of_le (ratio_periods r (.of_forall p) h 0) (ratio_periods r (.of_forall p) h 1)
    (fun i => ?_) fun i => ?_ <;> simp only [e, ← c] <;> refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.count_monotone _ ?_)) (by positivity)
  exacts [Nat.div_mul_le_self .., (Nat.lt_mul_div_succ _ (p i)).le.trans (mul_comm ..).le]

end RankTwoForms.Integers.Gauss
