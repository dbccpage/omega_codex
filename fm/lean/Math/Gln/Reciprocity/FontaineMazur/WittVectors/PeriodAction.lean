import Gln.Reciprocity.FontaineMazur.WittVectors.FontainePeriodDividesWitness
import Gln.Reciprocity.FontaineMazur.WittVectors.Action
import Gln.Reciprocity.FontaineMazur.Local.Periods.Operators

noncomputable section

open NumberField Function FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine
open scoped NNReal Matrix

namespace FontaineMazurTheory.Witt

open Real (exp log)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

structure OnBand {O : Type} [CommRing O] {k : ℕ} {P : Traces.Points} (W : ℝ → Stacks (Fin k → O) (ℓ ^ k) P) (β : ℝ → P.Pairing)
    (θ : O →+* PadicAlgClosureIntegers₄ ℓ) : Prop where
  anti : ∀ {δ δ'}, 0 < δ → δ ≤ δ' → ∀ {A : Type} [Finite A] [Nonempty A] (y x : P.Point A), (β δ').pair y x ≤ (β δ).pair y x
  atPlace : ∀ {δ}, 0 < δ → AtPlace W (β δ) ((openBall ℓ).comap θ) (fun κ => (ball ℓ κ).comap θ) (log δ)
  loss_le : ∀ {s : O} {r : ℕ} {u δ t : ℝ}, s ^ r = ℓ → 0 < δ → 0 < t → ℓ ^ (k - 1) * ℓ / r * exp u ≤ t ^ 2 * δ →
    (W u).loss (β δ) 1 (entries k (WittVector.teichmuller ℓ s)) ≤ 2 * t * log (ℓ ^ k : ℕ)

def width (k : ℕ) : ℕ := 2 * k.sqrt + 3

variable (ℓ) in
theorem le_pow_width (k : ℕ) : 2 * k + 1 ≤ ℓ ^ width k := by
  have := k.lt_succ_sqrt'.trans_le (Nat.pow_le_pow_left k.sqrt.lt_two_pow_self 2)
  refine le_trans ?_ (Nat.pow_le_pow_left hℓ.out.two_le _)
  rw [width, pow_add, pow_mul']
  omega

theorem exp_le_pow_width (k : ℕ) : exp (1 + √k) ≤ ℓ ^ (width k + 1) := by
  grw [← hℓ.out.two_le, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.real_sqrt_le_nat_sqrt_succ, width]
  push_cast
  nlinarith [Real.log_two_gt_d9, k.sqrt.cast_nonneg (α := ℝ)]

def HasWitness {O : Type} [CommRing O] (c k : ℕ) (θ : O →+* PadicAlgClosureIntegers₄ ℓ) : Prop := ∃ (s : O) (ω q T : WittVector ℓ O),
  s ^ ℓ ^ (k - 1 + (3 * width k + 2)) = ℓ ∧ WittVector.map θ ω - ℓ ^ (c + 2 * (3 * width k + 2 + width k + 1)) ∈ inside ℓ k (openBall ℓ) ∧
    WittVector.map θ q ∈ inside ℓ k (openBall ℓ) ∧ Represents k (WittVector.map θ T) (twoPiI ℓ) ∧
    WittVector.map θ (q * T) ≡ WittVector.map θ (WittVector.teichmuller ℓ s * (WittVector.teichmuller ℓ s * ω)) [SMOD half ℓ k]

theorem HasWitness.mem {O : Type} [CommRing O] {c k : ℕ} {θ : O →+* PadicAlgClosureIntegers₄ ℓ} : HasWitness c k θ → twoPiI ℓ ∈ listed k θ :=
  fun ⟨_, _, _, T, _, _, _, h, _⟩ => ⟨T, h⟩

variable {I : Type} {S : Scale I} {P : I → Traces.Points} {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]

theorem map_mem_of_deeper [S.Moderate A] [S.Moderate B] {β β' : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] [∀ i, (β' i).IsLocal]
    (le : ∀ i (y x : (P i).Point (A i × B i)), (β' i).pair y x ≤ (β i).pair y x) {Z : ∀ i, (P i).Point (A i)} {Z' : ∀ i, (P i).Point (B i)}
    (hZ : S.IsCrudeSubgroup₂ Z) (hZ' : S.IsCrudeSubgroup₂ Z') (f : ∀ i, A i →+ B i) (h : ∀ E : Elements S β', ∀ x ∈ E.group Z, E.map f x ∈ E.group Z')
    (E : Elements S β) : ∀ x ∈ E.group Z, E.map f x ∈ E.group Z' := by
  let g (i) := (f i).comp (.fst _ (B i)) - .snd _ _
  have iff {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β) : E.group Z ≤ (E.group Z').comap (E.map f) ↔
      E.value (fun i => -(P i).mass (Z i) - (β i).pair ((P i).noise (g i)) ((P i).sum (Z i) (Z' i))) ≤ 0 := by
    rw [E.le_iff_dim_le, E.value_sub, E.value_neg, sub_nonpos, ← E.dim_group, ← E.dim_group_inf_ker _ g, E.group_sum,
      ← E.dim_graph_inf (_ ⊓ _) (E.map f)]
    congr! 2
    ext z
    simp [g, sub_eq_zero]
    grind
  exact (iff E).2 (E.value_nonpos ((Scale.small_of_elements β' fun E => (iff E).1 (h E)).mono fun i => sub_le_sub_left (le ..) _))

structure Below (δ u : I → ℝ) : Prop where
  pos : ∀ i, 0 < δ i
  le : ∀ i, δ i ≤ exp (u i) / 2

variable {δ u u' : I → ℝ}

theorem below_half (u : I → ℝ) : Below (fun i => exp (u i) / 2) u := ⟨fun _ => by positivity, fun _ => le_rfl⟩

theorem Below.mono (h : Below δ u) (le : ∀ i, u i ≤ u' i) : Below δ u' := ⟨h.pos, fun i => by grw [h.le, le]⟩

theorem Below.log_le (h : Below δ u) : (fun i => log (δ i)) ≤ u := fun i =>
  (Real.log_le_iff_le_exp (h.pos i)).2 ((h.le i).trans (half_le_self (Real.exp_pos _).le))

variable {β : ∀ i, ℝ → (P i).Pairing} [∀ i δ, (β i δ).IsLocal] {k : I → ℕ} [moderate : S.Moderate fun i => ZMod (ℓ ^ k i)] {O : I → Type}
  [∀ i, CommRing (O i)] {W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (ℓ ^ k i) (P i)} {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ}
  (h : ∀ i, OnBand (W i) (β i) (θ i)) (hu : Below δ u) (E : Elements S fun i => β i (δ i)) {a b : ∀ i, WittVector ℓ (O i)}
include h hu

theorem act_of_represents {x : I → Bmax ℓ} (ha : ∀ i, Represents (k i) (WittVector.map (θ i) (a i)) (x i))
    (hb : ∀ i, Represents (k i) (WittVector.map (θ i) (b i)) (x i)) : act E W u a = act E W u b :=
  act_congr E (fun i => (h i).atPlace (hu.pos i)) (fun i => map_mem_admissible.1 (ha i).1) (fun i => map_mem_admissible.1 (hb i).1)
    hu.log_le fun i j hj => ball_anti (κ' := 2⁻¹)
      (by rw [Real.exp_sub, Real.exp_log (hu.pos i), div_le_iff₀ (Real.exp_pos _)]; linarith [hu.le i])
      (by simpa only [← map_sub, WittVector.map_coeff, map_pow] using SModEq.sub_mem.1 ((ha i).unique (hb i)) j hj)

theorem act_one (v) : act E W u (fun _ => 1) v = v := by
  have := act_intCast E (fun i => (h i).atPlace (hu.pos i)) hu.log_le fun _ => 1
  simp only [Int.cast_one] at this
  rw [this, mulInt, E.map_congr (g := fun _ => .id _) (by simp), E.id_map]

theorem exists_periodOp : ∃ f : (∀ i, listed (k i) (θ i)) →+* AddMonoid.End (E.El fun i => ZMod (ℓ ^ k i)),
    ∀ x (b : ∀ i, WittVector ℓ (O i)), (∀ i, Represents (k i) (WittVector.map (θ i) (b i)) (x i).1) → ∀ v, f x v = act E W u b v := by
  choose r hr using fun (x : ∀ i, listed (k i) (θ i)) i => (x i).2
  have place (i) := (h i).atPlace (hu.pos i)
  have adm (x i) := map_mem_admissible.1 (hr x i).1
  have eq (x b hb v) := DFunLike.congr_fun (act_of_represents (b := b) h hu E (hr x) hb) v
  refine ⟨.mk' ⟨⟨fun x => act E W u (r x), AddMonoidHom.ext fun v => ?_⟩, fun x y => AddMonoidHom.ext fun v => ?_⟩
    fun x y => AddMonoidHom.ext fun v => ?_, eq⟩
  · exact (eq 1 _ (fun i => by simpa using represents_natCast (ℓ := ℓ) (k := k i) 1) v).trans (act_one h hu E v)
  · exact (eq (x * y) _ (fun i => by rw [map_mul]; exact (hr x i).mul (hr y i)) v).trans (act_mul E place (adm x) (adm y) v)
  · exact (eq (x + y) _ (fun i => by rw [map_add]; exact (hr x i).add (hr y i)) v).trans (act_add E place (adm x) (adm y) v)

def periodOp : (∀ i, listed (k i) (θ i)) →+* AddMonoid.End (E.El fun i => ZMod (ℓ ^ k i)) := (exists_periodOp h hu E).choose

theorem periodOp_eq (x : ∀ i, listed (k i) (θ i)) (hb : ∀ i, Represents (k i) (WittVector.map (θ i) (b i)) (x i).1) (v) :
    periodOp h hu E x v = act E W u b v := (exists_periodOp h hu E).choose_spec x b hb v

theorem periodOp_const (x : ∀ i, listed (k i) (θ i)) (c : I → ℤ_[ℓ]) (mem : ∀ i, (x i).1 - algebraMap _ _ (c i) ∈ Periods.deep ℓ) (v) :
    periodOp h hu E x v = E.map (fun i => .mulLeft ((c i).toZModPow (k i))) v := by
  rw [periodOp_eq h hu E x (b := fun i => (((c i).toZModPow (k i)).val : ℤ)) fun i => by
    rw [map_intCast, Int.cast_natCast]; exact (represents_algebraMap _).congr (mem i), act_intCast E (fun i => (h i).atPlace (hu.pos i)) hu.log_le]
  simp only [mulInt, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem periodOp_bijective {c : ℕ} (witness : ∀ i, HasWitness c (k i) (θ i)) (comparable : ∀ i, exp (u i - 1 - √(k i)) ≤ δ i) :
    Function.Bijective (periodOp h hu E fun i => ⟨_, (witness i).mem⟩) := by
  have place (i) := (h i).atPlace (hu.pos i)
  have l1 := one_lt_ell (ℓ := ℓ)
  have lg := Real.log_pos l1
  choose s ω q T root hω hq hT eq using id witness
  replace hω (i) : ω i - ℓ ^ (c + 2 * (3 * width (k i) + 2 + width (k i) + 1)) ∈ inside ℓ (k i) ((openBall ℓ).comap (θ i)) :=
    map_mem_inside.1 (by rw [map_sub, map_pow, map_natCast]; exact hω i)
  have aω (i) : ω i ∈ admissible ℓ (k i) ((openBall ℓ).comap (θ i)) := mem_admissible.2 ⟨ℓ ^ _, by rw [Int.cast_pow]; exact hω i⟩
  have aq (i) := admissible_of_mem (map_mem_inside.1 (hq i))
  have aT (i) := map_mem_admissible.1 (hT i).1
  have as (i) : WittVector.teichmuller ℓ (s i) ∈ admissible ℓ (k i) ((openBall ℓ).comap (θ i)) :=
    admissible_of_mem (teichmuller_mem_inside (Ideal.IsPrime.mem_of_pow_mem inferInstance _ ((root i).symm ▸ (place i).mem)))
  have first := act_bijective_of_intPart (u := u) E place hω <|
    ((((moderate.bounded.const_mul (log ℓ)⁻¹).mono (f := fun i => k i) fun i => by simp; field_simp; rfl).small_sqrt.const_mul 16).add
      (S.small_const (c + 30))).mono fun i => by
        simp only [width]; push_cast; linarith [Real.nat_sqrt_le_real_sqrt (a := k i)]
  have second := act_bijective_of_loss (u := u) E place as <| (S.small_const (2 * log ℓ)).mono fun i => by
    refine ((h i).loss_le (t := (2 * k i + 1 : ℕ)⁻¹) (root i) (hu.pos i) (by positivity) ?_).trans ?_
    · grw [← comparable i, sub_sub, Real.exp_sub, exp_le_pow_width (ℓ := ℓ), le_pow_width ℓ]
      exact le_of_eq (by push_cast; field_simp; ring)
    · push_cast [Real.log_pow]; field_simp; linarith [(k i).cast_nonneg (α := ℝ)]
  have same := act_congr (u := u) E place (fun i => mul_mem (aq i) (aT i)) (fun i => mul_mem (as i) (mul_mem (as i) (aω i)))
    hu.log_le fun i j hj => ball_anti (κ' := 2⁻¹)
      (by rw [Real.exp_sub, Real.exp_log (hu.pos i), div_le_iff₀ (Real.exp_pos _)]; linarith [hu.le i])
      (by simpa only [← map_sub, WittVector.map_coeff, map_pow] using SModEq.sub_mem.1 (eq i) j hj)
  rw [show ⇑(periodOp h hu E fun i => ⟨_, (witness i).mem⟩) = act E W u T from funext (periodOp_eq h hu E _ hT)]
  refine bijective_of_injective E fun v v' hv => first.1 (second.1 (second.1 ?_))
  simp only [← act_mul E place as aω, ← act_mul E place as fun i => mul_mem (as i) (aω i), ← same, act_mul E place aq aT, hv]

def operators {c : ℕ} (witness : ∀ i, HasWitness c (k i) (θ i)) (comparable : ∀ i, exp (u i - 1 - √(k i)) ≤ δ i) : Periods.Operators ℓ E k where
  ring i := listed (k i) (θ i)
  twoPiI_mem i := (witness i).mem
  fr_mem _ _ := fun ⟨b, hb⟩ => ⟨b.frobenius, by rw [map_frobenius]; exact hb.frobenius⟩
  op := periodOp h hu E
  op_eq := periodOp_const h hu E
  bijective := periodOp_bijective h hu E witness comparable

theorem periodOp_frobenius (j : I → ℕ) (hu' : Below δ fun i => u i + j i * log ℓ) {x y : ∀ i, listed (k i) (θ i)}
    (eq : ∀ i, (y i).1 = PeriodRingTheory.fr^[j i] (x i).1) (v) : periodOp h hu E y v = periodOp h hu' E x v := by
  choose b hb using fun i => (x i).2
  rw [periodOp_eq h hu' E x hb, act_frobenius E (fun i => (h i).atPlace (hu.pos i)) (fun i => map_mem_admissible.1 (hb i).1) hu.log_le]
  refine periodOp_eq h hu E y (fun i => ?_) v
  rw [eq]
  induction j i with
  | zero => exact hb i
  | succ j ih => simpa only [Function.iterate_succ_apply', map_frobenius] using ih.frobenius

theorem sum_periodOp_of_deeper [S.Moderate A] {Z : ∀ i, (P i).Point (A i)} (hZ : S.IsCrudeSubgroup₂ Z) {ι : Type} [Fintype ι]
    (f : ι → ∀ i, A i →+ ZMod (ℓ ^ k i)) (x : ι → ∀ i, listed (k i) (θ i))
    (deep : ∀ E : Elements S fun i => β i (exp (u i) / 2), ∀ z ∈ E.group Z, ∑ t, periodOp h (below_half u) E (x t) (E.map (f t) z) = 0) :
    ∀ z ∈ E.group Z, ∑ t, periodOp h hu E (x t) (E.map (f t) z) = 0 := by
  choose b hb using fun t i => (x t i).2
  let g (i) : A i →+ ι ⊕ Unit → ZMod (ℓ ^ k i) := AddMonoidHom.pi (Sum.elim (f · i) 0)
  let M (i) := graphRows (entries (k i) (1 : WittVector ℓ (O i))) (.of fun (_ : Unit) t => entries (k i) (b t i))
  have iff {δ} (hu : Below δ u) (E : Elements S fun i => β i (δ i)) (z) :
      (E.map g z ∈ E.group fun i => (W i (u i)).solutionGroupPoint (M i)) ↔ ∑ t, periodOp h hu E (x t) (E.map (f t) z) = 0 := by
    have place (i) := (h i).atPlace (hu.pos i)
    refine (mem_graphRows E (by simp) (acts S u place fun _ => one_mem _) (fun _ t => acts S u place fun i => map_mem_admissible.1 (hb t i).1)
      (Function.LeftInverse.injective (g := id) (act_one h hu E))).trans ?_
    simp only [fun t => E.proj_map (k := g) (j := .inl t) (f t) fun _ _ => rfl, fun t => E.proj_map (k := g) (j := .inr t) (fun _ => 0) fun _ _ => rfl,
      E.zero_map, map_zero, Matrix.of_apply, forall_const, periodOp_eq h hu E _ (hb _)]
    exact eq_comm
  exact fun z hz => (iff hu E z).1 (map_mem_of_deeper (fun i => (h i).anti (hu.pos i) (hu.le i)) hZ
    (isCrudeSubgroup S _ fun _ => freeRows_graphRows (by simp) _) g (fun E z hz => (iff (below_half u) E z).2 (deep E z hz)) E z hz)

end FontaineMazurTheory.Witt
