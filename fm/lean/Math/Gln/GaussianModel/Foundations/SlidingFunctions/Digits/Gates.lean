import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Registers

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Set Function Matrix
open Motives.Arithmetic (numeral numeral_modEq)
open Motives.Boxes (numeral_lt numeral_inj exists_numeral)
variable {ℓ r r' s j n m : ℕ} {α : Type}

def block (r s j n : ℕ) : Finset Digit := ({r} ×ˢ Finset.range s ×ˢ Finset.Ico j n).map .inl

@[simp] theorem inl_mem_block {i a} : .inl (r', i, a) ∈ block r s j n ↔ r' = r ∧ i < s ∧ j ≤ a ∧ a < n := by simp [block]; grind
@[simp] theorem inr_mem_block {a} : .inr a ∉ block r s j n := by simp [block]
@[simp] theorem card_block (r s j n) : (block r s j n).card = s * (n - j) := by simp [block]

theorem eqOn_block {x y : Digit → α} :
    EqOn x y (block r s j n) ↔ ∀ (i : Fin s) a, j ≤ a → a < n → x (.inl (r, i, a)) = y (.inl (r, i, a)) := by
  simp [EqOn, Fin.forall_iff]; grind

theorem disjoint_block {s' j' n'} (h : r ≠ r' ∨ n ≤ j' ∨ n' ≤ j) : Disjoint (block r s j n) (block r' s' j' n') := by
  simp [Finset.disjoint_left]; grind

theorem block_mono {j' n'} (h : j' ≤ j) (k : n ≤ n') : block r s j n ⊆ block r s j' n' := by simp [Finset.subset_iff]; grind

def number (r n i : ℕ) (x : State ℓ) : ℕ := numeral (fun a => x (.inl (r, i, a))) n

variable [Fact ℓ.Prime] {b b' : Fin s → ℤ_[ℓ]} {x y : State ℓ}

theorem number_modEq : (∀ i : Fin s, number r (j + m) i x ≡ number r (j + m) i y [MOD ℓ ^ m]) ↔ EqOn x y (block r s j (j + m)) := by
  simp only [number, numeral_modEq, eqOn_block]
  exact forall_congr' fun i => ⟨fun h a p q => by simpa [p] using h (a - j) (by omega), by grind⟩

theorem coordinate_eq (r n i) (x : State ℓ) : coordinate r n i x = number r n i x / ℓ ^ n := by
  unfold coordinate number
  induction n with
  | zero => simp [numeral]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [numeral, pow_succ, field, NeZero.ne]

variable (ℓ) in
@[simps digits] def register (r s n : ℕ) : Register Digit (Fin ℓ) (Fin s → ZMod (ℓ ^ n)) where
  digits := block r s 0 n
  read x i := number r n i x
  read_eq x y := by simp [funext_iff, ZMod.natCast_eq_natCast_iff', number, Nat.mod_eq_of_lt, numeral_lt, numeral_inj, eqOn_block]
  surjective v := by
    choose d e using fun i => exists_numeral (v i).val_lt
    exact ⟨fun | .inl (_, i, a) => if h : i < s then d ⟨i, h⟩ a else 0 | _ => 0, by simp [number, e]⟩

theorem register_read (x i) : (register ℓ r s n).read x i = number r n i x := rfl

theorem off_controls {u : Controls ℓ → α} (h : Finitary u) : (register ℓ r s n).Off fun x => u (x ∘ .inr) :=
  Boxes.Register.off_of_dependsOn h.controls (dependsOn_inr u) (by simp [disjoint_left])

theorem off_register {s' n'} (h : r ≠ r') : (register ℓ r s n).Off (register ℓ r' s' n').read :=
  Boxes.Register.off_read (disjoint_block (.inl h))

def residue (n : ℕ) : (Fin s → ℤ_[ℓ]) →+ Fin s → ZMod (ℓ ^ n) := (PadicInt.toZModPow n).toAddMonoidHom.compLeft _

theorem residue_apply (b : Fin s → ℤ_[ℓ]) (i) : residue n b i = PadicInt.toZModPow n (b i) := rfl
theorem residue_dot (b v : Fin s → ℤ_[ℓ]) : residue n b ⬝ᵥ residue n v = PadicInt.toZModPow n (b ⬝ᵥ v) :=
  ((PadicInt.toZModPow n).map_dotProduct b v).symm

theorem residue_vecMul (b : Fin s → ℤ_[ℓ]) (g) : residue n (b ᵥ* g) = residue n b ᵥ* (PadicInt.toZModPow n).mapMatrix g :=
  funext ((PadicInt.toZModPow n).map_vecMul g b)

theorem residue_mulVec (v : Fin s → ℤ_[ℓ]) (g) : residue n (g *ᵥ v) = (PadicInt.toZModPow n).mapMatrix g *ᵥ residue n v :=
  funext ((PadicInt.toZModPow n).map_mulVec g v)

def fracPow (n : ℕ) : ℤ_[ℓ] →+ UnitAddCircle := ZMod.toAddCircle.comp (PadicInt.toZModPow n).toAddMonoidHom

theorem fracPow_apply (a : ℤ_[ℓ]) : fracPow n a = (PadicInt.toZModPow n a).toAddCircle := rfl
@[simp] theorem fracPow_intCast (a : ℤ) : fracPow n (a : ℤ_[ℓ]) = (a / ℓ ^ n : ℝ) := by simp [fracPow_apply, ZMod.toAddCircle_intCast]
@[simp] theorem fracPow_natCast (a : ℕ) : fracPow n (a : ℤ_[ℓ]) = (a / ℓ ^ n : ℝ) := by simpa using fracPow_intCast (ℓ := ℓ) (n := n) a

theorem fracPow_eq (a : ℤ_[ℓ]) : fracPow n a = frac (a / ℓ ^ n : ℚ_[ℓ]) := by
  obtain ⟨u, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
  rw [eq_add_of_sub_eq e, map_add, fracPow_natCast, fracPow_apply, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self]
  simpa [add_div, NeZero.ne, frac_eq_zero (x := (u : ℚ_[ℓ])) u.2] using (frac_div (ℓ := ℓ) (a.appr n) n).symm

theorem fracPow_pow_mul (a : ℤ_[ℓ]) : fracPow (n + m) ((ℓ : ℤ_[ℓ]) ^ m * a) = fracPow n a := by
  simp only [fracPow_eq]; congr 1; simp [pow_add, field, NeZero.ne]

theorem coefficient_eq (r n) (b : Fin s → ℤ_[ℓ]) (x) : coefficient r n b x = fracPow n (b ⬝ᵥ fun i => number r n i x) := by
  simp only [coefficient, dotProduct, map_sum, fracPow_eq, coordinate_eq]; congr! 2; push_cast; ring

theorem coefficient_eq_read (r n) (b : Fin s → ℤ_[ℓ]) (x) : coefficient r n b x = (residue n b ⬝ᵥ (register ℓ r s n).read x).toAddCircle := by
  simp [coefficient_eq, fracPow_apply, dotProduct, residue_apply, register_read]

theorem coefficient_add (b b' : Fin s → ℤ_[ℓ]) (x) : coefficient r n (b + b') x = coefficient r n b x + coefficient r n b' x := by
  simp [coefficient_eq]

theorem coefficient_congr (h : residue n b = residue n b') : coefficient r n b = coefficient r n b' := by ext; simp [coefficient_eq_read, h]

theorem dependsOn_coefficient (r n) (b : Fin s → ℤ_[ℓ]) : DependsOn (coefficient r n b) (block r s 0 n) := fun _ _ e => by
  simp [coefficient_eq_read, (register ℓ r s n).dependsOn e]

theorem finitary_coefficient (r n) (b : Fin s → ℤ_[ℓ]) : Finitary (coefficient r n b) := ⟨_, dependsOn_coefficient r n b⟩

theorem dependsOn_coefficient_sub (l : j ≤ n) : DependsOn (fun x => coefficient r n b x - coefficient r j b x) (block r s j n) := fun x y e => by
  simp only [coefficient, ← map_sub, ← Finset.sum_sub_distrib, ← sub_mul, coordinate, ← Finset.sum_Ico_eq_sub _ l]
  congr! 7 with i - a m; exact e _ (by simpa using m)

theorem coefficient_eq_of_block {s' n'} (h : ∀ i ∉ block r s' 0 n', x i = y i) (d : r' ≠ r) : coefficient r' n b x = coefficient r' n b y :=
  dependsOn_coefficient _ _ _ fun i m => h i (Finset.disjoint_left.1 (disjoint_block (.inl d)) m)

section
variable {e : State ℓ → Fin s → ZMod (ℓ ^ n)}

theorem coefficient_move (h : (register ℓ r s n).Off e) (x) :
    coefficient r n b (pull ((register ℓ r s n).move e) x) = coefficient r n b x + (residue n b ⬝ᵥ e x).toAddCircle := by
  simp [coefficient_eq_read, Boxes.Register.read_move h]

theorem coefficient_move_ne {s'} {b : Fin s' → ℤ_[ℓ]} (d : r' ≠ r) (x) :
    coefficient r' m b (pull ((register ℓ r s n).move e) x) = coefficient r' m b x :=
  coefficient_eq_of_block (fun _ => (register ℓ r s n).move_apply e x) d

@[simp] theorem move_inr (x) : pull ((register ℓ r s n).move e) x ∘ .inr = x ∘ .inr := funext fun _ => Boxes.Register.move_apply e x (by simp)

end

def push (r n : ℕ) (e : Controls ℓ → Fin s → ℤ_[ℓ]) : Gate Digit (Fin ℓ) := (register ℓ r s n).move fun x => residue n (e (x ∘ .inr))

variable {e e' : Controls ℓ → Fin s → ℤ_[ℓ]}

theorem read_push (h : Finitary e) (x) :
    (register ℓ r s n).read (pull (push r n e) x) = (register ℓ r s n).read x + residue n (e (x ∘ .inr)) :=
  Boxes.Register.read_move (off_controls (h.map _)) x

theorem coefficient_push (h : Finitary e) (x) :
    coefficient r n b (pull (push r n e) x) = coefficient r n b x + fracPow n (b ⬝ᵥ e (x ∘ .inr)) := by
  simp [coefficient_eq_read, read_push h, residue_dot, fracPow_apply]

theorem coefficient_push_ne (d : r' ≠ r) (x) : coefficient r' m b (pull (push r n e) x) = coefficient r' m b x := coefficient_move_ne d x
@[simp] theorem push_inr (x) : pull (push r n e) x ∘ .inr = x ∘ .inr := move_inr x
theorem push_apply (x) {i} (h : i ∉ block r s 0 n) : pull (push r n e) x i = x i := Boxes.Register.move_apply _ x h

theorem push_add (h : Finitary e) (h' : Finitary e') : push r n (e + e') = push r n e * push r n e' :=
  .trans (by simp [push, Pi.add_def (ι := State ℓ)]) (Boxes.Register.move_add (off_controls (h.map _)) (off_controls (h'.map _)))

@[simp] theorem push_zero : push r n (0 : Controls ℓ → Fin s → ℤ_[ℓ]) = 1 := by
  simpa using push_add (ℓ := ℓ) (r := r) (s := s) (n := n) (e := 0) (e' := 0) (.const _) (.const _)

theorem push_neg (h : Finitary e) : push r n (-e) = (push r n e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← push_add (e := -e) (h.map (-·)) h]; simp)
theorem push_congr (h : ∀ u, residue n (e u) = residue n (e' u)) : push r n e = push r n e' := by simp [push, h]

theorem push_on {S} (h : DependsOn e S) : GateOn (block r s 0 n ∪ .inr '' S) (push r n e).1 :=
  Boxes.Register.move_on ((dependsOn_controls (dependsOn_map h _)).mono subset_union_right) subset_union_left

variable (ℓ) in
def mix (s n : ℕ) : Gate Digit (Fin ℓ) := (register ℓ 0 s n).move (register ℓ 1 s n).read

theorem read_mix (x) : (register ℓ 0 s n).read (pull (mix ℓ s n) x) = (register ℓ 0 s n).read x + (register ℓ 1 s n).read x :=
  Boxes.Register.read_move (off_register zero_ne_one) x

@[simp] theorem coefficient_mix (x) : coefficient 0 n b (pull (mix ℓ s n) x) = coefficient 0 n b x + coefficient 1 n b x := by
  simp [coefficient_eq_read, read_mix]

@[simp] theorem coefficient_mix_ne (d : r ≠ 0) (x) : coefficient r m b (pull (mix ℓ s n) x) = coefficient r m b x := coefficient_move_ne d x
@[simp] theorem mix_inr (x) : pull (mix ℓ s n) x ∘ .inr = x ∘ .inr := move_inr x
theorem mix_apply (x) {i} (h : i ∉ block 0 s 0 n) : pull (mix ℓ s n) x i = x i := Boxes.Register.move_apply _ x h

theorem mix_on : GateOn (block 0 s 0 n ∪ block 1 s 0 n) (mix ℓ s n).1 :=
  Boxes.Register.move_on ((register ℓ 1 s n).dependsOn.mono subset_union_right) subset_union_left

theorem push_mul_mix (h : Finitary e) : push 1 n e * mix ℓ s n = mix ℓ s n * push 1 n e * push 0 n e := gate_ext fun x => by
  have a := off_register (ℓ := ℓ) (s := s) (n := n) (s' := s) (n' := n) zero_ne_one
  have b := off_register (ℓ := ℓ) (s := s) (n := n) (s' := s) (n' := n) one_ne_zero
  refine (register ℓ 0 s n).ext (by simp only [pull_mul, read_mix, read_push h]; simp [push, b.move, read_mix, add_assoc]) fun i m => ?_
  simp only [pull_mul, mix_apply _ m, push_apply _ m]
  by_cases k : i ∈ block 1 s 0 n
  · exact ((register ℓ 1 s n).read_eq ..).1 (by simp [read_push h, mix, a.move]) k
  · simp only [push_apply _ k, mix_apply _ m]

variable (ℓ) in
def exchange (s n : ℕ) : Gate Digit (Fin ℓ) := ((register ℓ 0 s n).exists_swap (K' := register ℓ 1 s n) (disjoint_block (by simp))).choose

theorem exchange_on : GateOn (block 0 s 0 n ∪ block 1 s 0 n) (exchange ℓ s n).1 := by
  unfold exchange; generalize_proofs h; exact h.choose_spec.1

@[simp] theorem read_exchange (x) : (register ℓ 0 s n).read (pull (exchange ℓ s n) x) = (register ℓ 1 s n).read x ∧
    (register ℓ 1 s n).read (pull (exchange ℓ s n) x) = (register ℓ 0 s n).read x := by
  unfold exchange; generalize_proofs h; exact h.choose_spec.2 x

@[simp] theorem coefficient_exchange (x) : coefficient 0 n b (pull (exchange ℓ s n) x) = coefficient 1 n b x ∧
    coefficient 1 n b (pull (exchange ℓ s n) x) = coefficient 0 n b x := by simp [coefficient_eq_read]

@[simp] theorem exchange_inr (x) : pull (exchange ℓ s n) x ∘ .inr = x ∘ .inr := funext fun _ => exchange_on.inv.writes x _ (by simp)

private def linearPerm (n : ℕ) : GL (Fin s) ℤ_[ℓ] →* Equiv.Perm (Fin s → ZMod (ℓ ^ n)) := MonoidHom.toHomPerm <|
  .comp (N := Matrix (Fin s) (Fin s) (ZMod (ℓ ^ n))) ⟨⟨mulVec, funext one_mulVec⟩, fun g h => funext fun v => (mulVec_mulVec v g h).symm⟩
    ((PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp (Units.coeHom _))

def linear (r n : ℕ) : GL (Fin s) ℤ_[ℓ] →* Gate Digit (Fin ℓ) := (register ℓ r s n).perm.comp (linearPerm n)

theorem read_linear (g : GL (Fin s) ℤ_[ℓ]) (x) :
    (register ℓ r s n).read (pull (linear r n g) x) = (PadicInt.toZModPow n).mapMatrix g⁻¹.1 *ᵥ (register ℓ r s n).read x :=
  (register ℓ r s n).read_perm (linearPerm n g) x

theorem coefficient_linear (g : GL (Fin s) ℤ_[ℓ]) (x) : coefficient r n b (pull (linear r n g) x) = coefficient r n (b ᵥ* g⁻¹.1) x := by
  simp only [coefficient_eq_read, read_linear, residue_vecMul, dotProduct_mulVec]

theorem linear_on (g : GL (Fin s) ℤ_[ℓ]) : GateOn (block r s 0 n) (linear r n g).1 := (register ℓ r s n).perm_on (linearPerm n g)
theorem linear_apply (g : GL (Fin s) ℤ_[ℓ]) (x) {i} (h : i ∉ block r s 0 n) : pull (linear r n g) x i = x i := (linear_on g).inv.writes x i h
@[simp] theorem linear_inr (g : GL (Fin s) ℤ_[ℓ]) (x) : pull (linear r n g) x ∘ .inr = x ∘ .inr := funext fun _ => linear_apply g x (by simp)

theorem coefficient_linear_ne (d : r' ≠ r) (g : GL (Fin s) ℤ_[ℓ]) (x) : coefficient r' m b (pull (linear r n g) x) = coefficient r' m b x :=
  coefficient_eq_of_block (fun _ => linear_apply g x) d

theorem linear_eq_one {g : GL (Fin s) ℤ_[ℓ]} (h : (PadicInt.toZModPow n).mapMatrix g.1 = 1) : linear r n g = 1 := by
  rw [← inv_eq_one, ← map_inv]
  exact gate_ext fun x => (register ℓ r s n).ext (by rw [read_linear, inv_inv, h]; simp) fun _ => linear_apply _ x

theorem linear_mul_push (h : Finitary e) (g : GL (Fin s) ℤ_[ℓ]) : linear r n g * push r n e = push r n (g.1 *ᵥ e ·) * linear r n g :=
  gate_ext fun x => (register ℓ r s n).ext
    (by simp only [pull_mul, read_linear, read_push h, read_push (h.map (g.1 *ᵥ ·)), mulVec_add, ← residue_mulVec]; simp)
    fun _ m => by simp only [pull_mul, linear_apply _ _ m, push_apply _ m]

@[simp] theorem coefficient_control (γ : Gate ℕ (Fin ℓ)) (x) : coefficient r n b (pull (control γ) x) = coefficient r n b x := rfl

theorem control_mul_push (h : Finitary e) (γ : Gate ℕ (Fin ℓ)) : control γ * push r n e = push r n (fun u => e (pull γ u)) * control γ :=
  gate_ext fun x => (register ℓ r s n).ext ((read_push h _).trans (read_push (h.gate γ⁻¹) x).symm) fun
    | .inl _, m => by simp [push_apply _ m]
    | .inr i, m => (push_apply _ m).trans (show pull γ (x ∘ .inr) i = pull γ (pull (push r n _) x ∘ .inr) i by rw [push_inr])

end GaussianFoundations.SlidingFunctions
