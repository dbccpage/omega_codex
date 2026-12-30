import Gln.Reciprocity.FontaineMazur.Local.Periods.Bezout
import Gln.Reciprocity.FontaineMazur.Local.Periods.Operators

noncomputable section

open PeriodRingTheory FontaineMazurTheory.Traces FontaineMazurTheory.Fine Finset

namespace FontaineMazurTheory.Local.Periods.Operators

variable {ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing}
  {E : Elements S β} {k : I → ℕ} (O : Operators ℓ E k) {n κ : Type} [Fintype n] [Fintype κ] {j r h : I → ℕ} {w : ℕ}

local notation "Z" => fun i => ZMod (ℓ ^ k i)

def t (i : I) : O.ring i := ⟨_, O.twoPiI_mem i⟩

def pow (r : I → ℕ) (i : I) : O.ring i := ℓ ^ r i

@[simp] theorem coe_t (i : I) : (O.t i : Bmax ℓ) = twoPiI ℓ := rfl

@[simp] theorem coe_pow (i : I) : (O.pow r i : Bmax ℓ) = ℓ ^ r i := by simp [pow]

@[simp] theorem coe_frob (b) (i : I) : (O.frob j b i : Bmax ℓ) = fr^[j i] (b i) := rfl

theorem op_mul (a b x) : O.op (a * b) x = O.op a (O.op b x) := by rw [map_mul]; rfl

theorem op_comm (a b x) : O.op a (O.op b x) = O.op b (O.op a x) := by rw [← op_mul, mul_comm, op_mul]

theorem op_deep {b : ∀ i, O.ring i} (h : ∀ i, (b i : Bmax ℓ) ∈ deep ℓ) (x) : O.op b x = 0 := by
  rw [O.op_eq b 0 (by simpa using h), ← O.op_eq 0 0 (by simp), map_zero]; rfl

theorem op_congr {a b : ∀ i, O.ring i} (h : ∀ i, (a i : Bmax ℓ) - b i ∈ deep ℓ) (x) : O.op a x = O.op b x := by
  have := O.op_deep (b := a - b) h x
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem op_pow (x) : O.op (O.pow r) x = E.map (fun i => AddMonoidHom.mulLeft ((ℓ : ZMod (ℓ ^ k i)) ^ r i)) x := by
  rw [O.op_eq _ (fun i => ℓ ^ r i) (by simp)]
  simp only [map_pow, map_natCast]

theorem injective_t_pow (w : ℕ) : Function.Injective (O.op (O.t ^ w)) := by
  rw [map_pow, AddMonoid.End.coe_pow]; exact O.bijective.1.iterate w

theorem fr_iterate_ell (m : ℕ) : fr^[m] (ℓ : Bmax ℓ) = ℓ := Function.iterate_fixed (map_natCast ..) m

variable {O} {Ψ : I → κ → n → Bmax ℓ} {c : κ → E.El fun i => ZMod (ℓ ^ k i)} {m : n → E.El fun i => ZMod (ℓ ^ k i)}

theorem Obeys.single (ob : O.Obeys w Ψ j c m) (a : n) (x : ∀ i, O.ring i) (y : κ → ∀ i, O.ring i)
    (h : ∀ i b, ∃ z ∈ O.ring i, x i * Ψ i b a + y b i * twoPiI ℓ ^ w = ℓ ^ k i * z) :
    O.op (O.frob j x) (m a) + ∑ b, O.op (O.frob j (y b)) (c b) = 0 := by
  classical
  have := ob (fun a' => if a' = a then x else 0) y fun i b => by
    rw [Fintype.sum_eq_single a fun a' ne => by simp [ne], if_pos rfl]; exact h i b
  rwa [Fintype.sum_eq_single a fun a' ne => O.op_deep (by simp [ne]) _, if_pos rfl] at this

theorem Obeys.eq (ob : O.Obeys w Ψ j c m) (a : n) (ψ : κ → ∀ i, O.ring i) (h : ∀ b i, ψ b i = Ψ i b a) :
    O.op (O.t ^ w) (O.op (O.pow fun i => w * j i) (m a)) = ∑ b, O.op (O.frob j (ψ b)) (c b) := by
  have := ob.single a (-O.t ^ w) ψ fun i b => ⟨0, zero_mem _, by simp [h, mul_comm]⟩
  have e : O.frob j (-O.t ^ w) = -(O.t ^ w * O.pow fun i => w * j i) := by
    ext i
    simp [fr_iterate_twoPiI]; ring
  rw [e, map_neg] at this
  rw [← op_mul]
  exact neg_add_eq_zero.1 this

@[simp] theorem op_pow_zero (x) : O.op (O.pow fun _ => 0) x = x := by
  rw [show (O.pow fun _ => 0) = 1 from funext fun _ => pow_zero _, map_one]; rfl

theorem Obeys.pow_eq_zero (ob : O.Obeys w Ψ j c m) (mem : ∀ i b a, Ψ i b a ∈ O.ring i) (zero : ∀ b, c b = 0) (a : n) :
    O.op (O.pow fun i => w * j i) (m a) = 0 := O.injective_t_pow w <| by
  rw [ob.eq a (fun b i => ⟨_, mem i b a⟩) fun _ _ => rfl]
  simp only [zero, map_zero, sum_const_zero]

theorem Obeys.divisible {Ψ₀ : n → Bmax ℓ} {c} {N : ℕ}
    (ob : O.Obeys (N + 2) (fun i (_ : Unit) a => (ℓ : Bmax ℓ) ^ r i * (twoPiI ℓ * Ψ₀ a)) j (fun _ => c) m) {a : n}
    {x y z : I → Bmax ℓ} (bez : ∀ i, IsBezout (Ψ₀ a) (j i) (h i) (x i) (y i) (z i))
    (mem : ∀ i, x i ∈ O.ring i ∧ y i ∈ O.ring i ∧ twoPiI ℓ * z i ∈ O.ring i) (fit : ∀ i, r i + j i + h i ≤ k i) :
    O.op (O.pow fun i => k i - h i) c = 0 := by
  choose d hd using fun i => Nat.exists_eq_add_of_le (fit i)
  have := ob.single a (fun i => ℓ ^ d i * O.t i ^ N * ⟨x i, (mem i).1⟩)
    (fun _ i => ℓ ^ (d i + r i) * (ℓ ^ j i + ⟨y i, (mem i).2.1⟩)) fun i _ =>
    ⟨_, mul_mem (mem i).2.2 (pow_mem (O.twoPiI_mem i) N), by
      push_cast [coe_t]
      rw [hd i]
      linear_combination (ℓ : Bmax ℓ) ^ (d i + r i) * twoPiI ℓ ^ (N + 1) * (bez i).eq⟩
  rw [O.op_deep (x := m a), zero_add, Fintype.sum_unique] at this
  · refine (O.op_congr (fun i => ?_) c).symm.trans this
    convert Ideal.mul_mem_left _ ((ℓ : Bmax ℓ) ^ (d i + r i)) (fr_iterate_mem_deep (bez i).dvd_y) using 1
    rw [coe_pow, show k i - h i = d i + r i + j i by have := hd i; omega]
    simp [fr_iterate_ell]; ring
  · exact fun i => fr_iterate_mem_deep (ℓ := ℓ) ((bez i).dvd_a.mul_left _)

variable (O) [S.Moderate fun i => ZMod (ℓ ^ k i)]

theorem exists_pow_eq (le : ∀ i, h i ≤ k i) {c} (zero : O.op (O.pow fun i => k i - h i) c = 0) :
    ∃ c', O.op (O.pow h) c' = c := by
  simp only [op_pow] at zero ⊢
  refine E.exists_map (fun i b e => ?_) zero
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective b
  have : ℓ ^ (k i - h i) * ℓ ^ h i ∣ ℓ ^ (k i - h i) * b := by
    rw [pow_sub_mul_pow _ (le i), ← ZMod.natCast_eq_zero_iff]; simpa using e
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos _) this
  exact ⟨a, by simp⟩

theorem dim_le_of_divisible (Y : AddSubgroup (E.El Z)) [E.IsDef Y] (le : ∀ i, r i ≤ k i)
    (dvd : ∀ c ∈ Y, ∃ c', O.op (O.pow r) c' = c) : E.dim Y + (E.value fun i => r i * Real.log ℓ) ≤ E.entropy Z := by
  simp only [op_pow] at dvd
  have := (E.dim_mono (X := Y) (X' := (E.map fun i => AddMonoidHom.mulLeft ((ℓ : ZMod (ℓ ^ k i)) ^ r i)).range) dvd).trans_eq (E.rank_map _)
  grw [this, ← E.value_add]
  refine E.value_mono fun i => ?_
  have sub : (AddMonoidHom.mulLeft ((ℓ : ZMod (ℓ ^ k i)) ^ r i)).range ≤ .zmultiples ((ℓ : ZMod (ℓ ^ k i)) ^ r i) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨b, by simp [mul_comm]⟩
  have card := (AddSubgroup.card_le_of_le sub).trans <| (Nat.card_zmultiples _).trans_le <|
    addOrderOf_le_of_nsmul_eq_zero (NeZero.pos (ℓ ^ (k i - r i))) (by
      rw [nsmul_eq_mul, ← Nat.cast_pow, ← Nat.cast_mul, pow_sub_mul_pow _ (le i), ZMod.natCast_self])
  have := Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 card)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (le i)] at this
  rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow]
  linarith

theorem le_codim {A C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (C i)] [S.Moderate A] [S.Moderate C]
    (cc : E.El C →+ E.El Z) [E.IsDefHom cc] (bij : Function.Bijective cc) (co : n → E.El A →+ E.El Z)
    (inj : ∀ m, (∀ a, co a m = 0) → m = 0) {Ψ₀ : n → Bmax ℓ} {a : n} {N M : ℕ} {x y z : I → Bmax ℓ}
    (bez : ∀ i, IsBezout (Ψ₀ a) (j i) (h i) (x i) (y i) (z i)) (memΨ : ∀ a i, twoPiI ℓ * Ψ₀ a ∈ O.ring i)
    (mem : ∀ i, x i ∈ O.ring i ∧ y i ∈ O.ring i ∧ twoPiI ℓ * z i ∈ O.ring i) (fit : ∀ i, M * h i + j i ≤ k i)
    (G₀ G₁ : Fin (M + 1) → AddSubgroup (E.El fun i => C i × A i)) (isDef : ∀ s, E.IsDef (G₀ s))
    (full : ∀ s, E.entropy C ≤ E.dim (G₀ s))
    (ob₀ : ∀ s c m, E.pair c m ∈ G₀ s → O.Obeys (N + 2)
      (fun i (_ : Unit) a => (ℓ : Bmax ℓ) ^ (s.1 * h i) * (twoPiI ℓ * Ψ₀ a)) (fun _ => 0) (fun _ => cc c) (co · m))
    (ob₁ : ∀ s c m, E.pair c m ∈ G₁ s → O.Obeys (N + 2)
      (fun i (_ : Unit) a => (ℓ : Bmax ℓ) ^ (s.1 * h i) * (twoPiI ℓ * Ψ₀ a)) j (fun _ => cc c) (co · m))
    (B : AddSubgroup (E.El A)) [E.IsDef B]
    (transport : ∀ s, (∀ m, E.pair 0 m ∈ G₁ s → ∀ a, O.op (O.pow fun i => (N + 2) * j i) (co a m) = 0) →
      ∀ c m, E.pair c m ∈ G₀ s → m ∈ B → ∃ m', E.pair c m' ∈ G₁ s) :
    E.dim B + (E.value fun i => (M * h i : ℕ) * Real.log ℓ) ≤ E.entropy A := by
  have eq (s c m) (hm : E.pair c m ∈ G₀ s) (a) : O.op (O.t ^ (N + 2)) (co a m) =
      O.op (fun i => ⟨_, memΨ a i⟩) (O.op (O.pow fun i => s.1 * h i) (cc c)) := by
    have := (ob₀ s c m hm).eq a (fun _ => (O.pow fun i => s.1 * h i) * fun i => ⟨_, memΨ a i⟩) (by simp)
    simp only [mul_zero, op_pow_zero, Fintype.sum_unique] at this
    rw [this, op_comm, ← op_mul]; rfl
  have graph (s) : ∃ ω, E.IsDefHom ω ∧ G₀ s = E.graph ω := by
    refine E.exists_eq_graph _ (full s) ((E.dim_nonpos_iff _).2 ((AddSubgroup.eq_bot_iff_forall _).2 (E.forall_pair.2 ?_)))
    rintro c m ⟨hm, zero⟩
    obtain rfl : c = 0 := by simpa using zero
    exact E.pair_eq_zero.2 ⟨rfl, inj m fun a => O.injective_t_pow (N + 2) (by simp only [eq s 0 m hm, map_zero])⟩
  choose ω _ graph using graph
  have on (s c) : E.pair c (ω s c) ∈ G₀ s := by simp [graph]
  have step (s : ℕ) (le : s ≤ M) : ∀ c ∈ (B.comap (ω 0)).map cc, ∃ c', O.op (O.pow fun i => s * h i) c' = c := by
    rintro _ ⟨c, hc, rfl⟩
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨c₁, e⟩ := bij.2.exists.1 (ih (by omega))
      let s' : Fin (M + 1) := ⟨s, by omega⟩
      have same : ω s' c₁ = ω 0 c := sub_eq_zero.1 <| inj _ fun a => by
        rw [map_sub, sub_eq_zero]
        refine O.injective_t_pow (N + 2) ?_
        rw [eq _ _ _ (on ..), eq _ _ _ (on ..), e]
        simp only [Fin.val_zero, zero_mul, op_pow_zero]
      obtain ⟨m', hm'⟩ := transport s' (fun m hm => (ob₁ _ _ _ hm).pow_eq_zero
        (fun i _ a => mul_mem (pow_mem (natCast_mem ..) _) (memΨ a i)) fun _ => map_zero _) c₁ _ (on ..) (same ▸ hc)
      have fit' (i) : s * h i + j i + h i ≤ k i := by nlinarith [fit i]
      obtain ⟨c₂, e₂⟩ := O.exists_pow_eq (fun i => le_add_self.trans (fit' i)) ((ob₁ _ _ _ hm').divisible bez mem fit')
      refine ⟨c₂, ?_⟩
      rw [← e, ← e₂, ← op_mul]
      exact O.op_congr (fun i => by simp [add_mul, pow_add]) _
  have h1 := O.dim_le_of_divisible _ (fun i => le_self_add.trans (fit i)) (step M le_rfl)
  rw [E.dim_map _ _ fun x _ => (map_eq_zero_iff _ bij.1).1, E.dim_comap] at h1
  have h2 := E.dim_le_of_surjOn ⊤ ⊤ cc fun y _ => by simpa using bij.2 y
  have h3 := E.rank_add_dim_ker (ω 0)
  have h4 := E.dim_sup_add_dim_inf (ω 0).range B
  have h5 := E.dim_le ((ω 0).range ⊔ B)
  simp only [Elements.rank, Elements.dim_top] at h2 h3
  linarith

end FontaineMazurTheory.Local.Periods.Operators
