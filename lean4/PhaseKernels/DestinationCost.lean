import PhaseKernels.SiteCost
/-!
# Destination-indexed quadratic step costs: mass keeping forces a constant coefficient (OWE-9503)

Core-only Lean 4.33; imports `PhaseKernels.SiteCost` (`DER-11506`), which builds on
`PhaseKernels.GaussNorm` (`DER-11501`) and `PhaseKernels.QuadraticMassKeeping` (`DER-11500`).

Terms (what must hold for the result to count), identical to `SiteCost`:
* `S` is a commutative ring with one (`Scalars R`) and `NoZeroDivisors S`;
* `z` has exact order `p` (`ExactOrder S p z`);
* `p` is an odd prime, given as Euclid's property over `Int` and `¬ (p : Int) ∣ 2`;
* `p` ones are not zero in `S` (`hp1 : sumTo S (fun _ => S.one) p ≠ S.zero`).

Setting. Destination site `x` carries the quadratic step coefficient `α(x)`:
`K(y, x) = z^(α(x) (x − y)²)`. Unlike `SiteCost`, where `α(y)` lives on the row and the row
pair reduces to a single quadratic Gauss sum, here row `y` against row `y'` has exponent
`α(x) ((x − y)² − (x − y')²) = (y' − y) · α(x) · (2 x − (y + y'))`.

Proof method (character projection + finite pigeonhole, no `CharZero` term needed):
1. From Euclid's property and `0 < p`, multiplication by `a` with `¬ p ∣ a` is injective on
   `0..p−1`, hence surjective by finite pigeonhole on `List.range p`; in particular `2` and any
   nonzero difference `α(x₀) − α(x₁)` mod `p` have modular inverses.
2. For any `s : Int` and `1 ≤ d < p`, solving `2 y ≡ s − d (mod p)` and `y' ≡ y + d (mod p)`
   gives distinct rows `y, y' < p`, so `F(d, s) = Σ_{x<p} z^(d · α(x) (2 x − s)) = 0`.
3. Summing `z^(−d C) F(d, s)` over `d < p` isolates `d = 0`, which equals `p` ones (`≠ 0`),
   while swapping sums and applying `geom_zero` shows that at least one `x < p` must satisfy
   `p ∣ α(x) (2 x − s) − C`.
4. Thus `x ↦ α(x) (2 x − s) mod p` is surjective onto `0..p−1` for every `s`, hence injective
   by finite pigeonhole. Evaluating at `s = 2 x₁` rules out `p ∣ α(x₀)`, and solving the linear
   collision `(α(x₀) − α(x₁)) s ≡ 2 (α(x₀) x₀ − α(x₁) x₁) (mod p)` rules out `¬ p ∣ α(x₀) − α(x₁)`.

Results:
* `dest_mass_keeping_iff`: distinct rows on `0..p−1` pair to zero iff `(∀ x < p, p ∣ α(x) − α(0))`
  and `¬ p ∣ α(0)`.
* `dest_uniform_coefficient` and `dest_nonzero_coefficient`: the two projections of that iff.
-/

namespace MassKeeping

set_option linter.unusedSimpArgs false

section FinitePigeonhole

private theorem mem_split_nat {x : Nat} : ∀ {L : List Nat}, x ∈ L →
    ∃ A B : List Nat, L = A ++ x :: B
  | [], h => nomatch h
  | _ :: ys, .head _ => ⟨[], ys, rfl⟩
  | y :: _, .tail _ hm =>
    let ⟨A, B, hAB⟩ := mem_split_nat hm
    ⟨y :: A, B, by rw [hAB]; rfl⟩

private theorem mem_append_of_ne_nat {y x : Nat} (hne : y ≠ x) :
    ∀ {A B : List Nat}, y ∈ A ++ x :: B → y ∈ A ++ B
  | [], B, h => by
    cases h with
    | head _ => exact absurd rfl hne
    | tail _ hm => exact hm
  | z :: A, B, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hm => exact .tail z (mem_append_of_ne_nat hne hm)

private theorem length_append_cons_nat (A : List Nat) (x : Nat) (B : List Nat) :
    (A ++ x :: B).length = (A ++ B).length + 1 := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, List.length_cons, ih]

private theorem nodup_sub_le_nat :
    ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    obtain ⟨A, B, rfl⟩ := mem_split_nat (hsub x (.head xs))
    have hxs_sub : ∀ y ∈ xs, y ∈ A ++ B := by
      intro y hy
      exact mem_append_of_ne_nat (fun e => hx_not (by rw [← e]; exact hy)) (hsub y (.tail x hy))
    have ih := nodup_sub_le_nat xs (A ++ B) hxs_nd hxs_sub
    rw [List.length_cons, length_append_cons_nat]
    exact Nat.succ_le_succ ih

private def natsBelow : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natsBelow n

private theorem natsBelow_length (n : Nat) : (natsBelow n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natsBelow, ih]

private theorem mem_natsBelow (n x : Nat) : x ∈ natsBelow n ↔ x < n := by
  induction n with
  | zero =>
    unfold natsBelow
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero x h)
  | succ n ih =>
    simp only [natsBelow, List.mem_cons, ih]
    constructor
    · rintro (rfl | hlt) <;> omega
    · intro hlt
      by_cases heq : x = n
      · exact Or.inl heq
      · exact Or.inr (by omega)

private theorem natsBelow_nodup (n : Nat) : (natsBelow n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [natsBelow, List.nodup_cons, mem_natsBelow]
    exact ⟨by omega, ih⟩

private theorem nodup_map_below {f : Nat → Nat} {L : List Nat}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hxs_nd (fun u hu v hv => hinj u (.tail x hu) v (.tail x hv))⟩
    rintro ⟨y, hy, hfy⟩
    have heq := hinj y (.tail x hy) x (.head xs) hfy
    exact hx_not (heq ▸ hy)

private theorem filter_ne_length_lt {x0 : Nat} :
    ∀ {L : List Nat}, L.Nodup → x0 ∈ L → (L.filter (fun x => decide (x ≠ x0))).length < L.length
  | [], _, hm => nomatch hm
  | y :: ys, hnd, hm => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hy_not, hys_nd⟩ := hnd
    rw [List.filter_cons]
    by_cases hyx : y = x0
    · subst hyx
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.length_cons]
      have hkeep : ys.filter (fun x => decide (x ≠ y)) = ys := by
        clear hm
        induction ys with
        | nil => rfl
        | cons z zs ihz =>
          have hzn : z ≠ y := fun e => hy_not (by rw [← e]; exact .head zs)
          have hsub : y ∉ zs := fun h => hy_not (.tail z h)
          rw [List.filter_cons, if_pos (decide_eq_true hzn), ihz hsub (List.nodup_cons.mp hys_nd).2]
      rw [hkeep]
      omega
    · rw [if_pos (decide_eq_true hyx), List.length_cons, List.length_cons]
      cases hm with
      | head _ => exact absurd rfl hyx
      | tail _ hmys =>
        have ih := filter_ne_length_lt hys_nd hmys
        omega

/-- An injection from `0..n−1` to `0..n−1` is surjective. -/
theorem inj_below_surj {n : Nat} {g : Nat → Nat}
    (hcod : ∀ x, x < n → g x < n)
    (hinj : ∀ x y, x < n → y < n → g x = g y → x = y) :
    ∀ c, c < n → ∃ x, x < n ∧ g x = c := by
  intro c hc
  let L1 := (natsBelow n).map g
  by_cases hmem : c ∈ L1
  · rcases List.mem_map.mp hmem with ⟨x, hx, hgx⟩
    exact ⟨x, (mem_natsBelow n x).mp hx, hgx⟩
  · exfalso
    let L2 := (natsBelow n).filter (fun y => decide (y ≠ c))
    have hnd1 : L1.Nodup := nodup_map_below (natsBelow_nodup n) (fun x hx y hy =>
      hinj x y ((mem_natsBelow n x).mp hx) ((mem_natsBelow n y).mp hy))
    have hsub : ∀ y ∈ L1, y ∈ L2 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hlt : g x < n := hcod x ((mem_natsBelow n x).mp hx)
      have hne : g x ≠ c := fun e => hmem (e ▸ hy)
      exact List.mem_filter.mpr ⟨(mem_natsBelow n (g x)).mpr hlt, decide_eq_true hne⟩
    have hle := nodup_sub_le_nat L1 L2 hnd1 hsub
    have hlt := filter_ne_length_lt (natsBelow_nodup n) ((mem_natsBelow n c).mpr hc)
    have hl1 : L1.length = n := by rw [List.length_map, natsBelow_length]
    rw [hl1] at hle
    rw [natsBelow_length] at hlt
    dsimp only [L2] at hle
    omega

/-- A surjection from `0..n−1` onto `0..n−1` is injective. -/
theorem surj_below_inj {n : Nat} {g : Nat → Nat}
    (hsurj : ∀ c, c < n → ∃ x, x < n ∧ g x = c) :
    ∀ x y, x < n → y < n → g x = g y → x = y := by
  intro x0 x1 hx0 hx1 heq
  by_cases hxy : x0 = x1
  · exact hxy
  · exfalso
    let Ldrop := (natsBelow n).filter (fun x => decide (x ≠ x0))
    have hcov : ∀ c ∈ natsBelow n, c ∈ Ldrop.map g := by
      intro c hc
      obtain ⟨x, hx, hgx⟩ := hsurj c ((mem_natsBelow n c).mp hc)
      rw [List.mem_map]
      by_cases hxx0 : x = x0
      · subst hxx0
        refine ⟨x1, List.mem_filter.mpr ⟨(mem_natsBelow n x1).mpr hx1, decide_eq_true (Ne.symm hxy)⟩, ?_⟩
        exact heq.symm.trans hgx
      · exact ⟨x, List.mem_filter.mpr ⟨(mem_natsBelow n x).mpr hx, decide_eq_true hxx0⟩, hgx⟩
    have hle := nodup_sub_le_nat (natsBelow n) (Ldrop.map g) (natsBelow_nodup n) hcov
    have hlt := filter_ne_length_lt (natsBelow_nodup n) ((mem_natsBelow n x0).mpr hx0)
    rw [List.length_map, natsBelow_length] at hle
    rw [natsBelow_length] at hlt
    dsimp only [Ldrop] at hle
    omega

end FinitePigeonhole

section ModularLinSolve

/-- Over an odd prime (Euclid's property), `a · x ≡ b (mod p)` has a solution `x < p` whenever
`¬ p ∣ a`. -/
theorem mod_lin_solve {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (a b : Int) (ha : ¬ (p : Int) ∣ a) :
    ∃ x : Nat, x < p ∧ (p : Int) ∣ (a * (x : Int) - b) := by
  let g : Nat → Nat := fun x => ((a * (x : Int)) % (p : Int)).toNat
  have hcod : ∀ x, x < p → g x < p := by
    intro x _
    have h0 := Int.emod_nonneg (a * (x : Int)) (by omega : (p : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos (a * (x : Int)) (by omega : (0 : Int) < p)
    dsimp [g]; omega
  have hinj : ∀ x y, x < p → y < p → g x = g y → x = y := by
    intro x y hx hy hgx
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have h0x := toNat_emod (p := p) hp (a * (x : Int))
      have h0y := toNat_emod (p := p) hp (a * (y : Int))
      have hmod : (a * (x : Int)) % (p : Int) = (a * (y : Int)) % (p : Int) := by
        dsimp [g] at hgx; omega
      have hsub0 : (a * (x : Int) - a * (y : Int)) % (p : Int) = 0 :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod
      have hdvd : (p : Int) ∣ a * ((x : Int) - (y : Int)) := by
        rw [Int.mul_sub]
        exact Int.dvd_of_emod_eq_zero hsub0
      rcases euclid _ _ hdvd with hda | hdd
      · exact ha hda
      · obtain ⟨k, hk⟩ := hdd
        have hlt1 : -((p : Int)) < (x : Int) - (y : Int) := by omega
        have hlt2 : (x : Int) - (y : Int) < (p : Int) := by omega
        have hk0 : k = 0 := by
          by_cases hkpos : 0 < k
          · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
            omega
          · by_cases hkneg : k < 0
            · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              omega
            · omega
        rw [hk0, Int.mul_zero] at hk
        omega
  let c := (b % (p : Int)).toNat
  have hc : c < p := by
    have h0 := Int.emod_nonneg b (by omega : (p : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos b (by omega : (0 : Int) < p)
    dsimp [c]; omega
  obtain ⟨x, hx, hgx⟩ := inj_below_surj hcod hinj c hc
  refine ⟨x, hx, ?_⟩
  have h0x := toNat_emod (p := p) hp (a * (x : Int))
  have h0b := toNat_emod (p := p) hp b
  have hmod : (a * (x : Int)) % (p : Int) = b % (p : Int) := by
    dsimp [g, c] at hgx; omega
  exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod)

end ModularLinSolve

variable {R : Type} (S : Scalars R) {p : Nat} {z : R}

/-- Exponent of the destination-indexed quadratic kernel: `α(x) (x − y)²`. -/
def destExp (α : Int → Int) (y x : Int) : Int := α x * (x - y) * (x - y)

theorem dest_exp_diff (α : Int → Int) (y y' x : Int) :
    destExp α y x - destExp α y' x = (y' - y) * (α x * (2 * x - (y + y'))) := by
  have e2 : 2 * x = x + x := by omega
  rw [e2]
  unfold destExp
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem sumTo_zero (n : Nat) : sumTo S (fun _ => S.zero) n = S.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, S.add_zero]

theorem sumTo_add (f g : Nat → R) (n : Nat) :
    sumTo S (fun i => S.add (f i) (g i)) n = S.add (sumTo S f n) (sumTo S g n) := by
  induction n with
  | zero => simp only [sumTo, S.add_zero]
  | succ n ih =>
    simp only [sumTo, ih]
    have : Std.Associative S.add := ⟨S.add_assoc⟩
    have : Std.Commutative S.add := ⟨S.add_comm⟩
    ac_rfl

theorem sumTo_swap (f : Nat → Nat → R) (m n : Nat) :
    sumTo S (fun i => sumTo S (fun j => f i j) n) m =
      sumTo S (fun j => sumTo S (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [sumTo]; exact (sumTo_zero S n).symm
  | succ m ih =>
    simp only [sumTo, ih, ← sumTo_add]

theorem odd_prime_ge_three (hord : ExactOrder S p z) (_h1 : S.one ≠ S.zero)
    (h2 : ¬ (p : Int) ∣ 2) : 3 ≤ p := by
  have hp := hord.pos
  by_cases hp1 : p = 1
  · subst hp1
    exact absurd ⟨2, by omega⟩ h2
  · by_cases hp2 : p = 2
    · subst hp2
      exact absurd ⟨1, by omega⟩ h2
    · omega

/-- If all distinct rows pair to zero, then for every `s` and `1 ≤ d < p`,
`Σ_{x<p} z^(d · α(x) (2 x − s)) = 0`. -/
theorem dest_mode_vanishes (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2)
    (α : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
    (d : Nat) (hd0 : 0 < d) (hdp : d < p) (s : Int) :
    sumTo S (fun x : Nat => zp S p z ((d : Int) * (α (x : Int) * (2 * (x : Int) - s)))) p
      = S.zero := by
  have hp := hord.pos
  obtain ⟨y, hy, hyd⟩ := mod_lin_solve hp euclid 2 (s - (d : Int)) h2
  let y' : Nat := (((y : Int) + (d : Int)) % (p : Int)).toNat
  have hy' : y' < p := by
    have h0 := Int.emod_nonneg ((y : Int) + (d : Int)) (by omega : (p : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos ((y : Int) + (d : Int)) (by omega : (0 : Int) < p)
    dsimp [y']; omega
  have hy'mod : ((y' : Int) - ((y : Int) + (d : Int))) % (p : Int) = 0 := by
    have h0 := toNat_emod (p := p) hp ((y : Int) + (d : Int))
    dsimp [y']
    rw [h0]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (Int.emod_emod _ _)
  have hdiff : (p : Int) ∣ ((y' : Int) - (y : Int) - (d : Int)) := by
    have : (y' : Int) - (y : Int) - (d : Int) = (y' : Int) - ((y : Int) + (d : Int)) := by omega
    rw [this]
    exact Int.dvd_of_emod_eq_zero hy'mod
  have hne : y ≠ y' := by
    intro heq
    rw [← heq] at hdiff
    obtain ⟨k, hk⟩ := hdiff
    have hd_pos : (0 : Int) < (d : Int) := by omega
    have hd_lt : (d : Int) < (p : Int) := by omega
    by_cases hk0 : k = 0
    · rw [hk0, Int.mul_zero] at hk; omega
    · by_cases hkpos : 0 < k
      · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
        omega
      · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  have hsum : (p : Int) ∣ (((y : Int) + (y' : Int)) - s) := by
    obtain ⟨k1, hk1⟩ := hyd
    obtain ⟨k2, hk2⟩ := hdiff
    refine ⟨k1 + k2, ?_⟩
    rw [Int.mul_add]
    omega
  have hrow := hk y y' hy hy' hne
  have hcongr : (fun x : Nat => zp S p z ((d : Int) * (α (x : Int) * (2 * (x : Int) - s))))
      = (fun x : Nat => zp S p z
          (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) := by
    funext x
    rw [dest_exp_diff]
    apply zp_congr S
    obtain ⟨k2, hk2⟩ := hdiff
    obtain ⟨ks, hks⟩ := hsum
    refine ⟨-(k2 * (α (x : Int) * (2 * (x : Int) - s))) +
      ((y' : Int) - (y : Int)) * (α (x : Int) * ks), ?_⟩
    have key : (d : Int) * (α (x : Int) * (2 * (x : Int) - s)) -
        ((y' : Int) - (y : Int)) * (α (x : Int) * (2 * (x : Int) - ((y : Int) + (y' : Int))))
        = -(((y' : Int) - (y : Int) - (d : Int)) * (α (x : Int) * (2 * (x : Int) - s))) +
          ((y' : Int) - (y : Int)) * (α (x : Int) * (((y : Int) + (y' : Int)) - s)) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
        Int.neg_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    rw [key, hk2, hks]
    simp only [Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hcongr]
  exact hrow

/-- Character projection over `d < p` shows `x ↦ α(x) (2 x − s) mod p` hits every residue `C`. -/
theorem dest_linear_surj (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
    (s C : Int) :
    ∃ x : Nat, x < p ∧ (p : Int) ∣ (α (x : Int) * (2 * (x : Int) - s) - C) := by
  have hp := hord.pos
  have hper := hord.period
  let term : Nat → Nat → R := fun d x =>
    zp S p z ((d : Int) * (α (x : Int) * (2 * (x : Int) - s) - C))
  -- Evaluate outer sum over d < p: d = 0 gives p ones, d > 0 gives 0.
  have hd_eval : sumTo S (fun d => sumTo S (fun x => term d x) p) p
      = sumTo S (fun _ => S.one) p := by
    have hd_pos : ∀ d : Nat, 0 < d → d < p → sumTo S (fun x => term d x) p = S.zero := by
      intro d hd0 hdp
      have hsplit : (fun x : Nat => term d x) =
          fun x : Nat => S.mul (zp S p z (-((d : Int) * C)))
            (zp S p z ((d : Int) * (α (x : Int) * (2 * (x : Int) - s)))) := by
        funext x
        dsimp [term]
        rw [← zp_add S hp hper]
        apply zp_congr S
        refine ⟨0, ?_⟩
        simp only [Int.mul_sub, Int.mul_zero]
        omega
      rw [hsplit, ← mul_sum S, dest_mode_vanishes S hord euclid h2 α hk d hd0 hdp s, mul_zero S]
    have hd0_val : sumTo S (fun x => term 0 x) p = sumTo S (fun _ => S.one) p := by
      congr 1; funext x; dsimp [term]; rw [Int.zero_mul, zp_zero]
    -- Peel from p down using induction on k ≤ p.
    have peel : ∀ k : Nat, k ≤ p → (0 < k) →
        sumTo S (fun d => sumTo S (fun x => term d x) p) k = sumTo S (fun _ => S.one) p := by
      intro k hkp hk0
      induction k with
      | zero => exact False.elim (Nat.not_lt_zero 0 hk0)
      | succ k ih =>
        cases k with
        | zero => simp only [sumTo, zero_add S, hd0_val]
        | succ k' =>
          have h1 : k' + 1 ≤ p := Nat.le_of_lt (Nat.lt_of_succ_le hkp)
          have h2' : 0 < k' + 1 := Nat.succ_pos k'
          have h3 : k' + 1 < p := Nat.lt_of_succ_le hkp
          rw [sumTo, ih h1 h2', hd_pos (k' + 1) h2' h3, S.add_zero]
    exact peel p (Nat.le_refl p) hp
  -- Suppose for contradiction that no x < p satisfies p ∣ (α(x)(2x - s) - C).
  -- Note: constructive bounded decidability on x < p!
  let hit : Bool := (natsBelow p).any (fun x =>
    decide (((α (x : Int) * (2 * (x : Int) - s) - C) % (p : Int)) = 0))
  cases hhit : hit with
  | true =>
    rcases List.any_eq_true.mp hhit with ⟨x, hx, hdec⟩
    exact ⟨x, (mem_natsBelow p x).mp hx, Int.dvd_of_emod_eq_zero (of_decide_eq_true hdec)⟩
  | false =>
    exfalso
    have hno : ∀ x : Nat, x < p → ¬ (p : Int) ∣ (α (x : Int) * (2 * (x : Int) - s) - C) := by
      intro x hx hdvd
      have hmem : x ∈ natsBelow p := (mem_natsBelow p x).mpr hx
      have hmod0 : (α (x : Int) * (2 * (x : Int) - s) - C) % (p : Int) = 0 :=
        Int.emod_eq_zero_of_dvd hdvd
      have hany : (natsBelow p).any (fun u =>
          decide (((α (u : Int) * (2 * (u : Int) - s) - C) % (p : Int)) = 0)) = true :=
        List.any_eq_true.mpr ⟨x, hmem, decide_eq_true hmod0⟩
      dsimp only [hit] at hhit
      rw [hany] at hhit
      cases hhit
    have hx_zero : ∀ x : Nat, x < p → sumTo S (fun d => term d x) p = S.zero := by
      intro x hx
      let L := α (x : Int) * (2 * (x : Int) - s) - C
      have hterm_pow : (fun d : Nat => term d x) = pow S (zp S p z L) := by
        funext d
        dsimp [term]
        have e : (d : Int) * L = L * (d : Int) := Int.mul_comm _ _
        rw [e, zp_mul_nat S hp hper]
      rw [hterm_pow]
      have hwp : pow S (zp S p z L) p = S.one := by
        rw [← zp_mul_nat S hp hper]
        rw [zp_congr S (b := 0) ⟨L, by rw [Int.sub_zero, Int.mul_comm]⟩, zp_zero]
      exact geom_zero S hz _ (zp_ne_one S hord L (hno x hx)) hwp
    have hall_zero : ∀ k : Nat, k ≤ p → sumTo S (fun x => sumTo S (fun d => term d x) p) k = S.zero := by
      intro k hkp
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumTo, ih (by omega), hx_zero k (by omega), S.add_zero]
    have hswap := sumTo_swap S term p p
    rw [hd_eval, hall_zero p (Nat.le_refl p)] at hswap
    exact hp1 hswap

/-- Injectivity corollary: for every `s`, distinct sites `x₀, x₁ < p` have distinct residues of
`α(x) (2 x − s)` modulo `p`. -/
theorem dest_linear_inj (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
    (s : Int) (x0 x1 : Nat) (hx0 : x0 < p) (hx1 : x1 < p)
    (hcong : (p : Int) ∣ (α (x0 : Int) * (2 * (x0 : Int) - s) -
      α (x1 : Int) * (2 * (x1 : Int) - s))) :
    x0 = x1 := by
  have hp := hord.pos
  let g : Nat → Nat := fun x => ((α (x : Int) * (2 * (x : Int) - s)) % (p : Int)).toNat
  have hsurj : ∀ c, c < p → ∃ x, x < p ∧ g x = c := by
    intro c hc
    obtain ⟨x, hx, hdvd⟩ := dest_linear_surj S hz hord euclid h2 hp1 α hk s (c : Int)
    refine ⟨x, hx, ?_⟩
    have hmod := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hdvd)
    have hcmod : (c : Int) % (p : Int) = (c : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hcmod] at hmod
    have h0 := toNat_emod (p := p) hp (α (x : Int) * (2 * (x : Int) - s))
    dsimp [g]; omega
  have hgx : g x0 = g x1 := by
    have hmod := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hcong)
    have h0 := toNat_emod (p := p) hp (α (x0 : Int) * (2 * (x0 : Int) - s))
    have h1 := toNat_emod (p := p) hp (α (x1 : Int) * (2 * (x1 : Int) - s))
    dsimp [g]; omega
  exact surj_below_inj hsurj x0 x1 hx0 hx1 hgx

/-- Mass keeping forces `¬ p ∣ α(x)` at every site `x < p`. -/
theorem dest_nonzero_coefficient (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
    (x0 : Nat) (hx0 : x0 < p) : ¬ (p : Int) ∣ α (x0 : Int) := by
  intro hdvd
  have hp3 := odd_prime_ge_three S hord (one_ne_zero S hp1) h2
  let x1 : Nat := if x0 = 0 then 1 else 0
  have hx1 : x1 < p := by dsimp [x1]; split <;> omega
  have hne : x0 ≠ x1 := by dsimp [x1]; split <;> omega
  obtain ⟨k, hk0⟩ := hdvd
  have hcong : (p : Int) ∣ (α (x0 : Int) * (2 * (x0 : Int) - 2 * (x1 : Int)) -
      α (x1 : Int) * (2 * (x1 : Int) - 2 * (x1 : Int))) := by
    refine ⟨k * (2 * (x0 : Int) - 2 * (x1 : Int)), ?_⟩
    rw [hk0, Int.sub_self, Int.mul_zero, Int.sub_zero, Int.mul_assoc]
  exact hne (dest_linear_inj S hz hord euclid h2 hp1 α hk (2 * (x1 : Int)) x0 x1 hx0 hx1 hcong)

/-- Mass keeping forces `α` to be constant modulo `p` across `0..p−1`. -/
theorem dest_uniform_coefficient (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α : Int → Int)
    (hk : ∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
    (x0 x1 : Nat) (hx0 : x0 < p) (hx1 : x1 < p) :
    (p : Int) ∣ (α (x0 : Int) - α (x1 : Int)) := by
  by_cases hxy : x0 = x1
  · subst hxy; exact ⟨0, by omega⟩
  · -- Constructive check on `(α x0 - α x1) % p == 0`:
    by_cases hdvd : ((α (x0 : Int) - α (x1 : Int)) % (p : Int)) = 0
    · exact Int.dvd_of_emod_eq_zero hdvd
    · exfalso
      have hndvd : ¬ (p : Int) ∣ (α (x0 : Int) - α (x1 : Int)) :=
        fun h => hdvd (Int.emod_eq_zero_of_dvd h)
      obtain ⟨s, _, hs⟩ := mod_lin_solve hord.pos euclid
        (α (x0 : Int) - α (x1 : Int))
        (2 * (α (x0 : Int) * (x0 : Int) - α (x1 : Int) * (x1 : Int)))
        hndvd
      have hcong : (p : Int) ∣ (α (x0 : Int) * (2 * (x0 : Int) - (s : Int)) -
          α (x1 : Int) * (2 * (x1 : Int) - (s : Int))) := by
        obtain ⟨k, hk_eq⟩ := hs
        refine ⟨-k, ?_⟩
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg,
          Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hk_eq ⊢
        omega
      exact hxy (dest_linear_inj S hz hord euclid h2 hp1 α hk (s : Int) x0 x1 hx0 hx1 hcong)

/-- Complete destination-indexed quadratic mass-keeping theorem (`OWE-9503`): at every odd prime
`p`, distinct rows of `K(y, x) = z^(α(x) (x − y)²)` pair to zero iff `α` is constant mod `p` on
`0..p−1` and `¬ p ∣ α(0)`. -/
theorem dest_mass_keeping_iff (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (α : Int → Int) :
    (∀ y y' : Nat, y < p → y' < p → y ≠ y' →
      sumTo S (fun x : Nat => zp S p z
        (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) p = S.zero)
      ↔ ((∀ x : Nat, x < p → (p : Int) ∣ (α (x : Int) - α 0)) ∧ ¬ (p : Int) ∣ α 0) := by
  have hp := hord.pos
  constructor
  · intro hk
    exact ⟨fun x hx => dest_uniform_coefficient S hz hord euclid h2 hp1 α hk x 0 hx hp,
      dest_nonzero_coefficient S hz hord euclid h2 hp1 α hk 0 hp⟩
  · rintro ⟨hconst, hα0⟩ y y' hy hy' hne
    have hny : ¬ (p : Int) ∣ ((y : Int) - (y' : Int)) := by
      intro hdvd
      obtain ⟨k, hk_eq⟩ := hdvd
      by_cases hk0 : k = 0
      · rw [hk0, Int.mul_zero] at hk_eq; omega
      · by_cases hkpos : 0 < k
        · have : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
          omega
        · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
    -- Rewrite sumTo over x < p to constant α 0.
    have hsum_eq : ∀ k : Nat, k ≤ p →
        sumTo S (fun x : Nat => zp S p z
          (destExp α (y : Int) (x : Int) - destExp α (y' : Int) (x : Int))) k
        = sumTo S (fun x : Nat => zp S p z
            (cost (α 0) 0 0 ((x : Int) - (y : Int)) - cost (α 0) 0 0 ((x : Int) - (y' : Int)))) k := by
      intro k hkp
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumTo, ih (by omega)]
        congr 1
        apply zp_congr S
        obtain ⟨q, hq⟩ := hconst k (by omega)
        refine ⟨q * (((k : Int) - (y : Int)) * ((k : Int) - (y : Int)) -
            ((k : Int) - (y' : Int)) * ((k : Int) - (y' : Int))), ?_⟩
        unfold destExp cost
        have key : α (k : Int) * ((k : Int) - (y : Int)) * ((k : Int) - (y : Int)) -
            α (k : Int) * ((k : Int) - (y' : Int)) * ((k : Int) - (y' : Int)) -
            ((α 0 * ((k : Int) - (y : Int)) * ((k : Int) - (y : Int)) + 0 * ((k : Int) - (y : Int)) + 0) -
             (α 0 * ((k : Int) - (y' : Int)) * ((k : Int) - (y' : Int)) + 0 * ((k : Int) - (y' : Int)) + 0))
            = (α (k : Int) - α 0) * (((k : Int) - (y : Int)) * ((k : Int) - (y : Int)) -
                ((k : Int) - (y' : Int)) * ((k : Int) - (y' : Int))) := by
          simp only [Int.sub_mul, Int.mul_sub, Int.zero_mul, Int.add_zero, Int.mul_assoc]
          omega
        rw [key, hq, Int.mul_assoc]
    rw [hsum_eq p (Nat.le_refl p)]
    exact row_orth S hz hord euclid h2 (α 0) 0 0 hα0 (y : Int) (y' : Int) hny

end MassKeeping

namespace DestinationCostFixture
open MassKeeping

def αDestBump : Int → Int := fun x => if x = 0 then 1 else 2

theorem dest_bump_breaks_row_pair :
    sumTo MassKeepingFixture.S7 (fun x : Nat => zp MassKeepingFixture.S7 3 (2 : Fin 7)
      (destExp αDestBump 0 (x : Int) - destExp αDestBump 1 (x : Int))) 3 ≠ 0 := by decide

theorem dest_const_keeps_row_pair :
    sumTo MassKeepingFixture.S7 (fun x : Nat => zp MassKeepingFixture.S7 3 (2 : Fin 7)
      (destExp (fun _ => 2) 0 (x : Int) - destExp (fun _ => 2) 1 (x : Int))) 3 = 0 := by decide

end DestinationCostFixture
