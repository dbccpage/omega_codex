import Mathlib

set_option maxHeartbeats 200000

open Ideal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Zariski

variable {T Q : Type} [CommRing T] [CommRing Q]

theorem smod_iff (w x y : T) (n : ℕ) :
    x ≡ y [SMOD (span {w} ^ n • ⊤ : Submodule T T)] ↔ w ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem eq_zero_of_dvd {w : T} (h : IsAdicComplete (span {w}) T) {x : T} (hx : ∀ m : ℕ, w ^ m ∣ x) :
    x = 0 :=
  h.toIsHausdorff.haus x fun n => (smod_iff w x 0 n).2 (by simpa using hx n)

def closure (w : T) (F : Submonoid T) : Ideal T where
  carrier := {x | ∀ m : ℕ, ∃ f ∈ F, w ^ m ∣ f * x}
  zero_mem' := fun _ => ⟨1, F.one_mem, by simp⟩
  add_mem' := fun {x y} hx hy m => by
    obtain ⟨f, hf, a, ha⟩ := hx m
    obtain ⟨g, hg, b, hb⟩ := hy m
    exact ⟨f * g, F.mul_mem hf hg, g * a + f * b, by linear_combination g * ha + f * hb⟩
  smul_mem' := fun r x hx m => by
    obtain ⟨f, hf, a, ha⟩ := hx m
    exact ⟨f, hf, r * a, by rw [smul_eq_mul]; linear_combination r * ha⟩

theorem isPrecomplete_of_surjective {w : T} (h : IsPrecomplete (span {w}) T) (π : T →+* Q)
    (hπ : Function.Surjective π) : IsPrecomplete (span {π w}) Q := by
  refine ⟨fun f hf => ?_⟩
  have h1 : ∀ n, ∃ d : T, f (n + 1) = f n + π (w ^ n * d) := fun n => by
    obtain ⟨z, hz⟩ := (smod_iff _ _ _ n).1 (hf (Nat.le_succ n))
    obtain ⟨d, rfl⟩ := hπ z
    exact ⟨-d, by rw [map_mul, map_pow, map_neg]; linear_combination -hz⟩
  choose d hd using h1
  obtain ⟨g0, hg0⟩ := hπ (f 0)
  let g : ℕ → T := fun n => g0 + ∑ i ∈ Finset.range n, w ^ i * d i
  have hs : ∀ n, g (n + 1) = g n + w ^ n * d n := fun n => by
    simp only [g, Finset.sum_range_succ, add_assoc]
  have hg : ∀ n, π (g n) = f n := fun n => by
    induction n with
    | zero => simpa [g] using hg0
    | succ n ih => rw [hs, map_add, ih, hd]
  obtain ⟨L, hL⟩ := h.prec (f := g) (fun {m n} hmn => by
    rw [smod_iff]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hs, ← sub_sub]
      exact dvd_sub ih ((pow_dvd_pow w hmn).mul_right _))
  refine ⟨π L, fun n => ?_⟩
  rw [smod_iff, ← hg, ← map_sub, ← map_pow]
  exact map_dvd π ((smod_iff _ _ _ n).1 (hL n))

theorem root_of_surjective (h : ∀ P : Polynomial T, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x)
    (π : T →+* Q) (hπ : Function.Surjective π) (P : Polynomial Q) (hP : P.Monic)
    (hd : 0 < P.natDegree) : ∃ x, P.IsRoot x := by
  obtain ⟨R, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts P).2 (Polynomial.map_surjective π hπ P)) hP
  obtain ⟨x, hx⟩ := h R h2 (h1 ▸ hd)
  exact ⟨π x, hx.map⟩

section
variable {w : T} {F : Submonoid T} {π : T →+* Q} (hπ : Function.Surjective π)
  (hK : ∀ x, π x = 0 ↔ ∀ m : ℕ, ∃ f ∈ F, w ^ m ∣ f * x)
include hK

theorem map_eq_one (hF : ∀ f ∈ F, IsIdempotentElem f) {f : T} (hf : f ∈ F) : π f = 1 := by
  have := (hK (1 - f)).2 fun m => ⟨f, hf, by rw [(hF f hf).mul_one_sub_self]; exact dvd_zero _⟩
  rw [map_sub, map_one, sub_eq_zero] at this
  exact this.symm

include hπ

theorem isAdicComplete (h : IsAdicComplete (span {w}) T) : IsAdicComplete (span {π w}) Q where
  toIsPrecomplete := isPrecomplete_of_surjective h.toIsPrecomplete π hπ
  haus' x hx := by
    obtain ⟨x, rfl⟩ := hπ x
    refine (hK x).2 fun m => ?_
    obtain ⟨z, hz⟩ := (smod_iff _ _ _ m).1 (hx m)
    obtain ⟨z, rfl⟩ := hπ z
    obtain ⟨f, hf, a, ha⟩ := (hK (x - w ^ m * z)).1
      (by rw [map_sub, map_mul, map_pow]; linear_combination hz) m
    exact ⟨f, hf, a + f * z, by linear_combination ha⟩

theorem torsionFree (h : ∀ x, w * x = 0 → x = 0) (x : Q) (hx : π w * x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := hπ x
  refine (hK x).2 fun m => ?_
  obtain ⟨f, hf, a, ha⟩ := (hK (w * x)).1 (by rw [map_mul, hx]) (m + 1)
  exact ⟨f, hf, a, sub_eq_zero.1 (h _ (by linear_combination ha))⟩

theorem perfect (hF : ∀ f ∈ F, IsIdempotentElem f) {p : ℕ} (hp : p ≠ 0)
    (hs : ∀ x y : T, (x - y) ^ p = x ^ p - y ^ p) (h : Function.Bijective fun x : T => x ^ p) :
    Function.Bijective fun x : Q => x ^ p := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨y, rfl⟩ := hπ y
    rw [← sub_eq_zero, ← map_sub]
    refine (hK _).2 fun m => ?_
    obtain ⟨f, hf, a, ha⟩ := (hK ((x - y) ^ p)).1
      (by rw [hs, map_sub, map_pow, map_pow]; exact sub_eq_zero.2 hxy) (m * p)
    obtain ⟨r, rfl⟩ := h.2 a
    refine ⟨f, hf, r, h.1 ?_⟩
    change (f * (x - y)) ^ p = (w ^ m * r) ^ p
    rw [mul_pow, mul_pow, (hF f hf).pow_eq hp, ← pow_mul]
    exact ha
  · obtain ⟨y, rfl⟩ := hπ y
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨π x, (map_pow π x p).symm⟩

theorem divisibility (hF : ∀ f ∈ F, IsIdempotentElem f) (hc : IsAdicComplete (span {w}) T)
    (h : ∀ (a g : T) (k : ℕ), g ∣ w ^ k → ∃ e, IsIdempotentElem e ∧ g ∣ e * a ∧ a ∣ (1 - e) * g)
    (a g : Q) (k : ℕ) (hg : g ∣ π w ^ k) :
    ∃ e, IsIdempotentElem e ∧ g ∣ e * a ∧ a ∣ (1 - e) * g := by
  obtain ⟨a, rfl⟩ := hπ a
  obtain ⟨g, rfl⟩ := hπ g
  obtain ⟨z, hz⟩ := hg
  obtain ⟨z, rfl⟩ := hπ z
  obtain ⟨f, hf, r, hr⟩ := (hK (g * z - w ^ k)).1
    (by rw [map_sub, map_mul, map_pow, hz, sub_self]) (k + 1)
  have hu : IsUnit (w * r + 1) := Ideal.mem_jacobson_bot.1
    (IsAdicComplete.le_jacobson_bot (span {w}) (Ideal.mem_span_singleton_self w)) r
  have hff : f * f = f := hF f hf
  have h1 : f * g + (1 - f) ∣ w ^ k := by
    rw [← hu.dvd_mul_right]
    exact ⟨f * z + (1 - f) * w ^ k, by
      linear_combination -hr - (g * z - g * w ^ k - z + w ^ k) * hff⟩
  have h2 : π (f * g + (1 - f)) = π g := by
    simp [map_eq_one hK hF hf]
  obtain ⟨e, he, h3, h4⟩ := h a _ k h1
  refine ⟨π e, he.map π, ?_, ?_⟩
  · rw [← h2, ← map_mul]; exact map_dvd π h3
  · have := map_dvd π h4
    rwa [map_mul, h2, map_sub, map_one] at this

end

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Zariski
