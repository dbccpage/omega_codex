import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Defs

namespace SteinbergRankThree.Picard.Cox
open Local

variable {Λ S : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {Z : (C.Net →₀ ℕ) → S → Prop}

@[simp] theorem line_single (j : C.Net) (k : ℕ) : C.line (.single j k) = k • j.line := by simp [line]

theorem Net.mem (j : C.Net) (c) : j.x c ∈ C.sec j.line := C.net_mem j.isNet c

theorem Net.mem_line (j : C.Net) (c) : j.x c ∈ C.sec (C.line (.single j 1)) := by simpa using j.mem c

variable (C) in
theorem exists_net_add : ∃ (z : C.Net) (w : Λ → C.Net), ∀ μ, (w μ).line = z.line + μ := by
  obtain ⟨ν, h⟩ := C.exists_net
  choose n x h using h
  exact ⟨⟨_, _, _, h 0⟩, fun μ => ⟨_, _, _, h μ⟩, by simp⟩

theorem Point.zero_le_of_line {p q : C.Point} (h : ∀ d, p.zero (C.line d) ≤ q.zero (C.line d)) : p.zero ≤ q.zero := fun μ s m => by
  obtain ⟨z, w, e⟩ := C.exists_net_add
  obtain ⟨c, n⟩ := q.net z.isNet
  have l : p.zero (z.line + μ) ≤ q.zero (z.line + μ) := by simpa [e] using h (.single (w μ) 1)
  exact ((q.mul (z.mem c) (p.le _ m)).1 (l ((p.mul (z.mem c) (p.le _ m)).2 (.inr m)))).resolve_left n

variable (C Z) in
structure IsPoint : Prop where
  sub {d s t} : s ∈ C.sec (C.line d) → t ∈ C.sec (C.line d) → Z d s → Z d t → Z d (s - t)
  mul {d e s t} : s ∈ C.sec (C.line d) → t ∈ C.sec (C.line e) → (Z (d + e) (s * t) ↔ Z d s ∨ Z e t)
  ϖ : Z 0 C.ϖ
  net (j : C.Net) : ∃ c, ¬Z (.single j 1) (j.x c)

namespace IsPoint

variable (h : C.IsPoint Z)
include h

theorem exists_not (d) : ∃ s ∈ C.sec (C.line d), ¬Z d s := by
  let M : AddSubmonoid (C.Net →₀ ℕ) :=
    { carrier := {d | ∃ s ∈ C.sec (C.line d), ¬Z d s}
      zero_mem' := by
        obtain ⟨z, -⟩ := C.exists_net_add
        obtain ⟨c, n⟩ := h.net z
        have m : 1 ∈ C.sec (C.line 0) := by simpa using C.one_mem
        exact ⟨1, m, fun k => n (by simpa using (h.mul m (z.mem_line c)).2 (.inl k))⟩
      add_mem' := fun ⟨s, m, n⟩ ⟨t, m', n'⟩ => ⟨s * t, by simpa using C.mul_mem m m', by simp [h.mul m m', n, n']⟩ }
  change d ∈ M
  rw [← d.sum_single]
  refine sum_mem fun j _ => ?_
  obtain ⟨c, n⟩ := h.net j
  simpa using M.nsmul_mem (x := .single j 1) ⟨_, j.mem_line c, n⟩ (d j)

theorem zero (d) : Z d 0 := by simpa using (h.mul (d := 0) (e := d) (by simpa using C.ϖ_mem) (zero_mem _)).2 (.inl h.ϖ)

def vanishing (μ : Λ) : AddSubgroup S :=
  .ofSub {s | s ∈ C.sec μ ∧ ∀ d ν, C.line d = μ + ν → ∀ t ∈ C.sec ν, Z d (s * t)} ⟨0, by simp [h.zero]⟩ fun s a s' b =>
    ⟨add_mem a.1 (neg_mem b.1), fun d ν e t m => by
      rw [← sub_eq_add_neg, sub_mul]
      exact h.sub (e ▸ C.mul_mem a.1 m) (e ▸ C.mul_mem b.1 m) (a.2 d ν e t m) (b.2 d ν e t m)⟩

theorem mem_vanishing {d s} (m : s ∈ C.sec (C.line d)) : s ∈ h.vanishing (C.line d) ↔ Z d s := by
  refine ⟨fun k => by simpa using k.2 d 0 (by simp) 1 C.one_mem, fun k => ⟨m, fun e ν q t mt => ?_⟩⟩
  obtain ⟨u, mu, n⟩ := h.exists_not d
  have := (h.mul m (q ▸ C.mul_mem mu mt)).2 (.inl k)
  rw [mul_left_comm, h.mul mu (q ▸ C.mul_mem m mt)] at this
  exact this.resolve_left n

theorem mul_mem_vanishing {μ ν s t} (k : s ∈ h.vanishing μ) (m : t ∈ C.sec ν) : s * t ∈ h.vanishing (μ + ν) :=
  ⟨C.mul_mem k.1 m, fun d _ e u mu => mul_assoc s t u ▸ k.2 d _ (e.trans (add_assoc ..)) _ (C.mul_mem m mu)⟩

def point : C.Point where
  zero := h.vanishing
  le _ _ k := k.1
  mul {μ ν s t} ms mt := by
    refine ⟨fun k => or_iff_not_imp_left.2 fun n => ⟨mt, fun e ν' q v mv => ?_⟩, ?_⟩
    · by_contra n'
      refine n ⟨ms, fun d μ' r u mu => ((h.mul (r ▸ C.mul_mem ms mu) (q ▸ C.mul_mem mt mv)).1 ?_).resolve_right n'⟩
      rw [mul_mul_mul_comm]
      exact k.2 _ _ (by rw [map_add, q, r, add_add_add_comm]) _ (C.mul_mem mu mv)
    · rintro (k | k)
      · exact h.mul_mem_vanishing k mt
      · rw [add_comm, mul_comm]; exact h.mul_mem_vanishing k ms
  ϖ_mem := by simpa using (h.mem_vanishing (d := 0) (by simpa using C.ϖ_mem)).2 h.ϖ
  net {n μ x} k := (h.net ⟨_, _, _, k⟩).imp fun c n m => n ((h.mem_vanishing (Net.mem_line ..)).1 (by simpa using m))

theorem mem_point {d s} (m : s ∈ C.sec (C.line d)) : s ∈ h.point.zero (C.line d) ↔ Z d s := h.mem_vanishing m

end IsPoint

namespace Operators

variable {Rel : ∀ {n}, (Fin n → C.Net →₀ ℤ) → Prop} {A : Type} [CommRing A] (O : C.Operators Z @Rel A)

theorem sub {d s t} (ms : s ∈ C.sec (C.line d)) (mt : t ∈ C.sec (C.line d)) : O.ρ d (s - t) = O.ρ d s - O.ρ d t := by
  rw [eq_sub_iff_add_eq, ← O.add (sub_mem ms mt) mt, sub_add_cancel]

theorem isPoint (k : Z 0 C.ϖ) {𝔭 : Ideal A} (p : 𝔭.IsPrime) (n : ∀ j : C.Net, ∃ c, O.ρ (.single j 1) (j.x c) ∉ 𝔭) :
    C.IsPoint fun d s => O.ρ d s ∈ 𝔭 where
  sub ms mt a b := O.sub ms mt ▸ sub_mem a b
  mul ms mt := O.mul ms mt ▸ p.mul_mem_iff_mem_or_mem
  ϖ := by simp [O.zero (d := 0) (by simpa using C.ϖ_mem) k]
  net := n

theorem exists_ratio (z x : C.Net) {a d} (e : C.line d = z.line + a) {y : Fin x.n → S} (m : ∀ c, y c ∈ C.sec a) (h : C.IsPoint Z)
    (minor : ∀ c c', x.x c * y c' - x.x c' * y c ∈ h.point.zero (x.line + a)) : ∃ φ ∈ O.deg (toInt d - .single z 1 - .single x 1),
      ∀ k c, φ ∣ O.ρ d (z.x k * y c) := by
  have M k c : z.x k * y c ∈ C.sec (C.line d) := e ▸ C.mul_mem (z.mem k) (m c)
  choose w mw q using fun c => O.divide z (fun k => O.mem (M k c)) fun k k' => by
    rw [← O.mul (z.mem_line _) (M ..), ← O.mul (z.mem_line _) (M ..), mul_left_comm]
  obtain ⟨φ, mφ, r⟩ := O.divide x mw fun c c' => sub_eq_zero.1 <| O.cancel z fun k => by
    have M' c c' : x.x c * (z.x k * y c') ∈ C.sec (C.line (.single x 1 + d)) := by rw [map_add]; exact C.mul_mem (x.mem_line c) (M k c')
    rw [mul_sub, mul_left_comm, q, mul_left_comm, q, ← O.mul (x.mem_line _) (M ..), ← O.mul (x.mem_line _) (M ..), ← O.sub (M' ..) (M' ..)]
    refine O.zero (sub_mem (M' ..) (M' ..)) ((h.mem_point (sub_mem (M' ..) (M' ..))).1 ?_)
    convert (h.point.mul (z.mem k) (h.point.le _ (minor c c'))).2 (.inr (minor c c')) using 1
    · simp [e, add_left_comm]
    · ring
  exact ⟨φ, mφ, fun k c => by rw [← q, ← r, ← mul_assoc]; exact dvd_mul_left ..⟩

include O in
theorem rel (h : C.IsPoint Z) (z : C.Net) {n} (x : Fin n → C.Net) {a : Fin n → Λ} {d : Fin n → _} (e : ∀ i, C.line (d i) = z.line + a i)
    {y : ∀ i, Fin (x i).n → S} (m : ∀ i c, y i c ∈ C.sec (a i))
    (minor : ∀ i c c', (x i).x c * y i c' - (x i).x c' * y i c ∈ h.point.zero ((x i).line + a i))
    (apart : ∀ q : C.Point, h.point.zero ≤ q.zero → ∃ i c, y i c ∉ q.zero (a i)) :
    Rel fun i => toInt (d i) - .single z 1 - .single (x i) 1 := by
  choose φ mφ q using fun i => O.exists_ratio z (x i) (e i) (m i) h (minor i)
  refine O.count mφ fun 𝔭 p l => ?_
  by_contra! n
  have g := O.isPoint h.ϖ p n
  obtain ⟨i, c, ny⟩ := apart g.point <| Point.zero_le_of_line fun d s k => by
    have m := h.point.le _ k
    simp [g.mem_point m, O.zero m ((h.mem_point m).1 k)]
  obtain ⟨k, nz⟩ := g.point.net z.isNet
  have := (g.mem_point (e i ▸ C.mul_mem (z.mem k) (m i c))).2 (𝔭.mem_of_dvd (q i k c) (l i))
  rw [e, g.point.mul (z.mem k) (m i c)] at this
  exact this.elim nz ny

end Operators

end SteinbergRankThree.Picard.Cox
