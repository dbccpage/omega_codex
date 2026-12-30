import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FontaineMinimalRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.LinearFormProducts
section
namespace EichlerShimuraIwahori.DivisibilityComparisonPieces
open EichlerShimuraIwahori.IdempotentPieceDecomposition
variable {A : Type} [CommRing A] {w : A}
theorem exists_idempotent_dvd_comparison (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {x g : A} (f : A) (hx : IsIdempotentElem x) {k : ℕ} (hg : g ∣ x * w ^ k) :
    ∃ e, IsIdempotentElem e ∧ g ∣ x * e * f ∧ f ∣ x * (1 - e) * g := by
  have x2 : x * x = x := hx
  obtain ⟨v, hv⟩ := hg
  obtain ⟨e, he, ⟨a, ha⟩, ⟨c, hc⟩⟩ := h.2 f (x * g + (1 - x)) k
    ⟨x * v + (1 - x) * w ^ k, by linear_combination x * hv + (-g * v + g * w ^ k + v - 2 * w ^ k) * x2⟩
  refine ⟨e, he, ⟨x * a, ?_⟩, ⟨x * c, ?_⟩⟩
  · linear_combination x * ha + (a * (g - 1)) * x2
  · linear_combination x * hc + ((1 - e) * (1 - g)) * x2
theorem dvd_mul_of_mul_eq_self {a x y c : A} (h : a ∣ x * c) (e : y * x = y) : a ∣ y * c := by
  rw [← e, mul_assoc]; exact h.mul_left y
theorem dvd_tr {a b c z z' : A} (h : a ∣ z' * b) (k : b ∣ z * c) (e : z' * z = z') (_i : z' * z' = z') :
    a ∣ z' * c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨v, hv⟩ := k
  exact ⟨m * v, by linear_combination z' * hv + v * hm - c * e⟩
theorem split2 (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {u y : A} {k : ℕ} (hu : u ∣ w ^ k) (c : A) (hy : IsIdempotentElem y) :
    Piece (fun z => u ∣ z * c ∨ c ∣ z * u) y := by
  obtain ⟨e, he, a, b⟩ := exists_idempotent_dvd_comparison h (x := 1) (g := u) (k := k) c IsIdempotentElem.one (by simpa using hu)
  refine .split e hy he (.base (hy.mul he) (.inl ?_)) (.base (hy.mul he.one_sub) (.inr ?_))
  · rw [one_mul] at a; rw [mul_assoc]; exact a.mul_left y
  · rw [one_mul] at b; rw [mul_assoc]; exact b.mul_left y
theorem split_fam (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {u y : A} {k : ℕ} (hu : u ∣ w ^ k) {ι : Type} [Fintype ι] (c : ι → A)
    (hy : IsIdempotentElem y) : Piece (fun z => (∀ i, u ∣ z * c i) ∨ ∃ i, c i ∣ z * u) y := by
  refine (Piece.all Finset.univ (fun _ => True) (fun i z => u ∣ z * c i ∨ c i ∣ z * u) (fun _ _ _ _ => trivial)
    (fun i x y q e => q.imp (dvd_mul_of_mul_eq_self · e) (dvd_mul_of_mul_eq_self · e)) (fun i x hx _ => split2 h hu (c i) hx) hy trivial).mono
    fun z q => ?_
  by_cases t : ∃ i, c i ∣ z * u
  · exact .inr t
  · exact .inl fun i => (q.2 i (Finset.mem_univ i)).resolve_right fun r => t ⟨i, r⟩
theorem best (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {u x : A} {k : ℕ} (hu : u ∣ w ^ k) {ι : Type} [Fintype ι] (c : ι → A)
    (hx : IsIdempotentElem x) (b : ∃ i, c i ∣ x * u) :
    Piece (fun z => ∃ j, c j ∣ z * u ∧ ∀ i, c j ∣ z * c i) x := by
  classical
  suffices s : ∀ T : Finset ι, Piece (fun z => ∃ j, c j ∣ z * u ∧ ∀ i ∈ T, c j ∣ z * c i) x from
    (s Finset.univ).mono fun z ⟨j, p, q⟩ => ⟨j, p, fun i => q i (Finset.mem_univ i)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact .base hx (b.imp fun j q => ⟨q, by simp⟩)
  | insert a T _ ih =>
    refine ih.bind fun z hz ⟨j, p, q⟩ => ?_
    have z2 : z * z = z := hz
    obtain ⟨e, he, d1, d2⟩ := exists_idempotent_dvd_comparison h (x := z) (g := c j) (k := k) (c a) hz
      (p.trans (mul_dvd_mul_left z hu))
    have i2 : (z * (1 - e)) * (z * (1 - e)) = z * (1 - e) := hz.mul he.one_sub
    have e2 : (z * (1 - e)) * z = z * (1 - e) := by linear_combination (1 - e) * z2
    have e1 : (z * e) * z = z * e := by linear_combination e * z2
    refine .split e hz he (.base (hz.mul he) ⟨j, dvd_mul_of_mul_eq_self p e1, fun i hi => ?_⟩)
      (.base (hz.mul he.one_sub) ⟨a, dvd_tr d2 p e2 i2, fun i hi => ?_⟩)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact d1
      · exact dvd_mul_of_mul_eq_self (q i hi) e1
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact dvd_mul_left _ _
      · exact dvd_tr d2 (q i hi) e2 i2
theorem eq_zero_of_pow_mul_eq_zero₂ (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {t : A} (k : ℕ) (e : w ^ k * t = 0) : t = 0 := by
  induction k with
  | zero => simpa using e
  | succ k ih => exact ih (h.1 _ (by rw [← e]; ring))
end EichlerShimuraIwahori.DivisibilityComparisonPieces
end
section
open Polynomial
namespace EichlerShimuraIwahori.GoodPiecePowerLift
open EichlerShimuraIwahori.IdempotentPieceDecomposition EichlerShimuraIwahori.DivisibilityComparisonPieces
variable {A : Type} [CommRing A] {w : A} {b : ℕ} {S S' : Type} [Fintype S] [Fintype S']
def LinearFormProductsAgreeModulo (e u : A) (l : S → Fin b → A) (l' : S' → Fin b → A) : Prop :=
  ∀ (B : Type) [CommRing B] (f : A →+* B), f u = 0 → f e = 1 → ∀ (z : B) (t : Fin b → B),
    ∏ s, (z - ∑ i, f (l s i) * t i) = ∏ s, (z - ∑ i, f (l' s i) * t i)
def Good (u : A) (l : S → Fin b → A) (l' : S' → Fin b → A) (M : ℕ) (x : A) : Prop :=
  u ∣ x ∨ ∃ σ : S ≃ S', ∀ s i, u ∣ x * (l s i - l' (σ s) i) ^ M
theorem prod_split {T R : Type} [Fintype T] [CommMonoid R] (s : T) [Fintype {x // x ≠ s}] (g : T → R) :
    ∏ x, g x = g s * ∏ x : {x // x ≠ s}, g x := by
  classical
  rw [← Fintype.prod_equiv (Equiv.optionSubtypeNe s) (fun o => g (Equiv.optionSubtypeNe s o)) g
    (fun _ => rfl), Fintype.prod_option]
  simp
theorem cancel {e u v y : A} (s : S) (s' : S') [Fintype {x // x ≠ s}] [Fintype {x // x ≠ s'}]
    {l : S → Fin b → A} {l' : S' → Fin b → A} (hu : v ∣ u) (hy : y * e = y) (H : LinearFormProductsAgreeModulo e u l l')
    (hc : ∀ i, v ∣ y * (l s i - l' s' i)) :
    LinearFormProductsAgreeModulo y v (fun x : {x // x ≠ s} => l x) (fun x : {x // x ≠ s'} => l' x) := by
  intro B _ f fv fy z t
  have fu : f u = 0 := by
    have := map_dvd f hu
    rwa [fv, zero_dvd_iff] at this
  have fe : f e = 1 := by
    have := congrArg f hy
    rwa [map_mul, fy, one_mul] at this
  have ci : ∀ i, f (l s i) = f (l' s' i) := fun i => by
    obtain ⟨m, hm⟩ := hc i
    have := congrArg f hm
    rw [map_mul, map_mul, fy, fv, one_mul, zero_mul, map_sub, sub_eq_zero] at this
    exact this
  have h := H B[X] (C.comp f) (by simp [fu]) (by simp [fe]) (X + C z) (fun i => C (t i))
  rw [prod_split s, prod_split s'] at h
  have e1 : (X + C z - ∑ i, (C.comp f) (l s i) * C (t i) : B[X]) =
      X + C (z - ∑ i, f (l s i) * t i) := by simp [map_sum, add_sub_assoc]
  have e2 : (X + C z - ∑ i, (C.comp f) (l' s' i) * C (t i) : B[X]) =
      X + C (z - ∑ i, f (l s i) * t i) := by simp [map_sum, add_sub_assoc, ci]
  rw [e1, e2] at h
  have h' := (monic_X_add_C (z - ∑ i, f (l s i) * t i)).isRegular.left h
  have h'' := congrArg (eval 0) h'
  simpa [eval_prod, eval_finsetSum] using h''
theorem zero_form {e u z : A} (s : S) {l : S → Fin b → A} {l' : S' → Fin b → A} (hz : z * e = z)
    (H : LinearFormProductsAgreeModulo e u l l') (B : Type) [CommRing B] (f : A →+* B) (fu : f u = 0) (fz : f z = 1) (t : Fin b → B) :
    ∏ s', ∑ i, f (l s i - l' s' i) * t i = 0 := by
  have fe : f e = 1 := by
    have := congrArg f hz
    rwa [map_mul, fz, one_mul] at this
  have h := H B f fu fe (∑ i, f (l s i) * t i) t
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (sub_self _)] at h
  rw [h]
  refine Finset.prod_congr rfl fun s' _ => ?_
  simp [sub_mul, Finset.sum_sub_distrib]
theorem piece2 (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) {u v x : A} {k d : ℕ} (hv : v ∣ w ^ k) (hu : v ^ (d + 1) = u)
    (hS : Fintype.card S' ≤ d) (hx : IsIdempotentElem x) (c : S' → Fin b → A)
    (q : ∀ s', ∃ j, c s' j ∣ x * v ∧ ∀ i, c s' j ∣ x * c s' i)
    (H : ∀ (B : Type) [CommRing B] (f : A →+* B), f u = 0 → f x = 1 → ∀ t : Fin b → B,
      ∏ s, ∑ i, f (c s i) * t i = 0) : u ∣ x := by
  have x2 : x * x = x := hx
  choose j h1 h2 using q
  choose a ha using fun s i => h2 s i
  obtain ⟨r, hr⟩ := hv
  have h3 : ∀ s, x * a s (j s) = x := fun s => by
    obtain ⟨m, hm⟩ := h1 s
    have e0 := ha s (j s)
    have : w ^ k * (x * a s (j s) - x) = 0 := by
      linear_combination (x * a s (j s) - x) * hr + r * (x * a s (j s) - x) * hm +
        (-(v * r) * (a s (j s) - 1) + r * m * c s (j s)) * x2 - r * m * x * e0
    have := eq_zero_of_pow_mul_eq_zero₂ h k this
    exact sub_eq_zero.1 this
  have hc := EichlerShimuraIwahori.LinearFormNonZeroDivisor.content hx c (fun s => c s (j s)) a j (fun s i => ha s i) h3 H
  have d1 : ∏ s, c s (j s) ∣ ∏ _s : S', x * v := Finset.prod_dvd_prod_of_dvd _ _ fun s _ => h1 s
  rw [Finset.prod_const, Finset.card_univ] at d1
  set n := Fintype.card S' with hn
  have e1 : x * (x * v) ^ n = x * v ^ n := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', hx.pow_succ_eq]
  obtain ⟨Q, hQ⟩ : u ∣ x * v ^ n := e1 ▸ hc.trans (mul_dvd_mul_left x d1)
  obtain ⟨m, hm⟩ : ∃ m, d + 1 = n + (m + 1) := ⟨d - n, by omega⟩
  rw [← hu, hm] at hQ
  have t : x - v ^ (m + 1) * Q = 0 := eq_zero_of_pow_mul_eq_zero₂ h (k * n) (by
    rw [pow_mul, hr, mul_pow]
    linear_combination r ^ n * hQ)
  have vx : v ∣ x := ⟨v ^ m * Q, by linear_combination t⟩
  have := pow_dvd_pow_of_dvd vx (d + 1)
  rwa [hu, hx.pow_succ_eq] at this
theorem root (h : PerfectRingCohomology.IsAbsolutelyIntegrallyClosed₂ A) (a : A) {k : ℕ} (hk : 0 < k) : ∃ c, c ^ k = a := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := h (X ^ k - C a) (monic_X_pow_sub_C a hk.ne') (by rwa [natDegree_X_pow_sub_C])
  exact ⟨c, by simpa [sub_eq_zero] using hc⟩
theorem pow_good {u v z a : A} {d : ℕ} (hz : IsIdempotentElem z) (hu : v ^ (d + 1) = u) (h : v ∣ z * a) :
    u ∣ z * a ^ (d + 1) := by
  have := pow_dvd_pow_of_dvd h (d + 1)
  rwa [hu, mul_pow, hz.pow_succ_eq] at this
omit [Fintype S] [Fintype S'] in
theorem lift_good {u v z : A} {d M : ℕ} (s : S) (s' : S') [Fintype {x // x ≠ s}] [Fintype {x // x ≠ s'}]
    {l : S → Fin b → A} {l' : S' → Fin b → A} (hz : IsIdempotentElem z) (hu : v ^ (d + 1) = u)
    (hM : 0 < M) (hc : ∀ i, v ∣ z * (l s i - l' s' i))
    (g : Good v (fun x : {x // x ≠ s} => l x) (fun x : {x // x ≠ s'} => l' x) M z) :
    Good u l l' (M * (d + 1)) z := by
  classical
  rcases g with g | ⟨σ, g⟩
  · left
    have := pow_good (a := 1) hz hu (by simpa using g)
    simpa using this
  · right
    refine ⟨((Equiv.optionSubtypeNe s).symm.trans (Equiv.optionCongr σ)).trans
      (Equiv.optionSubtypeNe s'), fun x i => ?_⟩
    by_cases hx : x = s
    · subst hx
      have := pow_good hz hu (hc i)
      simp only [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self, Equiv.optionCongr_apply,
        Option.map_none, Equiv.optionSubtypeNe_none]
      exact this.trans (mul_dvd_mul_left z (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hM)))
    · have := pow_good hz hu (g ⟨x, hx⟩ i)
      rw [← pow_mul] at this
      simpa [Equiv.optionSubtypeNe_symm_of_ne hx] using this
end EichlerShimuraIwahori.GoodPiecePowerLift
end
section
namespace EichlerShimuraIwahori.MatchingCardinality
open EichlerShimuraIwahori.IdempotentPieceDecomposition EichlerShimuraIwahori.DivisibilityComparisonPieces EichlerShimuraIwahori.GoodPiecePowerLift
variable {A : Type} [CommRing A] {w : A} {b : ℕ}
theorem card_ne {T : Type} [Fintype T] (s : T) [Fintype {x // x ≠ s}] :
    Fintype.card {x // x ≠ s} + 1 = Fintype.card T := by
  classical
  rw [← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe s)
theorem main (h : PerfectRingCohomology.IsTotallyDisconnectedPair w) (ha : PerfectRingCohomology.IsAbsolutelyIntegrallyClosed₂ A) (d : ℕ) : ∀ (n : ℕ) (S S' : Type) [Fintype S] [Fintype S']
    (l : S → Fin b → A) (l' : S' → Fin b → A) (e u : A) (k : ℕ), Fintype.card S = n →
    Fintype.card S' ≤ d → IsIdempotentElem e → u ∣ w ^ k → LinearFormProductsAgreeModulo e u l l' →
    Piece (Good u l l' ((d + 1) ^ n)) e := by
  intro n
  induction n with
  | zero =>
    intro S S' _ _ l l' e u k hS hS' he hu H
    have : IsEmpty S := Fintype.card_eq_zero_iff.1 hS
    by_cases c : IsEmpty S'
    · exact .base he (.inr ⟨Equiv.equivOfIsEmpty S S', fun s => isEmptyElim s⟩)
    · obtain ⟨s'⟩ := not_isEmpty_iff.1 c
      refine .base he (.inl ?_)
      have := EichlerShimuraIwahori.LinearFormNonZeroDivisor.content (T := Empty) (b := b) (u := u) he (fun s => s.elim) (fun s => s.elim)
        (fun s => s.elim) (fun s => s.elim) (fun s => s.elim) (fun s => s.elim) (fun B _ f fu fe t => by
          have q := H B f fu fe 0 0
          rw [Finset.prod_eq_zero (Finset.mem_univ s') (by simp)] at q
          simpa using q)
      simpa using this
  | succ n ih =>
    intro S S' _ _ l l' e u k hS hS' he hu H
    classical
    obtain ⟨s⟩ : Nonempty S := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v, hv⟩ := root ha u (k := d + 1) (by omega)
    have hvu : v ∣ u := hv ▸ dvd_pow_self v (by omega)
    have hvw : v ∣ w ^ k := hvu.trans hu
    let c : S' → Fin b → A := fun s' i => l s i - l' s' i
    have p1 : Piece (fun z => ∀ s', (∀ i, v ∣ z * c s' i) ∨ ∃ i, c s' i ∣ z * v) e :=
      (Piece.all Finset.univ (fun _ => True) (fun s' z => (∀ i, v ∣ z * c s' i) ∨ ∃ i, c s' i ∣ z * v)
        (fun _ _ _ _ => trivial)
        (fun s' x y q t => q.imp (fun r i => dvd_mul_of_mul_eq_self (r i) t) (fun ⟨i, r⟩ => ⟨i, dvd_mul_of_mul_eq_self r t⟩))
        (fun s' x hx _ => split_fam h hvw (c s') hx) he trivial).mono
        fun z q s' => q.2 s' (Finset.mem_univ s')
    refine p1.sub.bind fun y hy ⟨q, ye⟩ => ?_
    by_cases t : ∃ s', ∀ i, v ∣ y * c s' i
    · obtain ⟨s', hs'⟩ := t
      have c1 : Fintype.card {x // x ≠ s} = n := by
        have := card_ne s; omega
      have c2 : Fintype.card {x // x ≠ s'} ≤ d := by
        have := card_ne s'; omega
      have := ih {x // x ≠ s} {x // x ≠ s'} (fun x => l x) (fun x => l' x) y v k c1 c2 hy hvw
        (cancel s s' hvu ye H hs')
      rw [pow_succ]
      refine this.sub.bind fun z hz ⟨g, zy⟩ => .base hz ?_
      exact lift_good s s' hz hv (by positivity) (fun i => dvd_mul_of_mul_eq_self (hs' i) zy) g
    · have b0 : ∀ s', ∃ i, c s' i ∣ y * v := fun s' =>
        (q s').resolve_left fun r => t ⟨s', r⟩
      have p2 := Piece.all Finset.univ (fun z => ∀ s', ∃ i, c s' i ∣ z * v)
        (fun s' z => ∃ j, c s' j ∣ z * v ∧ ∀ i, c s' j ∣ z * c s' i)
        (fun x y r t s' => (r s').imp fun i r => dvd_mul_of_mul_eq_self r t)
        (fun s' x y ⟨j, p, r⟩ t => ⟨j, dvd_mul_of_mul_eq_self p t, fun i => dvd_mul_of_mul_eq_self (r i) t⟩)
        (fun s' x hx r => best h hvw (c s') hx (r s')) hy b0
      refine p2.sub.bind fun z hz ⟨⟨_, g⟩, zy⟩ => .base hz (.inl ?_)
      have ze : z * e = z := by rw [← zy, mul_assoc, ye]
      exact piece2 h hvw hv hS' hz c (fun s' => g s' (Finset.mem_univ s')) fun B _ f fu fz t =>
        zero_form s ze H B f fu fz t
end EichlerShimuraIwahori.MatchingCardinality
end
