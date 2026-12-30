import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Model
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Conductor
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open Submodule (span)
open AddMonoidAlgebra

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {A : Subalgebra 𝕜.int (P → Cl)} {f g u : P → Cl} {ρ σ : P → ℝ≥0}
  {J : Type} [Fintype J] {s : J → Finset (P → Cl)}

namespace Rees

theorem Sec_mul_le : Sec 𝕜 Y ρ * Sec 𝕜 Y σ ≤ Sec 𝕜 Y (ρ * σ) := Submodule.mul_le.2 fun _ a _ => mul_mem_Sec a

variable (𝕜 Y) in
def bounds : Submonoid (Submodule 𝕜.int (P → Cl) × (P → ℝ≥0)) where
  carrier := {x | x.1 ≤ Sec 𝕜 Y x.2}
  one_mem' := Submodule.one_le.2 (Integral 𝕜 Y).one_mem
  mul_mem' {x y} a b := (mul_le_mul' (a := x.1) (c := y.1) a b).trans Sec_mul_le

theorem mem_bounds {x} : x ∈ bounds 𝕜 Y ↔ x.1 ≤ Sec 𝕜 Y x.2 := .rfl

theorem span_le_Sec {s : Finset (P → Cl)} (k : ∀ g ∈ s, IsFn 𝕜 g) : span 𝕜.int (s : Set (P → Cl)) ≤ Sec 𝕜 Y (maxNorm s) :=
  Submodule.span_le.2 fun g m => ⟨k g m, fun z _ => Finset.le_sup (f := (‖· z‖₊)) m⟩

theorem pow_le_Sec {M} (h : M ≤ Sec 𝕜 Y ρ) (n : ℕ) : M ^ n ≤ Sec 𝕜 Y (ρ ^ n) := (bounds 𝕜 Y).pow_mem (x := (M, ρ)) h n

theorem prod_le_Sec {M : J → _} {ρ : J → P → ℝ≥0} (h : ∀ j, M j ≤ Sec 𝕜 Y (ρ j)) : ∏ j, M j ≤ Sec 𝕜 Y (∏ j, ρ j) := by
  have h : Prod.fst _ ≤ Sec 𝕜 Y _ := mem_bounds.1 ((bounds 𝕜 Y).prod_mem (t := .univ) (f := fun j => (M j, ρ j)) fun j _ => h j)
  rwa [Prod.fst_prod, Prod.snd_prod] at h

variable (A s) in
def ideal (n : J → ℕ) : Submodule 𝕜.int (P → Cl) := A.toSubmodule * ∏ j, span 𝕜.int (s j : Set (P → Cl)) ^ n j

theorem ideal_le (l : A ≤ Integral 𝕜 Y) (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) (n) : ideal A s n ≤ Sec 𝕜 Y (∏ j, maxNorm (s j) ^ n j) :=
  Submodule.mul_le.2 fun _ a _ b => Integral.mul_mem_Sec (l a) (prod_le_Sec (fun j => pow_le_Sec (span_le_Sec (k j)) _) b)

section
omit [Leaf P]

@[simp] theorem ideal_zero : ideal A s 0 = A.toSubmodule := by simp [ideal]

theorem submodule_pow_add (M : Submodule 𝕜.int (P → Cl)) (m n : ℕ) : M ^ (m + n) = M ^ m * M ^ n := pow_add M m n

theorem ideal_add (m n) : ideal A s (m + n) = ideal A s m * ideal A s n := by
  simp only [ideal, Pi.add_apply, submodule_pow_add, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm A.toSubmodule _ A.toSubmodule, A.isIdempotentElem_toSubmodule.eq]

variable (A s) in
theorem exists_mem_ideal (n) (z : P) : ∃ g ∈ ideal A s n, ‖g z‖₊ = (∏ j, maxNorm (s j) ^ n j) z := by
  have h j : ∃ g ∈ span 𝕜.int (s j : Set (P → Cl)), maxNorm (s j) z = ‖g z‖₊ := (s j).eq_empty_or_nonempty.elim
    (fun e => ⟨0, zero_mem _, by simp [maxNorm, e]⟩) fun h => (Finset.exists_mem_eq_sup _ h _).imp fun _ h => ⟨Submodule.subset_span h.1, h.2⟩
  choose g m e using h
  refine ⟨1 * ∏ j, g j ^ n j, Submodule.mul_mem_mul A.one_mem ?_, by simp [e]⟩
  exact Finset.prod_hom_rel (r := fun (g : P → Cl) (M : Submodule 𝕜.int _) => g ∈ M) (Submodule.one_le.1 le_rfl)
    fun j _ _ => Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (m j) _)

theorem coeff_single_mem {n} (h : f ∈ ideal A s n) (m) : (single n f).coeff m ∈ ideal A s m := by
  obtain rfl | e := eq_or_ne n m <;> simp [*]

variable (A s) in
def ring : Subalgebra 𝕜.int (AddMonoidAlgebra (P → Cl) (J → ℕ)) where
  carrier := {x | ∀ n, x.coeff n ∈ ideal A s n}
  add_mem' a b n := add_mem (a n) (b n)
  algebraMap_mem' c := coeff_single_mem (by rw [ideal_zero]; exact A.algebraMap_mem c)
  mul_mem' a b n := by
    rw [coeff_mul]; refine sum_mem fun i _ => sum_mem fun j _ => ?_
    dsimp only; split_ifs with e
    exacts [by rw [← e, ideal_add]; exact Submodule.mul_mem_mul (a i) (b j), zero_mem _]

theorem fg_ring (h : A.FG) : (ring A s).FG := by
  classical
  let B := A.map (singleZeroAlgHom (M := J → ℕ)) ⊔ Algebra.adjoin _ (⋃ j, single (Pi.single j 1) '' (s j : Set (P → Cl)))
  suffices e : B = ring A s from e ▸ (h.map _).sup (Subalgebra.fg_def.2 ⟨_, toFinite _, rfl⟩)
  refine (sup_le ?_ (Algebra.adjoin_le (iUnion_subset fun j => ?_))).antisymm fun x m => ?_
  · rintro _ ⟨a, m, rfl⟩; exact coeff_single_mem (by rwa [ideal_zero])
  · rintro _ ⟨g, m, rfl⟩; refine coeff_single_mem ?_
    simpa [ideal, Pi.single_apply] using Submodule.mul_mem_mul (M := A.toSubmodule) A.one_mem (Submodule.subset_span m)
  let G (M : Submodule 𝕜.int (P → Cl)) (n : J → ℕ) := ∀ g ∈ M, single n g ∈ B
  have base : G A.toSubmodule 0 := fun g m => Algebra.mem_sup_left ⟨g, m, rfl⟩
  have one : G 1 0 := fun g m => base g (Submodule.one_le.2 A.one_mem m)
  have mul {M N m n} (a : G M m) (b : G N n) : G (M * N) (m + n) := fun g h => Submodule.mul_induction_on h
    (fun f c g d => by rw [← single_mul_single]; exact mul_mem (a f c) (b g d)) fun f g a b => by rw [single_add]; exact add_mem a b
  have pow j (k : ℕ) : G (span 𝕜.int (s j : Set (P → Cl)) ^ k) (Pi.single j k) := by
    induction k with
    | zero => simpa using one
    | succ k h =>
      rw [Submodule.pow_succ, Pi.single_add]
      exact mul h (Submodule.span_le (p := B.toSubmodule.comap (lsingle (Pi.single j 1))).2 fun g m =>
        Algebra.mem_sup_right (Algebra.subset_adjoin (mem_iUnion.2 ⟨j, g, m, rfl⟩)))
  rw [← sum_coeff_single x]; refine sum_mem fun n _ => ?_
  simpa only [zero_add, toAdd_prod, toAdd_ofAdd, Finset.univ_sum_single] using mul base (Finset.prod_hom_rel (s := .univ) (r := fun M (n : Multiplicative _) => G M n.toAdd)
    (g := fun j => .ofAdd (Pi.single j (n j))) one (fun j _ _ => mul (pow j (n j)))) _ (m n)

end

theorem mul_ne_zero (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (c : f ≠ 0) (d : g ≠ 0) : f * g ≠ 0 := fun e => by
  obtain ⟨z, -⟩ := ne_iff.1 c
  have e := (a.taylor_mul b z).symm.trans (((a.mul b).taylor_eq_zero z).2 e)
  simp [a.taylor_eq_zero, b.taylor_eq_zero, c, d] at e

variable (𝕜 P J) in
def polynomials : Subring (AddMonoidAlgebra (P → Cl) (J → ℕ)) where
  carrier := {x | ∀ n, x.coeff n ∈ Fn 𝕜 P}
  add_mem' a b n := add_mem (a n) (b n)
  zero_mem' _ := zero_mem _
  neg_mem' a n := neg_mem (a n)
  one_mem' n := by rw [one_def, coeff_single, Finsupp.single_apply]; split; exacts [one_mem _, zero_mem _]
  mul_mem' a b n := by
    rw [coeff_mul]; refine sum_mem fun i _ => sum_mem fun j _ => ?_
    dsimp only; split; exacts [mul_mem (a i) (b j), zero_mem _]

theorem single_mem (h : IsFn 𝕜 f) (n) : single n f ∈ polynomials P 𝕜 J := fun m => by
  rw [coeff_single, Finsupp.single_apply]; split; exacts [mem_Fn.2 h, zero_mem _]

theorem ring_le (l : A ≤ Integral 𝕜 Y) (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) (x : ring A s) : x.1 ∈ polynomials P 𝕜 J := fun n =>
  mem_Fn.2 (ideal_le l k n (x.2 n)).1

theorem cancel {x y z} (a : x ∈ polynomials P 𝕜 J) (b : y ∈ polynomials P 𝕜 J) (c : z ∈ polynomials P 𝕜 J) (p : x ≠ 0) (e : x * y = x * z) : y = z := by
  have b := sub_mem b c
  rw [← sub_eq_zero] at e ⊢; rw [← mul_sub] at e; generalize y - z = y at b e ⊢
  by_contra q
  obtain ⟨m, c, n, d, u⟩ := UniqueSums.uniqueAdd_of_nonempty (A := x.coeff.support) (B := y.coeff.support) (by simpa) (by simpa)
  exact mul_ne_zero (mem_Fn.1 (a m)) (mem_Fn.1 (b n)) (by simpa using c) (by simpa using d) (by rw [← coeff_mul_add_of_uniqueAdd u, e]; rfl)

omit [Datum] in
theorem exists_finset {R α κ : Type} [CommRing R] (_ : IsNoetherianRing R) [Finite κ] (v : α → κ → R) :
    ∃ t : Finset α, ∀ a, ∃ c : α → R, ∀ S, v a S = ∑ b ∈ t, c b * v b S := by
  classical
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (v '' univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 l
  refine ⟨t, fun a => ?_⟩
  have m : v a ∈ span R (v '' t) := by rw [← Finset.coe_image, ← e]; exact Submodule.subset_span ⟨a, trivial, rfl⟩
  exact ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 m).imp fun c e S => by simp [← e]

end Rees
open Rees (ring ideal ideal_le ideal_zero ell_ne coeff_single_mem)

namespace IsModel

theorem eq_zero (M : IsModel Y A) {z} (m : z ∈ Y) (k : IsFn 𝕜 f) (h : ∀ z ∈ Y, f z = 0) : f = 0 := by_contra fun p => by
  obtain ⟨v, a, b, c⟩ := M.exists_mul_mem k
  obtain ⟨u, n, e⟩ := M.zeros ⊥ ⟨_, c⟩ fun z m _ => by simp [h z m]
  refine Rees.mul_ne_zero (M.le (1 - ℓ * u).2).1 (M.le c).1 (ne_iff.2 ⟨z, ?_⟩) (Rees.mul_ne_zero (M.le a).1 k (ne_iff.2 ⟨z, b z m⟩) p) (funext fun y => ?_)
  · exact nnnorm_ne_zero_iff.1 ((Rees.nnnorm_one_sub ((M.le u.2).2 z m)).trans_ne one_ne_zero)
  have e : (1 - ℓ * u.1 y) * (ℓ * (v y * f y)) ^ n = 0 := congrArg (·.1 y) (Ideal.mem_bot.1 e)
  exact mul_eq_zero.2 ((mul_eq_zero.1 e).imp_right fun e => (mul_eq_zero.1 (eq_zero_of_pow_eq_zero e)).resolve_left ell_ne)

theorem conductor (M : IsModel Y A) (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) {y} (m : y ∈ Y) : ∃ d : ring A s, d ≠ 0 ∧
    ∀ n, ∀ f ∈ Sec 𝕜 Y (∏ j, maxNorm (s j) ^ n j), ∃ u : ring A s, ((1 - ℓ * u) * d).1 * single n f ∈ ring A s := by
  have fn := Rees.ring_le M.le k
  have := (ring A s).fg_iff_finiteType.1 (Rees.fg_ring M.fg)
  have : CharZero (ring A s) := ⟨fun a b e => by simpa [coeff_natCast] using congrArg (·.1.coeff 0 y) e⟩
  have : NoZeroDivisors (ring A s) := ⟨fun {a b} e => or_iff_not_imp_left.2 fun p => Subtype.ext <|
    Rees.cancel (fn a) (fn b) (fn 0) (mod_cast p) ((congrArg Subtype.val e).trans (mul_zero _).symm)⟩
  have := NoZeroDivisors.to_isDomain (ring A s)
  let i : A →ₐ[𝕜.int] ring A s := ((singleZeroAlgHom (M := J → ℕ)).comp A.val).codRestrict _ fun a =>
    coeff_single_mem (by rw [ideal_zero]; exact a.2)
  have val a : (i a).1 = single 0 a.1 := rfl
  refine (exists_conductor 𝕜 (ring A s)).imp fun d ⟨p, H⟩ => ⟨p, fun n f h => ?_⟩
  by_cases! e : ∀ z ∈ Y, f z = 0
  · exact ⟨0, by simp [M.eq_zero m h.1 e]⟩
  obtain ⟨y, m, e⟩ := e
  obtain ⟨g, G, o⟩ := Rees.exists_mem_ideal A s n y
  obtain ⟨⟨v, a, v₀, vf⟩, w, b, w₀, wg⟩ := And.intro (M.exists_mul_mem h.1) (M.exists_mul_mem (ideal_le M.le k n G).1)
  have p : v * (w * g) ≠ 0 := ne_iff.2 ⟨y, mul_ne_zero (v₀ y m) (mul_ne_zero (w₀ y m) (nnnorm_pos.1 (o ▸ (nnnorm_pos.2 e).trans_le (h.2 y m))))⟩
  let T : ring A s := ⟨_, coeff_single_mem G⟩
  obtain ⟨u, c, e⟩ := H (i ⟨_, mul_mem b vf⟩ * T) (i ⟨_, mul_mem a wg⟩) (fun e => p (single_eq_zero.1 ((val _).symm.trans (congrArg Subtype.val e)))) fun φ B => by
    obtain ⟨z, m, e : ∀ a, φ (i a) = _⟩ := M.point (φ.comp i) fun _ => B _
    obtain ⟨q, Q, o⟩ := Rees.exists_mem_ideal A s n z
    obtain ⟨r, c, r₀, rq⟩ := M.exists_mul_mem (ideal_le M.le k n Q).1
    have E : i ⟨_, mul_mem b rq⟩ * T = i ⟨_, mul_mem c wg⟩ * ⟨_, coeff_single_mem Q⟩ := Subtype.ext <| by
      simp only [Subalgebra.coe_mul, val, T, single_mul_single]; congr 1; ring
    have E := congrArg φ E
    simp only [map_mul φ, e, Pi.mul_apply] at E ⊢
    have E : q z * φ T = g z * φ ⟨_, coeff_single_mem Q⟩ := mul_left_cancel₀ (mul_ne_zero (w₀ z m) (r₀ z m)) (by linear_combination E)
    have l : ‖f z‖₊ * ‖φ T‖₊ ≤ ‖g z‖₊ := by grw [h.2 z m, ← o, ← nnnorm_mul, E, nnnorm_mul, B, mul_one]
    simp only [nnnorm_mul]; grw [← l]; exact le_of_eq (by ring)
  refine ⟨u, ?_⟩
  generalize (1 - ℓ * u) * d = x at e
  have e : single 0 (v * (w * g)) * (x.1 * single n f) = single 0 (v * (w * g)) * c.1 := .trans (by
    rw [mul_left_comm]; simp only [Subalgebra.coe_mul, val, T, single_mul_single]; congr 2; ring) (congrArg Subtype.val e)
  rw [Rees.cancel (Rees.single_mem (M.le (mul_mem a wg)).1 0) (mul_mem (fn x) (Rees.single_mem h.1 n)) (fn c) (mt single_eq_zero.1 p) e]
  exact c.2

theorem noetherian_one (M : IsModel Y A) (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) {α κ : Type} [Finite κ] (deg : α → J → ℕ) (f : α → κ → P → Cl)
    (h : ∀ a S, f a S ∈ Sec 𝕜 Y (∏ j, maxNorm (s j) ^ deg a j)) : ∃ t : Finset α, ∀ a, ∃ u ∈ A, ∃ r ⊆ t, ∃ c : α → P → Cl,
      (∀ S, (1 - ℓ * u) * f a S = ∑ b ∈ r, c b * f b S) ∧ ∀ b ∈ r, ∃ n, deg a = n + deg b ∧ c b ∈ ideal A s n := by
  classical
  obtain rfl | ⟨y, m⟩ := Y.eq_empty_or_nonempty
  · obtain ⟨u, n, e⟩ := M.zeros ⊥ 1 nofun
    have e : 1 - ℓ * u.1 = 0 := funext fun z => by simpa [(Fact.out : ℓ.Prime).ne_zero] using congrArg (·.1 z) (Ideal.mem_bot.1 e)
    exact ⟨∅, fun _ => ⟨u, u.2, ∅, by simp [e]⟩⟩
  obtain ⟨d, p, H⟩ := M.conductor k m
  have fn := Rees.ring_le M.le k
  have := (ring A s).fg_iff_finiteType.1 (Rees.fg_ring M.fg)
  have H a : ∃ u : ring A s, ∀ S ∈ univ, ((1 - ℓ * u) * d).1 * single (deg a) (f a S) ∈ ring A s := by
    induction (univ : Set κ), (finite_univ : (univ : Set κ).Finite) using Set.Finite.induction_on with
    | empty => exact ⟨0, nofun⟩
    | @insert S _ _ _ I =>
      obtain ⟨⟨u, b⟩, v, c⟩ := And.intro I (H _ _ (h a S))
      refine ⟨u + v - ℓ * u * v, forall_mem_insert.2 ⟨?_, fun S m => ?_⟩⟩
      · convert mul_mem (1 - ℓ * u).2 c using 1; push_cast; ring
      · convert mul_mem (1 - ℓ * v).2 (b S m) using 1; push_cast; ring
  choose u H using H
  let v (a S) : ring A s := ⟨_, H a S trivial⟩
  refine (Rees.exists_finset (Algebra.FiniteType.isNoetherianRing 𝕜.int (ring A s)) v).imp fun t e a => ?_
  obtain ⟨c, e⟩ := e a
  let x b := c b * (1 - ℓ * u b)
  refine ⟨(u a).1.coeff 0, by simpa using (u a).2 0, t.filter (deg · ≤ deg a), t.filter_subset _, fun b => (x b).1.coeff (deg a - deg b), fun S => ?_,
    fun b m => ⟨_, (tsub_add_cancel_of_le (Finset.mem_filter.1 m).2).symm, (x b).2 _⟩⟩
  have e : (1 - ℓ * u a).1 * single (deg a) (f a S) = ∑ b ∈ t, (x b).1 * single (deg b) (f b S) := by
    refine Rees.cancel (fn d) (mul_mem (fn _) (Rees.single_mem (h a S).1 _)) (sum_mem fun b _ => mul_mem (fn _) (Rees.single_mem (h b S).1 _))
      (mod_cast p) ?_
    convert congrArg Subtype.val (e S) using 1
    · simp only [v, Subalgebra.coe_mul]; ring
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, x, v, Subalgebra.coe_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have E (x : AddMonoidAlgebra (P → Cl) (J → ℕ)) (m n g) : (x * single m g).coeff n = if m ≤ n then x.coeff (n - m) * g else 0 := by
    split_ifs with l
    · rw [← coeff_mul_single_add _ _ m, tsub_add_cancel_of_le l]
    · exact coeff_mul_single_of_forall_add_ne _ _ fun d e => l (e ▸ le_add_self)
  simpa [E, Finset.sum_filter, natCast_def, coeff_single_zero_mul] using congrArg (·.coeff (deg a)) e

theorem noetherian (M : IsModel Y A) (k : ∀ j, ∀ g ∈ s j, IsFn 𝕜 g) {α κ : Type} [Finite κ] (deg : α → J → ℕ) (f : α → κ → P → Cl) (C : ℝ≥0)
    (h : ∀ a S, f a S ∈ Sec 𝕜 Y (C • ∏ j, maxNorm (s j) ^ deg a j)) : ∃ t : Finset α, ∀ a, ∃ u ∈ A, ∃ r ⊆ t, ∃ c : α → P → Cl,
      (∀ S, (1 - ℓ * u) * f a S = ∑ b ∈ r, c b * f b S) ∧ ∀ b ∈ r, ∃ n, deg a = n + deg b ∧ c b ∈ ideal A s n := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt C one_lt_ell
  have u : IsUnit ((ℓ : P → Cl) ^ n) := (Pi.isUnit_iff.2 fun _ => ell_ne.isUnit).pow n
  simpa only [mul_left_comm _ ((ℓ : P → Cl) ^ n), ← Finset.mul_sum, u.mul_right_inj] using
    M.noetherian_one k deg (fun a S => ℓ ^ n * f a S) fun a S => ⟨((isFn_natCast ℓ).pow n).mul (h a S).1, fun z m => by
      simpa [inv_mul_le_iff₀ (pow_pos ell_pos n)] using ((h a S).2 z m).trans (mul_le_mul_left l.le _)⟩

end IsModel
end SteinbergRankThree.Half
