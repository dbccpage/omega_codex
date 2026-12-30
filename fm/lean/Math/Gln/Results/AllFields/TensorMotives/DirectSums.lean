import Gln.Results.AllFields.TensorMotives.MorphismLemmas

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Motive.π Motive.ρ Motive.Hom.app Alg gal hom Variety.Product.cross

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (K : TensorMotiveProperties k E) (P : Pinned φ Q)

namespace Biproduct

theorem of_retracts {C : Type*} [Category C] [Preadditive C] [IsIdempotentComplete C] {M N T : C} {i : M ⟶ T} {r : T ⟶ M} {j : N ⟶ T} {s : T ⟶ N}
    (ir : i ≫ r = 𝟙 _) (js : j ≫ s = 𝟙 _) (is : i ≫ s = 0) (jr : j ≫ r = 0) : HasBinaryBiproduct M N := by
  obtain ⟨S, a, e, ae, ea⟩ := IsIdempotentComplete.idempotents_split T (r ≫ i + s ≫ j) (by simp [reassoc_of% ir, reassoc_of% js, reassoc_of% is, reassoc_of% jr])
  refine hasBinaryBiproduct_of_total ⟨S, a ≫ r, a ≫ s, i ≫ e, j ≫ e, ?_, ?_, ?_, ?_⟩ ?_
  iterate 4 simp [reassoc_of% ea, ir, js, is, jr]
  have : a ≫ (r ≫ i + s ≫ j) ≫ e = 𝟙 S := by rw [← ea, Category.assoc, ae, Category.comp_id, ae]
  simpa using this

theorem isIso {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {M N T : C} {i : M ⟶ T} {r : T ⟶ M} {j : N ⟶ T} {s : T ⟶ N}
    (ir : i ≫ r = 𝟙 _) (js : j ≫ s = 𝟙 _) (is : i ≫ s = 0) (jr : j ≫ r = 0) (total : r ≫ i + s ≫ j = 𝟙 _) : IsIso (biprod.lift r s) :=
  ⟨biprod.desc i j, by rw [biprod.lift_desc, total], by ext <;> simp [ir, js, is, jr]⟩

theorem total {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [Module.Finite F U] [Module.Finite F V] {i j : U →ₗ[F] V} {r s : V →ₗ[F] U}
    (rank : Module.finrank F U + Module.finrank F U = Module.finrank F V) (ri : ∀ x, r (i x) = x) (sj : ∀ x, s (j x) = x) (si : ∀ x, s (i x) = 0) (rj : ∀ x, r (j x) = 0) :
    i ∘ₗ r + j ∘ₗ s = .id := by
  have inj : Function.Injective (i.coprod j) := Function.LeftInverse.injective (g := r.prod s) fun x => by simp [ri, sj, si, rj]
  ext z
  obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Module.finrank_prod.trans rank)).1 inj z
  simp [ri, sj, si, rj]

variable (E) in
abbrev O (X : Variety k) (m : ℤ) : Motive k E := (X.motive E).twist m

variable {W X Y : Variety k}

section

omit [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]

include K

theorem exists_hom {M N : Motive k E} (hM : ∀ v, M.π v = .id) (hN : ∀ v, N.π v = .id) {u : Fam E M.X N.X} {r : ℤ} (a : Alg r u) (e : M.m - N.m = r) :
    ∃ w : M ⟶ N, ∀ v, (φ _ _ w).app v = u v := by
  obtain ⟨w, h⟩ := Pinned.exists_hom K φ a e
  exact ⟨w, fun v => LinearMap.ext fun x => by rw [h, hM, hN, LinearMap.id_apply, LinearMap.id_apply]⟩

omit [Category.{0} (Motive k E)]

theorem π_O (X : Variety k) (m : ℤ) (v) : (O E X m).π v = .id := (K.basic.twist_π _ m v).trans (K.basic.motive_π X v)

theorem exists_push (f : W ⟶ X) (s : X ⟶ W) (e : s ≫ f = 𝟙 X) (d : W.d = X.d + 1) : ∃ (s' : Fam E X W) (f' : Fam E W X), Alg 1 s' ∧ Alg (-1) f' ∧ ∀ v x, f' v (s' v x) = x := by
  obtain ⟨s', a, hs⟩ := K.ring.transpose (s := 1) (K.ring.pull s) (by omega)
  obtain ⟨f', b, hf⟩ := K.ring.transpose (s := -1) (K.ring.pull f) (by omega)
  refine ⟨s', f', a, b, fun v x => sub_eq_zero.1 ((K.ring.perfect X v _).1 fun y => ?_)⟩
  rw [map_sub, LinearMap.sub_apply, map_sub, (hf v _ _).1, (hs v _ _).1, K.pull_pull, e, K.ring.pull_id, LinearMap.id_apply, sub_self]

theorem exists_line (X : Variety k) : ∃ (W : Variety k) (f : W ⟶ X) (s : X ⟶ W), s ≫ f = 𝟙 X ∧ W.d = X.d + 1 := by
  obtain ⟨h, ⟨p, hp⟩, -⟩ := K.examples.line
  obtain ⟨W, ⟨R⟩⟩ := K.products.exist X ⟨_, _, 1, h⟩
  exact ⟨W, R.fst, lift R (𝟙 X) ⟨X.f ≫ p, by rw [Category.assoc, hp, Category.comp_id]⟩, lift_fst _ _ _, R.dim⟩

theorem extend {a : X ⟶ W} {b : Y ⟶ W} (U : Variety.IsUnion a b) :
    ∃ a' : Fam E X W, Alg 0 a' ∧ ∀ v x, Variety.pull a v (a' v x) = x ∧ Variety.pull b v (a' v x) = 0 := by
  have := U.2.2.2.1
  obtain ⟨a', alg, h⟩ := K.ring.transpose (s := 0) (K.ring.pull a) (by omega)
  refine ⟨a', alg, fun v x => ?_⟩
  have key (y z) : X.integral v (X.mul v (Variety.pull a v (a' v x)) y) + Y.integral v (Y.mul v (Variety.pull b v (a' v x)) z) = X.integral v (X.mul v x y) := by
    obtain ⟨w, e⟩ := (K.examples.parts a b U v).1.2 (y, z)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [← (h v w x).1, (K.examples.parts a b U v).2, K.ring.pull_mul, K.ring.pull_mul]
  exact ⟨sub_eq_zero.1 ((K.ring.perfect X v _).1 fun y => by simpa [sub_eq_zero] using key y 0), (K.ring.perfect Y v _).1 fun z => by simpa using key 0 z⟩

end

include K P

theorem union {M N T : Motive k E} (hM : ∀ v, M.π v = .id) (hN : ∀ v, N.π v = .id) (hT : ∀ v, T.π v = .id) (m : M.m = T.m) (n : N.m = T.m) {a : M.X ⟶ T.X} {b : N.X ⟶ T.X}
    (U : Variety.IsUnion a b) {r : T ⟶ M} {s : T ⟶ N} (hr : ∀ v, (φ _ _ r).app v = Variety.pull a v) (hs : ∀ v, (φ _ _ s).app v = Variety.pull b v) :
    ∃ (i : M ⟶ T) (j : N ⟶ T), i ≫ r = 𝟙 _ ∧ j ≫ s = 𝟙 _ ∧ i ≫ s = 0 ∧ j ≫ r = 0 ∧ r ≫ i + s ≫ j = 𝟙 _ := by
  obtain ⟨a', aa, ha⟩ := extend K U
  obtain ⟨b', ab, hb⟩ := extend K (a := b) (b := a) ⟨U.2.1, U.1, U.2.2.1.symm, U.2.2.2.2, U.2.2.2.1⟩
  obtain ⟨i, hi⟩ := exists_hom (φ := φ) K hM hT aa (by omega)
  obtain ⟨j, hj⟩ := exists_hom (φ := φ) K hN hT ab (by omega)
  refine ⟨i, j, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Pinned.ext K φ fun v => LinearMap.ext fun x => ?_
  iterate 4 simp only [P.comp_apply, P.id, P.app_zero, hi, hj, hr, hs, ha, hb, hM, hN, LinearMap.id_apply, LinearMap.zero_apply]
  refine (K.examples.parts a b U v).1.1 (Prod.ext ?_ ?_) <;> simp [P.app_add, P.comp_apply, P.id, hi, hj, hr, hs, ha, hb, hT]

theorem raise (X : Variety k) (m : ℤ) (n : ℕ) : ∃ W : Variety k, W.d = X.d + n ∧ Nonempty (Retract (O E X m) (O E W m)) ∧ Nonempty (Retract (O E X m) (O E W (m - n))) := by
  induction n with
  | zero => exact ⟨X, rfl, ⟨.refl _⟩, by rw [Nat.cast_zero, sub_zero]; exact ⟨.refl _⟩⟩
  | succ n ih =>
    obtain ⟨Y, d, ⟨A⟩, ⟨B⟩⟩ := ih
    obtain ⟨W, f, s, e, d'⟩ := exists_line K Y
    obtain ⟨s', f', as, af, h⟩ := exists_push K f s e d'
    obtain ⟨i, hi⟩ := exists_hom (φ := φ) K (π_O K Y m) (π_O K W m) (K.ring.pull f) (sub_self _)
    obtain ⟨r, hr⟩ := exists_hom (φ := φ) K (π_O K W m) (π_O K Y m) (K.ring.pull s) (sub_self _)
    obtain ⟨i', hi'⟩ := exists_hom (φ := φ) K (π_O K Y (m - n)) (π_O K W (m - (n + 1 : ℕ))) as (by show (0 + _) - (0 + _) = _; omega)
    obtain ⟨r', hr'⟩ := exists_hom (φ := φ) K (π_O K W (m - (n + 1 : ℕ))) (π_O K Y (m - n)) af (by show (0 + _) - (0 + _) = _; omega)
    refine ⟨W, by omega, ⟨A.trans ⟨i, r, Pinned.ext K φ fun v => ?_⟩⟩, ⟨B.trans ⟨i', r', Pinned.ext K φ fun v => LinearMap.ext fun x => ?_⟩⟩⟩
    · rw [P.comp, hi, hr, P.id, π_O K, ← K.ring.pull_comp, e, K.ring.pull_id]
    · rw [P.comp_apply, hi', hr', P.id, π_O K]
      exact h v x

theorem lower (M : Motive k E) {m : ℤ} (h : m ≤ M.m) : ∃ W : Variety k, Nonempty (Retract M (O E W m)) := by
  obtain ⟨i, hi⟩ := Pinned.exists_hom K φ (M := M) (N := O E M.X M.m) (K.basic.alg M) (by show _ - (0 + _) = _; omega)
  obtain ⟨r, hr⟩ := Pinned.exists_hom K φ (M := O E M.X M.m) (N := M) (K.basic.alg M) (by show (0 + _) - _ = _; omega)
  obtain ⟨n, e⟩ := Int.le.dest h
  obtain ⟨W, -, -, B⟩ := raise K P M.X M.m n
  rw [show M.m - n = m by omega] at B
  exact ⟨W, B.map (Retract.trans ⟨i, r, Pinned.ext K φ fun v => LinearMap.ext fun x => by simp only [P.comp_apply, hi, hr, P.id, π_O K, LinearMap.id_apply, K.π_π]⟩)⟩

theorem binary (M N : Motive k E) : HasBinaryBiproduct M N := by
  have := P.complete
  obtain ⟨X, ⟨A⟩⟩ := lower K P M (min_le_left M.m N.m)
  obtain ⟨Y, ⟨B⟩⟩ := lower K P N (min_le_right M.m N.m)
  generalize min M.m N.m = m at A B
  obtain ⟨X', d, ⟨A'⟩, -⟩ := raise K P X m Y.d
  obtain ⟨Y', d', ⟨B'⟩, -⟩ := raise K P Y m X.d
  obtain ⟨W, a, b, U⟩ := K.examples.union X' Y' (by omega)
  obtain ⟨r, hr⟩ := exists_hom (φ := φ) K (π_O K W m) (π_O K X' m) (K.ring.pull a) (sub_self _)
  obtain ⟨s, hs⟩ := exists_hom (φ := φ) K (π_O K W m) (π_O K Y' m) (K.ring.pull b) (sub_self _)
  obtain ⟨i, j, ir, js, is, jr, -⟩ := union K P (π_O K X' m) (π_O K Y' m) (π_O K W m) rfl rfl U hr hs
  exact of_retracts (i := (A.trans A').i ≫ i) (r := r ≫ (A.trans A').r) (j := (B.trans B').i ≫ j) (s := s ≫ (B.trans B').r)
    (by rw [Category.assoc, reassoc_of% ir, Retract.retract]) (by rw [Category.assoc, reassoc_of% js, Retract.retract])
    (by rw [Category.assoc, reassoc_of% is, zero_comp, comp_zero]) (by rw [Category.assoc, reassoc_of% jr, zero_comp, comp_zero])

theorem line [HasBinaryBiproducts (Motive k E)] (L : Variety k) (d : L.d = 1) (p : AlgebraicGeometry.Spec (.of k) ⟶ L.X) (hp : p ≫ L.f = 𝟙 _)
    (rank : ∀ v : Place E, Module.finrank (PadicAlgCl v.ℓ) (L.Coh v) = 2) : Nonempty (L.motive E ≅ 𝟙_ _ ⊞ (𝟙_ (Motive k E)).twist 1) := by
  obtain ⟨iso, dim, zero, one⟩ := P.unit
  generalize 𝟙_ (Motive k E) = U at *
  obtain ⟨pt, -⟩ := K.examples.scalars _ iso dim
  have one' (v) : (U.twist 1).π v = .id := (K.basic.twist_π _ 1 v).trans (one v)
  let s : U.X ⟶ L := ⟨U.X.f ≫ p, by rw [Category.assoc, hp, Category.comp_id]⟩
  have e : s ≫ toPoint L U.X = 𝟙 _ := Subtype.ext ((cancel_mono U.X.f).1 ((s ≫ toPoint L U.X).2.trans (Category.id_comp _).symm))
  obtain ⟨s', f', as, af, h⟩ := exists_push K _ s e (by omega)
  have vanish {n : ℤ} {u : Fam E U.X U.X} (a : Alg n u) (c : n ≠ 0) (v x) : u v x = 0 := by
    have := K.ring.graded a v 0 _ (K.ring.one_mem U.X v)
    rw [K.ring.degree_bot U.X v _ (by omega), Submodule.mem_bot] at this
    rw [(pt v).2 x, map_smul, this, smul_zero]
  have ri (v : Place E) (x) : Variety.pull s v (Variety.pull (toPoint L U.X) v x) = x := by rw [K.pull_pull, e, K.ring.pull_id, LinearMap.id_apply]
  have si (v x) : f' v (Variety.pull (toPoint L U.X) v x) = 0 := vanish (K.ring.comp (K.ring.pull _) af rfl) (by omega) v x
  have rj (v x) : Variety.pull s v (s' v x) = 0 := vanish (K.ring.comp as (K.ring.pull _) rfl) (by omega) v x
  obtain ⟨i, hi⟩ := exists_hom (φ := φ) K one (K.basic.motive_π L) (K.ring.pull (toPoint L U.X)) (by show _ - 0 = _; omega)
  obtain ⟨r, hr⟩ := exists_hom (φ := φ) K (K.basic.motive_π L) one (K.ring.pull s) (by show 0 - _ = _; omega)
  obtain ⟨j, hj⟩ := exists_hom (φ := φ) K one' (K.basic.motive_π L) as (by show (_ + _) - 0 = _; omega)
  obtain ⟨t, ht⟩ := exists_hom (φ := φ) K (K.basic.motive_π L) one' af (by show 0 - (_ + _) = _; omega)
  have : IsIso (biprod.lift r t) := by
    refine isIso (i := i) (j := j) ?_ ?_ ?_ ?_ (Pinned.ext K φ fun v => ?_)
    iterate 4
      refine Pinned.ext K φ fun v => LinearMap.ext fun x => ?_
      simp only [P.comp_apply, P.id, P.app_zero, hi, hj, hr, ht, ri, si, rj, h, one, one', LinearMap.id_apply, LinearMap.zero_apply]
    have := K.ring.finite U.X v
    have := K.ring.finite L v
    have ne : U.X.one v ≠ 0 := fun c => by simpa [c] using (pt v).1
    rw [P.app_add, P.comp, P.comp, hi, hj, hr, ht, P.id, K.basic.motive_π]
    exact total (by rw [rank, finrank_eq_one _ ne fun x => ⟨_, ((pt v).2 x).symm⟩]) (ri v) (h v) (si v) (rj v)
  exact ⟨asIso (biprod.lift r t)⟩

end Biproduct

include K P in
open Biproduct in
theorem sums : Sums φ := by
  refine ⟨?_, fun [_] => ⟨?_, ?_⟩⟩
  · have : HasBinaryBiproducts (Motive k E) := ⟨binary K P⟩
    obtain ⟨Z, i, e, h, h'⟩ := P.complete.idempotents_split (𝟙_ _) 0 zero_comp
    have : HasZeroObject (Motive k E) := ⟨Z, (IsZero.iff_id_eq_zero Z).2 (by rw [← Category.id_comp (𝟙 Z), ← h, Category.assoc, reassoc_of% h', zero_comp, comp_zero])⟩
    have := hasFiniteProducts_of_has_binary_and_terminal (C := Motive k E)
    exact HasFiniteBiproducts.of_hasFiniteProducts
  · choose h hh using fun (X Y : Variety k) (a : Y ⟶ X) => exists_hom (φ := φ) K (K.basic.motive_π X) (K.basic.motive_π Y) (K.ring.pull a) (sub_self _)
    refine ⟨@h, hh, fun X => Pinned.ext K φ fun v => ?_, fun X Y W a b => Pinned.ext K φ fun v => ?_, fun X Y =>
      ⟨K.basic.eq_motive _ (P.tensor_m _ _) fun v => K.cross_ext (Q _ _) fun x y => ?_, K.examples.union X Y, fun W a b U => ?_⟩⟩
    · rw [hh, P.id, K.basic.motive_π, K.ring.pull_id]
    · rw [P.comp, hh, hh, hh, K.ring.pull_comp]
    · rw [P.tensor_π, K.basic.motive_π, K.basic.motive_π]
      rfl
    · obtain ⟨i, j, ir, js, is, jr, t⟩ := union K P (K.basic.motive_π X) (K.basic.motive_π Y) (K.basic.motive_π W) rfl rfl U (hh _ _ a) (hh _ _ b)
      exact isIso ir js is jr t
  · obtain ⟨s, ⟨p, hp⟩, rank⟩ := K.examples.line
    exact ⟨s, line K P _ rfl p hp rank⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
