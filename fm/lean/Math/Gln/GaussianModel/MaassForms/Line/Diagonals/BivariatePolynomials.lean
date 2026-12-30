import Gln.GaussianModel.MaassForms.Line.ReducedFrames

noncomputable section
namespace Maass.Line.Diagonals
open Polynomial Module Function
open scoped TensorProduct
variable {E R : Type} [NormedField E] [CharZero E] [CommRing R] [Algebra E R] {x y p q : R} {Y Y' Z Z' : Submodule E E[X]} {M : Submodule E R}
  {g h G G' H H' P P' : E[X]} {m n d d' : ℕ}

@[simp] theorem multiples_one : multiples (1 : E[X]) d = degreeLT E d := by simp [multiples]
@[simp] theorem multiples_zero : multiples H 0 = ⊥ := by ext; simp +contextual

theorem multiples_mono (v : G ∣ H) (l : d ≤ d') : multiples H d ≤ multiples G d' :=
  inf_le_inf (degreeLT_mono l) (Ideal.span_singleton_le_span_singleton.2 v)

instance : Module.Finite E (multiples H d) := Submodule.finiteDimensional_inf_left _ _

theorem mul_mem_multiples (l : g.natDegree ≤ n) (m : h ∈ multiples H d) : g * h ∈ multiples H (d + n) := by
  rw [mem_multiples] at m ⊢
  refine ⟨?_, m.2.mul_left g⟩
  grw [degree_mul, degree_le_of_natDegree_le l, add_comm, Nat.cast_add]
  exact WithBot.add_lt_add_right (by simp) m.1

def tens (x y : R) (Y Y' : Submodule E E[X]) : Submodule E R := Y.map (aeval x).toLinearMap * Y'.map (aeval y).toLinearMap

theorem tens_le : tens x y Y Y' ≤ M ↔ ∀ g ∈ Y, ∀ h ∈ Y', aeval x g * aeval y h ∈ M := by simp [tens, Submodule.mul_le]
theorem mem_tens (a : g ∈ Y) (b : h ∈ Y') : aeval x g * aeval y h ∈ tens x y Y Y' := tens_le.1 le_rfl g a h b
theorem tens_induction (ρ : R →ₗ[E] R) (m : p ∈ tens x y Y Y') (l : ∀ g ∈ Y, ∀ h ∈ Y', ρ (aeval x g * aeval y h) ∈ M) : ρ p ∈ M :=
  (tens_le (M := M.comap ρ)).2 l m
@[gcongr] theorem tens_mono (a : Y ≤ Z) (b : Y' ≤ Z') : tens x y Y Y' ≤ tens x y Z Z' := tens_le.2 fun _ m _ n => mem_tens (a m) (b n)

instance [Module.Finite E Y] [Module.Finite E Y'] : Module.Finite E (tens x y Y Y') :=
  .of_fg (((Module.Finite.iff_fg.1 ‹_›).map _).mul ((Module.Finite.iff_fg.1 ‹_›).map _))

variable (E) in
def total (x y : R) (n : ℕ) : Submodule E R := .span E {1, x, y} ^ n

theorem total_mono (l : m ≤ n) : total E x y m ≤ total E x y n := pow_le_pow_right' (Submodule.one_le.2 (Submodule.subset_span (by simp))) l
theorem one_mem_total : 1 ∈ total E x y n := total_mono n.zero_le (Submodule.one_le.1 le_rfl)

theorem mul_mem_total (a : p ∈ total E x y m) (b : q ∈ total E x y n) : p * q ∈ total E x y (m + n) := by
  rw [total, pow_add]; exact Submodule.mul_mem_mul a b

instance : SetLike.GradedMonoid (total E x y) := { one_mem := one_mem_total, mul_mem := fun _ _ _ _ => mul_mem_total }

theorem total_le {x' y' : R} (a : x' ∈ total E x y 1) (b : y' ∈ total E x y 1) : total E x' y' n ≤ total E x y n :=
  pow_le_pow_left' (pow_one (Submodule.span E {1, x, y}) ▸ Submodule.span_le.2 (by rintro _ (rfl | rfl | rfl); exacts [one_mem_total, a, b])) n

theorem left_mem_total : x ∈ total E x y 1 := by rw [total, pow_one]; exact Submodule.subset_span (by simp)
theorem right_mem_total : y ∈ total E x y 1 := by rw [total, pow_one]; exact Submodule.subset_span (by simp)
theorem form_mem_total (f : E) : x - f • y ∈ total E x y 1 := sub_mem left_mem_total (Submodule.smul_mem _ _ right_mem_total)

theorem aeval_mem_total (a : p ∈ total E x y 1) (g : E[X]) : aeval p g ∈ total E x y g.natDegree := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i m => Submodule.smul_mem _ _ (total_mono (by simpa using m) (SetLike.pow_mem_graded i a))

theorem total_mul_mem (a : p ∈ total E x y n) (b : q ∈ tens x y (multiples H d) (multiples H' d')) :
    p * q ∈ tens x y (multiples H (d + n)) (multiples H' (d' + n)) := by
  induction a using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ b
  | add _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | mem_mul z m i p _ c =>
    rw [mul_assoc]
    refine tens_induction (.mulLeft E z) c fun g a h b => ?_
    refine (Submodule.span_le (p := (tens x y _ _).comap (.mulRight E _))).2 ?_ m
    have u (G H : E[X]) (l : G.natDegree ≤ 1) (l' : H.natDegree ≤ 1) := mem_tens (x := x) (y := y) (mul_mem_multiples l a) (mul_mem_multiples l' b)
    rintro _ (rfl | rfl | rfl)
    · simpa [add_assoc] using u 1 1
    · simpa [add_assoc, mul_assoc] using u X 1
    · simpa [add_assoc, mul_left_comm, mul_assoc] using u 1 X

theorem total_mul_mem_sub (a : p ∈ total E x y n) (b : q ∈ tens x y (multiples H (d - n)) (multiples H' (d' - n))) :
    p * q ∈ tens x y (multiples H d) (multiples H' d') := by
  obtain l | l | l : d - n = 0 ∨ d' - n = 0 ∨ d - n + n = d ∧ d' - n + n = d' := by omega
  iterate 2 obtain rfl : q = 0 := (by simpa [l, tens] using b); simp
  simpa only [l] using total_mul_mem a b

theorem total_mul_aeval_mem (a : p ∈ total E x y n) (b : h ∈ multiples H m) (l : n < d) (l' : m + n ≤ d') :
    p * aeval y h ∈ tens x y (degreeLT E d) (multiples H d') := by
  simpa using tens_mono (multiples_mono (d' := d) dvd_rfl (by omega)) (multiples_mono dvd_rfl l')
    (total_mul_mem a (mem_tens (g := 1) (Y := multiples 1 1) (by simp [mem_degreeLT]) b))

theorem tens_le_total : tens x y (multiples H d) (multiples H' d') ≤ total E x y (d + d') := tens_le.2 fun g a h b =>
  total_mono (add_le_add (natDegree_le_of_degree_le (mem_multiples.1 a).1.le) (natDegree_le_of_degree_le (mem_multiples.1 b).1.le))
    (mul_mem_total (aeval_mem_total left_mem_total g) (aeval_mem_total right_mem_total h))

theorem total_le_of (l : ∀ g h : E[X], g.natDegree + h.natDegree ≤ n → aeval x g * aeval y h ∈ M) : total E x y n ≤ M := by
  induction n generalizing M with
  | zero => simpa [total] using l 1 1
  | succ n i =>
    rw [total, pow_succ, Submodule.mul_le]
    refine fun p a z b => (Submodule.span_le (p := M.comap (.mulLeft E p))).2 (fun z b => @i (M.comap (.mulRight E z)) (fun g h c => ?_) p a) b
    obtain rfl | rfl | rfl := b
    · simpa using l g h (by omega)
    · have := l (g * X) h (by grw [natDegree_mul_le, natDegree_X]; omega)
      simpa [mul_right_comm] using this
    · have := l g (h * X) (by grw [natDegree_mul_le, natDegree_X]; omega)
      simpa [mul_assoc] using this

variable (E) in
def IsAxes (x y : R) : Prop := Bijective (Algebra.TensorProduct.productMap (aeval x : E[X] →ₐ[E] R) (aeval y))

namespace IsAxes
variable (o : IsAxes E x y)
include o

theorem linear {a b c d : E} (n : a * d - b * c ≠ 0) : IsAxes E (a • x + b • y) (c • x + d • y) := by
  let θ (a b c d : E) : E[X] ⊗[E] E[X] →ₐ[E] E[X] ⊗[E] E[X] :=
    Algebra.TensorProduct.productMap (aeval (a • X ⊗ₜ 1 + b • 1 ⊗ₜ X)) (aeval (c • X ⊗ₜ 1 + d • 1 ⊗ₜ X))
  generalize e : a * d - b * c = t at n
  have : Bijective (θ a b c d) := by
    refine (AlgEquiv.ofAlgHom (θ a b c d) (θ (d / t) (-b / t) (-c / t) (a / t)) ?_ ?_).bijective <;> ext <;> simp [θ] <;> match_scalars <;> grind
  convert o.comp this
  rw [IsAxes, ← AlgHom.coe_comp]; congr! 2
  ext <;> simp [θ]

theorem shear (f : E) : IsAxes E (x - f • y) y := by simpa [sub_eq_add_neg] using o.linear (a := 1) (b := -f) (c := 0) (d := 1)

theorem cross {f f' : E} (n : f ≠ f') : IsAxes E (x - f • y) (x - f' • y) := by
  simpa [sub_eq_add_neg] using o.linear (a := 1) (b := -f) (c := 1) (d := -f') (by grind)

theorem finrank_tens : finrank E (tens x y Y Y') = finrank E Y * finrank E Y' := by
  let f := (Algebra.TensorProduct.productMap (aeval x : E[X] →ₐ[E] R) (aeval y)).toLinearMap ∘ₗ TensorProduct.mapIncl Y Y'
  have : tens x y Y Y' = f.range := eq_of_forall_ge_iff fun M => by
    simp [f, tens_le, LinearMap.range_comp, Submodule.map_le_iff_le_comap, TensorProduct.range_mapIncl, Submodule.map₂_le]
  rw [this, LinearMap.finrank_range_of_inj, finrank_tensorProduct]
  exact o.1.comp (TensorProduct.map_injective_of_flat_flat _ _ Y.subtype_injective Y'.subtype_injective)

theorem exists_divide (u : P.Monic) (v : H.Monic) : ∃ ρ : R →ₗ[E] R, (∀ p ∈ Ideal.span {aeval x P, aeval y H}, ρ p = p) ∧
    ∀ g h, ρ (aeval x g * aeval y h) = aeval x (g - g %ₘ P) * aeval y h + aeval x (g %ₘ P) * aeval y (h - h %ₘ H) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : R →ₗ[E] R, ∀ g h, ρ (aeval x g * aeval y h) = aeval x (g %ₘ P) * aeval y (h %ₘ H) := by
    let e := (AlgEquiv.ofBijective _ o).toLinearEquiv
    refine ⟨e.conj (TensorProduct.map P.modByMonicHom H.modByMonicHom), fun g h => ?_⟩
    change e.conj _ (e (g ⊗ₜ h)) = e ((g %ₘ P) ⊗ₜ (h %ₘ H)); simp
  refine ⟨1 - ρ, fun p m => ?_, fun g h => by simp only [LinearMap.sub_apply, e, map_sub, End.one_apply]; ring⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 m
  have (a : R) : ρ (a * aeval x P) = 0 ∧ ρ (a * aeval y H) = 0 := by
    obtain ⟨a, rfl⟩ := o.2 a
    induction a with
    | add a b c d => simp only [map_add, add_mul, c, d, add_zero, and_self]
    | tmul g h =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, mul_right_comm, ← map_mul, mul_assoc, ← map_mul, e, e]
      simp [u, v]
  simp [this]

omit o in
theorem dvd_sub_mod (g P : E[X]) : P ∣ g - g %ₘ P := dvd_sub_comm.1 (dvd_modByMonic_sub g P)

theorem mem_box (u : H.Monic) (v : H'.Monic) (a : G ∣ H) (m : p ∈ tens x y (multiples G d) (multiples G' d'))
    (i : p ∈ Ideal.span {aeval x H, aeval y H'}) : p ∈ tens x y (multiples H d) (multiples G' d') ⊔ tens x y (multiples G d) (multiples H' d') := by
  obtain ⟨ρ, f, e⟩ := o.exists_divide u v
  rw [← f p i]
  refine tens_induction ρ m fun g m h n => ?_
  have s {g : E[X]} {G d} (H) (m : g ∈ multiples G d) : g - g %ₘ H ∈ multiples H d :=
    mem_multiples.2 ⟨((degree_sub_le ..).trans (max_le le_rfl degree_modByMonic_le_left)).trans_lt (mem_multiples.1 m).1, dvd_sub_mod ..⟩
  rw [e]
  exact Submodule.add_mem_sup (mem_tens (s H m) n) (mem_tens (by simpa using sub_mem m (multiples_mono a le_rfl (s H m))) (s H' n))

theorem divide (u : P.Monic) (v : H.Monic) (m : p ∈ total E x y n) (i : p ∈ Ideal.span {aeval x P, aeval y H})
    (l : ∀ g h : E[X], g.natDegree < P.natDegree → H ∣ h → g.natDegree + h.natDegree ≤ n → aeval x g * aeval y h ∈ M) : ∃ q ∈ M, aeval x P ∣ p - q := by
  obtain ⟨ρ, f, e⟩ := o.exists_divide u v
  have : ρ p ∈ (Ideal.span {aeval x P}).restrictScalars E ⊔ M := by
    refine total_le_of (M := (_ ⊔ M).comap ρ) (fun g h c => ?_) m
    rw [Submodule.mem_comap, e]
    refine Submodule.add_mem_sup (Ideal.mem_span_singleton.2 ((_root_.map_dvd _ (dvd_sub_mod g P)).mul_right _)) ?_
    by_cases z : P = 1
    · simp [z]
    exact l _ _ (natDegree_modByMonic_lt g u z) (dvd_sub_mod ..) (by grw [natDegree_sub_le, natDegree_modByMonic_le_left, natDegree_modByMonic_le_left]; omega)
  obtain ⟨a, m, q, n, e⟩ := Submodule.mem_sup.1 this
  exact ⟨q, n, by rw [← f p i, ← e]; simpa [Ideal.mem_span_singleton] using m⟩

theorem divide_form (f : E) (u : P.Monic) (v : H.Monic) (m : p ∈ total E x y n) (i : p ∈ Ideal.span {aeval (x - f • y) P, aeval y H})
    (l : ∀ g h : E[X], g.natDegree < P.natDegree → H ∣ h → g.natDegree + h.natDegree ≤ n → aeval (x - f • y) g * aeval y h ∈ M) :
    ∃ q ∈ M, aeval (x - f • y) P ∣ p - q :=
  (o.shear f).divide u v (total_le (by simpa using form_mem_total (x := x - f • y) (y := y) (-f)) right_mem_total m) i l

theorem bezout {f f' : E} (z : f ≠ f') (u : P.Monic) (v : P'.Monic) (m : p ∈ total E x y n)
    (i : p ∈ Ideal.span {aeval (x - f • y) P, aeval (x - f' • y) P'}) :
    ∃ q ∈ tens x y (degreeLT E (P.natDegree + P'.natDegree)) (degreeLT E (n + 1 + P'.natDegree)),
      aeval (x - f' • y) P' ∣ q ∧ aeval (x - f • y) P ∣ p - q := by
  have t : y ∈ total E (x - f • y) (x - f' • y) 1 :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 z)).1 (by convert sub_mem (right_mem_total (E := E) (x := x - f • y) (y := x - f' • y)) left_mem_total using 1; module)
  obtain ⟨_, ⟨q, t, rfl⟩, a⟩ := (o.cross z).divide (M := (total E x y n).map (.mulLeft E (aeval (x - f' • y) P'))) u v
    (total_le (by simpa using add_mem left_mem_total (Submodule.smul_mem _ f t)) t m) i (by
      rintro g _ - ⟨h, rfl⟩ l
      obtain rfl | z := eq_or_ne h 0
      · simp
      exact ⟨_, total_mono (by rw [v.natDegree_mul' z] at l; omega)
        (mul_mem_total (aeval_mem_total (form_mem_total f) g) (aeval_mem_total (form_mem_total f') h)), by simp [mul_left_comm]⟩)
  obtain ⟨r, m, b⟩ := o.divide_form (M := tens x y (degreeLT E P.natDegree) (multiples 1 (n + 1))) f u monic_one t
    (Ideal.mem_span_pair.2 ⟨0, q, by simp⟩) fun g h l v l' => total_mul_aeval_mem (m := h.natDegree + 1) (aeval_mem_total (form_mem_total f) g)
      (mem_multiples.2 ⟨degree_le_natDegree.trans_lt (mod_cast Nat.lt_succ_self _), v⟩) l (by omega)
  rw [← multiples_one] at m
  refine ⟨_ * r, by simpa using total_mul_mem (aeval_mem_total (form_mem_total f') P') m, dvd_mul_right .., ?_⟩
  convert a.add (b.mul_left (aeval (x - f' • y) P')) using 1; simp [mul_sub]

end IsAxes

theorem mem_span_prod {I : Type*} {s : Finset I} {a : I → R} (c : (s : Set I).Pairwise (IsCoprime on a)) (h : ∀ i ∈ s, p ∈ Ideal.span {a i, q}) :
    p ∈ Ideal.span {∏ i ∈ s, a i, q} := by
  have e (a : R) : p ∈ Ideal.span {a, q} ↔ Ideal.Quotient.mk (.span {q}) a ∣ Ideal.Quotient.mk _ p := by
    rw [Ideal.span_insert, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  simp only [e, map_prod] at h ⊢
  exact Finset.prod_dvd_of_coprime (c.imp fun _ _ h => h.map _) h

variable (E)
@[irreducible] def ζ : E[X][X] := C X
@[irreducible] def ζ' : E[X][X] := X

theorem axes : IsAxes E (ζ E) (ζ' E) := by
  convert (polyEquivTensor E E[X]).symm.bijective
  rw [IsAxes, ← AlgEquiv.coe_toAlgHom]; congr! 2
  ext : 2 <;> simp [ζ, ζ', Algebra.smul_def]

end Maass.Line.Diagonals
