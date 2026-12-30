import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.StandardCondition
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MonoidAlgebra.Ideal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset AddMonoidAlgebra FormsAsCovers.Hall.Angles.Regular
variable {r : ℕ} {R : Type} [Ring R]

abbrev Exponent (r : ℕ) := Fin (r + 1) → ℚ≥0
abbrev Toric (r : ℕ) := AddMonoidAlgebra ℤ (Exponent r)
def degree : Exponent r →+ ℚ := .mk' (fun m => ∑ j, (m j : ℚ)) (by simp [sum_add_distrib])
def roots (r : ℕ) : ℚ → Submodule ℤ (Toric r) := gradeBy ℤ degree
instance : GradedRing (roots r) := gradeBy.gradedAlgebra degree

@[simp] theorem degree_single (j) (a : ℚ≥0) : degree (r := r) (Pi.single j a) = a := by simp [degree, ← NNRat.cast_sum]

abbrev monomial (m : Exponent r) : Subring.center (Toric r) := ⟨single m 1, Subring.mem_center_iff.2 fun _ => mul_comm ..⟩

theorem monomial_mem {m : Exponent r} {a} (e : degree m = a) : single m 1 ∈ roots r a := e ▸ single_mem_gradeBy degree m (1 : ℤ)

@[elab_as_elim] theorem roots_induction {a} {p : Toric r → Prop} {x} (h : x ∈ roots r a) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (base : ∀ m n, degree m = a → p (single m n)) : p x := x.sum_coeff_single ▸ sum_induction _ p add zero fun m k => base _ _ (h m k)

theorem pow_mem_span {s : Set (Toric r)} {j a} (h : single (Pi.single j a) 1 ∈ s) : ∃ n : ℕ, single (Pi.single j 1) 1 ^ n ∈ Ideal.span s := by
  obtain ⟨n, l⟩ := exists_nat_ge a
  exact ⟨n, Ideal.mem_of_dvd _ ⟨single (Pi.single j (n - a)) 1, by rw [single_pow, single_mul_single, ← Pi.single_add, ← Pi.single_nsmul]; simp [l]⟩ (Ideal.subset_span h)⟩

@[simps] def toric (r : ℕ) : Axes (roots r) r where
  h := 1
  x j := single (Pi.single j 1) 1
  mem _ := monomial_mem (by simp)
  central _ _ := .all ..
  strong g _ := pow_mem_span (a := ⟨_, Int.fract_nonneg g⟩) (Set.mem_iUnion.2 ⟨-⌊g⌋, monomial_mem ((degree_single ..).trans (by simp [← sub_eq_add_neg]))⟩)

def divisible (r : ℕ) : Divisible (toric r) :=
  ⟨.id ℚ, rfl, fun a p => ⟨fun j => monomial (Pi.single j ⟨a, p.le⟩), fun _ => monomial_mem (degree_single ..), fun j => pow_mem_span ⟨j, rfl⟩⟩⟩

def koszulAt (N : GrMod (roots r) (ModuleCat.{0} R)) (a : Finset (Fin (r + 1)) → ℚ) (c : ∀ T, N.obj (a T)) (U) : N.obj (a U) :=
  ∑ j ∈ U, Koszul.sign j U • N.act _ _ (single (Pi.single j 1) 1) (c (U.erase j))

def KoszulExact (N : GrMod (roots r) (ModuleCat.{0} R)) (a : Finset (Fin (r + 1)) → ℚ) : Prop := ∀ c, koszulAt N a c = 0 → ∃ b, koszulAt N a b = c

theorem good_of_koszul (N : GrMod (roots r) (ModuleCat.{0} R)) (h : ∀ n : ℕ, KoszulExact N (n + #·)) (n : ℕ) : (toric r).Good N n := by
  let X := Variety.space ℤ (Fin (r + 1))
  let S : X.System (Fin (r + 1)) := ⟨(1 : ℤ), MvPolynomial.X, (Axes.space r).mem,
    le_trans (show ∏ _ : Unit, Ideal.span (MvPolynomial.X '' .univ) ≤ _ by rw [Fintype.prod_unique, Set.image_univ]; exact le_rfl) Ideal.le_radical⟩
  have pol : X.Polarises S.deg := (Variety.ordinary_space ℤ _).polarises
  let φ : (toric r).Affine X := Hom.affine (X := X) (𝔸' := Axes.space r) (toric r).toSpace (S.fits pol)
  obtain ⟨M, ⟨E⟩⟩ := (φ.elementsAt N (𝟭 _) (Int.cast : ℤ → ℚ) fun (a b : ℤ) => (zsmul_one _).trans (Int.cast_sub b a)).other N
  refine (E.good_iff (n : ℤ)).2 ((M.good_iff_koszulExact (fun _ : Unit => S) (by simpa) (R := Set.range (Nat.cast : ℕ → ℤ)) fun _ ⟨n, e⟩ _ => ⟨n + 1, e ▸ rfl⟩).2 ?_ _ ⟨n, rfl⟩)
  rintro _ ⟨n, rfl⟩ - p c m z
  choose u e using fun T => E.mem_deg.1 (show c T ∈ M.deg (n + #T : ℤ) by convert m.mem T; exact cast_card (R := ℤ) T)
  obtain rfl := funext e
  have key (u U) : E.of _ (koszulAt N (fun T => (n + #T : ℤ)) u U) = Koszul.d S.val (fun T => E.of _ (u T)) U :=
    (map_sum ..).trans (sum_congr rfl fun j k => (map_zsmul ..).trans (congrArg _ ((congrArg (fun x => E.of _ (N.act _ _ x _)) ((toric r).toSpace.ring_x j)).symm.trans
      (E.of_act (x := S.val j) (by convert S.mem j; show (n + #U : ℤ) - (n + #(U.erase j)) = 1; simp [← card_erase_add_one k]) _))))
  specialize h n
  rw [show (fun T : Finset (Fin (r + 1)) => (n + #T : ℚ)) = fun T => ((n + #T : ℤ) : ℚ) by simp] at h
  obtain ⟨b, rfl⟩ := h u (funext fun U => E.of_eq_zero.1 ((key u U).trans (congrFun z U)))
  exact ⟨_, funext fun U => (key b U).symm⟩

theorem mem_span_axes {s : Set (Fin (r + 1))} {x : Toric r} : x ∈ Ideal.span ((toric r).x '' s) ↔ ∀ m, x.coeff m ≠ 0 → ∃ j ∈ s, 1 ≤ m j := by
  rw [show (toric r).x '' s = of' ℤ _ '' ((Pi.single · 1) '' s) by rw [Set.image_image]; rfl, mem_ideal_span_of'_image]
  simp only [Finsupp.mem_support_iff, Set.exists_mem_image, ← le_iff_exists_add', Pi.single, update_le_iff]; simp

theorem good_self (n : ℕ) : (toric r).Good (Grand.selfMod (roots r)) n := by
  refine good_of_koszul _ (fun n c z => ?_) n
  have key (c U) : (koszulAt (Grand.selfMod (roots r)) (n + #·) c U).1 = Koszul.d (toric r).x (fun T => (c T).1) U :=
    (AddSubmonoidClass.coe_finsetSum ..).trans (sum_congr rfl fun j k => by rw [GrMod.mk'_act (monomial_mem (by simp [← card_erase_add_one k]))]; rfl)
  obtain ⟨b, e⟩ := Koszul.exists_d_eq_of_regular (toric r).x (c := fun T => (c T).1)
    (fun a x h => by
      simp only [Ideal.smul_eq_mul, Ideal.mul_top, mem_span_axes] at h ⊢
      exact fun m k => (h (Pi.single a 1 + m) (by rwa [smul_eq_mul, toric_x, coeff_single_mul_add, one_mul])).imp fun j ⟨l, h⟩ => ⟨l, by simpa [(Set.mem_Iio.1 l).ne] using h⟩)
    (funext fun U => (key c U).symm.trans congr(($z U).1))
    (by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Set.image_univ, mem_span_axes]
      intro m k
      obtain ⟨j, -, l⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ => (1 : ℚ)) (le_trans (by simp) ((c univ).2 m (by simpa)).ge)
      exact ⟨j, trivial, mod_cast l⟩)
  refine ⟨fun T => DirectSum.decompose (roots r) (b T) _, funext fun U => Subtype.ext ?_⟩
  rw [key, ← DirectSum.decompose_of_mem_same (roots r) (c U).2, ← congrFun e U, ← GradedRing.proj_apply, Koszul.d_apply, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun j k => ?_
  beta_reduce; rw [map_zsmul, GradedRing.proj_apply, show (n + #U : ℚ) = 1 + (n + #(U.erase j)) by rw [← card_erase_add_one k]; push_cast; ring]
  exact congrArg _ (DirectSum.coe_decompose_mul_add_of_left_mem (roots r) ((toric r).mem j)).symm

theorem exists_angles (r w : ℕ) [NeZero r] : ∃ s : Scale r, s.b₀ = 1 ∧ w ≤ s.v ∧ ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability ((toric r).Mod R),
    Standard s σ ∧ (∀ a : ℚ, |a| ≤ w → σ.Turns σ.toSlicing (FinPart.map ((toric r).twist R a)).obj s.ε) ∧
      ∃ c, ∀ a : ℚ, σ.Turns σ.toSlicing (FinPart.map ((toric r).twist R a)).obj (c * |(a : ℝ)|) := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 1, v + w + 1⟩
  refine ⟨s, rfl, by grind, fun R _ _ _ => ?_⟩
  obtain ⟨σ, st⟩ := std s (by grind) (toric r) (fun n _ => by simpa using good_self n) R
  obtain ⟨K, -, good⟩ := good_standard s (by grind) one_pos
  have h := (good (divisible r) st).speed
  have e (a) : ((divisible r).setting R one_pos).T a = FinPart.map ((toric r).twist R a) := congrArg (fun a => FinPart.map ((toric r).twist R a)) (one_mul a)
  refine ⟨σ, st, fun a l => ?_, _, fun a => e a ▸ h a⟩
  have lo := st.turns_twist (n := -w) (by simp [s]; omega); have hi := st.turns_twist (n := w) (by simp [s]; omega)
  rw [← e] at lo hi ⊢
  exact ⟨fun _ _ b => h.below (speed_nonneg ..) (lo.below b) (by simpa using (abs_le.1 l).1), fun _ _ b => h.above (speed_nonneg ..) (hi.above b) (by simpa using (abs_le.1 l).2)⟩

end GaussianVarieties.Round
