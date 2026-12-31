import Gln.GaussianModel.Ramanujan.Module.Scale
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Defs

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Real Lines Axes Axes.Large
open scoped ENNReal

namespace Scale
variable {r : ℕ} [NeZero r] (s : Scale r) {R : Type} [Ring R] [BigLength R]

def K : ℕ := 1 + ⌈(exists_mass_le r s.point).choose⌉₊ + (exists_esize_up_le r).choose +
  ((exists_esize_le r s.b₀).choose + (exists_esize_le r s.far).choose) * 2 ^ r * (exists_hrank_up_le r).choose +
    (exists_esize_cone_le r s.far).choose * 2 ^ r * (exists_hrank_up_le r).choose * (Finset.Icc s.b₀ s.b₁).card

theorem one_le_K : (1 : ℝ) ≤ s.K := Nat.one_le_cast.2 (by unfold K; omega)

@[irreducible] def C : ℝ := 2 * s.K ^ 3 * s.cost ^ 2

theorem le_C {x : ℝ} (a : ℝ) (i j : ℕ) (e : x = a * s.K ^ i * s.cost ^ j := by ring) (l : a ≤ 2 ∧ i ≤ 3 ∧ j ≤ 2 := by norm_num) : x ≤ s.C := by
  have := s.one_le_K; have := s.cost_one_le_constant
  obtain ⟨_, _, _⟩ := l
  rw [e, C]; gcongr <;> assumption

theorem one_le_C : 1 ≤ s.C := s.le_C 1 0 0

theorem K_le_C : s.K ≤ s.C := s.le_C 1 1 0

theorem mass_le_K (E) : (s.lines R).mass E ≤ s.K * ‖E‖ ∧ ‖E‖ ≤ s.K * (s.lines R).mass E :=
  have l : (exists_mass_le r s.point).choose ≤ s.K := Nat.ceil_le.1 (by unfold K; omega)
  ((exists_mass_le r s.point).choose_spec.2 R E).imp (·.trans (mul_le_mul_of_nonneg_right l (by simp)))
    (·.trans (mul_le_mul_of_nonneg_right l (by simp)))

theorem mass_lines_le (E) : (s.lines R).mass E ≤ s.C * ‖E‖ := (s.mass_le_K E).1.trans (mul_le_mul_of_nonneg_right s.K_le_C (by simp))

theorem norm_le_mass_lines (E) : ‖E‖ ≤ s.C * (s.lines R).mass E := (s.mass_le_K E).2.trans (mul_le_mul_of_nonneg_right s.K_le_C (by simp))

def coef (n : Fin (r + 1)) : ℂ := ∑ a ∈ box r 0, weight (fun _ => s.point) a * (upDegs a).count (n : ℤ)

end Scale

namespace Axes
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R]

variable {𝔸 R} in
def Large.hsum (X : 𝔸.Large R) (s : Scale r) (J : Set ℤ) : ℝ≥0∞ := ∑ n ∈ .Icc s.b₀ s.b₁, ∑' j : J, X.hl (n • 𝔸.h) j

section
variable {𝔸 R}

private theorem cohomologyLength_bounded_and_tsum_ne_top (E : 𝔸.Mod R) (a : G) : (∃ N : ℕ, ∀ j : ℤ, N < |j| → E.obj.hl a j = 0) ∧ ∑' j, E.obj.hl a j ≠ ∞ :=
  ⟨exists_degrees E.property a, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) E.property.ne) ((𝔸.exists_tsum_cohomologyLength_le a).choose_spec R _)⟩

theorem hsum_ne_top (E : 𝔸.Mod R) (s : Scale r) (J : Set ℤ) : E.obj.hsum s J ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top (cohomologyLength_bounded_and_tsum_ne_top E _).2 (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)

theorem exists_box (E : (lines r).Mod R) (c : ℤ) : ∃ N, BoxCohomologyVanishesBelow c (-N) E.obj ∧ BoxCohomologyVanishesAbove c N E.obj := by
  choose N h using fun a => (cohomologyLength_bounded_and_tsum_ne_top E a).1
  refine ⟨((box r c).sup N : ℕ), ?_, ?_⟩ <;> exact fun a m n l => h a n (by have := Finset.le_sup (f := N) m; grind)

end

variable [NeZero r]

def U : 𝔸.Large R ⥤ (lines r).Large R := 𝔸.toSpace.push R ⋙ up r R

instance : (𝔸.U R).CommShift ℤ := inferInstanceAs ((_ ⋙ up r R).CommShift ℤ)
instance : (𝔸.U R).IsTriangulated := inferInstanceAs (𝔸.toSpace.push R ⋙ up r R).IsTriangulated
instance : KeepsFin (𝔸.U R) := ⟨fun h => KeepsFin.fin (F := up r R) (KeepsFin.fin h)⟩

def twistU (n : ℤ) : 𝔸.twist R (n • 𝔸.h) ⋙ 𝔸.U R ≅ 𝔸.U R ⋙ (lines r).twist R (n • 1) :=
  Functor.isoWhiskerRight (𝔸.toSpace.pushTwist R n _ rfl) (up r R) ≪≫ Functor.isoWhiskerLeft (𝔸.toSpace.push R) (upTwist r R n) ≪≫
    Functor.isoWhiskerLeft (𝔸.U R) (eqToIso (congrArg _ (by ext; simp)))

variable {𝔸 R} (s : Scale r) {X X' : 𝔸.Large R} {c : ℤ} {a : Fin r → ℤ} {J : Set ℤ}

theorem esize_U_le_K (X : 𝔸.Large R) : esize ((𝔸.U R).obj X) ≤ s.K * esize X :=
  ((exists_esize_up_le r).choose_spec R _).trans (mul_le_mul' (Nat.cast_le.2 (by unfold Scale.K; omega)) (by simp))

theorem le_esize_U (X : 𝔸.Large R) : esize X ≤ esize ((𝔸.U R).obj X) := le_trans (by simp) (esize_le_esize_up ((𝔸.toSpace.push R).obj X))

theorem esize_U_le (X : 𝔸.Large R) : esize ((𝔸.U R).obj X) ≤ .ofReal s.C * esize X := by grw [esize_U_le_K s, ← s.K_le_C]; simp

theorem esize_le_U (X : 𝔸.Large R) : esize X ≤ .ofReal s.C * esize ((𝔸.U R).obj X) := by grw [← le_esize_U, ← s.one_le_C]; simp

theorem hrank_U_le (f : X ⟶ X') (h : c = s.b₀ ∨ c = s.far) (m : a ∈ box r c) (j : ℤ) :
    hrank ((𝔸.U R).map f) a j ≤ (exists_hrank_up_le r).choose * ∑ n ∈ .Icc s.b₀ s.b₁, hrank f (n • 𝔸.h) j := by
  refine ((exists_hrank_up_le r).choose_spec R ((𝔸.toSpace.push R).map f) c j a m).trans (mul_le_mul' le_rfl ?_)
  have := s.le_far; have := s.far_le
  exact Finset.sum_le_sum_of_injOn (fun n : ℕ => c + n) (fun _ _ _ _ => by simp) (by intro; grind) (fun n _ => by simp) (by simp)

theorem tsum_U_le (X : 𝔸.Large R) (J : Set ℤ) (h : c = s.b₀ ∨ c = s.far) (m : a ∈ box r c) :
    ∑' j : J, ((𝔸.U R).obj X).hl a j ≤ (exists_hrank_up_le r).choose * X.hsum s J := by
  rw [hsum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun j => by simpa only [hl, CategoryTheory.Functor.map_id] using hrank_U_le s (𝟙 X) h m j

theorem cohomologyLength_underlying_eq_zero (z : X.hsum s J = 0) (h : c = s.b₀ ∨ c = s.far) (m : a ∈ box r c) {j : ℤ} (l : j ∈ J) : ((𝔸.U R).obj X).hl a j = 0 := by
  simpa [z] using (ENNReal.le_tsum ⟨j, l⟩).trans (tsum_U_le s X J h m)

theorem esize_le_hsum {A : (lines r).Large R} {j k : ℤ} (h : c = s.b₀ ∨ c = s.far) (ge : BoxCohomologyVanishesBelow c j A) (le : BoxCohomologyVanishesAbove c k A)
    (e : ∀ a ∈ box r c, ∀ n, A.hl a n = J.indicator (((𝔸.U R).obj X).hl a) n) : esize A ≤ s.K * X.hsum s J := by
  have l : (exists_esize_le r c).choose ≤ (exists_esize_le r s.b₀).choose + (exists_esize_le r s.far).choose := by rcases h with rfl | rfl <;> omega
  have l : (exists_esize_le r c).choose * 2 ^ r * (exists_hrank_up_le r).choose ≤ s.K := by grw [l]; unfold Scale.K; omega
  grw [(exists_esize_le r c).choose_spec R A j k ge le, ← l, Finset.sum_le_card_nsmul _ _ _ fun a m =>
    ((tsum_congr (e a m)).trans (tsum_subtype ..).symm).trans_le (tsum_U_le s X J h m)]
  simp [Lines.box, mul_assoc]

theorem exists_fin {A : (lines r).Large R} {x : ℝ≥0∞} (l : esize A ≤ s.K * x) (f : x ≠ ∞) : ∃ L : (lines r).Mod R, L.obj = A ∧ ‖L‖ ≤ s.K * x.toReal :=
  ⟨⟨A, l.trans_lt (by finiteness)⟩, rfl, by simpa [FinPart.norm_def] using ENNReal.toReal_mono (by finiteness) l⟩

theorem boxCohomologyVanishesBelow_underlying (neg : X.hsum s (.Iio 0) = 0) : BoxCohomologyVanishesBelow s.far 0 ((𝔸.U R).obj X) := fun _ m _ => cohomologyLength_underlying_eq_zero s neg (.inr rfl) m

theorem upper_U (neg : X.hsum s (.Iio 0) = 0) : (s.lines R).Upper (-s.ε / 8) ((𝔸.U R).obj X) := s.upper_of_box (boxCohomologyVanishesBelow_underlying s neg)

theorem below_U {E : 𝔸.Mod R} (pos : E.obj.hsum s (.Ioi 0) = 0) : (s.lines R).below (s.ε / 8) ((FinPart.map (𝔸.U R)).obj E) :=
  s.below_of_box (j := 0) fun _ m _ => cohomologyLength_underlying_eq_zero s pos (.inl rfl) m

theorem mass_lo_U (E : 𝔸.Mod R) :
    (s.lines R).mass ((s.lines R).lo (-s.ε / 2) ((FinPart.map (𝔸.U R)).obj E)) ≤ s.cost * (s.K * (s.K * (E.obj.hsum s (.Iio 0)).toReal)) := by
  have := s.pos; have := s.cost_one_le_constant
  obtain ⟨A, V, _, _, t, le, ge⟩ := exists_trunc s.far (-1) ((𝔸.U R).obj E.obj)
  obtain ⟨N, b, -⟩ := exists_box ((FinPart.map (𝔸.U R)).obj E) s.far
  have e a m := cohomologyLength_trunc_left t.isExt le ge (a := a) m
  obtain ⟨A, rfl, l⟩ := exists_fin s (esize_le_hsum s (X := E.obj) (J := .Iio 0) (j := -N) (.inr rfl)
    (fun a m n l => (e a m n).trans (ite_eq_right_iff.2 fun _ => b a m n l)) le fun a m n => by grind [Set.indicator]) (hsum_ne_top _ _ _)
  let V' : (lines r).Mod R := ⟨V, t.isExt.fin₃ A.property (KeepsFin.fin E.property)⟩
  grw [s.mass_lo_ext (A := A) (C := V') (FinPart.isExt_iff.2 t.isExt) (-s.ε / 4) (-s.ε / 2), (s.lines R).mass_lo_le _ A, (s.mass_le_K A).1, l,
    (s.lines R).mass_eq_zero.2 (Slicing.isZero_lo.2 (Slicing.upper_obj.1 (s.upper_of_box (X := V'.obj) (θ := -s.ε / 4) ge))), add_zero]

theorem mass_hi_U (E : 𝔸.Mod R) :
    (s.lines R).mass ((s.lines R).hi (s.ε / 2) ((FinPart.map (𝔸.U R)).obj E)) ≤ s.cost * (s.K * (s.K * (E.obj.hsum s (.Ioi 0)).toReal)) := by
  have := s.pos; have := s.cost_one_le_constant
  obtain ⟨A, V, _, _, t, le, ge⟩ := exists_trunc s.b₀ 0 ((𝔸.U R).obj E.obj)
  obtain ⟨N, -, b⟩ := exists_box ((FinPart.map (𝔸.U R)).obj E) s.b₀
  have e a m := cohomologyLength_trunc_right t.isExt le ge (a := a) m
  obtain ⟨V, rfl, l⟩ := exists_fin s (esize_le_hsum s (X := E.obj) (J := .Ioi 0) (k := N) (.inl rfl) ge
    (fun a m n l => (e a m n).trans (ite_eq_left_iff.2 fun _ => b a m n l)) fun a m n => by grind [Set.indicator]) (hsum_ne_top _ _ _)
  let A' : (lines r).Mod R := ⟨A, t.isExt.fin₁ (KeepsFin.fin E.property) V.property⟩
  grw [s.mass_hi_ext (A := A') (C := V) (FinPart.isExt_iff.2 t.isExt) (s.ε / 4) (s.ε / 2), (s.lines R).mass_hi_le _ V, (s.mass_le_K V).1, l,
    (s.lines R).mass_eq_zero.2 (Slicing.isZero_hi.2 (s.below_of_box (E := A') (θ := s.ε / 4) le)), zero_add]

theorem exists_sections (neg : X.hsum s (.Iio 0) = 0) (fin : X.hsum s {0} ≠ ∞) : ∃ (L : (lines r).Mod R) (V : (lines r).Large R)
    (i : L.obj ⟶ (𝔸.U R).obj X) (q : _ ⟶ V), IsTri i q ∧ BoxCohomologyVanishesAbove s.far 0 L.obj ∧ BoxCohomologyVanishesBelow s.far 1 V ∧ ‖L‖ ≤ s.K * (X.hsum s {0}).toReal := by
  obtain ⟨A, V, i, q, t, le, ge⟩ := exists_trunc s.far 0 ((𝔸.U R).obj X)
  have e a (m : a ∈ box r s.far) n : A.hl a n = Set.indicator {0} (((𝔸.U R).obj X).hl a) n := by
    have := boxCohomologyVanishesBelow_underlying s neg a m n
    rw [cohomologyLength_trunc_left t.isExt le ge m]; grind [Set.indicator]
  obtain ⟨A, rfl, l⟩ := exists_fin s (esize_le_hsum s (j := 0) (.inr rfl) (fun a m n l => by simp [e a m, l.ne]) le e) fin
  exact ⟨A, V, i, q, t, le, ge, l⟩

theorem exists_truncation (f : X ⟶ X') (neg : X.hsum s (.Iio 0) = 0) (neg' : X'.hsum s (.Iio 0) = 0)
    (fin : X.hsum s {0} ≠ ∞) (fin' : X'.hsum s {0} ≠ ∞) {η : ℝ} (pos : 0 ≤ η)
    (near : ∀ n ∈ Set.Icc s.b₀ s.b₁, X.hl (n • 𝔸.h) 0 + X'.hl (n • 𝔸.h) 0 ≤ 2 * Large.hrank f (n • 𝔸.h) 0 + .ofReal η) :
    ∃ (L L' : (lines r).Mod R) (V V' : (lines r).Large R) (i : L.obj ⟶ (𝔸.U R).obj X) (q : _ ⟶ V) (i' : L'.obj ⟶ (𝔸.U R).obj X')
      (q' : _ ⟶ V') (u : L ⟶ L'), IsTri i q ∧ IsTri i' q' ∧ (s.lines R).Upper (π - s.ε / 8) V ∧ (s.lines R).Upper (π - s.ε / 8) V' ∧
        u.hom ≫ i' = i ≫ (𝔸.U R).map f ∧ ConeLE (‖·‖) u (s.C * η) := by
  obtain ⟨L, V, i, q, t, le, ge, -⟩ := exists_sections s neg fin
  obtain ⟨L', V', i', q', t', le', ge', -⟩ := exists_sections s neg' fin'
  obtain ⟨u, e⟩ := exists_lift i t' le ge' ((𝔸.U R).map f)
  obtain ⟨K, k, c⟩ := IsTri.cone (ObjectProperty.homMk u : L ⟶ L')
  refine ⟨L, L', V, V', i, q, i', q', _, t, t', s.upper_of_box ge, s.upper_of_box ge', ?_, K, k, c, ?_⟩
  · exact e
  obtain ⟨_, p, tp⟩ := IsTri.cocone f
  obtain ⟨_, g, tg⟩ := IsTri.cone f
  have small n (m : n ∈ Finset.Icc s.b₀ s.b₁) : hrank p (n • 𝔸.h) 0 + hrank g (n • 𝔸.h) 0 ≤ .ofReal η := by
    have l := near n (Finset.mem_Icc.1 m)
    have z := ENNReal.sum_ne_top.1 fin n m
    rw [tsum_singleton, cohomologyLength_eq_hrank_add tp, ENNReal.add_ne_top] at z
    rw [cohomologyLength_eq_hrank_add tp, cohomologyLength_eq_hrank_add tg] at l
    exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) z.2) (le_of_eq_of_le (by ring) l)
  have small a (m : a ∈ box r s.far) := (add_le_add (hrank_U_le s p (.inr rfl) m 0) (hrank_U_le s g (.inr rfl) m 0)).trans <|
    (mul_add ..).ge.trans (mul_le_mul' le_rfl (Finset.sum_add_distrib.ge.trans (Finset.sum_le_card_nsmul _ _ _ small)))
  have l : (exists_esize_cone_le r s.far).choose * 2 ^ r * (exists_hrank_up_le r).choose * (Finset.Icc s.b₀ s.b₁).card ≤ s.K := by unfold Scale.K; omega
  grw [← s.K_le_C]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  grw [(exists_esize_cone_le r s.far).choose_spec R t t' le le' ge ge' (boxCohomologyVanishesBelow_underlying s neg) (boxCohomologyVanishesBelow_underlying s neg') e (FinPart.isTri_iff.1 c) (tp.map _) (tg.map _),
    Finset.sum_le_card_nsmul _ _ _ small, ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast, ← l]
  simp [Lines.box, mul_assoc, -Int.card_Icc]

theorem Z_lines_U (E : 𝔸.Mod R) : (s.lines R).Z ((FinPart.map (𝔸.U R)).obj E) = ∑ n : Fin (r + 1), s.coef n * E.obj.chi (n.1 • 𝔸.h) := by
  simp only [Scale.lines, stab_Z, hilb, Scale.coef, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a m => ?_
  have e j : ((𝔸.U R).obj E.obj).hl a j = ∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * E.obj.hl (n.1 • 𝔸.h) j := by
    have := cohomologyLength_up ((𝔸.toSpace.push R).obj E.obj) m 0 j
    simp only [add_zero, zero_add, Finset.sum_multiset_map_count] at this
    refine this.trans (Finset.sum_bij_ne_zero (fun (n : Fin (r + 1)) _ _ => (n : ℤ)) (by simp +contextual) (by simp [Fin.ext_iff]) (fun n h z => ?_) (by simp)).symm
    obtain ⟨p, l⟩ := upDegs_bound m (Multiset.mem_toFinset.1 h)
    lift n to ℕ using p
    exact ⟨⟨n, by omega⟩, by simp, by simpa using z, rfl⟩
  rw [← Finset.mul_sum]; congr 1; norm_cast
  change ((𝔸.U R).obj E.obj).chi a = _
  simp only [chi, mul_finsum]
  rw [sum_finsum_comm]
  · refine finsum_congr fun j => ?_
    rw [e, ENNReal.toReal_sum fun n _ => ENNReal.mul_ne_top (by simp) (ENNReal.ne_top_of_tsum_ne_top (cohomologyLength_bounded_and_tsum_ne_top E _).2 j)]
    simp [Finset.mul_sum, mul_left_comm]
  · intro n _
    obtain ⟨N, h⟩ := (cohomologyLength_bounded_and_tsum_ne_top E (n.1 • 𝔸.h)).1
    exact (Set.finite_Icc (-N : ℤ) N).subset fun j z => abs_le.1 (not_lt.1 fun l => z (by simp [h j l]))

end Axes
end RamanujanBound
