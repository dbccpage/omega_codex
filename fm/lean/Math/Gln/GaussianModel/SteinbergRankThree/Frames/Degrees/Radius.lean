import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Radius.MeanComparison
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture

noncomputable section

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls SteinbergRankThree.Radius

set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F F' : SubField Ω} {X Y M : Sys Ω} {N A A' C : Ω.Sub Unit} {κ a r ε : ℝ}

@[simp] theorem rad_zero : X.rad k κ 0 = 0 := by simp [rad]

theorem rad_nonneg (p : 0 < κ) (l : 0 ≤ r) : 0 ≤ X.rad k κ r := by
  simpa using (Mean.sq.mul 0).mono (X.mean k p) l fun x _ => by simpa using div_nonneg (hull_nonneg (by positivity)) p.le

theorem Over.rad_le (x : X.Over k F) (p : 0 < κ) (l : 0 ≤ r) : X.rad k κ r ≤ r :=
  (X.mean k p).mono .sq l fun _ _ => (div_le_iff₀' p).2 (x.hull_le (by positivity))

theorem Over.rad_mono (x : X.Over k F) (p : 0 < κ) (n : 0 ≤ a) (l : a ≤ r) : X.rad k κ a ≤ X.rad k κ r := by
  have := x
  simpa using (X.mean k p).le_sub (s := 0) (by simp) n l fun t ⟨i, _⟩ => by rw [zero_mul, sub_nonneg]; gcongr

theorem Over.rad_le_add (x : X.Over k F) (p : 0 < κ) (n : 0 ≤ a) (l : a ≤ r) : X.rad k κ r ≤ X.rad k κ a + (r - a) := by
  have := (X.mean k p).sub_le (s := 1) (by simp) n l fun t ⟨i, _⟩ => by
    rw [← sub_div, div_le_iff₀ p]; linarith [x.hull_le_add (Λ := κ * a ^ 2) (Λ' := κ * t ^ 2) (by positivity) (by gcongr)]
  linarith

theorem hull_sub_mem (X : Sys Ω) (k : SubField Ω) (p : 0 < κ) (z : 0 ≤ a) (l : a ≤ r) : (X.hull k (κ * r ^ 2) - X.hull k (κ * a ^ 2)) / κ ∈
    Set.Icc (2 * a * (X.rad k κ r - X.rad k κ a)) ((r + a) * (X.rad k κ r - X.rad k κ a)) := by
  constructor
  · obtain rfl | q := z.eq_or_lt
    · simpa using div_nonneg (hull_nonneg (by positivity)) p.le
    rw [← le_div_iff₀' (by positivity), sub_div]
    exact (X.mean k p).sub_le_div q l fun t ⟨i, _⟩ => by have := z.trans i; gcongr
  obtain rfl | q := l.eq_or_lt
  · simp
  have d : 0 < r ^ 2 - a ^ 2 := sub_pos.2 (by gcongr)
  have := (X.mean k p).le_sub (s := (X.hull k (κ * r ^ 2) - X.hull k (κ * a ^ 2)) / κ / (r ^ 2 - a ^ 2)) (by simp) z l fun t ⟨i, _⟩ => by
    have := z.trans i
    have c := (X.concaveOn_hull k).2 (by positivity : 0 ≤ κ * a ^ 2) (by positivity : 0 ≤ κ * r ^ 2)
      (div_nonneg (sub_nonneg.2 (by gcongr : t ^ 2 ≤ r ^ 2)) d.le) (div_nonneg (sub_nonneg.2 (by gcongr : a ^ 2 ≤ t ^ 2)) d.le) (by field_simp; ring)
    rw [le_sub_iff_add_le, le_div_iff₀ p]
    refine (c.trans_eq' ?_).trans_eq (congrArg _ ?_) <;> simp only [smul_eq_mul] <;> field_simp <;> ring
  exact (mul_le_mul_of_nonneg_left this (by linarith)).trans_eq' (by field_simp; ring)

theorem Over.concaveOn_rad (x : X.Over k F) (p : 0 < κ) : ConcaveOn ℝ (Set.Ici 0) (X.rad k κ) := by
  refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {a b c} (n : 0 ≤ a) _ l m => ?_
  obtain ⟨K, -, -, -, h⟩ := exists_minimiser x.source (Λ := κ * b ^ 2) (by positivity)
  have tangent (t : ℝ) : X.hull k (κ * t ^ 2) / κ - X.hull k (κ * b ^ 2) / κ ≤ K.rank / X.rank * (t ^ 2 - b ^ 2) := by
    have := x.pos
    simp only [hull_eq_div]; field_simp
    linarith [h (κ * t ^ 2) (by positivity)]
  refine ((div_le_iff₀ (sub_pos.2 m)).2 ((X.mean k p).sub_le (by simp) (n.trans l.le) m.le fun t _ => tangent t)).trans ?_
  refine (le_div_iff₀ (sub_pos.2 l)).2 (le_of_mul_le_mul_left (a := b + a) ?_ (by linarith))
  linear_combination tangent a + (X.hull_sub_mem k p n l.le).2

theorem rad_le_of_hull_le (p : 0 < κ) (l : 0 ≤ r) (h : ∀ Λ, 0 ≤ Λ → Λ ≤ κ * r ^ 2 → Y.hull k Λ ≤ X.hull k Λ + ε * Λ) :
    Y.rad k κ r ≤ X.rad k κ r + ε * r :=
  (Y.mean k p).mono ((X.mean k p).add (Mean.sq.mul ε)) l fun t ⟨_, _⟩ => by
    field_simp; linarith [h (κ * t ^ 2) (by positivity) (by gcongr)]

theorem Covers.rad_le (c : Covers k ε X Y) (p : 0 < κ) (l : 0 ≤ r) : Y.rad k κ r ≤ X.rad k κ r + ε * r :=
  rad_le_of_hull_le p l fun _ n _ => c.hull_le n

theorem rad_congr (p : 0 < κ) (h : ∀ Λ, 0 ≤ Λ → X.hull k Λ = Y.hull k Λ) : X.rad k κ r = Y.rad k κ r := by
  simp only [rad, fun t : ℝ => h (κ * t ^ 2) (by positivity)]

theorem rad_mul_const (h : k.Rich) (x : k X.source) (y : Y.Over k k) (p : 0 < κ) : (X * Y).rad k κ r = X.rad k κ r :=
  rad_congr p fun _ => hull_mul_const h x y

theorem rad_le_mul (h : k.Rich) (x : k X.source) (y : Y.Over k F) (p : 0 < κ) (l : 0 ≤ r) : X.rad k κ r ≤ (X * Y).rad k κ r := by
  simpa using rad_le_of_hull_le (ε := 0) p l fun Λ n _ => by simpa using hull_le_mul h x y n

theorem rad_mul_congr (n : k N) (m : k M.source) (p : 0 < κ) (e : N ⊓ A = N ⊓ A') : (sys N A * M).rad k κ r = (sys N A' * M).rad k κ r :=
  rad_congr p fun _ l => hull_mul_congr n m l e

theorem IsMix.rad {ι : Type*} [Fintype ι] {w : ι → ℝ} {Y : ι → Sys Ω} (m : X.IsMix k w Y) (h : k.Rich) (y : ∀ i, k (Y i).source) (z : 0 < X.rank)
    (p : 0 < κ) (l : 0 ≤ r) : X.rad k κ r = ∑ i, w i * (Y i).rad k κ r := by
  have := l
  have s (s : Finset ι) : Mean (fun t => ∑ i ∈ s, w i * ((Y i).hull k (κ * t ^ 2) / κ)) fun t => ∑ i ∈ s, w i * (Y i).rad k κ t := by
    induction s using Finset.cons_induction with
    | empty => simpa using Mean.sq.mul 0
    | cons i s _ h => simpa only [Finset.sum_cons] using (((Y i).mean k p).mul (w i)).add h
  simp only [(X.mean k p).eq, (s .univ).eq, fun t : ℝ => m.hull h y z (Λ := κ * t ^ 2) (by positivity), Finset.sum_div _ _ κ, mul_div_assoc]

theorem rad_mul_add_quot (c : k C) (n : k N) (m : M.Over k F) (p : 0 < κ) (l : 0 ≤ r) (h : C ≤ N) (A : Ω.Sub Unit) :
    exc C A * (sys C A * M).rad k κ r + exc N (A ⊔ C) * (sys N (A ⊔ C) * M).rad k κ r ≤ exc N A * (sys N A * M).rad k κ r :=
  (((mean _ k p).mul _).add ((mean _ k p).mul _)).mono ((mean _ k p).mul _) l fun t _ => by
    linear_combination κ⁻¹ * hull_mul_add_quot c n m (Λ := κ * t ^ 2) (by positivity) h A

theorem rad_mul_le_add_inf (n : k N) (m : M.Over k F) (p : 0 < κ) (l : 0 ≤ r) (A A' : Ω.Sub Unit) :
    exc N A * (sys N A * M).rad k κ r ≤ exc N A' * (sys N A' * M).rad k κ r + r * exc (N ⊓ A') A := by
  rw [mul_comm r]
  refine ((mean _ k p).mul _).mono (((mean _ k p).mul _).add (Mean.sq.mul _)) l fun t _ => ?_
  have z : 0 ≤ κ * t ^ 2 := by positivity
  have := m.pos
  simp only [← mul_div_assoc, excess_mul_hull_mul n m z]
  grw [mul_le_add_inf n m.source z A A']
  exact le_of_eq (by field_simp)

theorem _root_.Maass.unnormalisedHull_sub_anti {Λ Λ' : ℝ} (n : k N) (z : 0 ≤ Λ) (l : Λ ≤ Λ') (h : A ≤ A') :
    rawHull k Λ' N A + rawHull k Λ N A' ≤ rawHull k Λ' N A' + rawHull k Λ N A + (Λ' - Λ) * (exc N A - exc N A') := by
  have i := isMinimiser n z A
  have j := isMinimiser n (z.trans l) A'
  generalize minimiser k Λ N A = K at i
  generalize minimiser k Λ' N A' = L at j
  have a := excess_submodular₄ K A L A'
  have b := excess_submodular₄ N A (K ⊓ L) A'
  have c := excess_submodular₄ N K N L
  have le : K ⊓ L ≤ N := inf_le_left.trans i.le
  simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 le, inf_eq_right.2 le, sup_idem, inf_idem] at a b c
  have d : exc (K ⊓ L) A' ≤ exc L A' := excess_mono₃ inf_le_right le_rfl
  linarith [rawHull_le (N := N) (A := A) (z.trans l) (Class.inf _ i.mem j.mem), rawHull_le (N := N) (A := A') z (Class.sup _ i.mem j.mem), i.eq, j.eq,
    mul_le_mul_of_nonneg_left a z, mul_le_mul_of_nonneg_left (add_le_add b d) (sub_nonneg.2 l)]

theorem rad_mul_quot (n : k N) (m : M.Over k F) (p : 0 < κ) (z : 0 ≤ a) (l : a ≤ r) (h : A ≤ A') :
    exc N A' * (r - a - ((sys N A' * M).rad k κ r - (sys N A' * M).rad k κ a)) ≤
      exc N A * (r - a - ((sys N A * M).rad k κ r - (sys N A * M).rad k κ a)) := by
  have := (((mean (sys N A * M) k p).mul (exc N A)).add ((mean (sys N A' * M) k p).mul (-exc N A'))).sub_le (s := exc N A - exc N A') (by simp) z l ?_
  · linarith
  rintro t ⟨i, -⟩
  have q (t : ℝ) : 0 ≤ κ * t ^ 2 := by positivity
  simp only [neg_mul, ← mul_div_assoc, excess_mul_hull_mul n m (q _)]
  obtain ⟨W, K, S, o, b, b', -, w, c, rfl⟩ := M.exists_apart₄ N A A' A'
  have ⟨kw, _, pos⟩ := over_sys.1 m
  have := unnormalisedHull_sub_anti (Λ' := κ * t ^ 2) (Class.inf _ n kw) (q a) (by gcongr) (sup_le_sup_right h K)
  rw [excess_inf_sup_of_on_compl₂ o b w c, excess_inf_sup_of_on_compl₂ o b' w c] at this
  simp only [sys_mul o b w c, sys_mul o b' w c, raw_sys_eq_unnormalisedHull, rank_sys, ← neg_div, ← add_div, ← sub_div]
  rw [div_le_iff₀ p, div_le_iff₀ pos]
  linarith

theorem rad_mul_deficit_le (n : k N) (m : M.Over k F) (p : 0 < κ) (l : 0 ≤ r) (A A' : Ω.Sub Unit) :
    exc N A' * (r - (sys N A' * M).rad k κ r) ≤ exc N A * (r - (sys N A * M).rad k κ r) + r * exc (N ⊓ A) A' := by
  have a := rad_mul_quot n m p le_rfl l (inf_le_right : A ⊓ A' ≤ A')
  have b := rad_mul_le_add_inf n m p l A (A ⊓ A')
  rw [excess_eq_zero₂.2 (inf_le_right.trans inf_le_left)] at b
  rw [rad_zero, rad_zero] at a
  linear_combination a + b + r * excess_inf_eq_add₂ N A A'

theorem Over.sq_rad_le (x : X.Over k F) (p : 0 < κ) (l : 0 ≤ r) : X.rad k κ r ^ 2 ≤ X.hull k (κ * r ^ 2) / κ := by
  obtain z | q := (X.rad_nonneg (k := k) p l).eq_or_lt
  · simpa [← z] using div_nonneg (hull_nonneg (by positivity)) p.le
  have h := (X.hull_sub_mem k p q.le (x.rad_le p l)).1
  have c := (X.mean k p).sub_mono .sq q.le fun _ _ => (div_le_iff₀' p).2 (x.hull_le (by positivity))
  rw [sub_div] at h
  generalize X.hull k (κ * X.rad k κ r ^ 2) / κ = u at *
  field_simp at c
  linarith

theorem Over.hull_le_mul_rad (x : X.Over k F) (p : 0 < κ) (l : 0 ≤ r) : X.hull k (κ * r ^ 2) / κ ≤ r * X.rad k κ r := by
  have := x
  simpa using (X.hull_sub_mem k p le_rfl l).2

theorem Over.chord (x : X.Over k F) (p : 0 < κ) (z : 0 < a) (l : a ≤ r) :
    (X.hull k (κ * r ^ 2) + r / a * X.hull k (κ * a ^ 2)) / κ ≤ (r + a) * X.rad k κ r := by
  have c := mul_le_mul_of_nonneg_left ((div_le_iff₀' z).2 (x.hull_le_mul_rad p z.le)) (by linarith : 0 ≤ r + a)
  exact ((add_le_add c (X.hull_sub_mem k p z.le l).2).trans_eq (by ring)).trans_eq' (by field_simp; ring)

theorem Over.hull_sub_mem (x : X.Over k F) (p : 0 < κ) (z : 0 ≤ a) (l : a ≤ r) : (X.hull k (κ * r ^ 2) - X.hull k (κ * a ^ 2)) / κ ∈
    Set.Icc (2 * a * (X.rad k κ r - X.rad k κ a)) ((r + a) * (X.rad k κ r - X.rad k κ a)) := have _ := x; X.hull_sub_mem k p z l

end Maass.Sys
