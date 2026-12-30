import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.ChernCharacter
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.SplittingPrinciple

namespace RamanujanBound.Chern
open Function CategoryTheory Variety PowerSeries
variable {k : Type} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] {X Y : Variety k} [X.Projective] [Y.Projective] [(plain X).Smooth]
  {E L : X.Mod} {e i : ℕ} {f : Map Y X} {g : Fin e → Y.G}

omit [X.Projective] [Y.Projective] [(plain X).Smooth] in
theorem Splits.comp {W : Variety k} (s : Splits (f.pull E) g) (f' : Map W Y) : Splits ((f.comp f').pull E) fun i => f'.deg (g i) :=
  (s.pull f').of_iso (f.pullComp E f').symm

theorem Splits.frobenius (s : Splits (f.pull E) g) (h : X.Bundle E) (n : ℕ) :
    Chern.pull (f.comp (Y.frobenius p n)) (cls E) = ∑ i, line (p ^ n • g i) := (pull_cls _ h).trans (s.comp _).cls_eq

@[simp] theorem constantCoeff_total (a : BundleGrothendieckRing X) : constantCoeff (total a) = 1 := (solves_newton _).const
@[simp] theorem total_zero : total (0 : BundleGrothendieckRing X) = 1 := (Character.total_eq fun _ => by simp).trans (newton_C 0)
@[simp] theorem total_one : total (1 : BundleGrothendieckRing X) = 1 := (Character.total_eq fun _ => by simp).trans (newton_C 1)

variable [X.Integral]

theorem Descends.injective (d : Descends f) {y : Y.Point} (e : f.pt y = X.generic) : Injective (pull f).toRingHom :=
  (injective_iff_map_eq_zero _).2 <| mk_surjective.forall.2 fun a z =>
    (e ▸ d a y ⟨Y.O, inferInstance, by simp, mk_eq_zero.1 z⟩ : Kills a X.generic).eq_zero toTest_surjective

variable [IsAlgClosed k]

theorem Splits.total (s : Splits (f.pull E) g) (h : X.Bundle E) : (total (cls E)).map (Chern.pull f).toRingHom = ofRoots fun i => root (g i) :=
  map_total f g (s.frobenius h)

theorem total_add (a b : BundleGrothendieckRing X) : total (a + b) = total a * total b := by
  obtain ⟨P, h, -⟩ := exists_character a
  obtain ⟨Q, h', -⟩ := exists_character b
  rw [(h.add h').total_eq, h.total_eq, h'.total_eq, newton_add]

theorem total_frobenius (h : X.Bundle E) (n : ℕ) : total (cls ((X.frobenius p n).pull E)) = rescale ((p : BundleGrothendieckRing X) ^ n) (total (cls E)) := by
  obtain ⟨e, r⟩ := h.exists_rank
  obtain ⟨Y, _, f, y, g, o, d, s⟩ := exists_splits r X.generic
  have s' := (s.comp (Y.frobenius p n)).of_iso ((X.frobenius p n).pullComp E f (f.frobenius_comm p n))
  apply map_injective _ (d.injective o)
  rw [s'.total (h.pull _), ← rescale_map, s.total h, rescale_ofRoots]
  exact congrArg ofRoots (funext fun i => by simpa [← natCast_zsmul] using root_zsmul (p ^ n : ℕ) (g i))

theorem coeff_total_eq_zero (h : X.BundleOfRank E e) (l : e < i) : coeff i (total (cls E)) = 0 := by
  obtain ⟨Y, _, f, y, g, o, d, s⟩ := exists_splits h X.generic
  apply d.injective o
  rw [← coeff_map, s.total h.1, coeff_ofRoots_eq_zero _ (by simpa), map_zero]

theorem total_of_rank_one (h : X.BundleOfRank L 1) : total (cls L) = 1 + C (coeff 1 (total (cls L))) * .X := by
  ext (_ | _ | n) <;> simp [coeff_total_eq_zero h]

theorem total_dual [Module.Finite X.A E] (h : X.Bundle E) : total (cls (E.ihom X.O)) = rescale (-1) (total (cls E)) := by
  obtain ⟨e, r⟩ := h.exists_rank
  obtain ⟨Y, _, f, y, g, o, d, s⟩ := exists_splits r X.generic
  apply map_injective _ (d.injective o)
  rw [← rescale_map, s.total h, rescale_ofRoots, map_total f (-g ·) fun n => ?_]
  · exact congrArg ofRoots (funext fun i => by simpa using root_zsmul (-1) (g i))
  · rw [pull_cls (E := E.dual) _ h.dual, cls_pull_dual h, (s.comp _).cls_dual]; simp

theorem coeff_total_mul (h : X.BundleOfRank E e) (hL : X.BundleOfRank L 1) :
    coeff e (total (cls E * cls L)) = ∑ i ∈ .range (e + 1), coeff i (total (cls E)) * coeff 1 (total (cls L)) ^ (e - i) := by
  obtain ⟨Y, _, f, y, g, o, d, s⟩ := exists_splits h X.generic
  obtain ⟨W, _, f', z, l, rfl, d', t⟩ := exists_splits (hL.pull f) y
  replace s := s.comp f'
  replace t := t.of_iso (f.pullComp L f').symm
  have top {n} (x : Fin n → BundleGrothendieckRing W) : coeff n (ofRoots x) = ∏ i, x i := by simpa using coeff_ofRoots_top x
  apply (d.comp d').injective ((Map.pt_comp ..).trans o)
  simp only [map_sum, map_mul, map_pow, ← coeff_map, s.total h.1, t.total hL.1]
  rw [map_total (f.comp f') (fun i => f'.deg (g i) + l 0) fun n => by simp [s.frobenius h.1, t.frobenius hL.1, line_add, Finset.sum_mul]]
  simp [top, root_add, ← sum_coeff_ofRoots]

theorem coeff_total_line (g : X.G) : coeff 1 (total (line g)) = root g := by
  obtain ⟨P, h⟩ := exists_powers g
  rw [Character.total_eq (Q := P) fun n => by rw [h, pull_line, frobenius_deg, line_nsmul], h.newton, h.root]
  simp

theorem coeff_line_add (g h : X.G) : coeff 1 (total (line (g + h))) = coeff 1 (total (line g)) + coeff 1 (total (line h)) := by
  simp only [coeff_total_line, root_add]

theorem sum_wedge (h : X.BundleOfRank E e) (l : X.dim ≤ e) :
    ∑ i ∈ .range (e + 1), (-1 : ℤ) ^ i • cls (E.wedge i) = (-1 : ℂ) ^ e • coeff e (total (cls E)) := by
  obtain ⟨Y, _, f, y, g, o, d, s⟩ := exists_splits h X.generic
  set a := ∑ i ∈ .range (e + 1), (-1 : ℤ) ^ i • cls (E.wedge i)
  have key {f : Map Y X} {g : Fin e → Y.G} (s : Splits (f.pull E) g) : pull f a = ∏ i, (1 - line (g i)) := toTest_injective <| by
    rw [← s.eulerClass, additive.eulerClass_eq_sum s.bundle (lt_add_one _), map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul, map_zsmul, pull_cls f (h.1.wedge i), cls_iso (f.pullWedge E i), toTest_cls (s.bundle.1.wedge i)]
  obtain ⟨Q, c, n⟩ := exists_character a
  choose P hP using fun i => exists_powers (g i)
  have q := c.map_eq (P := ∏ i, (1 - P i)) f fun n => by
    simp only [key (s.comp _), Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, hP _ _, frobenius_deg, line_nsmul]
  have top := coeff_ofRoots_top fun i => root (g i)
  rw [← s.total h.1, coeff_map, Fintype.card_fin] at top
  refine d.injective o ((key s).trans ?_)
  rw [prod_one_sub hP (q ▸ Polynomial.natDegree_map_le.trans (by simpa using n.trans l))]
  simp [(hP _).root, ← top, Algebra.smul_def]

theorem euler_eq_integral (h : X.BundleOfRank E e) (d : X.dim ≤ e) :
    ((E.eulerClass fun V => V.euler 0 : ℤ) : ℂ) = (-1) ^ e * integral (coeff e (total (cls E))) := by
  have A : IsAdditive .univ fun V : X.Mod => V.euler 0 := additive_euler [] 0
  rw [← smul_eq_mul, ← map_smul, ← sum_wedge h d, A.eulerClass_eq_sum h (lt_add_one _), map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, integral_cls (h.1.wedge i)]; simp

end RamanujanBound.Chern
