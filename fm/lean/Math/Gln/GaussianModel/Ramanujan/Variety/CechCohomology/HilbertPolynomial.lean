import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.NewtonFiniteDifferences
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function Filter
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {M : X.Mod} {h : X.G} {r : ℕ}

theorem Mod.H_eq_zero_of_dim {i : ℕ} (hr : ∀ x ∈ X.supp M, x.dim < i) (c : X.H i M) : c = 0 := by
  induction c using (M.H i).induction with
  | add a b x y => rw [x, y, add_zero]
  | mem g c hc =>
    obtain ⟨S, _, fg, b, -, rfl⟩ := exists_fg_H hc
    have := Module.Finite.iff_fg.2 fg
    obtain ⟨h, hh⟩ := X.exists_ample
    obtain ⟨n, -, s, hs, e⟩ := hh.exists_forms (X.isClosed_supp S) fun x hx => hr x (supp_sub S hx)
    rw [H_eq_zero_of_cover (M := M.sub S) (fun j => ⟨_, s j, (hs j).1⟩) (fun j => affine_of_mem (Ideal.le_radical (hs j).2)) e (by simp) b, map_zero]

namespace Coherent
variable (hM : X.Coherent M)
include hM

theorem fwdDiff_euler (l : List X.G) (hr : ∀ x ∈ X.supp M, x.dim < l.length) : l.foldr fwdDiff M.euler = 0 := by
  obtain ⟨N, _, f, hf⟩ := hM.exists_finite
  rw [← Mod.euler_congr f hf]
  refine N.slice_induction (P := fun N => ∀ l : List X.G, (∀ x ∈ X.supp N, x.dim < l.length) → l.foldr fwdDiff N.euler = 0)
    (fun N _ z l _ => by simp [show N.euler = 0 from funext (Mod.euler_of_null z)]) (fun x _ N _ e H l hr => ?_)
    (fun K N Q _ _ _ f q a b c hK hQ l hr => ?_) l (hf.supp_eq ▸ hr)
  · have lt := hr x (e.ge (le_refl x))
    obtain _ | ⟨d, l⟩ := l
    · simp at lt
    have key {a} (h : a ∈ x.cone) : Periodic (l.foldr fwdDiff N.euler) a := fun g => by
      obtain ⟨s, hs, n⟩ := h
      obtain ⟨Q, q, S, hQ⟩ := H ⟨a, s, hs⟩ n
      have := hQ l fun y hy => (Point.dim_lt (S.lt e n hy)).trans_le (Nat.le_of_lt_succ lt)
      rw [← S.euler .of_finite, ← Newton.foldr_cons] at this
      exact sub_eq_zero.1 (congrFun this g)
    obtain ⟨h, hh⟩ := X.exists_ample
    obtain ⟨n, a, b⟩ := ((hh x d).and (hh x 0)).exists
    exact funext fun g => sub_eq_zero.2 (by simpa using (key a).sub_period (key b) g)
  · rw [show N.euler = K.euler + Q.euler from funext ((ShortExact.of_exact a c b).euler .of_finite), Newton.foldr_add,
      hK l fun x h => hr x (supp_subset_of_injective _ a h), hQ l fun x h => hr x (supp_subset_of_surjective _ b h), add_zero]

theorem fwdDiff_euler_const (l : List X.G) (hr : ∀ x ∈ X.supp M, x.dim ≤ l.length) (g g' : X.G) :
    l.foldr fwdDiff M.euler g = l.foldr fwdDiff M.euler g' :=
  Newton.const (fun e => hM.fwdDiff_euler (e :: l) fun x h => Nat.lt_succ_of_le (hr x h)) g g'

theorem exists_polynomial_coeff (hr : ∀ x ∈ X.supp M, x.dim ≤ r) (g e : X.G) : ∃ P : Polynomial ℚ, P.natDegree ≤ r ∧
    P.coeff r = ((fwdDiff e)^[r] M.euler g : ℤ) / r.factorial ∧ ∀ n : ℤ, M.euler (g + n • e) = P.eval (n : ℚ) :=
  Newton.exists_polynomial (by rw [← Newton.foldr_replicate]; exact hM.fwdDiff_euler _ (by simpa)) g

theorem exists_mvPolynomial (hr : ∀ x ∈ X.supp M, x.dim ≤ r) {ι : Type} [Fintype ι] (g : X.G) (e : ι → X.G) :
    ∃ P : MvPolynomial ι ℚ, P.totalDegree ≤ r ∧ ∀ n : ι → ℤ, M.euler (g + ∑ j, n j • e j) = P.eval fun j => (n j : ℚ) :=
  Newton.exists_mvPolynomial (fun l hl => hM.fwdDiff_euler l fun x h => (hr x h).trans_lt hl) _ g e

theorem exists_polynomial (hr : ∀ x ∈ X.supp M, x.dim ≤ r) (g e : X.G) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ r ∧ ∀ n : ℤ, M.euler (g + n • e) = P.eval (n : ℚ) :=
  (hM.exists_polynomial_coeff hr g e).imp fun _ h => ⟨h.1, h.2.2⟩

theorem fwdDiff_euler_sign (l : List X.G) (hl : ∀ e ∈ l, ∃ n > 0, X.Generated ((n : ℕ) • e)) (hr : ∀ x ∈ X.supp M, x.dim ≤ l.length) (g : X.G) :
    0 ≤ l.foldr fwdDiff M.euler g ∧ ((∀ e ∈ l, X.Ample e) → (∃ x ∈ X.supp M, x.dim = l.length) → 0 < l.foldr fwdDiff M.euler g) := by
  obtain ⟨N, _, f, hf⟩ := hM.exists_finite
  revert l
  rw [← Mod.euler_congr f hf, ← hf.supp_eq]
  refine N.slice_induction (P := fun N => ∀ l : List X.G, (∀ e ∈ l, ∃ n > 0, X.Generated ((n : ℕ) • e)) → (∀ x ∈ X.supp N, x.dim ≤ l.length) →
      0 ≤ l.foldr fwdDiff N.euler g ∧ ((∀ e ∈ l, X.Ample e) → (∃ x ∈ X.supp N, x.dim = l.length) → 0 < l.foldr fwdDiff N.euler g))
    (fun N _ z l _ _ => by simp [show N.euler = 0 from funext (Mod.euler_of_null z), z.supp_eq]) (fun x _ N _ e H l hl hr => ?_)
    fun K N Q _ _ _ f q a b c hK hQ l hl hr => ?_
  · have const := fwdDiff_euler_const (M := N) .of_finite l hr
    obtain _ | ⟨d, l⟩ := l
    · suffices 0 < N.euler g from ⟨this.le, fun _ _ => this⟩
      obtain ⟨d, m, hm, z⟩ : ∃ d, ∃ m ∈ N.deg d, ∀ a ∉ x.ideal, a • m ≠ 0 := by
        by_contra! z
        exact N.notMem_supp_of_deg z (e.ge (le_refl x))
      obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
      obtain ⟨a, ha, n⟩ := gen x
      obtain ⟨r, good⟩ := (hh.eventually_good N d).exists
      rw [show N.euler g = N.euler _ from const g (d + r • h), good.euler, Nat.cast_pos]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, N.smul_mem' (X.pow_mem ha r) hm (add_comm ..)⟩,
        fun e => z _ (mt (x.isPrime.mem_of_pow_mem r) n) (congrArg Subtype.val e)⟩
    rw [List.forall_mem_cons] at hl ⊢
    obtain ⟨n, pos, gen⟩ := hl.1
    obtain ⟨a, ha, z⟩ := gen x
    obtain ⟨Q, q, S, hQ⟩ := H ⟨_, a, ha⟩ z
    have le : ∀ y ∈ X.supp Q, y.dim ≤ l.length := fun y hy => Nat.le_of_lt_succ ((Point.dim_lt (S.lt e z hy)).trans_le (hr x (e.ge (le_refl x))))
    have key : l.foldr fwdDiff Q.euler g = n * (d :: l).foldr fwdDiff N.euler g := by
      rw [← S.euler .of_finite, ← Newton.foldr_cons]
      have := Finset.sum_range_sub (fun i => l.foldr fwdDiff N.euler (g + i • d)) n
      rw [Finset.sum_congr rfl fun i _ => .trans (by rw [succ_nsmul, ← add_assoc]; rfl) (const (g + i • d) g)] at this
      simpa [fwdDiff, mul_sub] using this.symm
    specialize hQ l hl.2 le
    rw [key] at hQ
    refine ⟨nonneg_of_mul_nonneg_right hQ.1 (by simpa), fun am ⟨w, hw, top⟩ => pos_of_mul_pos_right (hQ.2 am.2 ?_) n.cast_nonneg⟩
    have := Point.dim_anti (e.le hw)
    rw [List.length_cons] at top
    obtain ⟨y, xy, hy, dim⟩ := x.exists_zero_of_ample (fun _ : Unit => ⟨_, a, ha⟩) (fun _ => am.1.nsmul pos.ne') (by simp; omega)
    have mem := S.mem_supp (e.ge xy) (hy ())
    exact ⟨y, mem, le_antisymm (le y mem) (by simp at dim; omega)⟩
  · rw [supp_of_exact c a b] at hr ⊢
    specialize hK l hl fun x h => hr x (.inl h)
    specialize hQ l hl fun x h => hr x (.inr h)
    rw [show N.euler = K.euler + Q.euler from funext ((ShortExact.of_exact a c b).euler .of_finite), Newton.foldr_add]
    exact ⟨add_nonneg hK.1 hQ.1, fun am ⟨x, h, e⟩ => h.elim (fun h => add_pos_of_pos_of_nonneg (hK.2 am ⟨x, h, e⟩) hQ.1)
      fun h => add_pos_of_nonneg_of_pos hK.1 (hQ.2 am ⟨x, h, e⟩)⟩

theorem fwdDiff_euler_nonneg (l : List X.G) (hl : ∀ e ∈ l, X.Generated e) (hr : ∀ x ∈ X.supp M, x.dim ≤ l.length) (g : X.G) :
    0 ≤ l.foldr fwdDiff M.euler g := (hM.fwdDiff_euler_sign l (fun e h => ⟨1, one_pos, (hl e h).nsmul 1⟩) hr g).1

theorem fwdDiff_euler_pos (l : List X.G) (hl : ∀ e ∈ l, X.Ample e) (hr : ∀ x ∈ X.supp M, x.dim ≤ l.length)
    (top : ∃ x ∈ X.supp M, x.dim = l.length) (g : X.G) : 0 < l.foldr fwdDiff M.euler g :=
  (hM.fwdDiff_euler_sign l (fun e h => ((eventually_gt_atTop 0).and (hl e h).generated).exists) hr g).2 hl top

theorem exists_polynomial_pos (hh : X.Ample h) (hr : ∀ x ∈ X.supp M, x.dim ≤ r) (top : ∃ x ∈ X.supp M, x.dim = r) (g : X.G) :
    ∃ P : Polynomial ℚ, P.natDegree = r ∧ 0 < P.leadingCoeff ∧ ∀ n : ℤ, M.euler (g + n • h) = P.eval (n : ℚ) := by
  obtain ⟨P, d, c, e⟩ := hM.exists_polynomial_coeff hr g h
  have := hM.fwdDiff_euler_pos (.replicate r h) (by simp [hh]) (by simpa) (by simpa) g
  rw [Newton.foldr_replicate] at this
  have pos : 0 < P.coeff r := by rw [c]; positivity
  replace d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d pos.ne'
  exact ⟨P, d, by rwa [← d] at pos, e⟩

end Coherent
end RamanujanBound.Variety
