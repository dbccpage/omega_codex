import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Topology

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open ComplexConjugate

namespace Grp
variable {R : Subring (Adele k)}

structure IsRot (x y z w : Adele k) : Prop where
  det : x * w - y * z = 1
  int : IsInt x ∧ IsInt y ∧ IsInt z ∧ IsInt w
  inf : w.1 = conj x.1 ∧ y.1 = -conj z.1

def HasRot (R : Subring (Adele k)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, ∃ w ∈ R, IsRot x y z w ∧ a * x + b * z = 0

theorem exists_complex (a b : ℂ) :
    ∃ x z : ℂ, x * conj x + conj z * z = 1 ∧ a * x + b * z = 0 ∧ (a.im = 0 → b.im = 0 → x.im = 0 ∧ z.im = 0) := by
  by_cases h : a = 0
  · exact ⟨1, 0, by simp [h]⟩
  have pos : 0 < ‖b‖ ^ 2 + ‖a‖ ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 * (‖b‖ ^ 2 + ‖a‖ ^ 2) = 1 := ⟨√(‖b‖ ^ 2 + ‖a‖ ^ 2)⁻¹, by
    rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ pos.ne']⟩
  have hc' : (c : ℂ) ^ 2 * (b * conj b + a * conj a) = 1 := by rw [Complex.mul_conj', Complex.mul_conj']; exact_mod_cast hc
  refine ⟨c * b, -(c * a), ?_, by ring, by simp +contextual⟩
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  linear_combination hc'

theorem exists_quotient {a b : Adele k} (h : ∀ v, Valued.v (b.2 v) ≤ Valued.v (a.2 v)) : ∃ c, IsInt c ∧ a.2 * c.2 = b.2 := by
  have (v : Place k) : Valued.v (b.2 v / a.2 v) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ (h v) (by simp)
  refine ⟨mkAdele 0 (fun v => b.2 v / a.2 v) (.of_forall this), this, FiniteAdeleRing.ext _ fun v => ?_⟩
  exact mul_div_cancel_of_imp' fun e : a.2 v = 0 => by simpa [e] using h v

theorem isRot_of {a b e c d : Adele k} {x z : ℂ} (he : e * e = e) (ie : IsInt e) (ic : IsInt c) (id : IsInt d)
    (hc : a.2 * c.2 = e.2 * b.2) (hd : b.2 * d.2 = (1 - e.2) * a.2) (h1 : x * conj x + conj z * z = 1) (h2 : a.1 * x + b.1 * z = 0) :
    IsRot (x, (1 - e - e * c).2) (-conj z, (-e).2) (z, (e - (1 - e) * d).2) (conj x, (1 - e).2) ∧
      a * (x, (1 - e - e * c).2) + b * (z, (e - (1 - e) * d).2) = 0 := by
  have he : e.2 * e.2 = e.2 := congrArg Prod.snd he
  have ie' := isInt_one.sub ie
  refine ⟨⟨Prod.ext (by simpa using h1) ?_, ⟨ie'.sub (ie.mul ic), ie.neg, ie.sub (ie'.mul id), ie'⟩, rfl, rfl⟩, Prod.ext h2 ?_⟩ <;>
    simp only [Prod.snd_mul, Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.snd_one, Prod.snd_zero]
  · linear_combination (2 + c.2 + d.2) * he
  · linear_combination -e.2 * hc - (1 - e.2) * hd - (a.2 + b.2) * he

theorem isInt_idem (S : Set (Option (Place k))) : IsInt (idem S) := fun v => by
  classical
  rw [idem_snd]; split_ifs <;> simp

theorem exists_quotients {a b : Adele k} (h : ∀ v, some v ∈ S → Valued.v (b.2 v) ≤ Valued.v (a.2 v))
    (h' : ∀ v, some v ∉ S → Valued.v (a.2 v) ≤ Valued.v (b.2 v)) :
    (∃ c, IsInt c ∧ a.2 * c.2 = (idem S * b).2) ∧ ∃ d, IsInt d ∧ b.2 * d.2 = ((1 - idem S) * a).2 := by
  classical
  constructor <;> refine exists_quotient fun v => ?_ <;> by_cases hv : some v ∈ S <;> simp [hv, h, h']

theorem hasRot_top : HasRot (⊤ : Subring (Adele k)) := by
  intro a _ b _
  obtain ⟨⟨c, ic, hc⟩, d, id, hd⟩ := exists_quotients (S := some '' {v | Valued.v (b.2 v) ≤ Valued.v (a.2 v)}) (a := a) (b := b)
    (by simp) fun v h => le_of_lt (by simpa using h)
  obtain ⟨x, z, h1, h2, -⟩ := exists_complex a.1 b.1
  exact ⟨_, trivial, _, trivial, _, trivial, _, trivial, isRot_of (idem_mul _) (isInt_idem _) ic id hc hd h1 h2⟩

theorem real_quotient [IsImaginaryQuadratic k] {a b : Adele k} (ha : a ∈ realAdeles k) (hb : b ∈ realAdeles k)
    (h : ∃ c, IsInt c ∧ a.2 * c.2 = b.2) : ∃ c ∈ realAdeles k, IsInt c ∧ a.2 * c.2 = b.2 := by
  obtain ⟨c, ic, hc⟩ := h
  obtain ⟨y, rfl⟩ := (coords k).symm.surjective c
  have : (⟨_, ofReal_mem_realAdeles 0 ha⟩ : realAdeles k) • y = (⟨_, ofReal_mem_realAdeles 0 hb⟩, 0) := by
    apply (coords k).symm.injective
    rw [map_smul, coords_symm_apply (_, 0), ZeroMemClass.coe_zero, zero_mul, add_zero]
    exact Prod.ext (zero_mul _) hc
  rw [coords_symm_apply, ← isMul_one_iff, isMul_coords_iff one_ne_zero y.1.2 y.2.2] at ic
  exact ⟨_, y.1.2, ic.1.isInt, congrArg (·.1.1.2) this⟩

theorem hasRot_real [IsImaginaryQuadratic k] : HasRot (realAdeles k) := by
  intro a ha b hb
  let P := {p | ∀ v, below v = p → Valued.v (b.2 v) ≤ Valued.v (a.2 v)}
  have he := idem_mem_realAdeles (k := k) P
  have he' := sub_mem (one_mem _) he
  have := exists_quotients (S := {v | under v ∈ P}) (a := a) (b := b) (fun v h => h v rfl) fun w h => by
    obtain ⟨v, e, l⟩ : ∃ v, below v = below w ∧ Valued.v (a.2 v) < Valued.v (b.2 v) := by simpa [P, under] using h
    by_cases h0 : a.2 v = 0
    · simp [real_eq_zero ha h0 e.symm]
    obtain ⟨i, hi⟩ := exists_real_ord ha h0
    obtain ⟨j, hj⟩ := exists_real_ord hb (v := v) fun h => by simp [h] at l
    have key (w : Place k) (e : below w = below v) : StrictAnti fun i : ℤ => Valued.v ((below v : Adele k).2 w) ^ i :=
      zpow_right_strictAnti₀ (zero_lt_iff.2 (val_natCast_ne_zero (Nat.minFac_pos _).ne' w)) (val_natCast_lt_one_iff.2 e.dvd)
    rw [hi v rfl, hj v rfl] at l
    rw [hi w e.symm, hj w e.symm]
    exact (key w e.symm ((key v rfl).lt_iff_gt.1 l)).le
  obtain ⟨c, rc, ic, hc⟩ := real_quotient ha (mul_mem he hb) this.1
  obtain ⟨d, rd, id, hd⟩ := real_quotient hb (mul_mem he' ha) this.2
  obtain ⟨x, z, h1, h2, h3⟩ := exists_complex a.1 b.1
  obtain ⟨hx, hz⟩ := h3 (mem_realAdeles_iff.1 ha).1 (mem_realAdeles_iff.1 hb).1
  have mem {z : ℂ} {y : Adele k} (hz : z.im = 0) (hy : y ∈ realAdeles k) : (z, y.2) ∈ realAdeles k :=
    ⟨⟨z.re, Complex.ext rfl hz.symm⟩, hy.2⟩
  exact ⟨_, mem hx (sub_mem he' (mul_mem he rc)), _, mem (z := -conj z) (by simpa) (neg_mem he), _, mem hz (sub_mem he (mul_mem he' rd)),
    _, mem (z := conj x) (by simpa) he', isRot_of (idem_mul _) (isInt_idem _) ic id hc hd h1 h2⟩

def givensBlockMatrix (i j : Fin n) (x y z w : Adele k) : Matrix (Fin n) (Fin n) (Adele k) := .of fun a b =>
  if b = i then (if a = i then x else 0) + if a = j then z else 0
  else if b = j then (if a = i then y else 0) + if a = j then w else 0 else if a = b then 1 else 0

theorem mul_givensBlockMatrix (g : Matrix (Fin n) (Fin n) (Adele k)) (i j a b : Fin n) (x y z w : Adele k) : (g * givensBlockMatrix i j x y z w) a b =
    if b = i then g a i * x + g a j * z else if b = j then g a i * y + g a j * w else g a b := by
  simp [Matrix.mul_apply, givensBlockMatrix, mul_add, Finset.sum_add_distrib]

theorem givensBlockMatrix_mem (i j : Fin n) {x y z w : Adele k} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R) (a b) :
    givensBlockMatrix i j x y z w a b ∈ R := by
  rw [givensBlockMatrix, Matrix.of_apply]; split_ifs <;> simp [add_mem, hx, hy, hz, hw]

theorem exists_givensBlockMatrix {i j : Fin n} (ne : i ≠ j) {x y z w : Adele k} (h : IsRot x y z w) :
    ∃ κ ∈ Kmax k n, κ.1 = givensBlockMatrix i j x y z w := by
  have e : givensBlockMatrix i j x y z w * givensBlockMatrix i j w (-y) (-z) x = 1 := Matrix.ext fun a b => by
    have := h.det
    rw [mul_givensBlockMatrix]
    simp only [givensBlockMatrix, Matrix.of_apply, Matrix.one_apply, ne.symm, ite_true, ite_false]
    split_ifs <;> first | omega | linear_combination | linear_combination this
  obtain ⟨ix, iy, iz, iw⟩ := h.int
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨Matrix.mem_unitaryGroup_iff.2 ?_, forall_hasOrder_iff.2
    ⟨givensBlockMatrix_mem (R := intAdeles k) i j ix iy iz iw, givensBlockMatrix_mem (R := intAdeles k) i j iw iy.neg iz.neg ix⟩⟩, rfl⟩
  rw [← map_one (RingHom.fst ℂ (FiniteAdeleRing (𝓞 k) k)).mapMatrix]
  conv_rhs => rw [← e, map_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  change conj (givensBlockMatrix i j x y z w b a).1 = (givensBlockMatrix i j w (-y) (-z) x a b).1
  simp only [givensBlockMatrix, Matrix.of_apply]
  split_ifs <;> first | omega | simp [h.inf]

theorem exists_triangular (hR : HasRot R) (hg : ∀ i j, g i j ∈ R) :
    ∃ κ ∈ Kmax k n, (∀ i j, κ i j ∈ R) ∧ (g * κ).1.BlockTriangular id := by
  let P (r c : ℕ) := ∃ κ ∈ Kmax k n, (∀ i j, κ i j ∈ R) ∧
    ∀ i j : Fin n, j < i → r < i.1 ∨ r = i.1 ∧ j.1 < c → (g * κ) i j = 0
  have step (r c) : P r c → P r (c + 1) := by
    rintro ⟨κ, h1, h2, h3⟩
    by_cases l : c < r ∧ r < n
    swap; · exact ⟨κ, h1, h2, fun i j _ _ => h3 i j ‹_› (by omega)⟩
    obtain ⟨r, rfl⟩ : ∃ j : Fin n, j.1 = r := ⟨⟨r, l.2⟩, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ j : Fin n, j.1 = c := ⟨⟨c, by omega⟩, rfl⟩
    obtain ⟨x, hx, y, hy, z, hz, w, hw, rot, e⟩ := hR _ (mul_entry_mem hg h2 r c) _ (mul_entry_mem hg h2 r r)
    obtain ⟨κ', h1', e'⟩ := exists_givensBlockMatrix (i := c) (j := r) (by omega) rot
    refine ⟨κ * κ', mul_mem h1 h1', mul_entry_mem h2 (e' ▸ givensBlockMatrix_mem c r hx hy hz hw), fun i j lt h => ?_⟩
    rw [← mul_assoc, Units.val_mul, e', mul_givensBlockMatrix]
    obtain rfl | hi : i = r ∨ r < i := by omega
    · split_ifs; exacts [e, by omega, h3 _ _ lt (by omega)]
    · simp only [h3 i c (by omega) (.inl hi), h3 i r hi (.inl hi), h3 i j lt (.inl hi), zero_mul, add_zero, ite_self]
  have rows (r) (h : r ≤ n) : P r 0 := by
    induction h using Nat.decreasingInduction with
    | self => exact ⟨1, one_mem _, one_entry_mem R, fun _ _ _ _ => by omega⟩
    | of_succ r _ ih =>
      obtain ⟨κ, h1, h2, h3⟩ : P (r + 1) n := Nat.rec (motive := P (r + 1)) ih (step _) n
      exact ⟨κ, h1, h2, fun i j _ _ => h3 i j ‹_› (by omega)⟩
  obtain ⟨κ, h1, h2, h3⟩ := rows 0 n.zero_le
  exact ⟨κ, h1, h2, fun i j (l : j < i) => h3 i j l (by omega)⟩

theorem exists_torus (h : b.1.BlockTriangular id) : ∃ u ∈ Uni k n, ∃ t, b = u * torus t := by
  have := Matrix.isUnits_det_units b
  rw [Matrix.det_of_isUpperTriangular h, IsUnit.prod_univ_iff] at this
  choose t ht using this
  refine ⟨b * torus t⁻¹, mem_Uni.2 ⟨fun i j l => ?_, fun i => ?_⟩, t, by simp⟩ <;> rw [mul_torus_apply]
  · rw [h l, zero_mul]
  · rw [← ht, Pi.inv_apply, Units.mul_inv]

theorem torus_div_mem {t t' : Fin n → (Adele k)ˣ}
    (h : ∀ i, ‖(t i).1.1‖ = ‖(t' i).1.1‖ ∧ ∀ v, Valued.v ((t i).1.2 v) = Valued.v ((t' i).1.2 v)) :
    (torus t')⁻¹ * torus t ∈ Kmax k n := by
  rw [← map_inv, ← map_mul, torus_mem_maximalCompact_iff]
  refine fun i => ⟨?_, fun v => ?_⟩
  · rw [Pi.mul_apply, Units.val_mul, Prod.fst_mul, norm_mul, (h i).1, Pi.inv_apply, fst_inv]
    simp [fst_ne_zero]
  · rw [Pi.mul_apply, Units.val_mul, Prod.snd_mul, fin_mul_apply, map_mul, (h i).2, Pi.inv_apply, val_inv,
      inv_mul_cancel₀ (val_pos _ v).ne']

theorem exists_lower (e : r + s = n) (hu : u ∈ Uni k n) (t) : ∃ h x g', invTranspose₃ (u * torus t) = block e h x g' :=
  exists_block e fun i j => by
    rw [invTranspose_eq, transp_apply, mul_inv_rev, ← map_inv, torus_mul_apply, (mem_Uni.1 (inv_mem hu)).1 (by
      change i.1 < r + j.1; omega), mul_zero]

theorem exists_part_torus (S : Set (Option (Place k))) (t : Fin n → (Adele k)ˣ) :
    ∃ t', part S (torus t) = torus t' ∧ ∀ i, (t' i).1 = 1 + idem S * ((t i).1 - 1) := by
  refine ⟨fun i => .mkOfMulEqOne (1 + idem S * ((t i).1 - 1)) (1 + idem S * ((t i)⁻¹.1 - 1)) ?_,
    Units.ext (Matrix.ext fun i j => ?_), fun _ => rfl⟩
  · linear_combination ((t i).1 - 1) * ((t i)⁻¹.1 - 1) * idem_mul S + idem S * (t i).mul_inv
  · by_cases e : i = j <;> simp [part_apply, torus_apply, e]

end Grp
open Grp

theorem iwasawa (g : G k n) : ∃ u ∈ Uni k n, ∃ t, ∃ κ ∈ Kmax k n, g = u * torus t * κ ∧ ∀ i, (t i).1.1 = ‖(t i).1.1‖ := by
  obtain ⟨κ, hκ, -, h⟩ := exists_triangular (g := g) hasRot_top fun _ _ => trivial
  obtain ⟨u, hu, t, e⟩ := exists_torus h
  have (i : Fin n) : IsUnit (((‖(t i).1.1‖ : ℂ), (t i).1.2) : Adele k) :=
    Prod.isUnit_iff.2 ⟨by simp [fst_ne_zero], (t i).isUnit.map (RingHom.snd ℂ _)⟩
  choose t' ht using this
  refine ⟨u, hu, t', _, mul_mem (torus_div_mem (t := t) (t' := t') (by simp [ht])) (inv_mem hκ), ?_, by simp [ht]⟩
  rw [eq_mul_inv_of_mul_eq e]; group

theorem iwasawa_At (h : g ∈ SubgroupAtPlaces k n S) : ∃ u ∈ Uni k n ⊓ SubgroupAtPlaces k n S, ∃ t, ∃ κ ∈ Kmax k n ⊓ SubgroupAtPlaces k n S,
    g = u * torus t * κ ∧ torus t ∈ SubgroupAtPlaces k n S ∧ ∀ i, (t i).1.1 = ‖(t i).1.1‖ := by
  classical
  obtain ⟨u, hu, t, κ, hκ, e, pos⟩ := iwasawa g
  obtain ⟨t', e', ht⟩ := exists_part_torus S t
  refine ⟨_, ⟨part_mem_Uni S hu, part_mem_At _ _⟩, t', _, ⟨part_mem_maximalCompact S hκ, part_mem_At _ _⟩,
    by rw [← e', ← map_mul, ← map_mul, ← e, mem_At_iff_part.1 h], e' ▸ part_mem_At _ _, fun i => ?_⟩
  by_cases c : none ∈ S <;> simp [ht, c, ← pos]

theorem iwasawa_real [IsImaginaryQuadratic k] (h : g ∈ real k n) :
    ∃ u ∈ real k n ⊓ Uni k n, ∃ (x : Fin n → ℝ) (d : Fin n → {d : ℚ // 0 < d}),
    ∃ κ ∈ real k n ⊓ Kmax k n, g = u * torus (fun i => realUnit k (x i) (d i)) * κ := by
  obtain ⟨κ, hκ, rκ, tri⟩ := exists_triangular hasRot_real (real_entry h)
  obtain ⟨u, hu, t, e⟩ := exists_torus tri
  rw [← mem_real_iff] at rκ
  have rb : u * torus t ∈ real k n := e ▸ mul_mem h rκ
  have rt (i) : (t i).1 ∈ realAdeles k := by
    have := real_entry rb i i
    rwa [mul_torus_apply, (mem_Uni.1 hu).2, one_mul] at this
  choose d hd using fun i => (exists_rat_val_eq (rt i)).exists
  rw [← torus_mem_real] at rt
  let x (i) := Real.log ‖(t i).1.1‖
  refine ⟨u, ⟨(mul_mem_cancel_right rt).1 rb, hu⟩, x, d, _, Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem (inv_mem (torus_realUnit_mem_real x d)) rt) (inv_mem rκ),
    mul_mem (torus_div_mem fun i => ⟨?_, hd i⟩) (inv_mem hκ)⟩, by rw [eq_mul_inv_of_mul_eq e]; group⟩
  change _ = ‖((Real.exp (x i) : ℝ) : ℂ)‖
  rw [Real.exp_log (norm_pos_iff.2 (fst_ne_zero _))]
  simp

theorem iwasawa_unique {u' κ' : G k n} {t t'} (hu : u ∈ Uni k n) (hu' : u' ∈ Uni k n) (hκ : κ ∈ Kmax k n) (hκ' : κ' ∈ Kmax k n)
    (h : u * torus t * κ = u' * torus t' * κ') (i) :
    ‖(t i).1.1‖ = ‖(t' i).1.1‖ ∧ ∀ v, Valued.v ((t i).1.2 v) = Valued.v ((t' i).1.2 v) := by
  have key {u u' κ κ' : G k n} {t t'} (hu : u ∈ Uni k n) (hu' : u' ∈ Uni k n) (hκ : κ ∈ Kmax k n) (hκ' : κ' ∈ Kmax k n)
      (h : u * torus t * κ = u' * torus t' * κ') :
      ‖(t i).1.1‖ ≤ ‖(t' i).1.1‖ ∧ ∀ v, Valued.v ((t i).1.2 v) ≤ Valued.v ((t' i).1.2 v) := by
    have e : u'⁻¹ * u * torus t = torus t' * (κ' * κ⁻¹) := by rw [mul_assoc, eq_mul_inv_of_mul_eq h]; group
    have e : (u'⁻¹ * u * torus t : G k n) i i = (torus t' * (κ' * κ⁻¹) : G k n) i i := by rw [e]
    rw [mul_torus_apply, torus_mul_apply, (mem_Uni.1 (mul_mem (inv_mem hu') hu)).2, one_mul] at e
    have m := mul_mem hκ' (inv_mem hκ)
    simp only [e, Prod.fst_mul, Prod.snd_mul, fin_mul_apply, norm_mul, map_mul]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (norm_le_of_mem_maximalCompact m i i), fun v => mul_le_of_le_one_right' (isInt_of_mem_maximalCompact m i i v)⟩
  have h1 := key hu hu' hκ hκ' h
  have h2 := key hu' hu hκ' hκ h.symm
  exact ⟨h1.1.antisymm h2.1, fun v => (h1.2 v).antisymm (h2.2 v)⟩

theorem iwasawa_block (e : r + s = n) (g : G k n) : ∃ h x g', ∃ κ ∈ Kmax k n, g = block e h x g' * κ := by
  obtain ⟨u, hu, t, κ, hκ, eq, -⟩ := iwasawa (invTranspose₃ g)
  obtain ⟨h, x, g', eb⟩ := exists_lower e hu t
  exact ⟨h, x, g', invTranspose₃ κ, transp_mem_maximalCompact (inv_mem hκ), by rw [← eb, ← map_mul, ← eq, invTranspose_invTranspose₁₂]⟩

theorem iwasawa_block_real [IsImaginaryQuadratic k] (e : r + s = n) (hg : g ∈ real k n) : ∃ h ∈ real k r, ∃ x, ∃ g' ∈ real k s,
    ∃ κ ∈ real k n ⊓ Kmax k n, (∀ i j, x i j ∈ realAdeles k) ∧ g = block e h x g' * κ := by
  obtain ⟨u, hu, y, d, κ, hκ, eq⟩ := iwasawa_real (g := invTranspose₃ g) (transp_mem_real (inv_mem hg))
  obtain ⟨h, x, g', eb⟩ := exists_lower e hu.2 fun i => realUnit k (y i) (d i)
  obtain ⟨h1, h2, h3⟩ := (block_mem_real e h x g').1 (eb ▸ transp_mem_real (inv_mem (mul_mem hu.1 (torus_realUnit_mem_real y d))))
  exact ⟨h, h1, x, g', h3, invTranspose₃ κ, ⟨transp_mem_real (inv_mem hκ).1, transp_mem_maximalCompact (inv_mem hκ).2⟩, h2,
    by rw [← eb, ← map_mul, ← eq, invTranspose_invTranspose₁₂]⟩

end AutomorphicGLn.Family
