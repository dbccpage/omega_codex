import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Triangular
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Hermite
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {a a' : G k n} {ϖ : (Adele k)ˣ} {d d' : Fin n → ℕ} {c c' : Fin n × Fin n → v.adicCompletion k}

open WithZero

local notation "𝕜" => v.adicCompletion k

theorem val_sub {x y : Fin n → 𝕜} (hx : ∀ i, Valued.v (x i) ≤ 1) (hy : ∀ i, Valued.v (y i) ≤ 1) (i) : Valued.v ((x - y) i) ≤ 1 := by
  rw [Pi.sub_apply]; exact Valuation.map_sub_le (Valued.v (R := 𝕜)) (hx i) (hy i)

theorem mem_cong : a ∈ congruence n {v} 0 ↔ a ∈ orderSet n v 0 := mem_Cong_single

theorem mul_mem_orderSet {i} (h : a ∈ orderSet n v i) (h' : a' ∈ orderSet n v j) : a * a' ∈ orderSet n v (i + j) :=
  ⟨(SubgroupAtPlaces k n _).mul_mem h.1 h'.1, h.2.mul h'.2⟩

theorem val_entry (h : a ∈ orderSet n v j) (i l) : Valued.v ((locPart v a).1 i l) ≤ 1 := divides_zero.1 (h.2.1 i l)

theorem det_at (a : G k n) : a.1.det.2 v = (locPart v a).1.det := (compAt v).map_det _

theorem val_det_le (h : ∀ i l, Divides v 0 (a i l)) : Valued.v (a.1.det.2 v) ≤ 1 := by
  rw [det_at, Matrix.det_apply]
  refine Valuation.map_sum_le (Valued.v (R := 𝕜)) fun σ _ => ?_
  have : Valued.v (∏ i, (locPart v a).1 (σ i) i) ≤ 1 := by
    rw [map_prod]; exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => divides_zero.1 (h _ _)
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e] using this

theorem val_det_div {i} (h : HasOrder a v i) (h' : HasOrder a' v j) : Valued.v ((a * a'⁻¹).1.det.2 v) = exp (j - i : ℤ) := by
  have : Valued.v ((a * a'⁻¹ * a').1.det.2 v) = exp (-i : ℤ) := by rw [inv_mul_cancel_right, h.2]
  rw [Units.val_mul, Matrix.det_mul, Prod.snd_mul, fin_mul_apply, map_mul, h'.2] at this
  exact mul_right_cancel₀ exp_ne_zero (this.trans (by rw [← exp_add]; congr 1; ring))

theorem order_le {i} (h : HasOrder a v i) (h' : HasOrder a' v j) (int : ∀ i l, Divides v 0 ((a * a'⁻¹) i l)) : j ≤ i := by
  have := val_det_le int
  rw [val_det_div h h', ← exp_zero, exp_le_exp] at this
  omega

theorem div_mem_cong (h : a ∈ orderSet n v j) (h' : a' ∈ orderSet n v j) (int : ∀ i l, Divides v 0 ((a * a'⁻¹) i l)) :
    a * a'⁻¹ ∈ congruence n {v} 0 :=
  mem_cong.2 ⟨(SubgroupAtPlaces k n _).mul_mem h.1 ((SubgroupAtPlaces k n _).inv_mem h'.1), int, by rw [val_det_div h.2 h'.2]; simp⟩

theorem exists_order {x : 𝕜} (h : x ≠ 0) (le : Valued.v x ≤ 1) : ∃ j : ℕ, Valued.v x = exp (-j : ℤ) := by
  obtain ⟨l, hl⟩ : ∃ l, Valued.v x = exp l := ⟨_, (exp_log (by simpa using h)).symm⟩
  rw [hl, ← exp_zero, exp_le_exp] at le
  exact ⟨(-l).toNat, by rw [hl]; congr 1; omega⟩

theorem exists_hasOrder (h : ∀ i l, Divides v 0 (a i l)) : ∃ j, HasOrder a v j :=
  (exists_order (by rw [det_at]; exact (Matrix.isUnits_det_units _).ne_zero) (val_det_le h)).imp fun _ e => ⟨h, e⟩

theorem order_unique {i} (h : HasOrder a v i) (h' : HasOrder a v j) : i = j := by
  have := exp_injective (h.2.symm.trans h'.2); omega

theorem IsTri.hasOrder (h : IsTri d (locPart v a).1) : HasOrder a v (∑ i, d i) := by
  refine ⟨fun i l => divides_zero.2 (h.int i l), ?_⟩
  rw [det_at, Matrix.det_of_isUpperTriangular h.tri, map_prod]
  simp only [h.diag]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← exp_add]; congr 1; omega

theorem exists_isTri (h : a ∈ orderSet n v j) : ∃ κ ∈ congruence n {v} 0, ∃ d, ∑ i, d i = j ∧ IsTri d (locPart v (κ * a)).1 := by
  obtain ⟨u, hu, t, κ, hκ, e, -⟩ := iwasawa_At ((SubgroupAtPlaces k n _).inv_mem h.1)
  have κ0 : κ ∈ orderSet n v 0 := ⟨hκ.2, hκ.1.2 v⟩
  have mem := mul_mem_orderSet κ0 h
  have tri : (locPart v (κ * a)).1.BlockTriangular id := fun i l lt => by
    have : κ * a = torus t⁻¹ * u⁻¹ := by rw [inv_eq_iff_eq_inv.1 e, map_inv]; group
    rw [this, locPart_apply, torus_mul_apply, (mem_Uni.1 (inv_mem hu.1)).1 lt]; simp
  have ne := (Matrix.isUnits_det_units (locPart v (κ * a))).ne_zero
  rw [Matrix.det_of_isUpperTriangular tri, Finset.prod_ne_zero_iff] at ne
  choose d hd using fun i => exists_order (ne i (Finset.mem_univ _)) (val_entry mem i i)
  have : IsTri d _ := ⟨val_entry mem, tri, hd⟩
  exact ⟨κ, mem_cong.2 κ0, d, by simpa using order_unique this.hasOrder mem.2, this⟩

def upper (x : Fin n × Fin n → 𝕜) : G k n :=
  .mk'' (.of fun i l => if i < l then singleAt v (x (i, l)) else if i = l then 1 else 0) (by
    rw [Matrix.det_of_isUpperTriangular fun i l (h : l < i) => by simp [h.not_gt, h.ne']]; simp)

theorem upper_apply (x : Fin n × Fin n → 𝕜) (i l) :
    upper x i l = if i < l then singleAt v (x (i, l)) else if i = l then 1 else 0 := rfl

theorem upper_mem_Uni (x : Fin n × Fin n → 𝕜) : upper x ∈ Uni k n := fun i l h => by
  simp [upper_apply, h.not_gt, Matrix.one_apply]

theorem upper_mem_At (x : Fin n × Fin n → 𝕜) : upper x ∈ SubgroupAtPlaces k n {some v} := by
  have e (i l) : upper x i l = (1 : G k n) i l + if i < l then singleAt v (x (i, l)) else 0 := by
    by_cases h : i < l
    · simp [upper_apply, h, h.ne]
    · simp [upper_apply, h, Matrix.one_apply]
  rintro (_ | w) hw i l <;> rw [e] <;> split_ifs <;> simp_all

theorem torus_mem_At (hϖ : IsPrimeIdele v ϖ) (d : Fin n → ℕ) : torus (ϖ ^ d ·) ∈ SubgroupAtPlaces k n {some v} := by
  rintro (_ | w) hw i l <;> by_cases h : i = l <;> simp_all [torus_apply, hϖ.fst, hϖ.snd]

theorem _root_.AutomorphicGLn.Family.IsPrimeIdele.val_pow (hϖ : IsPrimeIdele v ϖ) (j : ℕ) : Valued.v (ϖ.1.2 v ^ j) = exp (-j : ℤ) := by
  rw [map_pow, hϖ.val, ← exp_nsmul]; simp

theorem unit_ne_zero (t : (Adele k)ˣ) (v : Place k) : t.1.2 v ≠ 0 := (t.isUnit.map (compAt v)).ne_zero

variable (v) in
def box (d : Fin n → ℕ) : Finset (Fin n × Fin n → 𝕜) := Fintype.piFinset fun p => if p.1 < p.2 then res v (d p.2) else {0}

theorem box_lt (h : c ∈ box v d) {i l} (lt : i < l) : c (i, l) ∈ res v (d l) := by
  simpa [lt] using Fintype.mem_piFinset.1 h (i, l)

theorem box_ge (h : c ∈ box v d) {i l} (le : l ≤ i) : c (i, l) = 0 := by
  simpa [le.not_gt] using Fintype.mem_piFinset.1 h (i, l)

def herm (ϖ : (Adele k)ˣ) (d : Fin n → ℕ) (c : Fin n × Fin n → 𝕜) : G k n :=
  upper (fun p => c p / ϖ.1.2 v ^ d p.2) * torus (ϖ ^ d ·)

theorem herm_apply (h : c ∈ box v d) (i l) : (locPart v (herm ϖ d c)).1 i l = c (i, l) + if i = l then ϖ.1.2 v ^ d l else 0 := by
  rw [locPart_apply, herm, mul_torus_apply, upper_apply]
  rcases lt_trichotomy i l with lt | rfl | lt
  · simp [lt, lt.ne, unit_ne_zero]
  · simp [box_ge h le_rfl]
  · simp [box_ge h lt.le, lt.not_gt, lt.ne']

theorem isTri_herm (hϖ : IsPrimeIdele v ϖ) (h : c ∈ box v d) : IsTri d (locPart v (herm ϖ d c)).1 := by
  have diag (i) : Valued.v ((locPart v (herm ϖ d c)).1 i i) = exp (-d i : ℤ) := by
    rw [herm_apply h, box_ge h le_rfl, zero_add, ite_eq_left rfl, hϖ.val_pow]
  have tri : (locPart v (herm ϖ d c)).1.BlockTriangular id := fun i l (lt : l < i) => by
    rw [herm_apply h]; simp [box_ge h lt.le, lt.ne']
  refine ⟨fun i l => ?_, tri, diag⟩
  rcases lt_trichotomy i l with lt | rfl | lt
  · rw [herm_apply h]; simpa [lt.ne] using res_le (box_lt h lt)
  · rw [diag, ← exp_zero, exp_le_exp]; omega
  · rw [tri lt]; simp

theorem herm_mem (hϖ : IsPrimeIdele v ϖ) (h : c ∈ box v d) : herm ϖ d c ∈ orderSet n v (∑ i, d i) :=
  ⟨(SubgroupAtPlaces k n _).mul_mem (upper_mem_At _) (torus_mem_At hϖ d), (isTri_herm hϖ h).hasOrder⟩

theorem row_div (a a' : G k n) (i) : (locPart v (a * a'⁻¹)).1 i ᵥ* (locPart v a').1 = (locPart v a).1 i := by
  rw [← Matrix.mul_apply_eq_vecMul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]

theorem cong_symm (h : a * a'⁻¹ ∈ congruence n {v} 0) : a' * a⁻¹ ∈ congruence n {v} 0 := by
  have := (Cong k n _ _).inv_mem h
  rwa [mul_inv_rev, inv_inv] at this

theorem cong_trans {b} (h : a * a'⁻¹ ∈ congruence n {v} 0) (h' : a' * b⁻¹ ∈ congruence n {v} 0) :
    a * b⁻¹ ∈ congruence n {v} 0 := by
  have := (Cong k n _ _).mul_mem h h'
  rwa [mul_assoc, inv_mul_cancel_left] at this

theorem IsTri.le (h : IsTri d (locPart v a).1) (h' : IsTri d' (locPart v a').1) (e : a * a'⁻¹ ∈ congruence n {v} 0) : d' ≤ d := by
  intro i
  have := h'.pivot (val_entry (mem_cong.1 e) i) i
  rw [row_div, h.diag, exp_le_exp] at this
  simpa using this fun l lt _ => h.tri lt

theorem herm_inj (hϖ : IsPrimeIdele v ϖ) (h : c ∈ box v d) (h' : c' ∈ box v d')
    (e : herm ϖ d c * (herm ϖ d' c')⁻¹ ∈ congruence n {v} 0) : d = d' ∧ c = c' := by
  have t := isTri_herm hϖ h
  have t' := isTri_herm hϖ h'
  obtain rfl := (t'.le t (cong_symm e)).antisymm (t.le t' e)
  refine ⟨rfl, funext fun ⟨i, l⟩ => ?_⟩
  have := t'.eq_zero (y := (locPart v (herm ϖ d c * (herm ϖ d c')⁻¹)).1 i - Pi.single i 1)
    (val_sub (val_entry (mem_cong.1 e) i) (val_single (by simp) _))
  rw [Matrix.sub_vecMul, row_div, Matrix.single_one_vecMul] at this
  simp only [funext_iff, Pi.sub_apply, Matrix.row_apply, herm_apply h, herm_apply h', add_sub_add_right_eq_sub,
    add_left_inj, sub_eq_zero] at this
  refine this (fun l le => ?_) l
  rcases lt_or_ge i l with lt | ge
  · exact res_inj (box_lt h lt) (box_lt h' lt) le
  · rw [box_ge h ge, box_ge h' ge]

theorem herm_surj (hϖ : IsPrimeIdele v ϖ) (h : a ∈ orderSet n v j) :
    ∃ d, ∑ i, d i = j ∧ ∃ c ∈ box v d, a * (herm ϖ d c)⁻¹ ∈ congruence n {v} 0 := by
  obtain ⟨κ, hκ, d, rfl, t⟩ := exists_isTri h
  generalize hb : (locPart v (κ * a)).1 = b at t
  have row (i) : ∃ y : Fin n → 𝕜, (∀ l, Valued.v (y l) ≤ 1) ∧ ∀ l,
      ((y ᵥ* b) l - if i = l then ϖ.1.2 v ^ d l else 0) ∈ if i < l then res v (d l) else {0} := by
    have hz := val_single (z := ϖ.1.2 v ^ d i / b i i) (by rw [map_div₀, hϖ.val_pow, t.diag, div_self exp_ne_zero]) i
    obtain ⟨y, hy, h0, h1⟩ := t.reduce (val_vecMul hz t.int) (i + 1)
    have int := val_sub (x := Pi.single i (ϖ.1.2 v ^ d i / b i i)) (y := y) hz hy
    refine ⟨_, int, fun l => ?_⟩
    rw [Matrix.sub_vecMul, Pi.sub_apply]
    rcases lt_trichotomy i l with lt | rfl | lt
    · simpa only [lt, lt.ne, ite_true, ite_false, sub_zero] using h1 l lt
    · simp [h0 i, t.ne_zero]
    · simp [h0 l (by omega), t.tri lt, lt.ne', lt.not_gt]
  choose y hy hc using row
  let c (p : Fin n × Fin n) := (y p.1 ᵥ* b) p.2 - if p.1 = p.2 then ϖ.1.2 v ^ d p.2 else 0
  have mem : c ∈ box v d := Fintype.mem_piFinset.2 fun p => hc p.1 p.2
  have e : (locPart v (herm ϖ d c)).1 = Matrix.of y * b := Matrix.ext fun i l => (herm_apply mem i l).trans (sub_add_cancel _ _)
  have e' : (locPart v (herm ϖ d c * a⁻¹)).1 = Matrix.of y * (locPart v κ).1 := by
    rw [map_mul, Units.val_mul, e, ← hb, mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel_right]
  refine ⟨d, rfl, c, mem, cong_symm (div_mem_cong (herm_mem hϖ mem) h fun i l => ?_)⟩
  rw [divides_zero, ← locPart_apply, e']
  exact val_vecMul (hy i) (val_entry (mem_cong.1 hκ)) l

structure Lists {ι : Type} (v : Place k) (j : ℕ) (S : Finset ι) (a : ι → G k n) : Prop where
  mem : ∀ i ∈ S, a i ∈ orderSet n v j
  inj : ∀ i ∈ S, ∀ l ∈ S, a i * (a l)⁻¹ ∈ congruence n {v} 0 → i = l
  surj : ∀ b ∈ orderSet n v j, ∃ i ∈ S, b * (a i)⁻¹ ∈ congruence n {v} 0

theorem Lists.sum_eq {ι ι' M : Type} [AddCommMonoid M] {S : Finset ι} {S' : Finset ι'} {a : ι → G k n} {a' : ι' → G k n}
    (h : Lists v j S a) (h' : Lists v j S' a') (Φ : G k n → M) (hΦ : ∀ a b, a * b⁻¹ ∈ congruence n {v} 0 → Φ a = Φ b) :
    ∑ i ∈ S, Φ (a i) = ∑ i ∈ S', Φ (a' i) := by
  choose f mem e using fun i hi => h'.surj _ (h.mem i hi)
  refine Finset.sum_bij f mem (fun i hi l hl eq => h.inj i hi l hl (cong_trans (e i hi) (eq ▸ cong_symm (e l hl))))
    (fun l hl => ?_) fun i hi => hΦ _ _ (e i hi)
  obtain ⟨i, hi, e'⟩ := h.surj _ (h'.mem l hl)
  exact ⟨i, hi, (h'.inj l hl _ (mem i hi) (cong_trans e' (e i hi))).symm⟩

theorem lists_herm (hϖ : IsPrimeIdele v ϖ) (n j : ℕ) :
    Lists v j ((Finset.piAntidiag (.univ : Finset (Fin n)) j).sigma (box v)) fun p => herm ϖ p.1 p.2 where
  mem p hp := by
    obtain ⟨rfl, h⟩ : ∑ i, p.1 i = j ∧ p.2 ∈ box v p.1 := by simpa using hp
    exact herm_mem hϖ h
  inj p hp p' hp' e :=
    have := herm_inj hϖ (Finset.mem_sigma.1 hp).2 (Finset.mem_sigma.1 hp').2 e
    Sigma.ext this.1 (heq_of_eq this.2)
  surj a h := by
    obtain ⟨d, hd, c, hc, e⟩ := herm_surj hϖ h
    exact ⟨⟨d, c⟩, by simpa using ⟨hd, hc⟩, e⟩

end AutomorphicGLn.Family.Hermite
