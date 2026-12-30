import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.DivisorBounds
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Determinant

noncomputable section

open MeasureTheory Finset

namespace FontaineMazurTheory.Zeros

open Cover TestAlgebra

variable {K : Type} [Group K] [SheetGroup K] {ι : Type} [DecidableEq ι] (Q : Form K) (M : ι → ι → TestAlgebra K)

def fixedFactor (s : Finset ι) (e : ι → ℝ) (l : ι) : ℝ := e l - ∑ i ∈ s, deg (M i l).fn

def baseDegree (w : ι → ℝ) (s : Finset ι) (a : ι → TestAlgebra K) : ℝ :=
  -((∑ j ∈ s, wt (a j).fn) * traceDet (halfTrace Q) M w s) - halfTrace Q (border M (traceDet (halfTrace Q) M w) s a (star a))

variable {Q M} {s : Finset ι} {j : ι} {w : ι → ℝ}

theorem fixedFactor_erase (h : j ∈ s) (e : ι → ℝ) : fixedFactor M (s.erase j) (fun l => e l - deg (M j l).fn) = fixedFactor M s e := by
  ext l; simp [fixedFactor, h]

theorem baseDegree_fibre (a m : ι → TestAlgebra K) (x : Pt K) : baseDegree Q M w s (a + fun l => moveLeft x (m l)) =
    baseDegree Q M w s a + baseDegree Q M w s m * x.freq - halfTrace Q (moveRight x
      (star (border M (traceDet (halfTrace Q) M w) s m (star a)) + border M (traceDet (halfTrace Q) M w) s a (star m))) := by
  have e : star (fun l => moveLeft x (m l)) = fun l => moveRight x (star m l) := funext fun l => star_moveLeft ..
  simp only [baseDegree, star_add, e, border_add_left, border_add_right, border_map_left _ (moveLeft_mul x),
    border_map_right _ (moveRight_mul x), map_add, Pi.add_apply, fn_add, (isTest _).wt_add (isTest _)]
  have comm : ∀ b : TestAlgebra K, moveRight x (moveLeft x b) = moveLeft x (moveRight x b) := fun b => fn_injective (right_left ..)
  simp only [comm, halfTrace_moveLeft_moveRight, fn_moveLeft, wt_left, sum_add_distrib, ← mul_sum]
  rw [halfTrace_moveLeft]
  ring

variable (loop : ∀ j, M j j = 0) (symm : ∀ i j, M j i = star (M i j))
include loop

theorem exists_nearlyNull_border {W : Set (ι → ℝ)} (hW : IsCompact W) (s : Finset ι) (R : ι → ℝ) :
    ∃ C, ∀ w ∈ W, ∀ η (a b : ι → TestAlgebra K), (∀ j, NearlyNull Q η (a j).fn) → (∀ j, (b j).total ≤ R j) →
      NearlyNull Q (C * η) (border M (traceDet (halfTrace Q) M w) s a b).fn := by
  induction s using eraseInduction generalizing R with | _ s ih => ?_
  choose! C hC using fun i hi => ih i hi fun l => (M l i).total
  choose B hB using fun s => hW.exists_bound_of_continuousOn (continuous_traceDet (halfTrace_comm Q) loop s).continuousOn
  refine ⟨∑ i ∈ s, R i * (B (s.erase i) + C i), fun w hw η a b ha hb => ?_⟩
  rw [border_eq_right, sum_mul]
  exact .sum fun i hi => ((((ha i).smul (hB _ w hw)).sub (hC i hi w hw η a _ ha fun _ => le_rfl)).mul_right (hb i)).weaken
    (le_of_eq (by ring))

include symm

theorem traceDet_fixedFactor (h : j ∈ s) (e : ι → ℝ) : traceDet (halfTrace Q) M (fixedFactor M s e) s =
    baseDegree Q M (fixedFactor M s e) (s.erase j) (M j) + e j * traceDet (halfTrace Q) M (fixedFactor M s e) (s.erase j) := by
  have : fixedFactor M s e j = e j - ∑ i ∈ s.erase j, wt (M j i).fn := by
    rw [fixedFactor, sum_erase _ (by simp [loop])]
    congr! 2 with i; rw [symm j i, fn_star, deg_reflect]
  rw [traceDet_eq (halfTrace_comm Q) loop h, expansion, baseDegree, this, show (M · j) = star (M j) from funext (symm j)]
  ring

theorem baseDegree_raise (h : j ∈ s) (a : ι → TestAlgebra K) (ψ : TestAlgebra K) {c : ℝ}
    (hw : traceDet (halfTrace Q) M w s =
      baseDegree Q M w (s.erase j) (M j) + (c - deg (a j).fn) * traceDet (halfTrace Q) M w (s.erase j)) :
    baseDegree Q M w s a - baseDegree Q M (w - Pi.single j (deg ψ.fn)) s (a + Pi.single j ψ) = ∫ x, ψ.fn x *
      (baseDegree Q M w (s.erase j) (a + fun l => moveLeft x (M j l)) +
        (c * x.freq - Q (a j).fn x - Q ψ.fn x / 2) * traceDet (halfTrace Q) M w (s.erase j)) := by
  have comm := halfTrace_comm Q
  let Z := traceDet (halfTrace Q) M w
  have := integral_test_affine ψ.isTest (continuous_halfTrace_moveRight (Z (s.erase j) • (a j + a j + ψ) -
      (star (border M Z (s.erase j) (M j) (star a)) + border M Z (s.erase j) a (star (M j)))) Q)
    (baseDegree Q M w (s.erase j) a - (wt (a j).fn + wt ψ.fn / 2) * Z (s.erase j)) (Z s - deg ψ.fn / 2 * Z (s.erase j))
  rw [integral_halfTrace_moveRight] at this
  convert this.symm using 1
  · have e₁ : ∀ b c, border M Z (s.erase j) (Pi.single j c) b = 0 := fun b c => by
      rw [border_eq]; exact sum_eq_zero fun i hi => by simp [ne_of_mem_erase hi]
    have e₂ : ∀ b c, border M Z (s.erase j) b (Pi.single j c) = 0 := fun b c => by
      rw [border_eq_right]; exact sum_eq_zero fun i hi => by simp [ne_of_mem_erase hi]
    have e₃ : ∑ l ∈ s, wt ((Pi.single j ψ : ι → TestAlgebra K) l).fn = wt ψ.fn := by
      rw [sum_eq_single_of_mem j h fun i _ ne => by simp [ne], Pi.single_eq_same]
    rw [baseDegree, baseDegree, baseDegree, border_sub_single comm loop h, traceDet_sub_single comm loop h]
    simp only [star_add, ← Pi.single_star, border_add_left, border_add_right, border_single_left h, Pi.add_apply, fn_add,
      (isTest _).wt_add (isTest _), sum_add_distrib, e₃, sum_erase_eq_sub h]
    simp only [Z] at e₁ e₂ ⊢
    simp only [border_single_right h, show (M · j) = star (M j) from funext (symm j), e₁, e₂, Pi.single_eq_same, Pi.star_apply,
      mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_sub, map_smul, smul_eq_mul, ← star_mul,
      halfTrace_star, halfTrace_mul_star ψ (a j), add_zero, sub_zero, smul_add]
    ring
  · congr! 3 with x
    have smul : ∀ (r : ℝ) (b : TestAlgebra K), moveRight x (r • b) = r • moveRight x b := fun _ _ => fn_injective (right_smul ..)
    simp only [baseDegree_fibre, pairing_fn, Z, hw, map_add, map_sub, smul, map_smul, smul_eq_mul]
    ring

variable (Q) in
theorem exists_euler : ∃ χ : Euler Q fun i j => (M i j).fn, ∀ s e, χ.rank s e = traceDet (halfTrace Q) M (fixedFactor M s e) s := by
  have comm := halfTrace_comm Q
  have lift : ∀ {D : ι → Pt K → ℝ}, (∀ l, IsTest (D l)) → ∃ a : ι → TestAlgebra K, D = fun l => (a l).fn :=
    fun h => ⟨fun l => mk _ (h l), rfl⟩
  have fibre : ∀ (a m : TestAlgebra K) x, of (a.fn + left x m.fn) = a + moveLeft x m ∧
      deg (a.fn + left x m.fn) = deg a.fn + deg m.fn :=
    fun a m x => ⟨of_fn (a + moveLeft x m), by rw [a.isTest.deg_add (m.isTest.left x), deg_left]⟩
  refine ⟨{
    rank := fun s e => traceDet (halfTrace Q) M (fixedFactor M s e) s
    degree := fun s e D => baseDegree Q M (fixedFactor M s fun l => e l - deg (D l)) s fun l => of (D l)
    rank_empty := by simp
    rank_congr := fun h => traceDet_congr comm loop fun j hj => by simp [fixedFactor, h j hj]
    degree_congr := fun {s e e' D D'} h => ?_
    degree_zero := fun s e => by simp [baseDegree, border_eq s, show of (0 : Pt K → ℝ) = 0 from of_fn 0]
    rank_eq := fun h e => by simp only [fixedFactor_erase h, of_fn, traceDet_fixedFactor loop symm h]
    continuous := fun s e j D hD => ?_
    degree_sub := fun {s j} h e D Ψ hD hΨ => ?_
    le_degree := fun s e A B ε pos => ?_ }, fun _ _ => rfl⟩
  · have hZ : ∀ t ⊆ s, traceDet (halfTrace Q) M (fixedFactor M s fun l => e l - deg (D l)) t =
        traceDet (halfTrace Q) M (fixedFactor M s fun l => e' l - deg (D' l)) t :=
      fun t ht => traceDet_congr comm loop fun j hj => by simp [fixedFactor, h j (ht hj)]
    rw [baseDegree, baseDegree, hZ s subset_rfl, sum_congr rfl fun j hj => by rw [(h j hj).2]]
    congr 2
    exact border_congr hZ (fun j hj => by simp [h j hj]) fun j hj => by simp [h j hj]
  · obtain ⟨a, rfl⟩ := lift hD
    simp only [fibre]
    exact .congr (by fun_prop) fun x => (baseDegree_fibre a (M j) x).symm
  · obtain ⟨a, rfl⟩ := lift hD
    obtain ⟨ψ, rfl⟩ : ∃ ψ : TestAlgebra K, ψ.fn = Ψ := ⟨mk _ hΨ, rfl⟩
    simp only [fibre, ← sub_sub, of_fn, fixedFactor_erase h fun l => e l - deg (a l).fn]
    refine Eq.trans ?_ (baseDegree_raise loop symm h a ψ (traceDet_fixedFactor loop symm h fun l => e l - deg (a l).fn))
    congr 2 <;> funext l <;> rcases eq_or_ne l j with rfl | ne
    · simp [fixedFactor, (a l).isTest.deg_add hΨ]; ring
    · simp [fixedFactor, ne]
    · simpa using of_fn (a l + ψ)
    · simp [ne]
  · obtain ⟨C, hC⟩ := exists_nearlyNull_border (Q := Q) loop
      (isCompact_Icc (a := fixedFactor M s fun l => e l - A) (b := fixedFactor M s e)) s fun _ => A + B
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos C
    refine ⟨η, hη, fun D hD => ?_⟩
    obtain ⟨a, rfl⟩ := lift fun j => (hD j).1.1.1
    simp only [of_fn, baseDegree]
    refine sub_le_sub_left ((le_abs_self _).trans ((hC _ ⟨fun l => ?_, fun l => ?_⟩ η a _ (fun j => (hD j).2)
      fun j => ?_).abs_halfTrace_le.trans small.le)) _
    · simp only [fixedFactor]; linarith [(hD l).1.deg_le]
    · simp only [fixedFactor]; linarith [deg_nonneg (hD l).1.nonneg]
    · rw [Pi.star_apply, total_star, total_of_nonneg (hD j).1.nonneg]
      exact add_le_add (hD j).1.deg_le (hD j).1.wt_le

end FontaineMazurTheory.Zeros
