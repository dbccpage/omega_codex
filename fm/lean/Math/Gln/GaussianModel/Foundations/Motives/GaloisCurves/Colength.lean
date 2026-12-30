import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularDivisors

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {J J' : ι → L.Place → ℝ} {X Y : L.Sub ι} {S : Set Site}

abbrev coord (i : ι) : Mat ι Unit := .pull fun _ => i

theorem le_box {L : Lin} {G : L.Sub ι} {I : ι → L.Sub Unit} : G ≤ box I ↔ ∀ i, G.map (coord i) ≤ I i := by
  simp only [map_le_iff]
  exact ⟨fun h i x m => by simpa using mem_box.1 (h m) i, fun h x m => mem_box.2 fun i => by simpa using h i m⟩

def twistColengthLeak (J : ι → L.Place → ℝ) (G : L.Sheaf ι) : ℝ := ∑ᶠ i, lenMod (J i) (G.map (coord i))

def total (J : ι → L.Place → ℝ) : ℝ := ∑ᶠ i, |∫ v, J i v|

def colength (J : ι → L.Place → ℝ) (X : L.Sub ι) : ℝ := ⨅ G : L.Sheaf ι, height G - ht (sat G) + twistColengthLeak J G + total J * exc X (sat G)

theorem twistColengthLeak_nonneg (J) (G : L.Sheaf ι) : 0 ≤ twistColengthLeak J G := finsum_nonneg (by simp)

omit [Finite ι] in
theorem total_nonneg (J : ι → L.Place → ℝ) : 0 ≤ total J := finsum_nonneg (by simp)

theorem twistColengthLeak_le_finsum (r : ∀ i, Integrable (J i)) {G : L.Sheaf ι} {I} (h : G ≤ box I) : twistColengthLeak J G ≤ ∑ᶠ i, lenMod (J i) (I i) := by
  have := Fintype.ofFinite ι
  simp only [twistColengthLeak, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => lenMod_mono (r i) (le_box.1 h i)

theorem colength_le (J) (X : L.Sub ι) (G) : colength J X ≤ height G - ht (sat G) + twistColengthLeak J G + total J * exc X (sat G) :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun G => by
    linarith [ht_sat_le G, twistColengthLeak_nonneg J G, mul_nonneg (total_nonneg J) (exc_nonneg X (sat G))]⟩ G

theorem colength_sub_le (J) (X Y : L.Sub ι) : colength J X - total J * exc X Y ≤ colength J Y := le_ciInf fun G => by
  linarith [colength_le J X G, mul_le_mul_of_nonneg_left (excess_triangle₄ X Y (sat G)) (total_nonneg J)]

@[fun_prop] theorem continuous_colength (J : ι → L.Place → ℝ) : Continuous (colength J) :=
  (LipschitzWith.of_le_add_mul' (total J) fun X Y => by
    linarith [colength_sub_le J X Y, mul_le_mul_of_nonneg_left (excess_le_dist₂ X Y) (total_nonneg J)]).continuous

theorem colength_congr (h : ∀ i, J i =ᵐ[volume] J' i) : colength J = colength J' := by
  ext; simp only [colength, twistColengthLeak, total, lenMod_congr (h _), integral_congr_ae (h _)]

@[simp] theorem twistColengthLeak_move (J g) (G : L.Sheaf ι) : twistColengthLeak J (move g G) = twistColengthLeak J G := by simp only [twistColengthLeak, ← Hom.map_map, lenMod_move]

theorem colength_perm (J g) (X : L.Sub ι) : colength J (perm g X) = colength J X :=
  have h g (X : L.Sub ι) : colength J (perm g X) ≤ colength J X := le_ciInf fun G => by
    simpa [Invariant.ht_perm] using colength_le J (perm g X) (move g G)
  (h g X).antisymm (by simpa using h g⁻¹ (perm g X))

theorem height_inf_box_le [Fintype ι] (r : ∀ i, Regular (J i)) (G : L.Sheaf ι) (I : ι → L.Sheaf Unit) :
    height (G ⊓ box I) ≤ height G + twistColengthLeak J G + ∑ i, waste (J i) (I i) := by
  have (s : Finset ι) : height (G ⊓ s.inf fun i => (I i).comap (coord i)) ≤ height G + ∑ i ∈ s, (lenMod (J i) (G.map (coord i)) + waste (J i) (I i)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.inf_cons, Finset.sum_cons, inf_left_comm, inf_comm, waste]
      set H := G ⊓ s.inf fun i => (I i).comap (coord i)
      have j := (r i).integrable
      linarith [height_fibre (coord i) H (I i), ht_add_le_height j (H.map (coord i) ⊔ I i), lenMod_sup_le j (H.map (coord i)) (I i),
        lenMod_mono j (map_mono (coord i) (inf_le_left : H ≤ G)), Degrees.ht_nonneg (isBundle_sat (H.map (coord i) ⊔ I i)),
        mul_le_mul_of_nonneg_right (rk_mono (sat.mono (le_sup_right : _ ≤ H.map (coord i) ⊔ I i))) (integral_nonneg_of_ae (r i).nonneg)]
  convert this .univ using 1
  · congr 2; ext; simp
  · rw [twistColengthLeak, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_assoc]

theorem tendsto_lenMod_sum {I : ι → ℕ → L.Sheaf Unit} (t : ∀ i, TendsTo (I i) (J i)) : Tendsto (fun n => ∑ᶠ i, lenMod (J i) (I i n)) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  simpa [finsum_eq_sum_of_fintype] using tendsto_finsetSum .univ fun i _ => (t i).lenMod

theorem eventually_le_height {G : ℕ → L.Sheaf ι} (s : Tendsto (fun n => sat (G n)) atTop (𝓝 X)) (l : Tendsto (fun n => twistColengthLeak J (G n)) atTop (𝓝 0))
    {ε : ℝ} (e : 0 < ε) : ∀ᶠ n in atTop, ht X + colength J X ≤ height (G n) + ε := by
  by_contra! h
  have t := (l.add ((((continuous_excess₃ continuous_const continuous_id (f := fun _ => X)).tendsto X).comp s).const_mul (total J))).const_add (ht X - ε)
  have := (bdl_and_height_le_of_tendsto s t (h.mono fun n h => ⟨isBundle_sat _, by dsimp; linarith [colength_le J X (G n)]⟩)).2
  simp at this; linarith

structure Approx (J : ι → L.Place → ℝ) (S : Set Site) where
  Q : ℕ → L.Sheaf Unit
  I : ι → ℕ → L.Sheaf Unit
  base : TendsTo Q 0
  tends (i) : TendsTo (I i) (J i)
  sat_eq (i n) : sat (I i n) = sat (Q n)
  countable : S.Countable
  lies_Q (n) : Lies S (Q n)
  lies (i n) : Lies S (I i n)

theorem exists_approx (r : ∀ i, Regular (J i)) (c : S.Countable) : ∃ T, Disjoint T S ∧ Nonempty (Approx J T) := by
  have := Fintype.ofFinite ι
  choose I t l using fun i => (r i).exists_off c
  choose T sub c l using fun i n => Lies.exists_countable (l i n)
  replace l i n : Lies (⋃ i, ⋃ n, T i n) (I i n) := Lies.mono (l i n) (Set.subset_iUnion₂ (s := T) i n)
  have base (s : Finset ι) : TendsTo (fun n => s.inf fun i => sheaf (sat (I i n))) (0 : L.Place → ℝ) := by
    induction s using Finset.cons_induction with
    | empty => exact tendsTo_top
    | cons i s _ ih => simpa using (tendsTo_sheaf_sat (t i)).inf ih
  have q n : Lies (⋃ i, ⋃ n, T i n) (Finset.univ.inf fun i => sheaf (sat (I i n))) := Class.finsetInf _ fun i _ => lies_sheaf (Lies.on_sat (l i n))
  exact ⟨_, Set.subset_compl_iff_disjoint_right.1 (Set.iUnion₂_subset sub), ⟨_, _, base .univ,
    fun i => ((base .univ).inf (t i)).congr ((t i).nonneg.mono fun _ => max_eq_right),
    fun i n => by simpa using Finset.inf_le (f := fun i => sat (I i n)) (Finset.mem_univ i), by simp [c], q, fun i n => Class.inf _ (q n) (l i n)⟩⟩

namespace Approx
variable (A : Approx J S)

def comp (e : κ → ι) : Approx (J ∘ e) S := { A with I := A.I ∘ e, tends _ := A.tends _, sat_eq _ := A.sat_eq _, lies _ := A.lies _ }

def cut (X : L.Sub ι) (n : ℕ) : L.Sheaf ι := sheaf X ⊓ box (A.I · n)

theorem sat_cut (b : Bdl X) (n) : sat (A.cut X n) = X ⊓ (sat (A.Q n)).pow ι := by simp [cut, b, A.sat_eq]

theorem lies_box (n) : Lies S (box (A.I · n)) := Class.inter _ fun i => Class.comap _ (A.lies i n)

theorem tendsto_sat (b : Bdl X) : Tendsto (fun n => sat (A.cut X n)) atTop (𝓝 X) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) (by simpa using (A.base.rk.const_sub 1).const_mul (Nat.card ι : ℝ)))
  simpa [A.sat_cut b, dist_of_le le_top, mul_sub] using dist_inf_inf X ((sat (A.Q n)).pow ι) X ⊤

theorem tendsto_rk (b : Bdl X) : Tendsto (fun n => rk (sat (A.cut X n))) atTop (𝓝 (rk X)) := (continuous_rk.tendsto X).comp (A.tendsto_sat b)

theorem tendsto_twistColengthLeak_zero {G : ℕ → L.Sheaf ι} (h : ∀ n, G n ≤ box (A.I · n)) : Tendsto (fun n => twistColengthLeak J (G n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => twistColengthLeak_nonneg ..) (fun n => twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (h n)) (tendsto_lenMod_sum A.tends)

theorem height_cut_le [Fintype ι] (b : Bdl X) (o : On Sᶜ X) {G : L.Sheaf ι} (g : On Sᶜ (sat G)) (n) : height (A.cut X n) ≤
    height G - ht (sat G) + ht (X ⊓ sat G) + twistColengthLeak J G + ∑ i, waste (J i) (A.I i n) +
      (height (A.Q n) + ∑ i, height (A.I i n)) * exc X (sat G) + rk (sat (A.Q n)) * (ht X - ht (X ⊓ sat G)) := by
  let U := A.Q n ⊓ Finset.univ.inf (A.I · n)
  have u : Lies S U := Class.inf _ (A.lies_Q n) (Class.finsetInf _ fun i _ => A.lies i n)
  have su : sat U = sat (A.Q n) := by simp [U, A.sat_eq]
  have hu : height U ≤ _ := (height_inf_le ..).trans (add_le_add le_rfl (height_finsetInf_le ..))
  have le : U.pow ι ≤ box (A.I · n) := box_mono fun i => inf_le_of_right_le (Finset.inf_le (Finset.mem_univ i))
  clear_value U
  have y := Bdl.inf b (isBundle_sat G)
  have h {X : L.Sub ι} (b : Bdl X) (o : On Sᶜ X) : height (sheaf X ⊓ U.pow ι) = rk X * height U + rk (sat (A.Q n)) * ht X := by
    have a : Sheaf.Apart U (sheaf X) := ⟨S, u, lies_sheaf o⟩
    simp [← smul_sheaf a, height_smul a, b, su]
  have h₁ := height_anti (F := sheaf X ⊓ G ⊓ box (A.I · n) ⊔ sheaf X ⊓ U.pow ι) (G := A.cut X n)
    (sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ le)) (by rw [Hom.map_sup, A.sat_cut b]; exact le_sup_of_le_right (by simp [b, su]))
  have h₂ := height_anti (F := sheaf X ⊓ G ⊓ box (A.I · n) ⊓ (sheaf X ⊓ U.pow ι)) (G := sheaf (X ⊓ sat G) ⊓ U.pow ι)
    (inf_le_inf (inf_le_of_left_le ((le_sheaf_iff y).2 (by simp [b]))) inf_le_right)
    (by simp only [Hom.map_inf, sat_sheaf b, sat_sheaf y, Hom.map_box, A.sat_eq, box_const, Lax.map_pow, su]; order)
  have h₃ := len_inf_right (F := sheaf (sat G)) (G := G) (by simp) (sheaf X)
  rw [len_of_ge (inf_le_inf_right _ (le_sheaf_sat G)), len_of_ge (le_sheaf_sat G), inf_comm, inf_comm _ (sheaf X), ← sheaf_inf b (isBundle_sat G),
    height_sheaf y, height_sheaf (isBundle_sat G)] at h₃
  have h₄ : twistColengthLeak J (sheaf X ⊓ G) ≤ twistColengthLeak J G := twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (le_box.2 fun i => map_mono _ inf_le_right)
  have h₅ := mul_le_mul_of_nonneg_right hu (exc_nonneg X (sat G))
  rw [excess_eq_rank_sub_rank_inf₂] at h₅ ⊢
  linarith [height_sup_add_inf (sheaf X ⊓ G ⊓ box (A.I · n)) (sheaf X ⊓ U.pow ι), h b o, h y (Class.inf _ o g),
    height_inf_box_le (fun i => ⟨_, A.tends i⟩) (sheaf X ⊓ G) (A.I · n)]

theorem tendsto_height (b : Bdl X) (o : On Sᶜ X) : Tendsto (fun n => height (A.cut X n)) atTop (𝓝 (ht X + colength J X)) := by
  have := Fintype.ofFinite ι
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · filter_upwards [eventually_le_height (A.tendsto_sat b) (A.tendsto_twistColengthLeak_zero fun _ => inf_le_right) (half_pos (sub_pos.2 l))] with n h
    linarith
  obtain ⟨G, h⟩ := exists_lt_of_ciInf_lt (lt_sub_iff_add_lt'.2 l)
  obtain ⟨T, c, t⟩ := exists_on (sat G)
  obtain ⟨g, e, d⟩ := Lies.exists_move (lies_sheaf o) A.countable disjoint_compl_left c
  replace e : exc X (perm g (sat G)) = exc X (sat G) := by
    rw [← (perm g).excess_hom_eq X (sat G), show perm g X = X by simpa [b] using congrArg (sat ·) e]
  let H := move g G
  refine (Tendsto.eventually_lt_const ?_ ((((tendsto_finsetSum .univ fun i _ => (A.tends i).waste).const_add _).add
    ((A.base.height.add (tendsto_finsetSum .univ fun i _ => (A.tends i).height)).mul_const _)).add (A.base.rk.mul_const _))).mono
    fun n => (A.height_cut_le b o (G := H) (by rw [sat_move]; exact On.compl (On.image t g) d) n).trans_lt
  simp only [total, finsum_eq_sum_of_fintype, abs_of_nonneg (A.tends _).integral_nonneg] at h
  simp [H, e, Invariant.ht_perm]; linarith

end Approx
end GaussianFoundations.Motives.GaloisCurveConstruction
