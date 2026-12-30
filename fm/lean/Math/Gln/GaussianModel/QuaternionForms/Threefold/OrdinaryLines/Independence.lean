import Gln.GaussianModel.QuaternionForms.Walls.Main

noncomputable section
namespace QuaternionForms.Threefold
open GaussianFoundations.Laurent Walls Walls.Elem Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] {Z Z' : Variety B R ι} {i j : ι} {y : Pt B} {n : ι → ℝ≥0} {m m' : ℝ≥0}
  {ψ : ι → Pt R → ℝ≥0∞} {f g : Pt R → ℝ≥0∞}

structure Exchange (Z Z' : Variety B R ι) (i : ι) : Prop where
  alg : Z'.alg = Z.alg
  act : Z'.act = Z.act
  param {j : ι} : j ≠ i → Z'.Param j = Z.Param j
  le : ∃ C : ℝ≥0, ∀ x, Z'.depth i x ≤ C * Z.depth i x
  ge : ∃ C : ℝ≥0, ∀ x, Z.depth i x ≤ C * Z'.depth i x

theorem ae_le_const [y.IsAnchored] (h : ∀ i, Z.Proper y i (n i) (ψ i)) {c d : ℝ≥0} (p : 0 < c) (q : 0 < d) (k : Z.Coord y f)
    (e : ∀ x, ψ i x = min (n i * Z.depth i x) (min (c + f x) d)) : ∀ᵐ x ∂Z.zeros y ψ, n i * Z.depth i x ≤ d ∨ c + f x ≤ d := by
  refine (walls h (i := i) (w := fun (j : Option Bool) x => j.elim (n i * Z.depth i x) fun b => bif b then c + f x else d) none (fun _ _ => rfl) ?_
    fun x _ => by simp [e, iInf_option, iInf_bool_eq]).mono fun x h => ?_
  · rintro (_ | _ | _) o
    exacts [(o rfl).elim, ⟨d, q, _, .zero, by simp⟩, ⟨c, p, f, k, fun _ _ => rfl⟩]
  · simpa [Option.exists] using h (some false) upperSemicontinuousWithinAt_const (by simp)

namespace Exchange
variable (X : Exchange Z Z' i)
include X

theorem symm : Exchange Z' Z i := ⟨X.alg.symm, X.act.symm, fun o => (X.param o).symm, X.ge, X.le⟩
theorem depth_eq (o : j ≠ i) : Z'.depth j = Z.depth j := funext fun x => depth_eq_of_len fun _ _ p => Param.len_eq (X.param o ▸ p) x

theorem exists_le (j) : ∃ C : ℝ≥0, ∀ x, Z'.depth j x ≤ C * Z.depth j x := by
  obtain rfl | o := eq_or_ne j i
  exacts [X.le, ⟨1, by simp [X.depth_eq o]⟩]

theorem subset : Z.space y ⊆ Z'.space y := fun x h => ⟨X.alg ▸ h.1, fun j =>
  let ⟨_, l⟩ := X.symm.exists_le j; (ENNReal.mul_pos_iff.1 ((h.2 j).trans_le (l x))).2⟩

theorem space_eq : Z'.space y = Z.space y := X.symm.subset.antisymm X.subset

theorem coord (h : Z'.Coord y f) : Z.Coord y f := by
  induction h with
  | divisor d => exact .divisor ⟨by simpa only [Variety.Divides, X.act] using d.1, X.space_eq ▸ d.2⟩
  | add _ _ a b => exact a.add b
  | const_mul _ c a => exact a.const_mul c
  | congr _ e a => exact a.congr (e.mono X.subset)

theorem monic (o : j ≠ i) {K a} : Z'.Monic K j m a ↔ Z.Monic K j m a := by simp only [Variety.Monic, X.alg, X.param o]
theorem proper (o : j ≠ i) : Z'.Proper y j m f ↔ Z.Proper y j m f := by simp only [Variety.Proper, X.space_eq, X.depth_eq o]

variable (y) in
def map : Z.space y ≃ₜ Z'.space y := .setCongr X.space_eq.symm

theorem pulls : Pulls (X.map y) (Z.coords y) (Z'.coords y) := ⟨(X.map y).continuous, by rintro _ ⟨_, h, rfl⟩; exact (X.coord h).mem⟩

variable [y.IsAnchored]

section
variable [DecidableEq ι]

theorem common_symm {a : ι → R} {b} (h : ∀ i, ∃ n, Z.Monic {y} i n (a i)) (k : ∀ j, ∃ n, Z'.Monic {y} j n (update a i b j)) :
    ∫⁻ x, x.len b ∂Z.common y a = ∫⁻ x, x.len (a i) ∂Z'.common y (update a i b) := by
  choose _ h using h
  choose _ k using k
  obtain ⟨g, j, p, q, r, s⟩ := Resultant.exists_fresh a b Z.act
  have r' (l) := (r l).symm
  have u := (isCommon_common h).len g p q r s
  have w := (isCommon_common k).len (update g i j) (b := g i • a i)
  simp only [Pt.len_smul, Variety.length, X.act] at u w
  clear h k
  rw [u, w (by grind [Pairwise]) (by grind) (by grind [Pairwise]) (q i)]; refine congrArg (Z.length y.hom) ?_
  simp only [Subset.antisymm_iff, insert_subset_iff, range_subset_iff]
  refine ⟨⟨.inr ⟨i, by simp⟩, fun l => ?_⟩, .inr ⟨i, rfl⟩, fun l => ?_⟩ <;> obtain rfl | o := eq_or_ne l i
  exacts [.inl rfl, .inr ⟨l, by simp [o]⟩, by simp, .inr ⟨l, by simp [o]⟩]

theorem lintegral_le (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z'.Proper y i m f) (q : Z.Proper y i m' g) :
    ∫⁻ x, f x ∂Z.zeros y (update ψ i g) ≤ ∫⁻ x, g x ∂Z'.zeros y (update ψ i f) := by
  rw [lintegral_zeros (proper_update h q) (X.space_eq ▸ p.isPot),
    lintegral_zeros (proper_update (fun j o => (X.proper o).2 (h j o)) p) (X.space_eq.symm ▸ q.isPot)]
  obtain ⟨A⟩ := exists_approx p
  refine iSup₂_le fun a c => iSup_le fun l => ?_
  rw [A.rises.lintegral ((ae_mem_space_common fun j => (l j).1.choose_spec).mono fun _ m => X.subset m) (by fun_prop), ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have l' j : (∃ n, Z'.Monic {y} j n (update a i (A.a k) j)) ∧
      ∀ x ∈ Z'.space y, update c i (A.c k) j * x.len (update a i (A.a k) j) ≤ update ψ i f j x := by
    obtain rfl | o := eq_or_ne j i
    · simpa using ⟨⟨_, A.monic k⟩, fun x m => A.rises.le k m⟩
    · simpa [o, X.monic o, X.space_eq] using l j
  refine le_iSup₂_of_le _ _ (le_iSup_of_le l' ?_)
  have e : (∏ j, c j) * A.c k = (∏ j, update c i (A.c k) j) * c i := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]; ring
  rw [lintegral_const_mul _ (Pt.measurable_len _), X.common_symm (fun j => (l j).1) fun j => (l' j).1, ← mul_assoc, ← ENNReal.coe_mul, e,
    ENNReal.coe_mul, mul_assoc, ← lintegral_const_mul _ (Pt.measurable_len _)]
  exact mul_le_mul' le_rfl (lintegral_mono_ae ((ae_mem_space_common fun j => (l' j).1.choose_spec).mono fun x m => by
    simpa using (l i).2 x (X.symm.subset m)))

theorem reciprocity (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z'.Proper y i m f) (q : Z.Proper y i m' g) :
    ∫⁻ x, g x ∂Z'.zeros y (update ψ i f) = ∫⁻ x, f x ∂Z.zeros y (update ψ i g) :=
  (X.symm.lintegral_le (fun j o => (X.proper o).2 (h j o)) q p).antisymm (X.lintegral_le h p q)

theorem exists_zeros (h : ∀ j, Z'.Proper y j (n j) (ψ j)) {b δ : ℝ≥0} (l : ∀ x ∈ Z'.space y, ψ i x ≤ b) (pos : 0 < δ) : ∃ N > (0 : ℝ≥0),
    (∀ x, δ < Z'.depth i x → 1 + b < N * Z.depth i x) ∧ (Z.zeros y (update ψ i fun x => min (N * Z.depth i x) (1 + ψ i x))).restrict
      {x | δ < Z'.depth i x} = (Z'.zeros y ψ).restrict {x | δ < Z'.depth i x} := by
  obtain ⟨ε, p, small, low⟩ : ∃ ε > (0 : ℝ≥0), ε ≤ δ ∧ ∀ x ∈ Z'.space y, n i * min (Z'.depth i x) ε ≤ ψ i x :=
    let ⟨ε, p, l⟩ := (h i).exists_le
    ⟨min ε δ, lt_min p pos, min_le_right .., fun x m => le_trans (by gcongr; exact min_le_left ..) (l x m)⟩
  obtain ⟨N, q, big⟩ : ∃ N > (0 : ℝ≥0), ∀ x, ε < Z'.depth i x → (1 + max b (n i * ε) : ℝ≥0) < N * Z.depth i x := by
    obtain ⟨C, l⟩ := X.le
    refine ⟨(1 + max b (n i * ε)) / ε * (C + 1), by positivity, fun x m => ?_⟩
    nth_rw 1 [← div_mul_cancel₀ (1 + max b (n i * ε)) p.ne']
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
    exact ENNReal.mul_lt_mul_right (by positivity) ENNReal.coe_ne_top (m.trans_le ((l x).trans (by gcongr; simp)))
  have deep {x} (m : δ < Z'.depth i x) : ε < Z'.depth i x := lt_of_le_of_lt (by simpa) m
  have big' x m : 1 + b < N * Z.depth i x := lt_of_le_of_lt (by push_cast; gcongr; simp) (big x m)
  refine ⟨N, q, fun x m => big' x (deep m), ?_⟩
  have r j (o : j ≠ i) := (X.proper o).1 (h j)
  have np := (h i).pos
  have p₂ : Z'.Proper y i _ _ := isProper_min_const np (mul_pos np p)
  have q₁ : Z.Proper y i _ _ := isProper_min_add q one_pos (X.space_eq ▸ (h i).isPot)
  have q₂ : Z.Proper y i _ _ := isProper_min_add q one_pos (X.space_eq ▸ p₂.isPot)
  have lt {x} (m : δ < Z'.depth i x) : (n i * ε : ℝ≥0) < n i * Z'.depth i x :=
    ENNReal.mul_lt_mul_right (a := n i) (by positivity) (by simp) (deep m)
  have z₁ := Measure.restrict_eq_zero.2 <| measure_eq_zero_iff_ae_notMem (s := {x | δ < Z'.depth i x}).2 <|
    (ae_le_const (i := i) (proper_update (fun j _ => h j) p₂) (c := n i * ε + 1) (by positivity) (mul_pos np p) .zero (by simp)).mono fun x k m =>
      (lt m).not_ge (k.elim (by simp) fun k => by norm_cast at k; simp at k)
  have z₂ := Measure.restrict_eq_zero.2 <| measure_eq_zero_iff_ae_notMem (s := {x | δ < Z'.depth i x}).2 <|
    (ae_le_const (i := i) (proper_update r q₂) (d := 1 + n i * ε) one_pos (by positivity) (X.coord ((Coord.depth i).const_mul (n i)))
      (by simp [add_min])).mono fun x k m => k.elim
        (fun k => (big x (deep m)).not_ge (le_trans (by simp) (k.trans (by gcongr; simp))))
        fun k => (lt m).not_ge ((ENNReal.add_le_add_iff_left (by simp)).1 k)
  suffices e : Z.zeros y (update ψ i fun x => min (N * Z.depth i x) ((1 : ℝ≥0) + ψ i x)) +
      Z'.zeros y (update ψ i fun x => min (n i * Z'.depth i x) (n i * ε : ℝ≥0)) = Z'.zeros y (update ψ i (ψ i)) +
      Z.zeros y (update ψ i fun x => min (N * Z.depth i x) ((1 : ℝ≥0) + min (n i * Z'.depth i x) (n i * ε : ℝ≥0))) by
    have := congrArg (·.restrict {x | δ < Z'.depth i x}) e
    simp only [Measure.restrict_add, z₁, z₂, add_zero, update_eq_self] at this
    exact this
  have a {χ} : ∀ᵐ x ∂Z'.zeros y χ, x ∈ Z.space y := X.space_eq ▸ ae_mem_space
  refine ext_proper i regular_add regular_add (ae_add_measure_iff.2 ⟨ae_mem_space, a⟩) (ae_add_measure_iff.2 ⟨a, ae_mem_space⟩) fun _ u k => ?_
  rw [lintegral_add_measure, lintegral_add_measure, X.reciprocity r p₂ k, X.reciprocity r (h i) k, Variety.reciprocity r k q₁, Variety.reciprocity r k q₂,
    ← lintegral_add_right _ (by fun_prop), ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_congr_ae (ae_mem_space.mono fun x m => ?_)
  replace m := X.subset m
  obtain s | s := le_or_gt (Z'.depth i x) ε
  · have e : ψ i x = min (n i * Z'.depth i x) (n i * ε : ℝ≥0) := by
      rw [ENNReal.coe_mul, ← mul_min]; exact le_antisymm (by simpa [s] using (h i).le m) (low x m)
    simp only [← e]; exact add_comm ..
  · dsimp only
    rw [min_eq_right (le_trans (by simp only [ENNReal.coe_one]; gcongr; exact l x m) (big' x s).le),
      min_eq_right (a := N * Z.depth i x) (le_trans (by push_cast; gcongr; simp) (big x s).le)]
    ring

theorem exists_form {K ε δ} {f : ι → Z'.space y → ℝ} (h : ∀ j, Z'.IsForm y K ε j (f j) (ψ j)) (pos : (0 : ℝ≥0) < δ) : ∃ χ : ι → Pt R → ℝ≥0∞,
    (∀ j, Z.IsForm y (X.map y ⁻¹' (K ∩ {x | δ < Z'.depth i x})) ε j (f j ∘ X.map y) (χ j)) ∧
      (Z.zeros y χ).restrict {x | δ < Z'.depth i x} = (Z'.zeros y ψ).restrict {x | δ < Z'.depth i x} := by
  choose n p using fun j => Product.proper (h j).minimum
  replace h j := Product.isForm_mono (h j) (inter_subset_left (t := {x : Z'.space y | δ < Z'.depth i x})) le_rfl
  obtain ⟨m, b, k, c, u, -, -, t, e⟩ := (h i).minimum
  have l x s : ψ i x ≤ b := (e x s).trans_le (by simp)
  obtain ⟨N, q, big, z⟩ := X.exists_zeros p l pos
  refine ⟨_, fun j => ?_, z⟩
  obtain ⟨⟨m', b', k', c', u', a₁, a₂, t', e'⟩, poly, w, lin, near⟩ := h j
  obtain rfl | o := eq_or_ne j i
  · have v (x : Z.space y) (s : δ < Z'.depth j x) : (min (N * Z.depth j x) (1 + ψ j x)).toReal = 1 + (ψ j x).toReal := by
      have l := l _ (X.subset x.2)
      rw [min_eq_right (le_trans (by gcongr) (big _ s).le), ENNReal.toReal_add (by simp) (ne_top_of_le_ne_top (by simp) l), ENNReal.toReal_one]
    rw [update_self]
    refine ⟨⟨N, 1 + b, k + 1, Fin.cons 1 (1 + c ·), Fin.cons (m * Z'.depth j ·) u, q, by positivity,
      Fin.cases ⟨one_pos, X.coord ((Coord.depth j).const_mul m)⟩ fun a => ⟨by simp, X.coord (t a).2⟩, fun x s => ?_⟩, ?_,
      _, add_mem one_mem_linearOn (X.pulls.linearOn lin), fun x s => ?_⟩
    · refine eq_of_forall_le_iff fun r => ?_
      simp [e x (X.subset s), add_min, ENNReal.add_iInf, Fin.forall_fin_succ, add_assoc]; tauto
    · obtain ⟨r, l, a, b⟩ := Elem.polyhedralOn_add (Product.polyhedralOn_linear one_mem_linearOn) (X.pulls.polyhedralOn poly)
      exact ⟨r, l, a, fun x s => (v x s.2).trans (b x s)⟩
    · rw [v x s.2, Pi.add_apply, Pi.one_apply, add_sub_add_left_eq_sub]; exact near _ s
  · rw [update_of_ne o]
    exact ⟨⟨m', b', k', c', u', a₁, a₂, fun a => (t' a).imp id X.coord, fun x s => X.depth_eq o ▸ e' x (X.subset s)⟩, X.pulls.polyhedralOn poly,
      _, X.pulls.linearOn lin, fun x => near _⟩

end

theorem inter_eq {φ c} (t : Tests (Z'.coords y) φ c) : Z.inter y (φ ∘ X.map y) (c.map (.comap (X.map y))) = Z'.inter y φ c := by
  classical
  refine (Product.eq_of_basic ((Z.isInter y).1.map_proper X.pulls (X.map y).isProperMap) (fun _ _ n => (Z.isInter y).card (by simpa)) ?_ t).trans (one_mul _)
  rintro φ _ - ⟨a, k, K, f, ψ, ε, b, l, h, rfl⟩
  obtain ⟨c, p, deep⟩ := exists_deep k i
  obtain ⟨δ, p, q⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 p
  choose χ form e using fun n => X.exists_form (h n) (ENNReal.coe_pos.1 p)
  rw [one_mul, Multiset.map_map]
  refine tendsto_nhds_unique ((Z.isInter y).zeros (a.comp (X.map y).continuous) (k.comp_homeomorph _) (fun x m => ?_) l form)
    (((Z'.isInter y).zeros a k b l h).congr fun n => ?_)
  · replace m := tsupport_comp_subset_preimage φ (X.map y).continuous m
    exact ⟨X.pulls.tendsto x (inter_mem (b _ m).1 ((tendsto_coord (depth_mem_coords i) (by fun_prop)).eventually_const_lt (q.trans_le (deep _ m)))),
      fun j => X.pulls.smoothAt ((b _ m).2 j)⟩
  obtain ⟨Φ, rfl, z⟩ : ∃ Φ : Pt R → ℝ, (fun x : Z'.space y => Φ x) = φ ∧ ∀ x ∉ {x | δ < Z'.depth i x}, Φ x = 0 :=
    ⟨fun x => if m : x ∈ Z'.space y then φ ⟨x, m⟩ else 0, by simp,
      fun x o => dite_eq_right_iff.2 fun m => image_eq_zero_of_notMem_tsupport fun s => o (q.trans_le (deep _ s))⟩
  refine Eq.trans ?_ (Product.integral_zerosOn _ Φ).symm
  rw [Product.integral_zerosOn, ← setIntegral_eq_integral_of_forall_compl_eq_zero z, ← e, setIntegral_eq_integral_of_forall_compl_eq_zero z]

end Exchange
end QuaternionForms.Threefold
