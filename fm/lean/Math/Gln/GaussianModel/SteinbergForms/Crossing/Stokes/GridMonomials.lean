import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.NearbyLattices
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Annulus
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology FilledFibreForms Finset
open SteinbergRankThree (Bop)
open Divisor (hodge deg Primitive)
open scoped NNReal

theorem exists_grid (n : ℕ) [NeZero n] (k : ℕ) : ∃ s : Finset (Fin n → ℕ), #s = k ^ (n - 1) ∧ ∀ e ∈ s, ∑ i, e i = n * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  refine ⟨(Fintype.piFinset fun _ : Fin m => range k).image fun g => Fin.cons ((m + 1) * k - ∑ i, g i) g,
    (card_image_of_injective _ fun _ _ e => (Fin.cons_inj.1 e).2).trans (by simp), forall_mem_image.2 fun g h => ?_⟩
  have : ∑ i, g i ≤ m * k := (sum_le_card_nsmul _ _ k fun i _ => (mem_range.1 (Fintype.mem_piFinset.1 h i)).le).trans (by simp)
  rw [Fin.sum_cons, add_one_mul]; omega

variable [SteinbergRankThree.Datum] {n : ℕ} {D D' E B : Divisor n}

theorem Divisor.Primitive.plus (h : D.Primitive) (k : E.Primitive) : (D + E).Primitive := fun l m => by classical exact (mem_union.1 (Finsupp.support_add m)).elim (h l) (k l)

theorem Divisor.Primitive.total {ι : Type} [Fintype ι] {D : ι → Divisor n} (h : ∀ i, (D i).Primitive) : (∑ i, D i).Primitive :=
  sum_induction _ _ (fun _ _ => .plus) (by simp [Primitive]) fun i _ => h i

theorem Divisor.primitive_axis (k) (i : Fin n) (r : ℝ) : Primitive (.single (.coord k i) r) := fun l m => by
  simp [mem_singleton.1 (Finsupp.support_single_subset m), Wall.coord, Pi.norm_single]

variable [n.AtLeastTwo]

theorem Divisor.primitive_standard (w) : (std n w).Primitive := std_apply (n := n) w ▸ .total fun _ => primitive_axis _ _ _

namespace Annulus
variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {S : Set Site}

variable (𝒜) in
def germ (i : Fin 2) : 𝒜.B →+* (Y i).Germ :=
  .mk' ⟨⟨(𝒜.res i ·), Germ.coe_eq.2 (𝒜.res_one i)⟩, fun _ _ => Germ.coe_eq.2 (𝒜.res_mul ..)⟩ fun _ _ => Germ.coe_eq.2 (𝒜.res_add ..)

theorem Rich.exists_grid (h : 𝒜.Rich) (s : S.Countable) (le : ∀ i, (Y i).sites ⊆ S) (L : ℝ≥0) (k : ℕ) : letI E := (k : ℝ) • Divisor.std n fun _ => L * n
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → 𝒜.B), Fintype.card ι = k ^ (2 * (n - 1)) ∧ (∀ e, u e ∈ 𝒜.sec E) ∧ ∀ i, ∃ w : ι → _,
      (∀ e, (Y i).Integral E (w e) ∧ Off S (w e) ∧ 𝒜.res i (u e) =ᶠ[(Y i).large] w e) ∧ ∀ D F, D + E = F → (∀ j, deg D j ≤ L) → ∀ s : Finset ι, ∀ e ∉ s,
        (Y i).frame D ⊓ ((Y i).act D F (w e)).preimage (s.sup fun e => ((Y i).act D F (w e)).image ((Y i).frame D)) = ⊥ := by
  obtain ⟨X, card, sum⟩ := Filling.exists_grid n k
  set E := (k : ℝ) • Divisor.std n fun _ => L * n
  let e (g : Fin 2 → X) (j i) : ℝ≥0 := L * (g j).1 i
  have dg (e : Fin 2 → Fin n → ℝ≥0) (j) : deg (.mono Wall.coord e) j = ∑ i, (e j i : ℝ) := by fin_cases j <;> simp [Divisor.mono, Wall.coord]
  have prim (g) : (E - .mono Wall.coord (e g)).Primitive := .diff (by simpa only [map_smul] using Divisor.primitive_standard (n := n) ((k : ℝ) • fun _ => (L * n : ℝ)))
    (.total fun _ => .total fun _ => Divisor.primitive_axis _ _ _)
  have axial (g) : E - .mono Wall.coord (e g) ∈ Finsupp.supported ℝ ℝ {l | ∃ k i, Wall.coord k i = l} :=
    sub_mem (Submodule.smul_mem _ _ (by rw [Divisor.std_apply]; exact sum_mem fun k _ => Finsupp.single_mem_supported _ _ ⟨k, 0, rfl⟩))
      (sum_mem fun k _ => sum_mem fun i _ => Finsupp.single_mem_supported _ _ ⟨k, i, rfl⟩)
  choose u mu v mv inv ou using fun g => h.unit s (axial g) (by ext j; simp [dg, E, e, ← mul_sum, ← Nat.cast_sum, sum _ (g j).2]; ring)
  have low (g) : E - .mono Wall.coord (e g) ≤ E := sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by simp)
  refine ⟨Fin 2 → X, inferInstance, u, by simp [card, pow_mul'], fun g => 𝒜.sec_mono (low g) (mu g), fun i => ?_⟩
  choose w iw ow ew using (ou · i)
  refine ⟨w, fun g => ⟨⟨(Y i).forms_mono (low g) (iw g).mem, (𝒜.res_mem i (map_smul (Divisor.std n) .. ▸ Divisor.primitive_standard _ :
    Primitive ((k : ℝ) • Divisor.std n fun _ => L * n)) (𝒜.sec_mono (low g) (mu g))).2.mp ((Germ.coe_eq.1 (ew g)).mono fun _ e l => e ▸ l)⟩, ow g, Germ.coe_eq.1 (ew g).symm⟩, ?_⟩
  rintro D _ rfl l t g' m
  refine Fibre.preimage_sup_eq_bot (e := e) (v := 𝒜.res i (v g')) (fun g r p => ?_)
    (fun g => .of_mem (iw g).mem ((ow g).mono (le i))) (.of_mem (𝒜.res_mem i (by simpa only [Primitive, Finsupp.support_neg] using prim g') (mv g')).mem (𝒜.off_res i _))
    (Germ.coe_eq.1 (by rw [Germ.coe_mul, ew]; exact map_mul_eq_one (𝒜.germ i) (inv g')))
  · obtain ⟨j, ne⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem r m)
    have : n * k + 1 ≤ ∑ i, max ((g j).1 i) ((g' j).1 i) := by
      by_contra! lt
      have k (x : X) (l : ∀ i, x.1 i ≤ max ((g j).1 i) ((g' j).1 i)) :=
        (sum_eq_sum_iff_of_le (s := univ) fun i _ => l i).1 ((sum_le_sum fun i _ => l i).antisymm (by rw [sum _ x.2]; omega))
      exact ne (Subtype.ext (funext fun i => (k _ (fun _ => le_sup_left) i (mem_univ i)).trans (k _ (fun _ => le_sup_right) i (mem_univ i)).symm))
    have p := p j
    replace := (Nat.cast_le (α := ℝ)).2 this
    simp [dg, E, e, ← mul_max_of_nonneg _ _ L.coe_nonneg, ← mul_sum] at p this
    nlinarith [l j, L.coe_nonneg]

omit [n.AtLeastTwo] in
theorem tendsto_volume_div (D E : Divisor n) : Tendsto (fun k : ℕ => ((k : ℝ) ^ (2 * (n - 1)))⁻¹ * (D + (k : ℝ) • E).volume) atTop (𝓝 E.volume) := by
  refine (((Divisor.continuous_volume D E).tendsto' 0 _ (by simp)).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).congr' ((eventually_gt_atTop 0).mono fun k p => ?_)
  dsimp only [Function.comp]
  rw [← inv_pow, ← Divisor.volume_smul (by positivity), smul_add, inv_smul_smul₀ (by positivity)]

omit [SteinbergRankThree.Datum] in
theorem dist_preimage_le {L : Lin} [Ranked L] (f : L.Map Unit Unit) (X V) : dist (f.preimage X) (f.preimage V) ≤ dist X V := by
  simp only [dist_eq_excess_add_excess, ← excess_image_eq₃]; gcongr <;> exact Lin.Map.image_le_iff.2 le_rfl

end Annulus
end SteinbergForms.Filling
