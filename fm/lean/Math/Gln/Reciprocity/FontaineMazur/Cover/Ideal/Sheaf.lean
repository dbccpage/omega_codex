import Gln.Reciprocity.FontaineMazur.Cover.Ideal.CommonLeftFactor
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Ideal
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}
  {X : Scales ℕ} [X.IsFar] [law.Along X] {d d' a s ε η η' : ℝ} {S S' : (Pt K → ℝ) → G.Sub} {c c' : ℝ → ℝ} {U U' R : G.Sub}

namespace Ideal

theorem isClosed_sections {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} {C : Pt K → ℝ} (h : IsPrecurve V d S)
    (hC : IsDivisor C) (adm : Admissible d C) : IsClosed {U | ∃ f, IsDivisor f ∧ f ≤ C ∧ S f = U} := by
  refine IsSeqClosed.isClosed fun W U mem lim => ?_
  choose f hf le eq using mem
  obtain rfl : (fun n => S (f n)) = W := funext eq
  have dist_eq : ∀ n (g : Lp ℝ 1 (volume : Measure (Pt K))), dist (hf n).2.toL1 g = ∫ x, |f n x - g x| := fun n g =>
    (L1.dist_eq_integral_dist _ _).trans (integral_congr_ae ((hf n).2.coeFn_toL1.mono fun x e => by
      simp only [e, Real.dist_eq]))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (u := fun n => (hf n).2.toL1) <| Metric.cauchySeq_iff.2 fun ε pos =>
    (Metric.cauchySeq_iff.1 lim.cauchySeq (ε / d) (div_pos pos h.pos)).imp fun N hN i hi j hj => by
      refine lt_of_eq_of_lt ?_ ((lt_div_iff₀' h.pos).1 (hN i hi j hj))
      rw [h.dist_of_admissible (hf i) (hf j) (adm.mono (sup_le (le i) (le j))), dist_eq]
      exact integral_congr_ae ((hf j).2.coeFn_toL1.mono fun x e => by simp only [e])
  have div : IsDivisor ((⇑g ⊔ 0) ⊓ C) := .inf ⟨le_sup_right, (L1.integrable_coeFn g).sup (integrable_zero ..)⟩ hC
  refine ⟨_, div, inf_le_right, tendsto_nhds_unique (h.tendsto (.of_forall hf) div ?_) lim⟩
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 hg)
  rw [dist_eq]
  refine integral_mono ((hf n).2.sub div.2).abs ((hf n).2.sub (L1.integrable_coeFn g)).abs fun x => ?_
  have := le n x
  have := (hf n).apply_nonneg x
  simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]
  grind

def IsSheaf (X : Scales ℕ) [X.IsFar] (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → G.Sub) (c : ℝ → ℝ) (U : G.Sub)
    (η : ℝ) : Prop := ∃ Y, X.HasLattice V d S G.tensor c U Y η

namespace IsSheaf

variable (h : IsSheaf X V d S c U η) (h' : IsSheaf X V d S c U' η')
include h

omit [law.Along X] in
theorem jets : HasJets V d S c := let ⟨_, _, h⟩ := h; h.jets

theorem nonneg : 0 ≤ η := let ⟨_, h⟩ := h; h.nonneg

theorem mono (le : η ≤ η') : IsSheaf X V d S c U η' := h.imp fun _ h => h.mono le

theorem of_dist (U' : G.Sub) : IsSheaf X V d S c U' (η + d * dist U U') := h.imp fun _ h => h.of_dist U'

theorem copy (f : ℕ ↪ ℕ) : IsSheaf X V d S c ((onRight G f).sub U) η :=
  let ⟨_, l⟩ := h
  ⟨_, l.map h.jets.curve _ (G.rename f) (fun _ => onRight_left ..) fun Y => by
    rw [onRight_lat, G.unit_lat, G.rename_rename_lat]⟩

include h'

theorem sup : IsSheaf X V d S c (U ⊔ U') (η + η') := let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.sup h'⟩

theorem inf : IsSheaf X V d S c (U ⊓ U') (η + η') := let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.inf h'⟩

end IsSheaf

theorem exists_divisor_of_equal_copies (h : ∀ ε > 0, IsSheaf X V d S c U ε)
    (eq : (onRight G IndexRelabelling.even).sub U = (onRight G IndexRelabelling.odd).sub U) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ G.tensor.left (S f) = U := by
  have jets := (h 1 one_pos).jets
  have curve := jets.curve.tensorLeft G.tensor
  have hd := curve.pos
  refine (isClosed_sections curve.1 (isDivisor_base jets.nonneg jets.integrable)
    (admissible_base jets.integrable jets.lt)).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨κ, hκ, one, small⟩ : ∃ κ > 0, κ ≤ 1 ∧ κ ≤ ε / 4 := ⟨min 1 (ε / 4), by positivity, by simp⟩
  obtain ⟨Y, l⟩ := h (κ * d * κ) (by positivity)
  have ne := relabelling_ne_trans_odd (f := IndexRelabelling.even) (g := IndexRelabelling.odd) fun m n => by simp; omega
  have := l.map (t' := G.tensorOn _ _ ne) curve (onRight G IndexRelabelling.odd) (.refl _) (by simp) (by simp [onRight_lat])
  rw [← eq, ← G.tensorOn_left _ _ ne] at this
  obtain ⟨f, hf, le, near⟩ := this.exists_divisor_tensorOn hκ one
  rw [mul_div_assoc, mul_div_cancel_right₀ _ hκ.ne'] at near
  exact ⟨_, ⟨f, hf, le, rfl⟩, lt_of_mul_lt_mul_left (by nlinarith [jets.lt]) hd.le⟩

theorem exists_divisor_of_class (p : ℝ → G.Sub → Prop) (mono : ∀ ε ε' U, ε ≤ ε' → p ε U → p ε' U)
    (sheaf : ∀ ε U, p ε U → IsSheaf X V d S c U ε) (ne : ∀ ε > 0, ∃ U, p ε U ∧ a ≤ val U)
    (sup : ∀ ε > 0, ∃ δ > 0, ∀ f g U U', p δ U → p δ U' → p ε ((onRight G f).sub U ⊔ (onRight G g).sub U')) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ a ≤ val (G.tensor.left (S f)) ∧
      ∀ ε > 0, G.tensor.left (S f) ∈ closure {W | p ε W} := by
  obtain ⟨U, eq, le, mem⟩ := exists_equal_copies (onRight G IndexRelabelling.even) (onRight G IndexRelabelling.odd) p mono ne
    fun ε pos => (sup ε pos).imp fun _ h => ⟨h.1, h.2 _ _⟩
  have hd : 0 < d := let ⟨_, h, _⟩ := ne 1 one_pos; (sheaf _ _ h).jets.curve.pos
  have : ∀ ε > 0, IsSheaf X V d S c U ε := fun ε pos => by
    obtain ⟨W, hW, near⟩ := Metric.mem_closure_iff.1 (mem _ (half_pos pos)) (ε / 2 / d) (by positivity)
    rw [lt_div_iff₀' hd, dist_comm] at near
    exact ((sheaf _ _ hW).of_dist U).mono (by linarith)
  obtain ⟨f, hf, below, rfl⟩ := exists_divisor_of_equal_copies this eq
  exact ⟨f, hf, below, le, mem⟩

theorem exists_divisor_of_degree (F : G.Sub → ℝ) [IsDegree F]
    (inv : ∀ f (U : G.Sub), U.FinDeg → F ((onRight G f).sub U) = F U)
    (ne : ∀ ε > 0, ∃ U : G.Sub, (IsSheaf X V d S c U ε ∧ U.FinDeg) ∧ a ≤ F U) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ (G.tensor.left (S f)).FinDeg ∧ a ≤ F (G.tensor.left (S f)) := by
  obtain ⟨B, bdd⟩ := IsDegree.exists_le F
  obtain ⟨m, le, near, max⟩ := exists_limit_sup (fun ε U => IsSheaf X V d S c U ε ∧ U.FinDeg) F (fun U h => bdd U h.2) ne
  obtain ⟨f, hf, below, -, mem⟩ := exists_divisor_of_class (a := 0)
    (fun ε U => IsSheaf X V d S c U ε ∧ U.FinDeg ∧ m - ε ≤ F U)
    (fun _ _ _ le h => ⟨h.1.mono le, h.2.1, by linarith [h.2.2]⟩) (fun _ _ h => h.1)
    (fun ε pos => (near ε pos).imp fun U h => ⟨and_assoc.1 h, CompleteMetricLattice.val_nonneg U⟩) fun ε pos => by
      obtain ⟨δ, hδ, max⟩ := max (ε / 2) (half_pos pos)
      obtain ⟨θ, hθ, h₁, h₂⟩ : ∃ θ > 0, θ ≤ δ / 2 ∧ θ ≤ ε / 4 := ⟨min (δ / 2) (ε / 4), by positivity, by simp⟩
      refine ⟨θ, hθ, fun f g U U' ⟨s, fin, ge⟩ ⟨s', fin', ge'⟩ =>
        ⟨((s.copy f).sup (s'.copy g)).mono (by linarith), by fin_deg, ?_⟩⟩
      have := max _ ⟨((s.copy f).inf (s'.copy g)).mono (by linarith), by fin_deg⟩
      linarith [IsDegree.supermodular F ((onRight G f).finDeg_sub fin) ((onRight G g).finDeg_sub fin'),
        inv f U fin, inv g U' fin']
  have := fun ε pos => closure_minimal (fun _ h => And.right h) (IsDegree.isClosed F (m - ε)) (mem ε pos)
  exact ⟨f, hf, below, (this 1 one_pos).1, le.le.trans (le_of_forall_sub_le fun ε pos => (this ε pos).2)⟩

theorem exists_divisor_of_slopesGE
    (ne : ∀ ε > 0, ∃ U, (IsSheaf X V d S c U ε ∧ SlopesGE Sub.deg ⊥ U s ∧ relVal U (G.tensor.left R) ≤ ε) ∧ a ≤ val U) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ a ≤ val (G.tensor.left (S f)) ∧ G.tensor.left (S f) ≤ G.tensor.left R ∧
      SlopesGE Sub.deg ⊥ (G.tensor.left (S f)) s := by
  obtain ⟨f, hf, below, le, mem⟩ := exists_divisor_of_class
    (fun ε U => IsSheaf X V d S c U ε ∧ SlopesGE Sub.deg ⊥ U s ∧ relVal U (G.tensor.left R) ≤ ε)
    (fun _ _ _ le h => ⟨h.1.mono le, h.2.1, h.2.2.trans le⟩) (fun _ _ h => h.1) ne fun ε pos => by
      refine ⟨ε / 2, half_pos pos, fun f g U U' ⟨h, sl, le⟩ ⟨h', sl', le'⟩ =>
        ⟨((h.copy f).sup (h'.copy g)).mono (by linarith), .sup (by simpa using (onRight G f).slopesGE sl)
          (by simpa using (onRight G g).slopesGE sl'), ?_⟩⟩
      rw [← (onRight G f).relVal_sub, onRight_left] at le
      rw [← (onRight G g).relVal_sub, onRight_left] at le'
      have := relVal_inf_add_relVal_sup_le ((onRight G f).sub U) (G.tensor.left R) ((onRight G g).sub U') (G.tensor.left R)
      rw [sup_idem] at this
      linarith [le_of_add_le_of_nonneg_right this (relVal_nonneg ..)]
  refine ⟨f, hf, below, le, relVal_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_), ?_⟩
  · obtain ⟨W, hW, lim⟩ := mem_closure_iff_seq_limit.1 (mem ε pos)
    exact le_of_tendsto' (lim.relVal tendsto_const_nhds) fun n => (hW n).2.2
  · obtain ⟨W, hW, lim⟩ := mem_closure_iff_seq_limit.1 (mem 1 one_pos)
    exact .of_tendsto lim tendsto_const_nhds (.of_forall fun n => (hW n).2.1)

end FontaineMazurTheory.Cover.Ideal
