import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.PathAbsorption
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PairingLimit

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass Filter Filling Sections
open RankTwoForms (ValuedField)
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool} {A : ∀ c, Acting (S c) (q c) Y (Z c)} {μ : Mapping G Y} {D D' : Filling.Divisor n} {T T' : Frame K G μ.P}
set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Sections.Mapping.Wide.wider (h : μ.Wide D) (l : deg D ≤ deg D') : μ.Wide D' :=
  ⟨fun k => (h.le k).trans (l k), h.one.trans (μ.width_mono l), fun k m => (h.big k m).trans l⟩

namespace ScaledJetEmbedding
variable (B : ScaledJetEmbedding A) {c : Bool} {d : Bool × Fin 2 → ℕ} (wide : μ.Wide D) (wide' : μ.Wide D') (thick : deg (B.div c D d) ≤ deg (B.H c))
  (thick' : deg (B.div (!c) D' d) ≤ deg (B.H !c))
include wide wide' thick thick'

theorem exists_frames {U : Set Site} (u : U.Countable) (off : Disjoint B.sites U) : ∃ κ ≥ 0, ∃ F F' : Frame K G μ.P, Disjoint F.sites F'.sites ∧
    (F ∈ μ.V.frames ∧ 1 ≤ F.width ∧ Disjoint U F.sites) ∧ (F' ∈ μ.V.frames ∧ 1 ≤ F'.width ∧ Disjoint U F'.sites) ∧ ∀ {T T' α α' C}, Cyc.FitsUnitWidthFrames μ.V α → Cyc.FitsUnitWidthFrames μ.V α' →
      μ.V.Fits T α → μ.V.Fits T' α' → T.sites ⊆ U → T'.sites ⊆ U → On U C →
        exc (B.whole c D D' C d) (B.null μ c D D' C ⊥ T T' α α' d) ≤ κ * exc (C ⊓ F.space ⊓ F'.space) (C ⊓ F.D T α ⊔ F'.D T' α') := by
  replace wide := wide.wider (Divisor.deg_le (B.le_div c D d)); replace wide' := wide'.wider (Divisor.deg_le (B.le_div (!c) D' d))
  have fresh {D} {U : Set Site} (h : μ.Wide D) (u : U.Countable) : ∃ A ∈ μ.V.frames, A.width = μ.framed.width (deg D) ∧ Disjoint U A.sites :=
    have ⟨A, m, w, d⟩ := μ.V.exists_tuple (ι := Unit) u fun _ => μ.framed.width_pos h.ample
    ⟨_, m (), w (), d.mono_right (A.subset_sites ())⟩
  obtain ⟨F, m, w, a⟩ := fresh wide (u.union B.countable)
  obtain ⟨F', m', w', b⟩ := fresh wide' (u.union F.countable)
  have pos (c) (F : Frame K G μ.P) := (div_pos (mul_pos (B.E c).rk_Q_pos μ.framed.degree_pos) F.unit_pos).le
  refine ⟨_, mul_nonneg (pos c F) (pos (!c) F'), F, F', b.mono_left le_sup_right, ⟨m, w ▸ wide.one, a.mono_left le_sup_left⟩, ⟨m', w' ▸ wide'.one, b.mono_left le_sup_left⟩,
    fun {T T' α α' C} s s' f f' l l' o => ?_⟩
  have o₁ := (On _).inf (On.inl o) (On.inr ((B.E !c).on_R (B.div (!c) D' d)))
  have one := (B.E c).corank μ thick ⟨wide.ample, s.1, (bound_smul_peak_le_one_of_slim s).trans wide.one⟩ f m w (le_sup_of_le_left l) ((B.off c off).union_right ((B.disjoint c).mono le_sup_left le_sup_left))
    (a.mono_left (Set.union_subset_union_right _ (le_sup_left.trans (B.subset _)))) o₁ ((On _).inf o₁ (On.mono ((B.E !c).on_end_relation μ (D := B.div (!c) D' d) (ψ := α')
      (μ.framed.algebraic f'.mem) (B.off _ (off.mono_right l'))) (sup_le le_sup_right (le_sup_of_le_left l')))) inf_le_left
  have two := (B.E !c).corank μ thick' ⟨wide'.ample, s'.1, (bound_smul_peak_le_one_of_slim s').trans wide'.one⟩ f' m' w' (le_sup_of_le_left l') (B.off _ (off.union_right (a.mono_left le_sup_right))) b
    ((On _).inf (On.inl o) (On.inr F.on_space)) ((On _).inf (On.inl o) (On.mono (F.on_D T α) (sup_le le_sup_right (le_sup_of_le_left l)))) (inf_le_inf_left _ (Frame.D_le_left ..))
  rw [← mul_div_assoc, mul_div_right_comm] at one two
  rw [mul_assoc, ← two]
  have t (D) := ((B.E c).packedFrameDiagonal_le (D := D) (ψ := α) (μ.framed.algebraic f.mem) (B.off _ (off.mono_right l))).trans inf_le_left
  have t' (D) := ((B.E !c).packedFrameDiagonal_le (D := D) (ψ := α') (μ.framed.algebraic f'.mem) (B.off _ (off.mono_right l'))).trans inf_le_left
  exact (excess_mono₃ le_rfl (sup_le (le_sup_of_le_right (le_sup_of_le_right (inf_assoc ..).ge)) (le_sup_of_le_left (le_inf (inf_le_inf_right _ (t _)) inf_le_left)))).trans
    (one.trans_le (mul_le_mul_of_nonneg_left (excess_mono₃ (le_of_eq (by ac_rfl)) (sup_le (le_sup_of_le_right (inf_le_of_right_le inf_le_right))
      (le_sup_of_le_left (le_inf (le_inf (inf_le_of_right_le inf_le_left) (inf_le_of_left_le (t' _))) inf_le_left)))) (pos ..)))

variable (m : T ∈ μ.V.frames) (one : 1 ≤ T.width) (off : Disjoint B.sites T.sites)
include m one off

theorem exists_product (m' : T' ∈ μ.V.frames) (one' : 1 ≤ T'.width) (off' : Disjoint B.sites T'.sites) (apart : Disjoint T.sites T'.sites) :
    ∃ C, ∀ {α α'}, Cyc.FitsUnitWidthFrames μ.V α → Cyc.FitsUnitWidthFrames μ.V α' →
      exc (B.whole c D D' (T.space ⊓ T'.space) d) (B.null μ c D D' (T.space ⊓ T'.space) ⊥ T T' α α' d) ≤ C * (α.area * α'.area) := by
  obtain ⟨κ, pos, F, F', far, ⟨f, w, a⟩, ⟨f', w', b⟩, h⟩ := B.exists_frames wide wide' thick thick' (T.countable.union T'.countable) (off.union_right off')
  have fits {T α} (m : T ∈ μ.V.frames) (w : 1 ≤ T.width) (s : Cyc.FitsUnitWidthFrames μ.V α) : μ.V.Fits T α := ⟨m, s.1, (bound_smul_peak_le_one_of_slim s).trans w⟩
  have edge {F T α} (s : Cyc.FitsUnitWidthFrames μ.V α) (f : μ.V.Fits F α) (t : μ.V.Fits T α) (d : Disjoint T.sites F.sites) :
      exc (F.space ⊓ T.space) (F.D T α) ≤ F.unit * G.vol (F.width + T.width + 1) * (T.unit * α.area) := (μ.V.excess_diagonal_le₃ f t d.symm).trans (by
    have := F.unit_pos; have := T.unit_pos; have := α.area_nonneg
    gcongr _ * ?_ * _; exact G.vol_mono (add_nonneg (add_nonneg F.width_pos.le T.width_pos.le) (smul_nonneg μ.V.bound_pos.le α.peak_nonneg)) (add_le_add le_rfl (bound_smul_peak_le_one_of_slim s)))
  refine ⟨κ * (F.unit * G.vol (F.width + T.width + 1) * T.unit) * (F'.unit * G.vol (F'.width + T'.width + 1) * T'.unit), fun {α α'} s s' =>
    (h s s' (fits m one s) (fits m' one' s') le_sup_left le_sup_right ((On _).inf (On.inl T.on_space) (On.inr T'.on_space))).trans ?_⟩
  rw [Set.disjoint_union_left] at a b
  have d := (far.union_right a.2.symm).union_left (b.1.union_right apart)
  have x := edge s (fits f w s) (fits m one s) a.1
  have := (Cycle.excess_prod₂ ((On _).inf (On.inl F.on_space) (On.inr T.on_space)) (F.on_D T α) (On.compl ((On _).inf (On.inl F'.on_space) (On.inr T'.on_space)) d)
    (On.compl (F'.on_D T' α') d) inf_le_left inf_le_left).trans_le (mul_le_mul x (edge s' (fits f' w' s') (fits m' one' s') b.2) (exc_nonneg ..) ((exc_nonneg ..).trans x))
  refine (mul_le_mul_of_nonneg_left (le_trans (excess_mono₃ (le_of_eq (by ac_rfl)) (sup_le_sup (le_inf (inf_le_inf (Frame.D_le_right ..) inf_le_right) inf_le_left) inf_le_right)) this)
    pos).trans_eq (by ring)

theorem exists_star : ∃ C, ∀ g, ∀ᶠ α in G.thin, ∀ ψ, Cyc.FitsUnitWidthFrames μ.V ψ → Cyc.FitsUnitWidthFrames μ.V ψ.star →
    exc (B.whole c D D' T.space d) (B.null μ c D D' T.space ⊥ (T.translate g) T ψ α d) ≤ C * (ψ.area * α.area) := by
  obtain ⟨κ, pos, F, F', far, ⟨f, w, a⟩, ⟨f', w', b⟩, h⟩ := B.exists_frames wide wide' thick thick' T.countable off
  have fits {T α} (m : T ∈ μ.V.frames) (w : 1 ≤ T.width) (s : Cyc.FitsUnitWidthFrames μ.V α) : μ.V.Fits T α := ⟨m, s.1, (bound_smul_peak_le_one_of_slim s).trans w⟩
  refine ⟨κ * (T.unit * G.vol (T.width + (F.width + 1 + (F'.width + 1))) * F.unit * F'.unit), fun g => ?_⟩
  filter_upwards [eventually_thin_cell_and_star μ.V, (Minors.Modules.tendsto_conj g).eventually (eventually_thin_cell_and_star μ.V)] with α ⟨s, _⟩ ⟨_, s'⟩ ψ t t'
  have star := μ.V.star_le (T := T.translate g) (L := (cond · F (F'.translate g))) (α := (cond · ψ.star ((g⁻¹ • α).about g).star)) ⟨μ.V.translate_mem m g, fun k => by
    have := t'.2 k; have := s'.2 k; have : 1 ≤ (T.translate g).width k := one k
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith,
      Bool.rec (fits (μ.V.translate_mem f' g) w' s') (fits f w t'), Bool.rec b a, by simpa [Pairwise, disjoint_comm] using! far⟩
  have e : (g • (g⁻¹ • α).about g).about g⁻¹ = α := by ext; simp [mul_assoc]
  simp only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, Finset.inf_insert, Finset.inf_singleton, Bool.cond_true, Bool.cond_false, Frame.D_star] at star
  rw [Frame.D_translate, e, ← Fintype.univ_bool, Fintype.sum_bool, Fintype.prod_bool] at star
  have p (N : Frame K G μ.P) (χ : Cell G) := add_nonneg N.width_pos.le (smul_nonneg μ.V.bound_pos.le χ.peak_nonneg)
  have := T.unit_pos; have := F.unit_pos; have := F'.unit_pos; have := α.area_nonneg; have := ψ.area_nonneg
  have vol := G.vol_mono (add_nonneg T.width_pos.le (add_nonneg (p F ψ) (p F' α))) (add_le_add le_rfl (add_le_add (add_le_add le_rfl (bound_smul_peak_le_one_of_slim t)) (add_le_add le_rfl (bound_smul_peak_le_one_of_slim s))))
  grw [h t s (fits (μ.V.translate_mem m g) one t) (fits m one s) le_rfl le_rfl T.on_space, inf_assoc, inf_eq_right.2 (show F.D (T.translate g) ψ ≤ T.space from Frame.D_le_right F (T.translate g) ψ)]
  refine (mul_le_mul_of_nonneg_left star pos).trans ?_
  grw [← vol]; simp; linarith

end ScaledJetEmbedding
end SteinbergForms.Crossing.Diagonal
