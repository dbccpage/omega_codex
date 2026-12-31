import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.ComponentVector
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.NullSetChange
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.GaussListTranslation
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.LabelOverlap

noncomputable section
namespace SteinbergForms.Crossing.Spread
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Descent Filling
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (label haar OfLabels leafLattice)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] [Tensor K] [ValuedField K] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {N : ℕ} {a : Ideles.Place F → ℂ} {t : ℂ}
  {φ : (Full D)ˣ → ℂ} {e : Smoothing N φ} {B : Basis 𝓜₀ e.e} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth] [𝓜.S.Generating]
  {W : Spread B 𝓜} {S : Set Site} [SteinbergRankThree.Datum] {P : SplitPrime D ℓ} {I J : Type} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} [HasRationals V.K] {out : I → J} {pt}
  {Y : Filled (Cover.Points.leafLattice P) V out pt} {ρ} (rep : B.Represents (toSym 𝔰 N) ρ)

set_option linter.unusedSectionVars false

namespace Middle
variable (M : W.Middle Y)

def factor : ℝ := (-1) ^ m * m.factorial ^ 2 * (Filling.Divisor.std n (M.width 1)).volume

theorem factor_ne : M.factor ≠ 0 := mul_ne_zero (by simp [Nat.factorial_ne_zero])
  (Filling.Divisor.Ample.volume_pos (by simpa [Filling.Divisor.Ample, -Fin.forall_fin_two] using! M.f.sections.pos ·)).ne'

theorem hasAtom : Filling.FilledFibreOverMultiple.HasAtom M.f.φ :=
  M.atom _ 1 ((Full.isOpenQuotientMap_toGc.continuous.comp (adele P).continuous).congr (M.act · |>.symm)) fun _ => by ext1; simp

theorem exists_scene (h : W.Holds S) (off : S ⊆ Y.sitesᶜ) : ∃ X : W.Scene S Y.toFibre M.f.map, X.μ = M.f.sections ∧ ∀ {q} [NeZero q] {Z U}, Y.HasScheme Z q →
    (∀ p, ∃ A, M.f.Separates A ∧ ∀ᶠ y in Y.gauss.mean.ae, Z y = p ↔ y ∈ A) → Set.Countable U → ∃ T ⊇ U, ∃ A : Sections.Acting T q Y.toFibre Z, X.o.HasModels X.f X.P A := by
  obtain ⟨c, D, i, good, points, eq, ⟨Γ⟩⟩ := M.grid
  obtain ⟨U, v⟩ := Sections.Mapping.exists_power V.K
  have : IsRich D.lin := (c.rich_range.hasPackingsAndSwaps_of_le_of_le (by rintro _ _ _ ⟨X, -, rfl⟩; exact good.imitable.mem X) good.leOfRange).isRich_lin
  have const (X : E'.Sub Unit) : D.incl.comp i (W.u X) = M.f.σ.emb (𝓕.const X) := by rw [M.f.σ.const, M.const, eq]; rfl
  let o := M.f.toOver W.ext (Lifting.Field.ground B (D.incl.comp i)) fun X => by
    rw [M.const, eq]; exact congrArg (M.whole ·) ((Fibres.inside_const ..).trans congr($(h.comm.symm) X))
  refine ⟨⟨o, Γ, U, rfl, h, Set.subset_compl_iff_disjoint_right.1 off, e.integrable, e.symm, fun b => ?_⟩, rfl, fun has sep u => (has.exists_acting u).imp fun _ =>
    .imp_right (.imp fun A plain => M.f.hasModels M.dense rfl (M.hasAtom _) good points (by
      rw [M.const, ← eq]; rintro _ _ _ ⟨X, -, rfl⟩; exact D.incl_mem _) o v has plain sep)⟩
  simp only [const, ← W.fn_terms b]
  exact ⟨b.terms.late.image M.f.σ, M.f.total_eq b.terms⟩

variable (f : IsForm a φ) (trace : HasTrace P t φ)
include f trace

theorem separates_side {j : Fin 2} {s} (null : haar P (frontier (labels P φ j s)) = 0) (p : Bool) : M.f.Separates {y | label Y {0, 1} y ∈ labels P φ j s ↔ p} := by
  have i := f.ofLabels trace (j := j) (s := s) (J := {0, 1}) (by fin_cases j <;> simp)
  cases p
  · simpa using! M.separates (A := (labels P φ j s)ᶜ) (i.comp Not) (by simpa) fun z w h => mt (f.twin trace w z h.symm)
  simpa using! M.separates i null (f.twin trace)

theorem pairing_eq (int : P.full.Integral) {μ} (eq : μ = M.f.sections) {o : μ.Over 𝓜₀.v.toGround} {j : Bool → Fin 2} {s : Bool → Level} {Z : Bool → _} {w : Bool → Width} {x}
    (p : o.Pairing B.𝒰 e.e Z (fun c => ℓ ^ (j c).1) (Filling.Divisor.std n <| w ·) x) (h : ∀ c, IsSide Y φ (j c) (s c) (Z c) ∧ haar P (frontier (labels P φ (j c) (s c))) = 0) :
    x = Y.unit ^ 2 * (M.factor * cross ℓ (j true) (j false) * ∫ g, e.e g * overlap φ (offset P (j true)) (offset P (j false)) (s true) (s false) g) := by
  classical
  subst eq
  let := M.f.sections.action
  let A (c) := labels P φ (j c) (s c)
  have i (c) : OfLabels (leafLattice P) {0, 1} (· ∈ A c) := f.ofLabels trace (by generalize j c = j; fin_cases j <;> simp)
  have meas (c) : MeasurableSet (A c) := measurableSet_peak (Continuous.measurable (by have := f.continuous; fun_prop)) _
  have null (c u) := (haar_eq isClosed_frontier.measurableSet (i c).frontier u).trans ((haar_eq isClosed_frontier.measurableSet (i c).frontier 1).symm.trans (show haar P ((· * 1) ⁻¹' frontier (A c)) = 0 by
    simpa using (h c).2))
  rw [(p.congrSidesAE (Z' := fun c y => label Y {0, 1} y ∈ A c) fun c => (h c).1.label.mono fun y k => Bool.eq_iff_iff.2 (by simpa)).eq_crossing
    (f := fun g => overlap φ (offset P (j true)) (offset P (j false)) (s true) (s false) g⁻¹) (M.f.hasMonomials M.dense rfl (M.hasAtom _)) le_rfl (inv_pos.2 Filling.Limit.pos)
    (fun k => Diagonal.hasLabel M.f.sections.framed (by convert M.separates_side f trace (h false).2 k using 1; cases k <;> simp <;> rfl) (inv_pos.2 Filling.Limit.pos))
    (fun c => Diagonal.labelled M.tubular Cover.Points.spreads (i c) (h c).2 (by simp)) (fun _ => Cover.Points.std_toric _)
    (fun _ => (abs_of_nonneg MeasureTheory.measureReal_nonneg).trans_le MeasureTheory.measureReal_le_one) (fun g ne => ?_) e.integrable
    ((f.measurable_overlap ..).comp measurable_inv).aestronglyMeasurable]
  · have : M.f.sections.framed.degree = Y.unit * (Filling.Divisor.std n (M.width 1)).volume := by simpa using! M.f.sections.degree_eq
    rw [← MeasureTheory.integral_inv_eq_self]
    simp only [inv_inv, e.symm, Diagonal.crossing, factor, cross, Nat.add_sub_cancel]; erw [this]; push_cast; ring
  obtain ⟨⟨u, b⟩, eq, mem, int⟩ := e.exists_turn int ((e.symm g).symm ▸ ne)
  obtain ⟨lat, height, -⟩ := Diagonal.same_vertex Y.toric int
  refine ⟨(u, b), ⟨eq ▸ M.act _ ▸ M.f.pt_move (u, b), height, ⟨(Y.toric.graded b 0).1, lat ▸ (Y.toric.graded b 0).2⟩, fun k x z m => ?_⟩, ?_⟩
  · have := Diagonal.mean_turn M.tubular Cover.Points.spreads (A := cond k (A false) (A false)ᶜ) (k.rec ((i _).comp Not) (i _)) int (g := u)
      (by cases k <;> simpa using (h _).2) (by cases k <;> simpa using null _ _) m x z
    cases k <;> simpa using! this
  have both : OfLabels (leafLattice P) {0, 1} (· ∈ A true ∩ (· * (u, 1)) ⁻¹' A false) := fun γ m k l w =>
    congrArg₂ And (i _ γ m k l w) (by simpa [Prod.mul_def, mul_assoc] using i false γ m k l (w.1 * u, w.2))
  rw [← eq, f.overlap_eq trace mem, MeasureTheory.Measure.real, ← haar_eq ((meas _).inter (measurable_mul_const _ (meas _))) both 1]
  refine .trans ?_ ((Diagonal.prob_label M.tubular Cover.Points.spreads both (null_frontier_inter (h _).2
    (MeasureTheory.measure_mono_null (Continuous.frontier_preimage_subset (by fun_prop) _) (null ..)))).trans (by simp only [mul_one]; rfl))
  refine (fun h : ∀ᶠ y in Y.gauss.mean.ae, (_ ↔ _) => (Y.gauss.mean.prob_mono_ae (h.mono fun _ => Iff.mp)).antisymm (Y.gauss.mean.prob_mono_ae (h.mono fun _ => Iff.mpr)))
    ((Diagonal.ae_turn M.tubular int u).mono fun y k => ?_)
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
  exact and_congr_right' (M.tubular.apply_eq (i false) (M.tubular.at_label k.1) k.2).to_iff

theorem exists_far (h : W.Holds S) (off : S ⊆ Y.sitesᶜ) (int : P.full.Integral) {Z : Fin 2 → Level → Y.Pt → Bool} (sides : ∀ j : Fin 2, ∀ᶠ s in levels, IsSide Y φ j s (Z j s)) :
    ∃ ξ : Fin 2 → Level → Width → (Fin B.r → ℝ) × ℝ, (∀ size, ∀ᶠ d in atTop, ∀ j : Fin 2, ∀ᶠ s in levels, W.Counts S Y.toFibre M.f.map (Z j s) (ℓ ^ j.1) size d (ξ j s d)) ∧
      ∀ᶠ d : Fin 2 → Width in atTop, (∀ j, ∃ b, ∀ᶠ s in levels, ‖(ξ j s (d j)).1‖ ≤ b) ∧
        ∀ b, (∀ (j : Fin 2) (x : NormOneGroup D FullAdeleRing), ‖φ (x * offset P j)‖ ≤ b) → ∀ i j : Fin 2, letI v (j) := layer b fun s k => ((ξ j s (d j)).1 k : ℂ)
          (classes rep).dot (v i) (v j) = M.factor * (cross ℓ i j * e.gram (offset P i) (offset P j)) := by
  obtain ⟨X, eq, acts⟩ := M.exists_scene h off
  let Good (s) := ∀ j : Fin 2, IsSide Y φ j s (Z j s) ∧ haar P (frontier (labels P φ j s)) = 0
  have good : ∀ᶠ s in levels, Good s := eventually_all.2 fun j => (sides j).and ((f.eventually_null P).mono fun _ h => h j)
  replace acts {s} (g : Good s) (j) {U} := acts (U := U) (g j).1.scheme fun p => ⟨_, M.separates_side f trace (g j).2 p, (g j).1.label.mono fun y k => by simp [← k]⟩
  have (j : Fin 2) (s) : ∃ ξ, Good s → ∃ T ⊇ S, ∃ A : Sections.Acting T (ℓ ^ j.1) Y.toFibre (Z j s), X.o.HasModels X.f X.P A ∧ ξ = X.vector A := by
    by_cases g : Good s; exacts [let ⟨T, l, A, k⟩ := acts g j h.countable; ⟨_, fun _ => ⟨T, l, A, k, rfl⟩⟩, ⟨0, (g · |>.elim)⟩]
  choose ξ T sub A has same using this
  have counts (v) : ∀ᶠ d in atTop, ∀ j : Fin 2, ∃ b, ∀ s, Good s → W.Counts S Y.toFibre M.f.map (Z j s) (ℓ ^ j.1) v d (ξ j s d) ∧ ‖(ξ j s d).1‖ ≤ b :=
    (X.eventually_counts v).mono fun d h j => (h (ℓ ^ j.1)).imp fun b h s g => same j s g ▸ h _ (has j s g) (sub j s g)
  refine ⟨ξ, fun v => (counts v).mono fun d h j => good.mono fun s g => ((h j).choose_spec s g).1, ?_⟩
  obtain ⟨⟨v, unique⟩, d₀, pairs⟩ := And.intro X.eventually_unique X.exists_pairing
  obtain ⟨d₁, k⟩ := eventually_atTop.1 ((counts v).and ((X.eventually_counts v).and (eventually_ge_atTop d₀)))
  filter_upwards [eventually_ge_atTop fun _ => d₁] with d le
  choose C count bound using fun j => (k _ (le j)).1 j
  refine ⟨fun j => ⟨_, good.mono (bound j)⟩, fun b small i j => ?_⟩
  have norm (j s) (g : Good s) : ‖fun k => ((ξ j s (d j)).1 k : ℂ)‖ ≤ C j := by simpa [Pi.norm_def] using bound j s g
  rw [← mul_assoc]
  refine e.dot_layer f _ (small i) (small j) good (norm i) (norm j) fun s t g g' => ?_
  obtain ⟨T, sub, A, has⟩ := acts g i h.countable
  obtain ⟨T', sub', A', has'⟩ := acts g' j (h.countable.union A.countable)
  obtain ⟨w, ⟨p⟩⟩ := pairs (d := (d <| cond · i j)) (T := (cond · T T')) (q := fun c => ℓ ^ (cond c i j).1) (Z := fun c => Z (cond c i j) (cond c s t)) (Bool.rec A' A)
    (Bool.rec ⟨(k _ (le j)).2.2, has', le_sup_left.trans sub'⟩ ⟨(k _ (le i)).2.2, has, sub⟩) (le_sup_right.trans sub')
  have := mul_left_cancel₀ (pow_pos Y.unit_pos 2).ne' (M.pairing_eq f trace int eq p (s := (cond · s t)) (Bool.rec (g' j) (g i)))
  rw [classes_dot rep, unique A.hasCut (count i s g) (((k _ (le i)).2.1 _).choose_spec A has sub).1,
    unique A'.hasCut (count j t g') (((k _ (le j)).2.1 _).choose_spec A' has' (le_sup_left.trans sub')).1]
  simpa using congrArg Complex.ofReal this

end Middle

theorem Middle.exists_vectors (M : W.Middle Y) (h : W.Holds S) (off : S ⊆ Y.sitesᶜ) (f : IsForm a φ)
    (trace : HasTrace P t φ) (int : P.full.Integral) {Z : Fin 2 → Level → Y.Pt → Bool} (sides : ∀ j : Fin 2, ∀ᶠ s in levels, IsSide Y φ j s (Z j s)) :
    ∃ ξ : Fin 2 → Level → Width → (Fin B.r → ℝ) × ℝ, (∀ size, ∀ᶠ d in atTop, ∀ j : Fin 2, ∀ᶠ s in levels, W.Counts S Y.toFibre M.f.map (Z j s) (ℓ ^ j.1) size d (ξ j s d)) ∧
      ∀ᶠ d : Fin 2 → Width in atTop, (∀ j, ∃ b, ∀ᶠ s in levels, ‖(ξ j s (d j)).1‖ ≤ b) ∧ ∃ κ ≠ (0 : ℝ), ∃ c : Fin 2 → ℝ, (∀ j, 0 < c j) ∧
        ∀ b, (∀ (j : Fin 2) (x : NormOneGroup D FullAdeleRing), ‖φ (x * offset P j)‖ ≤ b) → ∀ i j : Fin 2, letI v (j) := layer b fun s k => ((ξ j s (d j)).1 k : ℂ)
          (classes rep).dot (v i) (v j) = (κ * c i * c j : ℝ) * (cross ℓ i j * e.gram (offset P i) (offset P j)) :=
  (M.exists_far rep f trace h off int sides).imp fun _ => .imp_right (·.mono fun _ => .imp_right fun k => ⟨_, M.factor_ne, 1, fun _ => one_pos, by simpa only [Pi.one_apply, mul_one]⟩)

end SteinbergForms.Crossing.Spread
