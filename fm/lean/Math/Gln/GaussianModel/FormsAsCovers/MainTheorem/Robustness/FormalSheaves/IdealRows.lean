import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Division

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (idealInDegree)

variable {R Λ : Type} [Sections R] [Ring Λ] {k : ℕ} {G : Gauge Λ}

theorem exists_parts {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} {C} (nice : Formula.Nice 𝔾 Y C) {𝔞 𝔟 : Set (ℚ × R)} (sub : 𝔞 ∪ 𝔟 ⊆ (sections R).all)
    (count : (𝔞 ∪ 𝔟).Countable) {v s} (m : s ∈ (sections R).sec v) (zero : ∀ t ≥ v, Y.G (idealInDegree Y.toSpace {(v, s)} t) (idealInDegree Y.toSpace (𝔞 ∪ 𝔟) t) = 0) :
    ∃ f ∈ (sections R).sec v, ∀ t : ℚ, Y.G (Y.im (s - f) (t - v)) (idealInDegree Y.toSpace 𝔞 t) = 0 ∧ Y.G (Y.im (0 - f) (t - v)) (idealInDegree Y.toSpace 𝔟 t) = 0 := by
  let F (𝔠 : Set (ℚ × R)) : Set (ℝ × R) := (fun p => (p.1, p.2)) '' 𝔠
  have e (𝔠) (t : ℚ) : Y.ideal (F 𝔠) t = idealInDegree Y.toSpace 𝔠 t := Formula.ideal_eq.trans iSup_image
  have gens {𝔠} (le : 𝔠 ⊆ 𝔞 ∪ 𝔟) : Formula.IsGens (F 𝔠) := ⟨(count.mono le).image _, forall_mem_image.2 fun _ m => sub (le m), forall_mem_image.2 fun _ _ => Formula.cast_mem _⟩
  obtain ⟨f, x, y⟩ := nice.split (gens subset_union_left) (gens subset_union_right) <| (congrArg (s ∈ Formula.secs _ · _) (image_union ..)).mp <|
    nice.mem_idealSections_of_im_le_cl (gens le_rfl) m fun n => Formula.le_cl.2 <| by
      have := zero (v + 1 / (n + 1)) (le_add_of_nonneg_right (by positivity))
      rw [idealInDegree, iSup_singleton, ← e] at this; simpa using this
  have key {𝔠 f} (m : f ∈ Formula.secs Y.toSpace (F 𝔠) v) (t : ℚ) : Y.G (Y.im f (t - v)) (idealInDegree Y.toSpace 𝔠 t) = 0 :=
    e 𝔠 t ▸ Formula.le_cl.1 (Submodule.map_le_iff_le_comap.2 fun _ i => Formula.idealSections_smul m i)
  exact ⟨f, x.1, fun t => ⟨key y t, key (sub_mem (zero_mem _) x) t⟩⟩

variable (k) in
abbrev Row.times (J : Site ↪ Site) (g : R) (p : ℚ × R) : Row R k Unit := ⟨none, p.1, fun _ _ => moveHom J (g * p.2)⟩

theorem rows_times {J g} {𝔞 : Set (ℚ × R)} (m : g ∈ (sections R).sec 0) (fin : 𝔞.Finite) (sub : ∀ p ∈ 𝔞, 0 ≤ p.1 ∧ p ∈ (sections R).all) : Rows (Row.times k J g '' 𝔞) :=
  ⟨fin.image _, forall_mem_image.2 fun p i => ⟨(sub p i).1, fun _ _ => full_sections.move J (by simpa using Graded.mul_mem _ m (sub p i).2)⟩⟩

theorem exists_arrow (g : Row R k Unit) (C) {v u} (pos : 0 ≤ v) (mem : u ∈ (sections R).sec v) :
    ∃ f : (Formal.twist ⟨0, {g}, C⟩ v).Arrow ⟨0, {g.mul v fun (_ : Unit) _ => u}, (·.mul v fun _ _ => u) '' C⟩ (sections R),
      {g.mul v fun _ _ => u} ⊆ (·.mul (0 + v - 0) f.u) '' {g} :=
  ⟨⟨fun _ _ => u, by simpa, by simpa, by simp, by simp only [zero_add, sub_zero, subset_rfl]⟩, by simp⟩

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

set_option maxHeartbeats 800000 in
theorem len_times [NeZero k] : ∃ m : ℝ≥0, ∀ {J g 𝔞 𝔟 t} {ε : ℝ≥0} {A B}, Rows A → Rows B → g ∈ (sections X.Lim).sec 0 → 𝔞 ∪ 𝔟 ⊆ (sections X.Lim).all → (𝔞 ∪ 𝔟).Finite →
    A ⊆ B ∪ Row.times k J g '' 𝔞 → Row.times k J g '' 𝔟 ⊆ B → X.geometry.G (idealInDegree X.geometry.toSpace 𝔞 t) (idealInDegree X.geometry.toSpace 𝔟 t) ≤ ε →
      (Formal.mk 0 A B).len M G t ≤ m * ε := by
  have pv := X.tower.v_pos
  obtain ⟨m, e⟩ : ∃ m : ℝ≥0, m = .ofReal X.tower.v⁻¹ * G (⊤ : Submodule Λ (Unit → M.W)) ⊥ := ⟨_, ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gauge_ne_top fin _ _))⟩
  refine ⟨m, fun {J g 𝔞 𝔟 t ε A B} a b mg sub few x y small => ?_⟩
  obtain ⟨μ, len, mg, sub⟩ := ((a.len fin b 0 t).and (scaledLengthModels_ring ((Graded.eventually_mem mg).and (Graded.eventually_subset sub few.countable)))).exists
  have pos := μ.pos
  let N : SubquotientModule₂ ℚ X.Lim Λ := .free ((entrywise Unit M).comp (moveConsts (Layer.lift (J.trans odd)))) μ.π
  have key := Layer.thick_ideal (N := N) (μ.is.thick_free (G := G) (m := μ.ν.toNNReal * m) ((entrywise Unit M).comp (moveConsts (Layer.lift (J.trans odd))))
    (by rw [div_eq_mul_inv, ENNReal.ofReal_mul pos.le, mul_assoc, ← e]; rfl)) (subset_union_left.trans sub) (subset_union_right.trans sub) t
  have eq {𝔠} (le : 𝔠 ⊆ 𝔞 ∪ 𝔟) : spans M μ.π (Row.times k J g '' 𝔠) t = (N.ideal 𝔠 N.top t).map (entrywise Unit M (μ.π t t (od (moveHom J g)))) := by
    simp only [spans, iSup_image, SubquotientModule₂.ideal, Submodule.map_iSup]
    refine biSup_congr fun p i => (span_scalar ..).trans (.trans ?_ (map_entrywise M _ (moveConsts _ (μ.π (t - p.1) t p.2)) ⊤).symm)
    have m := Graded.mem_sub (sub (le i)) t
    rw [← Layer.model_move μ.is μ.full _ m, ← μ.is.isRep.mul (c := t) (s := od (moveHom J g)) (μ.full.move odd (μ.full.move J (sub_self t ▸ mg))) (μ.full.move _ m), map_mul (moveHom J), map_mul od]
    simp only [od, QuaternionForms.moveHom_apply, Grand.Variety.move_move']
  rw [len, sub_zero, div_le_iff₀' pos]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((G.mono_left (spans_mono x)).trans ?_)
  rw [spans_union, G.self_sup]
  refine (G.anti_right (spans_mono y)).trans ?_
  rw [eq subset_union_left, eq subset_union_right]
  refine (G.map_le ..).trans (key.trans ?_)
  grw [small, ENNReal.ofReal_mul pos.le, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc]; rfl

theorem IsBracket.rank_twist {𝓓 w σ v u} {g : Row X.Lim k Unit} {C D} (b : IsBracket M G 𝓓 w σ) (rg : Rows {g}) (c : Rows C) (r : Rows D) (zero : g.deg = 0) (low : v ∈ Icc 0 w)
    (mem : u ∈ (sections X.Lim).sec v) (sub : Within M ((·.mul v fun _ _ => u) '' C) D) (j) :
    rank M G 𝓓 (σ j) ⟨0, {g.mul v fun (_ : Unit) _ => u}, D⟩ ≤ rank M G 𝓓 (σ j) (.twist ⟨0, {g}, C⟩ v) := by
  have p {D} (r : Rows D) : (Formal.mk 0 {g.mul v fun (_ : Unit) _ => u} D).Fits (sections _) w :=
    Formal.fits_iff.2 ⟨by simpa only [image_singleton] using rg.mul (u := fun (_ : Unit) _ => u) low.1 fun _ _ => mem, r, by simpa [zero] using low⟩
  have q := p (c.mul (u := fun (_ : Unit) _ => u) low.1 fun _ _ => mem)
  refine le_trans (b.rank_le_of_within fin q (p r) (within_of_subset subset_union_left) (within_of_subset subset_union_left) sub j) ?_
  obtain ⟨f, onto⟩ := exists_arrow g C low.1 mem
  have p : (Formal.twist ⟨0, {g}, C⟩ v).Fits (sections _) w := Formal.fits_iff.2 ⟨rg, c, by simpa [zero] using low⟩
  exact (b.rank_onto fin f p q onto j :)

end FormsAsCovers.Summit.Robustness
