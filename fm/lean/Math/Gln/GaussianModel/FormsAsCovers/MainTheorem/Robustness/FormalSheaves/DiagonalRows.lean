import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.BracketRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] [Fintype ι] [DecidableEq ι] {k : ℕ} {e w t : ℚ} {G : Gauge Λ}

variable (ι) in
abbrev Row.diag (x : Row R k Unit) : Row R k ι := ⟨x.src, x.deg, fun _ => x.q ()⟩

abbrev Formal.diag (g : Row R k Unit) (C : ι → Set (Row R k Unit)) : Formal R k := ⟨0, {g.diag ι}, ⋃ i, Row.single i '' C i⟩

omit [Fintype ι] [DecidableEq ι] in
theorem rows_singleton {x : Row R k ι} : Rows {x} ↔ 0 ≤ x.deg ∧ x.In (sections R) := by simp [Rows]

omit [Fintype ι] [DecidableEq ι] in
theorem Rows.diag {g : Row R k Unit} (h : Rows {g}) : Rows {g.diag ι} := rows_singleton.2 ((rows_singleton.1 h).imp_right fun h _ => h ())

theorem rows_pi {C : ι → Set (Row R k Unit)} (h : ∀ i, Rows (C i)) : Rows (⋃ i, Row.single i '' C i) := rows_iUnion fun i => (h i).single i

theorem fits_diag {g : Row R k Unit} {C : ι → _} (h : Rows {g}) (c : ∀ i, Rows (C i)) (low : g.deg ≤ w) : (Formal.diag g C).Fits (sections R) w :=
  Formal.fits_iff.2 ⟨h.diag, rows_pi c, by simp [low, (rows_singleton.1 h).1]⟩

variable (Λ ι) in
abbrev spread (W : Type) [AddCommGroup W] [Module Λ W] : (Unit → W) →ₗ[Λ] ι → W := .pi fun _ => .proj ()

section

variable {M : Presentation R Λ k} {π : Rep R} {𝓡 : Graded ℚ R} {C : ι → Set (Row R k Unit)}

omit [Fintype ι] [DecidableEq ι] in
theorem spans_diag (g : Row R k Unit) : spans M π {g.diag ι} t = (g.span M π t).map (spread Λ ι M.W) := iSup_singleton.trans (by rw [Row.span, Row.span, ← Submodule.map_comp]; rfl)

theorem spans_pi (rep : IsRep 𝓡 π) : spans M π (⋃ i, Row.single i '' C i) t = .pi univ fun i => (spans M π (C i) t).map (.proj ()) := by
  rw [← Submodule.iSup_map_single, spans, iSup_iUnion]
  refine iSup_congr fun i => .trans (spans_image fun x _ => .trans (congrArg (Submodule.map · _) (LinearMap.ext fun w => funext fun j => ?_)) (Submodule.map_comp ..))
    (Submodule.map_comp ..)
  obtain rfl | ne := eq_or_ne j i
  exacts [by simp, by simp [ne, lin_apply, rep.zero]]

theorem mem_spans_pi (rep : IsRep 𝓡 π) {ξ} : ξ ∈ spans M π (⋃ i, Row.single i '' C i) t ↔ ∀ i, (fun _ => ξ i) ∈ spans M π (C i) t := by
  rw [spans_pi rep]
  exact ⟨fun h i => have ⟨_, m, e⟩ := h i trivial; e ▸ m, fun h i _ => ⟨_, h i, rfl⟩⟩

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {A C D : ι → Set (Row X.Lim k Unit)} {g h : Row X.Lim k Unit}
  (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)

theorem within_diag : Within M {g.diag ι} (⋃ i, Row.single i '' {g}) := .of_forall fun μ t => by
  rw [spans_diag]; rintro _ ⟨ξ, m, rfl⟩; exact (mem_spans_pi μ.is.isRep).2 fun _ => le_spans (mem_singleton g) m

theorem within_glued (rg : Rows {g}) (rh : Rows {h}) (src : g.src = none) (a : ι → X.Lim) (mem : ∀ i, a i ∈ (sections _).sec (h.deg - g.deg))
    (sub : ∀ i j, ⟨none, h.deg, fun ω l => (if j = i then h.q ω l else 0) - g.q ω l * a i⟩ ∈ D j) :
    Within M (⋃ i, Row.single i '' {h}) ({g.diag ι} ∪ ⋃ i, Row.single i '' D i) := by
  filter_upwards [rg.eventually, rh.eventually, scaledLengthModels_ring (eventually_all.2 fun i => Graded.eventually_mem (mem i))] with μ mg mh mem t
  refine iSup₂_le fun x m => ?_
  obtain ⟨i, h, rfl, rfl⟩ := mem_iUnion.1 m
  rintro _ ⟨w, -, rfl⟩
  have m : od (a i) ∈ μ.𝓡.sec (t - g.deg - (t - h.deg)) := by rw [sub_sub_sub_cancel_left]; exact μ.full.move odd (mem i)
  have x := (mg g rfl).od μ.full t (); have y := (mh h rfl).od μ.full t ()
  have rep := μ.is.isRep
  rw [spans_union]
  refine Submodule.mem_sup.2 ⟨_, le_spans (mem_singleton (g.diag ι)) ⟨(M.const (μ.π (t - h.deg) (t - g.deg) (od (a i))) <| w ·), by simp [src], rfl⟩, _,
    (mem_spans_pi rep).2 fun j => le_spans (sub i j) ⟨w, trivial, funext fun _ => ?_⟩, add_sub_cancel ..⟩
  simp only [LinearMap.pi_apply, Pi.sub_apply, lin_apply, ← Finset.sum_sub_distrib, map_sub, map_mul, Pi.single_apply, ite_apply, Pi.zero_apply]
  congr 1; ext1 l
  rw [rep.map_sub (by split_ifs; exacts [y l, by simp]) (Graded.mul_mem' (x l) m), rep.mul (x l) m, map_sub, map_mul]; rfl

include fin

theorem len_pi (a : ∀ i, Rows (A i)) (c : ∀ i, Rows (C i)) : (Formal.pi e A C).len M G t = ∑ i, (Formal.mk e (A i) (C i)).len M G t := by
  obtain ⟨μ, x, y⟩ := (((rows_pi a).len fin (rows_pi c) e t).and (eventually_all.2 fun i => (a i).len fin (c i) e t)).exists
  rw [x, spans_pi μ.is.isRep, spans_pi μ.is.isRep, G.pi]
  simp only [y, G.map_eq (f := (.proj () : (Unit → M.W) →ₗ[Λ] M.W)) fun _ _ e => funext fun _ => e]
  rw [ENNReal.toReal_sum fun _ _ => gauge_ne_top fin _ _, Finset.sum_div]

variable (rg : Rows {g}) (rh : Rows {h}) (c : ∀ i, Rows (C i)) (r : ∀ i, Rows (D i))
include rg rh r

theorem len_rest {B} (b : Rows B) (inside : Within M B (⋃ i, Row.single i '' {g})) :
    (Formal.mk 0 B ((⋃ i, Row.single i '' {h}) ∪ ⋃ i, Row.single i '' D i)).len M G t ≤ ∑ i, (Formal.mk 0 {g} ({h} ∪ D i)).len M G t := by
  have r (i) := rows_union.2 ⟨rh, r i⟩
  simp only [← len_pi fin (fun _ => rg) r, ← iUnion_union_distrib, ← image_union]
  exact len_mono fin b (rows_pi r) (rows_pi fun _ => rg) (rows_pi r) inside (within_of_subset le_rfl)

variable (sub : C ≤ D) (glued : Within M (⋃ i, Row.single i '' {h}) ({g.diag ι} ∪ ⋃ i, Row.single i '' D i))
include sub glued

theorem le_len_diag : ∑ i, (Formal.mk 0 {g} (C i)).len M G t ≤
    (Formal.diag g C).len M G t + ∑ i, ((Formal.mk 0 {g} ({h} ∪ D i)).len M G t + (Formal.mk 0 (D i) (C i)).len M G t) := by
  have c (i) := (r i).mono (sub i)
  have all : Rows (⋃ i : ι, Row.single i '' {g}) := rows_pi fun _ => rg
  have x := Finset.sum_le_sum (s := .univ) fun i _ => len_triangle (e := 0) (t := t) fin rg (r i) (c i)
  simp only [fun i => union_eq_left.2 (sub i), Finset.sum_add_distrib, ← len_pi fin (fun _ => rg) r] at x ⊢
  linarith [len_triangle (e := 0) (t := t) fin all rg.diag (rows_pi r), len_rest (t := t) fin rg rh r all (within_of_subset le_rfl),
    len_mono (e := 0) (t := t) fin all (rows_union.2 ⟨rg.diag, rows_pi r⟩) all (rows_union.2 ⟨rows_pi fun _ => rh, rows_pi r⟩) (within_of_subset le_rfl)
      (glued.union (within_of_subset subset_union_right)),
    len_mono (e := 0) (t := t) fin rg.diag (rows_pi r) rg.diag (rows_pi c) (within_of_subset le_rfl) (within_of_subset (iUnion_mono fun i => image_mono (sub i)))]

theorem IsBracket.rank_diag {𝓓 σ} (b : IsBracket M G 𝓓 w σ) (lg : g.deg ≤ w) (lh : h.deg ≤ w) (j) : rank M G 𝓓 (σ j) (.diag g C) ≤
    ∑ i, rank M G 𝓓 (σ j) ⟨0, {h}, D i⟩ + 2 * ∑ t ∈ 𝓓, ∑ i, ((Formal.mk 0 {g} ({h} ∪ D i)).len M G t + (Formal.mk 0 (D i) (C i)).len M G t) := by
  have c (i) := (r i).mono (sub i)
  have low : 0 + h.deg ∈ Icc 0 w := by simp [lh, (rows_singleton.1 rh).1]
  have x := b.rank_near fin (fits_diag rg r lg) (fits_diag rg c lg) (within_of_subset subset_union_left) j
  rw [(within_of_subset subset_union_left).mass fin rg.diag (rows_union.2 ⟨rg.diag, rows_pi c⟩)] at x
  have y := b.rank_near fin (Formal.fits_iff (P := .pi 0 (fun _ => {h}) D) |>.2 ⟨rows_pi fun _ => rh, rows_pi r, fun _ m => by
    obtain ⟨i, _, rfl, rfl⟩ := mem_iUnion.1 m; exact low⟩) (fits_diag rg r lg) glued j
  rw [(within_of_subset le_rfl).mass fin (rows_pi r) (rows_pi r), b.rank_pi fin (A := fun _ => {h}) (C := D) fun i => Formal.fits_iff.2 ⟨rh, r i, fun _ e => e ▸ low⟩] at y
  have z := Finset.sum_le_sum (s := 𝓓) fun t _ => len_rest (t := t) fin rg rh r rg.diag within_diag
  simp only [Formal.mass, len_pi fin r c, Finset.sum_add_distrib] at x y ⊢
  linarith

end FormsAsCovers.Summit.Robustness
