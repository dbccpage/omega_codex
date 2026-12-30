import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumAttained

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {B S W : Set (Pt n)} {σ φ : Pt n → ℝ} {D E : ℝ}

def Peaks (W : Set (Pt n)) (σ : Pt n → ℝ) (E : ℝ) : Prop := ∀ T, Edge univ W T → ∀ G, Harmonic W G → ∀ x ∈ W,
  ∃ (𝒰 : Ultrafilter (Pt n)) (t : Fin (2 * n - 1) → _), (∀ i, t i ∈ T) ∧ Free 𝒰.1 t ∧ ∀ᶠ z in 𝒰, z ∈ W ∧ σ x + G x - E ≤ σ z + G z

theorem Peaks.of_rough (h : Affinoid W → Rough W σ E) (p : 0 < E) : Peaks W σ (6 * E) := fun T e G k x m => by
  convert e.peak (subset_univ _) ((h e.affinoid).add k (lt_two_mul_self p)) (by positivity) m using 11; ring

theorem Peaks.near (h : Peaks W φ E) (k : ∀ z ∈ W, σ z - φ z ∈ Icc 0 D) : Peaks W σ (E + D) := fun T e G a x m =>
  let ⟨𝒰, t, u, f, h⟩ := h T e G a x m; ⟨𝒰, t, u, f, h.mono fun z h => ⟨h.1, by linarith [h.2, (k z h.1).1, (k x m).2]⟩⟩

theorem peaks_local {N} (h : N ∈ close B) :
    ∃ C > 0, ∀ σ, ∀ E > 0, ∀ W ⊆ B, BddAbove (σ '' W) → (∀ V ⊆ W, (∀ x ∈ V, ∀ z ∈ V, (x, z) ∈ N) → Peaks V σ E) → Peaks W σ (C * E) := by
  apply close_induction h
  · exact ⟨1, one_pos, fun σ E _ W _ _ h => by simpa using h W .rfl⟩
  · exact fun M N ⟨C, p, h⟩ ⟨D, q, k⟩ => ⟨_, mul_pos p q, fun σ E e W l o H => mul_assoc C D E ▸ h σ _ (mul_pos q e) W l o fun V v a =>
      k σ E e V (v.trans l) (o.mono (image_mono v)) fun U u b => H U (u.trans v) fun x i z j => ⟨a x (u i) z (u j), b x i z j⟩⟩
  · exact fun M N ⟨C, p, h⟩ k => ⟨C, p, fun σ E e W l o H => h σ E e W l o fun V v a => H V v fun x i z j => k _ (a x i z j) (l (v i))⟩
  intro s g m u v l
  obtain ⟨a, l, r⟩ := exists_btwn l
  obtain ⟨b, c, r⟩ := exists_btwn r
  have p := sub_pos.2 (powNeg_lt_powNeg_iff.1 c)
  have an {W} : Analytic W g := ⟨s, .of_polys m⟩
  have leg (W q) : HasAnalyticLeadingTerm W (g · / scalar q) := .of_analytic (analytic_mul₂ an (analytic_const _))
  obtain ⟨R, bound⟩ := exists_nnnorm_le_of_analytic (V := univ) an
  obtain ⟨d, pos, hd⟩ : ∃ d > (0 : ℝ), d * (a - b) = 4 := ⟨_, div_pos four_pos p, div_mul_cancel₀ _ p.ne'⟩
  refine ⟨3 + d * |lg R + b|, by positivity, fun σ E e W _ ⟨S, o⟩ H T edge G harm x w => ?_⟩
  obtain ⟨y, m, top⟩ : ∃ y ∈ W, ∀ z ∈ W, σ z + G z ≤ σ y + G y + E := by
    obtain ⟨_, ⟨y, m, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := (fun z => σ z + G z) '' W) ⟨_, x, w, rfl⟩ (sub_lt_self _ e)
    obtain ⟨C, k⟩ := harm.bdd
    exact ⟨y, m, fun z m => (sub_le_iff_le_add.1 l.le).trans' (le_csSup ⟨S + C, forall_mem_image.2 fun z m => add_le_add (o ⟨z, m, rfl⟩) (k z m)⟩ ⟨z, m, rfl⟩)⟩
  have loss := mul_le_mul_of_nonneg_left (le_abs_self (lg R + b)) (mul_pos pos e).le
  by_cases far : ∃ z ∈ W, pw b ≤ ‖g z‖₊ ∧ σ y + G y - E ≤ σ z + G z
  · obtain ⟨z, m, k, near⟩ := far
    have := edge.ge (leg W a)
    simp only [nnnorm_div, nnnorm_scalar, one_le_div (negPower_pos _)] at this
    obtain ⟨𝒰, t, m, f, h⟩ := H _ (sep_subset ..) (fun x i z j => ⟨fun o => absurd (i.2.trans o) l.not_ge, fun o => absurd (j.2.trans o) l.not_ge⟩) _ this _
      ((harm.subset (sep_subset ..)).add ((Harmonic.of_analytic an ⟨_, negPower_pos a, fun _ => And.right⟩).const_mul (d * E))) z ⟨m, c.le.trans k⟩
    replace k := mul_le_mul_of_nonneg_left (neg_le_log₂ k) (mul_pos pos e).le
    refine ⟨𝒰, t, fun i => (m i).resolve_left fun k => ?_, f, h.mono fun z ⟨m, h⟩ => ⟨m.1, ?_⟩⟩
    · obtain ⟨z, one, m, h⟩ := ((f.eventually_norm i).and h).exists
      replace one : pw a = ‖g z‖₊ := eq_of_div_eq_one (by simpa [k] using one)
      simp only [← one, log_negPower] at h; linarith [top z m.1, congr($hd * E)]
    · linarith [top x w, mul_le_mul_of_nonneg_left (log_le_log₂ ((negPower_pos a).trans_le m.2) (bound z trivial)) (mul_pos pos e).le]
  have := edge.le (leg W b)
  simp only [nnnorm_div, nnnorm_scalar, div_le_one (negPower_pos _)] at this
  obtain ⟨𝒰, t, m, f, h⟩ := H _ (sep_subset ..) (fun x i z j => ⟨fun _ => r.trans_le' j.2, fun _ => r.trans_le' i.2⟩) _ this G (harm.subset (sep_subset ..)) y
    ⟨m, le_of_not_ge fun k => far ⟨y, m, k, by linarith⟩⟩
  refine ⟨𝒰, t, fun i => (m i).resolve_left fun k => ?_, f, h.mono fun z ⟨m, h⟩ => ⟨m.1, by linarith [top x w, show 0 ≤ d * |lg R + b| * E by positivity]⟩⟩
  obtain ⟨z, one, m, h⟩ := ((f.eventually_norm i).and h).exists
  exact far ⟨z, m.1, (eq_of_div_eq_one (by simpa [k] using one)).ge, h⟩

theorem peaks_of_fine {𝒜} (h : 𝒜 ∈ fine B) :
    ∃ C > 0, ∀ σ, ∀ E > 0, ∀ W ⊆ B, BddAbove (σ '' W) → (∀ V ⊆ W, V ∈ 𝒜 → Peaks V σ E) → Peaks W σ (C * E) :=
  let ⟨_, m, k⟩ := fine_iff.1 h
  (peaks_local m).imp fun _ => .imp_right fun h σ E e W l b H => h σ E e W l b fun V v a T e G o x m => H V v (k x (l (v m)) V (a x m)) T e G o x m

end SteinbergForms.Leaf.Potential
