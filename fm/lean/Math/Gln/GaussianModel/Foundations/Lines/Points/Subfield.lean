import Gln.GaussianModel.Foundations.Lines.Points.Division

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

theorem _root_.GaussianFoundations.Lines.Points.total_le_of_crossing {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} {T U : Tripod L i}
    {T' U' : Tripod L j} {D D' : ℝ → L} (d : T.IsGraph T' D) (d' : U.IsGraph U' D') (e : U.1 = T.1) (e' : U'.1 = T'.1) (hc : 0 ≤ c)
    (h : Disjoint (T.deg (2 * c)) (D c ⊓ D' c)) : total T.x T'.x (2 * c) ≤ D c ⊔ D' c := by
  have ne := d.ne
  have mono := monotone_total T.deg T'.mono
  suffices ∀ t, 2 * c ≤ t → T.strip T'.1 (2 * c) t ≤ D c ⊔ D' c from T.le_of_inf_total T'.1 fun t =>
    (le_inf (inf_le_right.trans (mono (le_max_left t _))) inf_le_left).trans (this _ (le_max_right _ _))
  intro t ht
  have rk' := d'.rk_total hc
  have hom' := d'.hom c
  rw [e, e'] at rk' hom'
  have split {X} (h : T.Hom T'.1 X) : X ⊓ total T.deg T'.deg t ≤ X ⊓ total T.deg T'.deg (2 * c) ⊔ T.strip T'.1 (2 * c) t := by
    rw [Graded.strip, inf_comm (total _ _ t), ← sup_inf_assoc_of_le _ (inf_le_right.trans (mono ht))]
    exact inf_le_inf_right _ ((h _).trans (sup_le_sup_left inf_le_right _))
  have small : rk {i, j} (D c ⊓ D' c ⊓ total T.deg T'.deg t) ≤ rk {i, j} (D (2 * c) ⊓ total T.deg T'.deg t) := by
    have l := (proj_le_self_iff (d.isCompl (2 * c))).1 (d.rem_total_deg (t := t) _ le_rfl)
    have := rk_mono {i, j} (sup_le le_sup_left ((inf_le_right (a := D c ⊓ D' c)).trans l))
    rwa [rk_sup_of_disjoint _ (h.mono (inf_le_right (a := total T.deg T'.deg t)) (inf_le_left (b := total T.deg T'.deg t))),
      rk_sup_of_disjoint _ (((d.isCompl (2 * c)).disjoint.inf_left' (total T.deg T'.deg t)).inf_right' (total T.deg T'.deg t)),
      add_le_add_iff_left, inf_comm _ (D (2 * c))] at this
  have l := sup_le_sup (split (d.hom c)) (split hom')
  rw [← sup_sup_distrib_right, Graded.strip] at l
  refine le_sup_right.trans ((eq_of_rk_le {i, j} l ?_).ge.trans (sup_le_sup inf_le_left inf_le_left))
  have add {X Y : L} (hX : FinRank {i, j} X) (hY : FinRank {i, j} Y) : rk {i, j} (X ⊔ Y) ≤ rk {i, j} X + rk {i, j} Y := by
    linarith [rk_sup_add_rk_inf {i, j} X Y, rk_nonneg {i, j} (X ⊓ Y)]
  have H := rk_sup_add_rk_inf {i, j} (D c ⊓ total T.deg T'.deg t) (D' c ⊓ total T.deg T'.deg t)
  rw [← inf_inf_distrib_right, d.rk_total hc, rk', max_eq_left (by linarith)] at H
  rw [d.rk_total (by linarith), max_eq_left (by linarith)] at small
  refine (add (by legs) (by legs)).trans ((add_le_add (add (by legs) (by legs)) (T.rk_strip T'.1 ne (by linarith) ht).le).trans ?_)
  rw [d.rk_total hc, rk', max_eq_left (by linarith)]
  linarith

def doubleTripod {a b b' : A.Point} (h : a ≠ b) (h' : a ≠ b') (n : b ≠ b') (k) : Tripod L (r, k) :=
  { a.graded k with
    m c := b.step k (c / 2) ⊓ b'.step k (c / 2)
    flag_m := IsFlag.div (u := fun c => b.step k c ⊓ b'.step k c)
      ⟨(b.flag k).anti.inf (b'.flag k).anti, fun h => by simp [(Point.flag _ k).top h]⟩ two_pos
    lies_m := by legs
    rank_eq t s c hs hc := by
      have := rank_steps k {0, 1, 2} ![a, b, b'] ![s, c / 2, c / 2] t (by simp [Set.InjOn]; grind) (by simp; grind)
      rw [Finset.iInf_insert, Finset.iInf_insert, Finset.iInf_singleton, ← inf_assoc] at this
      exact this.trans (by simp [sub_sub]) }

variable [Infinite A.Point]

theorem half_step_le {h : A.Point} (e : -1 * h + 1 = h) (d : ((A.about 1 0 one_ne_zero).tripod k).IsGraph (A.tripod l) D) (hc : 0 ≤ c) :
    h.step k (2 * c) ≤ A.diag k l c ⊔ D c := by
  have ne : k ≠ l := by simpa using d.ne
  have h₀ : h ≠ 0 := by rintro rfl; simp at e
  have h₁ : h ≠ 1 := by rintro rfl; simp at e
  obtain ⟨D', box, H⟩ := exists_affine (A := A) (α := -1) (by simp) 1 ne
  obtain rfl := d.unique (H one_ne_zero zero_ne_one (by simp) (by simp))
  have d₀ := (A.about h 0 h₀).isGraph ne
  have d₁ := H h₁ h₀ e.symm (by simp)
  refine le_trans ?_ (total_le_of_crossing d₀ d₁ rfl rfl hc ?_)
  · exact le_trans (by simp [(h.flag l).top]) (le_total_of_eq _ _ (add_zero _))
  have := (doubleTripod h₀ h₁ zero_ne_one k).disjoint_of_hom (doubleTripod h₀ h₁ zero_ne_one l) (Y := A.diag k l c ⊓ D c) d.ne
    ((h.graded k).hom_inf (h.graded l) d.ne (d₀.hom c) (d₁.hom c)) (fun δ _ => ?_) (sub_zero (2 * c)).le
  · rwa [(Graded.flag_x _).top le_rfl, inf_top_eq] at this
  have a (z : A.Point) := z.box ne ((2 * c - δ) / 2) (δ / 2)
  have b (z) := box z ((2 * c - δ) / 2) (δ / 2)
  rw [show (2 * c - δ) / 2 + δ / 2 = c by ring] at a b
  simp only [doubleTripod]
  rw [Exact.inf_sup {(r, k)}, Exact.inf_sup' {(r, l)}, Exact.inf_sup' {(r, l)}]
  exact le_inf (inf_le_inf (a 0) (by simpa using b 1)) (le_inf (inf_le_right.trans (by simpa using b 0)) (inf_le_left.trans (a 1)))

theorem exists_subfield (A : Line L r) [Infinite A.Point] {P : L → Prop} (hP : IsGround P)
    (h : ∀ k t, P ((A.tripod k).deg t) ∧ P ((A.tripod k).x t) ∧ P ((A.tripod k).m t)) :
    ∃ K : Subfield A.Point, ∀ a k, a ∈ K ↔ ∀ c, P (a.step k c) := by
  obtain ⟨K, mem⟩ : ∃ K : Set A.Point, ∀ a k, a ∈ K ↔ ∀ c, P (a.step k c) := by
    refine ⟨{a | ∀ k c, P (a.step k c)}, fun a k => ⟨(· k), fun H l => ?_⟩⟩
    obtain rfl | n := eq_or_ne l k
    exacts [H, (a.matching n).ground hP (Tripod.ground_graph _ _ hP (h l) (h k)) H]
  have zero : 0 ∈ K := (mem _ 0).2 fun c => (h 0 c).2.1
  have one : 1 ∈ K := (mem _ 0).2 fun c => (h 0 c).2.2
  have graph {b c} (n : b ≠ c) (hb : b ∈ K) (hc : c ∈ K) (k l) : ∀ t, P (((A.about b c n).tripod k).graph (A.tripod l) t) :=
    Tripod.ground_graph _ _ hP (fun t => ⟨(h k t).1, (mem b k).1 hb t, (mem c k).1 hc t⟩) (h l)
  have affine {b c} (n : b ≠ c) (hb : b ∈ K) (hc : c ∈ K) (z) : (c - b) * z + b ∈ K ↔ z ∈ K := by
    obtain ⟨e, he, rfl, rfl⟩ := exists_mem_symmetries n
    have m := he zero_ne_one n rfl rfl (show 0 ≠ 1 by decide) z
    rw [← symmetry_apply he, mem _ 1, mem _ 0]
    exact ⟨m.ground hP (by rw [Tripod.graph_comm]; exact graph n hb hc 1 0), m.symm.ground hP (graph n hb hc 1 0)⟩
  have mul {a b} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K := by
    obtain rfl | n := eq_or_ne 0 a
    · simpa
    · simpa using (affine n zero ha b).2 hb
  have inv (a) (ha : a ∈ K) : a⁻¹ ∈ K := by
    obtain rfl | n := eq_or_ne a 0
    · simpa
    · exact (affine n.symm zero ha _).1 (by simpa [n])
  have sub {a} (ha : a ∈ K) : 1 - a ∈ K := by simpa [neg_add_eq_sub] using (affine one_ne_zero one zero a).2 ha
  have half {z : A.Point} (e : -1 * z + 1 = z) : z ∈ K := (mem z 0).2 fun c => by
    obtain ⟨D, d⟩ := HasGraph.graph (A.hasGraph_about 1 0 one_ne_zero) 1 2
    have d₁ := A.isGraph (show 0 ≠ 1 by decide)
    have d₂ := A.isGraph (show 1 ≠ 2 by decide)
    rw [← z.step_max, (z.uniform 0).eq_spans d₁ (S := {(r, 1), (r, 2)}) (Z := fun ε => A.diag 1 2 (ε / 2) ⊔ D (ε / 2)) (by simp) (by simp)
      (fun _ => (d₂.lies _).sup (d.lies _)) (fun ε p top => ?_) (le_max_right c 0) fun ε p => ?_]
    · refine hP.iSup fun _ => hP.iSup fun _ => hP.span ((d₂.lies _).sup (d.lies _)) (hP.sup ?_ ?_) ?_
      · rw [d₂.eq_graph]; exact graph zero_ne_one zero one _ _ _
      · rw [d.eq_graph]; exact graph _ one zero _ _ _
      · rw [d₁.eq_graph]; exact graph zero_ne_one zero one _ _ _
    · have := sup_le (z.box (show 1 ≠ 2 by decide) (ε / 2 / 2) (ε / 2 / 2)) ((box_affine_iff d).2 (by rw [zero_sub, e]) _ _)
      rw [add_halves, top, top_le_iff, Exact.sup_eq_top {(r, 1)}] at this
      exact this.elim (z.step_ne_top _ (by positivity)) (z.step_ne_top _ (by positivity))
    · exact (z.box (by decide) _ _).trans (sup_le_sup_left (by simpa [mul_div_cancel₀] using half_step_le e d (half_pos p).le) _)
  have neg {a} (ha : a ∈ K) : -a ∈ K := by
    by_cases two : (2 : A.Point) = 0
    · convert ha using 1; linear_combination -a * two
    · convert mul (sub (inv _ (half (z := 2⁻¹) (by field_simp; ring)))) ha using 1; rw [inv_inv]; ring
  refine ⟨{ carrier := K, zero_mem' := zero, one_mem' := one, mul_mem' := mul, inv_mem' := inv, neg_mem' := neg, add_mem' := ?_ }, mem⟩
  intro a b ha hb
  obtain rfl | n := eq_or_ne a 0
  · simpa
  · convert mul ha (sub (neg (mul hb (inv a ha)))) using 1; field_simp; ring

end GaussianFoundations.Lines.Line
