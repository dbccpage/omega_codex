import Gln.GaussianModel.Foundations.Lines.ConcreteLines.Field
import Gln.GaussianModel.Foundations.Lines.Frobenius.MainResults
import Gln.GaussianModel.Foundations.Lines.Closure.RichFields

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function Model Polynomial
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A : Flags Ω} {q : ℝ} {p n : ℕ}

theorem Line.Models.rescaled {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω} [∀ i, Nontrivial (E i).Sub] {r : N}
    {B : Line (Model E) r} (h : B.Models A) (hq : 0 < q) : (B.rescale q hq).Models (A.rescale q) := ⟨fun k => (h.tripod k).rescale q hq⟩

theorem card_pow_eq_self (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (h : 1 < p ^ n) : Nat.card {z : K // z ^ p ^ n = z} = p ^ n := by
  have s := galois_poly_separable (K := K) p (p ^ n) (dvd_pow_self p (by rintro rfl; simp at h))
  have c := card_rootSet_eq_natDegree (K := K) s (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K h, ← Nat.card_eq_fintype_card] at c
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)).trans c
  simp [mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero K h), sub_eq_zero]

namespace Flags
variable [A.IsLine]

theorem Descends.isAlgClosed (d : A.Descends A) : IsAlgClosed A.Point := by
  obtain ⟨B, h⟩ := A.exists_row
  have := h.closed d
  exact .of_ringEquiv _ _ h.exists_ringEquiv.choose.symm

theorem isAlgClosed_comp {Ω₁ Ω₂ : Lin} [Tensor Ω₁] [Complete Ω₁] [Tensor Ω₂] [Complete Ω₂] (j : SitedFieldEmbedding Ω Ω₁) (i : SitedFieldEmbedding Ω₁ Ω₂) :
    letI := IsLine.map (A := A.map j) i; IsAlgClosed ((A.map j).map i).Point ↔ IsAlgClosed (A.map (i.comp j)).Point := by
  have key (B B' : Flags Ω₂) (_ : B.IsLine) (_ : B'.IsLine) (e : B = B') : IsAlgClosed B.Point ↔ IsAlgClosed B'.Point := by subst e; rfl
  exact key _ _ _ _ (A.map_map j i)

variable (A) in
theorem exists_isAlgClosed : ∃ E : A.Extension, IsAlgClosed (A.map E.j).Point := by
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  by_cases rich : (⊤ : SubField Ω).Rich
  · obtain ⟨E, i, rfl, r, s⟩ := NewPoints.exists_rich_surjective_point_map A rich j
    have := IsLine.map (A := A.map E.j) i
    have := (A.isAlgClosed_comp E.j i).2 d.isAlgClosed
    obtain ⟨f, e⟩ := (A.map E.j).exists_incl i
    exact ⟨A.extension E.j fun _ => r, .of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, e ▸ s⟩).symm⟩
  · exact ⟨A.extension j (absurd · rich), d.isAlgClosed⟩

theorem IsGraph.box_affine {b c z w : A.Point} {L} (g : IsGraph (A.about b.step c.step) A L) (n : b ≠ c) :
    Box L w.step z.step ↔ w = (c - b) * z + b :=
  .trans ⟨fun x => ⟨L, g, x⟩, fun ⟨_, g', x⟩ => g'.unique (isLine_about n).tripod IsLine.tripod g ▸ x⟩ (affine_iff n)

theorem IsGraph.about_points {b c z z' w w' : A.Point} {L} (g : IsGraph (A.about b.step c.step) A L) (n : b ≠ c) (hw : w ≠ w') (hz : z ≠ z')
    (x : Box L w.step z.step) (x' : Box L w'.step z'.step) : IsGraph (A.about w.step w'.step) (A.about z.step z'.step) L := by
  obtain ⟨B, h⟩ := A.exists_row
  have k : (0 : Fin 8) ≠ 1 := by decide
  have d := (((h.about_point n).tripod 0).isGraph_iff (h.tripod 1) (by simp)).2 g
  exact (((h.about_point hw).tripod 0).isGraph_iff ((h.about_point hz).tripod 1) (by simp)).1 <|
    Line.isGraph_about d ((B.aboutEquiv ..).injective.ne (h.point.injective.ne hw)) (h.point.injective.ne hz)
      ((h.box_iff h k).2 x) ((h.box_iff h k).2 x')

theorem Iso.takes_affine {b c : A.Point} (g : Iso A (A.about b.step c.step)) (n : b ≠ c) (z : A.Point) :
    g.Takes z.step ((c - b) * z + b).step := by
  have := isLine_about n
  obtain ⟨L, l, t⟩ := g.exists_graph
  obtain ⟨D, d⟩ := IsLine.diagonal (A := A)
  let w := (c - b) * z + b
  refine (t z ⟨w.step, w.flag, w.corank, fun e => ?_⟩).2 ((l.box_affine n).2 rfl)
  exact (d.about n).unique this.tripod this.tripod e ▸ w.box d.toIsGraph

variable (A) in
theorem theorem1 : A.LinePointFieldStructure where
  zero := step_zero
  one := step_one
  graph _ _ := affine_iff
  subfield j := ⟨_, A.incl j, fun _ _ => by rw [incl_apply]; rfl⟩
  affine g := by
    obtain ⟨b, c, n, h, e⟩ := g.exists_iso
    exact ⟨c - b, b, sub_ne_zero.2 n.symm, fun z => (e ..).1 (h.takes_affine n z)⟩
  symmetry a b rich ha := by
    have n : b ≠ a + b := by simpa
    have := isLine_about n
    obtain ⟨L, l, -⟩ := (affine_iff n (z := 0)).2 rfl
    obtain ⟨Ω', _, _, j, g, u, r, strict⟩ := (HasGraph.symm ⟨L, l⟩).strict rich
    have n' : b.map j ≠ (a + b).map j := (Point.map_injective j).ne n
    obtain ⟨s, x, e⟩ := Iso.exists_symmetry (b := b.map j) (c := (a + b).map j) g n'
    refine ⟨A.extension j fun _ => r, s, u, x strict, fun z => ?_⟩
    have t := (e ..).1 (Iso.takes_affine (b := b.map j) (c := (a + b).map j) g n' z)
    rwa [← incl_apply, ← incl_apply, map_add, add_sub_cancel_right] at t
  root f h := let ⟨E, _⟩ := A.exists_isAlgClosed; ⟨E, IsAlgClosed.exists_eval₂_eq_zero _ f h.ne'⟩

def Point.rescale (z : A.Point) (hq : 0 < q) : (A.rescale q).Point where
  step c := z.step (c / q)
  flag := z.flag.div hq
  corank h := by rw [IsLine.tripod.unit_rescale hq]; exact (z.corank (by positivity)).trans (by congr 1; ring)
  box g := by
    obtain ⟨D, d⟩ := IsLine.diagonal (A := A)
    have t := IsLine.tripod (A := A)
    obtain rfl := g.unique (t.rescale hq) (t.rescale hq) (d.rescale t t hq)
    exact fun u v => by simpa [add_div] using z.box d.toIsGraph (u / q) (v / q)

theorem IsGraph.frobenius_of_infinite [Infinite A.Point] {L} (g : IsGraph (A.rescale q) A L) (one : 1 < q) :
    ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n ∧ ∀ z : A.Point, Box L (fun c => (z ^ p ^ n).step (c / q)) z.step := by
  obtain ⟨B, h⟩ := A.exists_row
  have := h.point.infinite_iff.1 ‹_›
  obtain ⟨e, he⟩ := h.exists_ringEquiv
  have d := (((h.rescaled (one_pos.trans one)).tripod 0).isGraph_iff (h.tripod 1) (by simp)).2 g
  obtain ⟨p, n, hp, c, hq, b⟩ := B.frobenius one d.symm
  refine ⟨p, n, hp, (e.toRingHom.charP_iff_charP p).2 c, hq, fun z => ((h.leg 0).box_iff (h.leg 1) (by simp)).1 fun u v => ?_⟩
  have := b (e z) v u
  rwa [← map_pow, he, h.step_point, h.step_point, add_comm, sup_comm] at this

theorem IsGraph.frobenius {L} (g : IsGraph (A.rescale q) A L) (one : 1 < q) :
    ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n ∧ ∀ z : A.Point, Box L (fun c => (z ^ p ^ n).step (c / q)) z.step := by
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  have := d.infinite
  have g' := (isGraph_map j).2 g
  obtain ⟨p, n, hp, c, hq, b⟩ := IsGraph.frobenius_of_infinite (A := A.map j) (q := q) g' one
  refine ⟨p, n, hp, ((A.incl j).charP_iff_charP p).2 c, hq, fun z => (box_map j).1 ?_⟩
  have := b (A.incl j z)
  simp only [← map_pow] at this; simp only [incl_apply] at this
  exact this

theorem hasGraph_of_charP (hp : p.Prime) (c : CharP A.Point p) (e : q = p ^ n) : HasGraph A (A.rescale q) := by
  have hq : 0 < q := e ▸ pow_pos (mod_cast hp.pos) n
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  obtain ⟨B, h⟩ := (A.map j).exists_row
  have := h.closed d
  have := ((h.exists_ringEquiv.choose.toRingHom.comp (A.incl j)).charP_iff_charP p).1 c
  exact (hasGraph_map j IsLine.tripod (IsLine.tripod.rescale hq)).1 ((h.hasGraph_iff (h.rescaled hq)).1 (B.hasGraph_of_charP hp hq e))

theorem HasGraph.charP (h : HasGraph A (A.rescale q)) (one : 1 < q) : ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n := by
  have := A.isLine_rescale (one_pos.trans one)
  obtain ⟨L, g⟩ := h.symm
  obtain ⟨p, n, hp, c, e, -⟩ := g.frobenius one
  exact ⟨p, n, hp, c, e⟩

theorem Iso.frobenius (g : Iso A (A.rescale q)) (one : 1 < q) :
    ∃ p n : ℕ, CharP A.Point p ∧ q = p ^ n ∧ ∀ z w : A.Point, (g.Takes z.step fun c => w.step (c / q)) ↔ z ^ p ^ n = w := by
  have hq := one_pos.trans one
  have := A.isLine_rescale hq
  obtain ⟨L, l, t⟩ := g.exists_graph
  obtain ⟨p, n, -, c, e, b⟩ := l.frobenius one
  obtain ⟨f, hf⟩ := Isom.exists_equiv l
  refine ⟨p, n, c, e, fun z w => (t z (w.rescale hq)).trans ⟨fun x => ?_, fun x => x ▸ b z⟩⟩
  have := f.injective (((hf ((z ^ p ^ n).rescale hq) z).1 (b z)).trans ((hf ..).1 x).symm)
  exact Point.ext (funext fun c => by simpa [Point.rescale, hq.ne'] using congrArg (·.step (c * q)) this)

variable (A) in
theorem theorem2 (one : 1 < q) : A.RescalingIsomorphismCriterion q :=
  have := A.isLine_rescale (one_pos.trans one)
  { necessary h := h.hasGraph.charP one
    sufficient rich hp c e := (hasGraph_of_charP hp c e).strict rich
    frobenius g := let ⟨p, n, _, e, t⟩ := g.frobenius one; ⟨p ^ n, by simpa, fun _ => (t ..).2 rfl⟩
    fixed h := by
      obtain ⟨E, ⟨g⟩⟩ : ∃ E : A.Extension, Nonempty (Iso (A.map E.j) ((A.map E.j).rescale q)) := by
        by_cases rich : (⊤ : SubField Ω).Rich
        · obtain ⟨_, _, _, j, g, -, r, -⟩ := h.hasGraph.strict rich; exact ⟨A.extension j fun _ => r, ⟨g⟩⟩
        · obtain ⟨_, _, _, j, g⟩ := h; exact ⟨A.extension j (absurd · rich), g⟩
      obtain ⟨F, c⟩ := (A.map E.j).exists_isAlgClosed
      have := (A.isAlgClosed_comp E.j F.j).1 c
      refine ⟨A.extension (F.j.comp E.j) (F.rich ∘ E.rich),
        (A.map_map E.j F.j).subst (motive := fun B => Nonempty (Iso B (B.rescale q))) ⟨(g.exists_map F.j).choose⟩, fun g => ?_⟩
      obtain ⟨p, n, _, e, t⟩ := g.frobenius one
      simp only [t]
      rw [card_pow_eq_self _ (by exact_mod_cast e ▸ one), e, Nat.cast_pow] }

end Flags
end GaussianFoundations.Lines
