import Gln.GaussianModel.Foundations.Lines.Points.Isomorphisms
import Gln.GaussianModel.Foundations.Lines.Points.SharplyTwoTransitive

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

def _root_.GaussianFoundations.Lines.Points.ringEquivOfAffine {K K' : Type} [Field K] [Field K'] (e : K ≃ K') (e₀ : e 0 = 0)
    (h : ∀ b c z, e ((c - b) * z + b) = (e c - e b) * e z + e b) : K ≃+* K' where
  toEquiv := e
  map_mul' a b := by simpa [e₀] using h 0 a b
  map_add' a b := by
    change e (a + b) = e a + e b
    have mul (a b) : e (a * b) = e a * e b := by simpa [e₀] using h 0 a b
    have sub {c} (n : c ≠ 0) (b) : e (c - b) = e c - e b := by
      obtain ⟨z, rfl⟩ : c ∣ b := (IsUnit.mk0 c n).dvd
      simpa [e₀, mul, neg_add_eq_sub] using h c 0 z
    obtain ⟨c, hc⟩ := e.surjective (e a + e b)
    by_cases n : c = 0
    · by_cases m : a + b = 0
      · rw [m, ← hc, n]
      · rw [← sub_eq_iff_eq_add, ← sub m, add_sub_cancel_right]
    · rw [← hc, e.apply_eq_iff_eq, ← eq_sub_iff_add_eq, ← e.apply_eq_iff_eq, sub n, hc, add_sub_cancel_right]

theorem hasGraph_about_zero {a : A.Point} (h : 0 ≠ a) : (A.about 0 a h).HasGraph A := by
  obtain ⟨g, hg⟩ := Point.exists_scaling (Point.apart h) (k := 0) (l := 1) (by decide)
  obtain ⟨D, d, -⟩ := hg.exists_graph (A.isGraph (l := 1) (by decide))
  exact hasGraph_of (A := A.about 0 a h) d

theorem hasGraph_about (A : Line L r) (a b : A.Point) (h : a ≠ b) [Infinite A.Point] : (A.about a b h).HasGraph A := by
  classical
  have same {a b c} (h : a ≠ b) (h' : a ≠ c) : (A.about a b h).HasGraph (A.about a c h') :=
    hasGraph_about_zero (A := A.about a c h') ((A.aboutEquiv a c h').injective.ne h)
  obtain ⟨c, ca, c₀⟩ : ∃ c, c ≠ a ∧ c ≠ 0 := by simpa using Infinite.exists_notMem_finset (α := A.Point) {a, 0}
  obtain ⟨D, d⟩ := HasGraph.graph (same ca c₀) 0 1
  have : (A.about a c ca.symm).HasGraph (A.about 0 c c₀.symm) := hasGraph_of (d.flip (straight_of d))
  intro k l
  exact HasGraph.trans (same h ca.symm) (HasGraph.trans this (hasGraph_about_zero _))

def symmetries (A : Line L r) : Subgroup (Equiv.Perm A.Point) where
  carrier := {e | IsInduced e}
  one_mem' := isInduced_about zero_ne_one
  mul_mem' h h' := IsInduced.trans h' h
  inv_mem' h := IsInduced.symm h

theorem symmetries_comm {e f} (he : e ∈ A.symmetries) (hf : f ∈ A.symmetries) {a} (ea : e a = a) (fa : f a = a) (b) :
    e (f b) = f (e b) := by
  obtain rfl | n := eq_or_ne a b
  · rw [fa, ea, fa]
  have ne {e : Equiv.Perm A.Point} (ea : e a = a) {b} (n : a ≠ b) : a ≠ e b := ea ▸ e.injective.ne n
  obtain ⟨g, hg⟩ := Corr.exists_scaling {(r, 1)} ((A.about a b n).tripod 2) (a.graded 0) ((A.about a _ (ne fa n)).tripod 2) rfl
  have iso {e} (he : e ∈ A.symmetries) (ea : e a = a) :
      g.IsIso ((A.about a _ (ne ea n)).tripod 0) ((A.about a _ (ne ea (ne fa n))).tripod 0) :=
    have m := (he n (ne ea n) ea rfl (show 2 ≠ 0 by decide) (f b)).symm
    hg rfl rfl m.isGraph m.box
  have := (A.symmetries.one_mem n n rfl rfl (show 1 ≠ 0 by decide) (e b)).symm.carries
    (hf n (ne fa n) fa rfl (show 1 ≠ 0 by decide) (e b)).symm (iso (one_mem _) rfl) rfl
  exact Point.step_injective 0 (funext fun c => g.unique ((iso he ea).m c) (this c))

theorem exists_mem_symmetries [Infinite A.Point] {a b : A.Point} (h : a ≠ b) : ∃ e ∈ A.symmetries, e 0 = a ∧ e 1 = b :=
  ⟨((A.aboutEquiv a b h).trans (HasGraph.equiv (A.hasGraph_about a b h))).symm,
    IsInduced.symm (IsInduced.trans (isInduced_about h) (HasGraph.isInduced _)), by simp only [Equiv.symm_apply_eq]; simp⟩

theorem isSharp (A : Line L r) [Infinite A.Point] : IsSharp A.symmetries A.Point where
  two h h' := by
    obtain ⟨e, he, rfl, rfl⟩ := exists_mem_symmetries h
    obtain ⟨f, hf, rfl, rfl⟩ := exists_mem_symmetries h'
    exact ⟨⟨f * e⁻¹, mul_mem hf (inv_mem he)⟩, by simp⟩
  ext {_ _ e f} n ha hb := Subtype.ext (IsInduced.ext e.2 f.2 n ha hb)
  comm {_ e f} ea fa := Subtype.ext (Equiv.ext (symmetries_comm e.2 f.2 ea fa))

instance [Infinite A.Point] : Field A.Point := A.isSharp.field

section
variable [Infinite A.Point] [Infinite A'.Point]

theorem symmetry_apply {e} (h : e ∈ A.symmetries) (z) : e z = (e 1 - e 0) * z + e 0 := A.isSharp.smul_eq ⟨e, h⟩ z

theorem affine_mem_symmetries {α : A.Point} (hα : α ≠ 0) (β) : ∃ e ∈ A.symmetries, ∀ z, e z = α * z + β := by
  obtain ⟨e, he, e₀, e₁⟩ := exists_mem_symmetries (a := β) (b := α + β) (by simpa)
  exact ⟨e, he, fun z => by rw [symmetry_apply he, e₀, e₁, add_sub_cancel_right]⟩

namespace IsInduced
variable {e : A.Point ≃ A'.Point} (h : IsInduced e) (e₀ : e 0 = 0) (e₁ : e 1 = 1)
include h e₀ e₁

theorem map_affine (b c z) : e ((c - b) * z + b) = (e c - e b) * e z + e b := by
  obtain rfl | n := eq_or_ne b c
  · simp
  obtain ⟨f, hf, rfl, rfl⟩ := exists_mem_symmetries n
  rw [← symmetry_apply hf]
  simpa [← e₀, ← e₁] using symmetry_apply (e := e.symm.trans (f.trans e)) (trans (symm h) (trans hf h)) (e z)

end IsInduced

def HasGraph.ringEquiv (h : A.HasGraph A') : A.Point ≃+* A'.Point :=
  ringEquivOfAffine (equiv h) (equiv_zero h) (IsInduced.map_affine (isInduced h) (equiv_zero h) (equiv_one h))

@[simp] theorem HasGraph.ringEquiv_apply (h : A.HasGraph A') (a) : ringEquiv h a = equiv h a := rfl

theorem exists_affine {α : A.Point} (hα : α ≠ 0) (β : A.Point) (ne : k ≠ l) : ∃ D, (∀ z, Box D ((α * z + β).step k) (z.step l)) ∧
    ∀ {y y' z z'} (h : y ≠ y') (h' : z ≠ z'), y = α * z + β → y' = α * z' + β →
      ((A.about y y' h).tripod k).IsGraph ((A.about z z' h').tripod l) D := by
  obtain ⟨e, he, ez⟩ := affine_mem_symmetries hα β
  obtain ⟨D, box, d⟩ := IsInduced.exists_graph he ne.symm
  simp only [← ez]
  exact ⟨D, fun z => box_symm (box z), fun h h' a b => (d h' h a.symm b.symm).symm⟩

theorem box_affine_iff {b c z z' : A.Point} {h : b ≠ c} (d : ((A.about b c h).tripod k).IsGraph (A.tripod l) D) :
    Box D (z'.step k) (z.step l) ↔ z' = (c - b) * z + b := by
  obtain ⟨D', box, d'⟩ := exists_affine (k := k) (l := l) (sub_ne_zero.2 h.symm) b (by simpa using d.ne)
  obtain rfl := d.unique (d' h zero_ne_one (by simp) (by simp))
  exact ⟨fun box' => Point.step_injective k
    ((Matches.of d (z'.uniform k) (z.uniform l) box').unique (.of d (((c - b) * z + b).uniform k) (z.uniform l) (box z))), fun e => e ▸ box z⟩
end

section
variable (A) (q : ℝ) (hq : 0 < q)

def rescaleEquiv : A.Point ≃ (A.rescale q hq).Point where
  toFun z := ⟨fun k c => z.step k (c / q), fun k => (z.flag k).div hq, fun k _ => z.lies k _,
    fun k c hc => by rw [z.corank k (by positivity), rescale_unit]; congr 1; ring,
    fun h u v => by simpa [add_div] using z.box h (u / q) (v / q)⟩
  invFun z := ⟨fun k c => z.step k (c * q), fun k => by simpa using (z.flag k).div (inv_pos.2 hq), fun k _ => z.lies k _,
    fun k c hc => by rw [z.corank k (by positivity), rescale_unit]; congr 1; field_simp,
    fun h u v => by simpa [add_div, hq.ne'] using z.box h (u * q) (v * q)⟩
  left_inv z := Point.ext (by simp [hq.ne'])
  right_inv z := Point.ext (by simp [hq.ne'])

@[simp] theorem rescaleEquiv_step (z k c) : (A.rescaleEquiv q hq z).step k c = z.step k (c / q) := rfl
@[simp] theorem rescaleEquiv_symm_step (z k c) : ((A.rescaleEquiv q hq).symm z).step k c = z.step k (c * q) := rfl
@[simp] theorem rescaleEquiv_zero : A.rescaleEquiv q hq 0 = 0 := rfl
@[simp] theorem rescaleEquiv_one : A.rescaleEquiv q hq 1 = 1 := rfl

instance [Infinite A.Point] : Infinite (A.rescale q hq).Point := (A.rescaleEquiv q hq).infinite_iff.1 ‹_›

instance [H : A.Closed] : (A.rescale q hq).Closed :=
  ⟨inferInstance, fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (H.exists_point h₁ h₂ h₃
    (fun c hc => by simpa [rem, hq.ne'] using h₄ _ (mul_pos hc hq)) h₅ h₆ (div_pos h₇ hq) h₈).imp' (A.rescaleEquiv q hq) fun _ => id⟩

theorem rescale_mem_symmetries {e} (h : e ∈ A.symmetries) : (A.rescaleEquiv q hq).permCongr e ∈ (A.rescale q hq).symmetries := by
  intro a b a' b' n n' ha hb k l ne z
  obtain ⟨a, rfl⟩ := (A.rescaleEquiv q hq).surjective a
  obtain ⟨b, rfl⟩ := (A.rescaleEquiv q hq).surjective b
  obtain ⟨z, rfl⟩ := (A.rescaleEquiv q hq).surjective z
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at ha hb ⊢
  subst ha hb
  have m := h (ne_of_apply_ne _ n) (ne_of_apply_ne _ n') rfl rfl ne z
  exact .of (m.isGraph.rescale hq) ((A.rescaleEquiv q hq z).uniform k) ((A.rescaleEquiv q hq (e z)).uniform l)
    fun u v => by simpa [add_div] using m.box (u / q) (v / q)

variable [Infinite A.Point]

theorem rescaleEquiv_affine (b c z) : letI e := A.rescaleEquiv q hq; e ((c - b) * z + b) = (e c - e b) * e z + e b := by
  obtain rfl | n := eq_or_ne b c
  · simp
  obtain ⟨f, hf, rfl, rfl⟩ := exists_mem_symmetries n
  have := symmetry_apply (A.rescale_mem_symmetries q hq hf) (A.rescaleEquiv q hq z)
  rw [← symmetry_apply hf]
  simpa only [← rescaleEquiv_zero, ← rescaleEquiv_one, Equiv.permCongr_apply, Equiv.symm_apply_apply] using this

def rescaleRingEquiv : A.Point ≃+* (A.rescale q hq).Point := ringEquivOfAffine (A.rescaleEquiv q hq) rfl (A.rescaleEquiv_affine q hq)

@[simp] theorem rescaleRingEquiv_apply (z) : A.rescaleRingEquiv q hq z = A.rescaleEquiv q hq z := rfl
end

protected theorem HasGraph.rescale (h : A.HasGraph A') (q : ℝ) (hq : 0 < q) : (A.rescale q hq).HasGraph (A'.rescale q hq) :=
  fun n => (h n).elim fun _ d => ⟨_, d.rescale hq⟩

end GaussianFoundations.Lines.Line
