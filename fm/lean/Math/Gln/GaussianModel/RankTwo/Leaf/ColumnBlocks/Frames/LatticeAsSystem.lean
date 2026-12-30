import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.SectionsOfGivenExponent
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.GeneralSections
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GeneralSectionMultiplication
import Gln.GaussianModel.RankTwo.Congruence.Rows.ExponentIncrease

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A A' : P → K.Sub Unit} {M J J' Y : K.Mod Unit} {N E C D : K.Sub Unit}
  {X X' T T' : Samp K P} {U : Set P} {S : Set Site} {s s' r r' θ ε ε' Λ L : ℝ}

structure Form (A : P → K.Sub Unit) (J : K.Mod Unit) (T : Samp K P) : Prop where
  hasLim : HasLim A
  bounded : J ≲ ball 0
  le (z) : A z ≤ span J
  eq : ∃ (E : K.Sub Unit) (b : Basis J E), sampledSystem₂ E (fun z => b.rel.relPreimage (A z)) = T

theorem relImage_relSymm (R : K.Sub (Unit ⊕ Unit)) (D) : R.relSymm.relImage D = R.relPreimage D := by ext; simp

theorem exists_sites (R : K.Sub (Unit ⊕ Unit)) (A : P → K.Sub Unit) [h : HasLim A] : ∃ S : Set Site, S.Countable ∧ On S R ∧ ∀ z, On S (A z) :=
  have ⟨⟨S, s, a⟩, T, t, n⟩ := And.intro h.out (Site.exists_large (eventually_on R)); ⟨S ∪ T, s.union t, On.inr n, fun z => On.inl (a z)⟩

theorem span_eq (hi : J ≤ lat N) (lo : twist s (lat N) ≤ J) : span J = N := by simpa using (span.mono hi).antisymm (by simpa using span.mono lo)

theorem form_self (X : Samp K P) : Form X.kernel (lat X.source) X := by
  refine ⟨inferInstance, by within, by simp, X.source, ⟨_, (graphIso_refl X.source).1, (graphIso_refl X.source).2, ?_⟩, .trans (sampled_congr fun z => ?_) X.sampled_source_kernel⟩
  · ext; simp [lat, and_comm]
  · rw [← inf_left_idem X.source (X.kernel z)]; congr 1; ext; simpa using fun h => X.kernel_le z h

theorem gap_down (b : Basis M E) (v : M ≲ ball 0) (l : Y ≤ M) (j : J ≲ M := by within) (u : Y ≲ J := by within) :
    gap w (fun z => b.rel.relPreimage (A z)) (b.down Y) (b.down J) = gap w A Y J := w.congr fun _ => by
  rw [← b.down_sub, ← b.down_sup (span_le_iff.1 j.span_le), b.len_down (span.mono l) (by simp [core_eq_bot v])]

theorem exists_form (X : Samp K P) (hi : J ≤ lat X.source) (lo : twist s (lat X.source) ≤ J) : ∃ T, X.Iso T ∧ Form X.kernel J T := by
  have e := span_eq hi lo
  have v : J ≲ ball 0 := by within
  obtain ⟨b⟩ := nonempty_basis_span J
  have i := b.iso.symm
  rw [core_eq_bot v] at i
  exact ⟨_, by simpa only [e, X.sampled_source_kernel, relImage_relSymm] using! Samp.iso_sampled_relImage i X.kernel, inferInstance, v, by simp [e], _, b, rfl⟩

theorem preimage_top (b : Basis J E) : b.rel.relPreimage ⊤ = E := .trans (by ext; simp [relPreimage]) b.source

theorem preimage_inf (b : Basis J E) (v : J ≲ ball 0) (o : On S b.rel) (c : On Sᶜ C) (D) : b.rel.relPreimage (D ⊓ C) = b.rel.relPreimage D ⊓ C := by
  have i := b.iso.symm
  have : On S b.rel.relSymm := Class.comap _ o
  rw [core_eq_bot v] at i
  simpa [relImage_relSymm] using relImage_inf_pow (Z := C) i (by sites) D

theorem preimage_span_inf (b : Basis J E) (D) : b.rel.relPreimage (span J ⊓ D) = b.rel.relPreimage D := by
  simpa only [relImage_relSymm] using relImage_source_inf b.iso.symm D

theorem preimage_sup (b : Basis J E) (v : J ≲ ball 0) (o : On S b.rel) (c : On Sᶜ C) (l : D ≤ span J) :
    b.rel.relPreimage (D ⊔ C) = (b.rel.relPreimage D ⊔ C) ⊓ E := by
  have h := congrArg (span ·) (b.down_sup (sub.mono l) (sub (⊤ ⊓ C)))
  simp only [b.span_down, Hom.map_sup, span_sub, preimage_inf b v o c] at h
  simpa [preimage_top, sup_inf_assoc_of_le, inf_comm E] using h

namespace Form
variable (h : Form A J T)
include h

theorem hullAt (w θ Λ) : T.hullAt w θ Λ = w.hullAt θ Λ J A := by
  obtain ⟨_, -, -, E, b, rfl⟩ := h; rw [Samp.hullAt_sampled, Weight.hullAt_down]

theorem copy (g) : Form (fun z => perm g (A z)) (move g J) T := by
  obtain ⟨_, v, l, E, b, rfl⟩ := h
  exact ⟨inferInstance, by simpa using v.move g, fun z => by simpa using (perm g).mono (l z), _, b.copy g rfl rfl, by rw [← sampled_perm g E]; simp⟩

theorem mul (k : Form A' J' T') : ∃ g S, Lies S J ∧ (∀ z, On S (A z)) ∧ Lies Sᶜ (move g J') ∧ (∀ z, On Sᶜ (perm g (A' z))) ∧
    Form (fun z => span (J * move g J') ⊓ (A z ⊔ perm g (A' z))) (J * move g J') (T * T') := by
  obtain ⟨⟨_, v, l, E, b, rfl⟩, _, v', l', E', b', rfl⟩ := And.intro h k
  obtain ⟨⟨S, c, o, a⟩, S', c', o', a'⟩ := And.intro (exists_sites b.rel A) (exists_sites b'.rel A')
  obtain ⟨g, d⟩ := Site.exists_disjoint c' c
  replace a' (z) := On.compl (On.image (a' z) g) d
  replace l' (z) : perm g (A' z) ≤ span (move g J') := by simpa using (perm g).mono (l' z)
  replace v' : move g J' ≲ ball 0 := by simpa using v'.move g
  obtain ⟨F, β, o', e⟩ : ∃ (F : K.Sub Unit) (β : Basis (move g J') F), On Sᶜ β.rel ∧
      sampledSystem₂ E' (fun z => b'.rel.relPreimage (A' z)) = sampledSystem₂ F fun z => β.rel.relPreimage (perm g (A' z)) :=
    ⟨_, b'.copy g rfl rfl, On.compl (On.image o' g) d, by rw [← sampled_perm g E']; simp⟩
  have n : On S E := b.source ▸ Class.map _ o
  have n' : On Sᶜ F := β.source ▸ Class.map _ o'
  have j : Lies S J := b.up_lat ▸ b.lies_up o (lies_lat.2 n)
  have j' : Lies Sᶜ (move g J') := β.up_lat ▸ β.lies_up o' (lies_lat.2 n')
  have pre (D) : (β.rel.relComp b.rel).relPreimage D = b.rel.relPreimage (β.rel.relPreimage D) := by ext; simp
  refine ⟨g, S, j, a, j', a', inferInstance, by simpa using v.mul v', fun _ => inf_le_left, E ⊓ F, ⟨β.rel.relComp b.rel, ?_, ?_, ?_⟩, ?_⟩
  · have h := preimage_inf b v o n' ⊤
    rw [preimage_top, top_inf_eq] at h
    rw [← h, ← congrArg b.rel.relPreimage (preimage_top β), ← pre]; simp [relPreimage]
  · have h := pre ⊥
    nth_rw 2 [← core_eq_bot v'] at h
    rw [β.relPreimage_core, show b.rel.relPreimage ⊥ = ⊥ by simpa only [core_eq_bot v] using b.relPreimage_core] at h
    generalize β.rel.relComp b.rel = R at h
    exact .trans (by ext; simp; rfl) h
  · rw [mul_comm, ← Heights.Complete.up_eq_mul β v' o' j]; simp [Basis.up, relImage_relComp, b.image]
  · rw [e, sampledSystem_mul n (by sites) n' (by sites)]
    refine sampled_congr fun z => ?_
    rw [pre, span_mul, inf_assoc (span J), inf_comm (span J), preimage_inf β v' o' (by sites), sup_comm (A z), preimage_span_inf,
      preimage_sup β v' o' (by sites) (l' z), inf_comm _ (span J), preimage_span_inf, preimage_inf b v o n', sup_comm _ (A z), preimage_sup b v o (by sites) (l z)]
    order

end Form
end RankTwoForms.Leaf.Near
