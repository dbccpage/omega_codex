import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.SubquotientProduct
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Main
import Gln.GaussianModel.RationalPoints.ProfileCalculus.SymmetryLeadingTerms
import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelSlopes
import Mathlib.Algebra.DualNumber

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset Lin.Sub Rules
variable {L : Lin} [World L] {Λ : Type} [DecidableEq Λ]

structure Within (A B : L.Sub Unit) (u r : ℝ) : Prop where
  isSubbundlePair₃ : IsSubbundlePair A B
  le : SlopesLe 0 A B u
  ge : SlopesGe 0 A B (u - r)

theorem Within.neutral {A B : L.Sub Unit} (a : Neutral A) (b : Neutral B) (l : A ≤ B) : Within A B 0 0 :=
  ⟨⟨a.1, b.1, l⟩, by simpa using SlopesLe.of_neutral (D := 0) (V := 0) a (fun _ => le_rfl) B,
    by simpa using SlopesGe.of_neutral (D := 0) (V := 0) b (fun _ => le_rfl) A⟩

def character (A B : L.Sub Unit) : DualNumber ℝ := .inl (rk B - rk A) + .inr (ht A - ht B)

@[simp] theorem fst_character (A B : L.Sub Unit) : (character A B).fst = rk B - rk A := by simp [character]
@[simp] theorem snd_character (A B : L.Sub Unit) : (character A B).snd = ht A - ht B := by simp [character]

def floor (s : Finset Λ) (A B : Λ → L.Sub Unit) : L.Sub Unit := s.sup fun ℓ => A ℓ ⊓ s.inf B

theorem product {S : Λ → Set Site} {A B : Λ → L.Sub Unit} {u r : Λ → ℝ} (d : Pairwise fun a b => Disjoint (S a) (S b)) (a : ∀ ℓ, On (S ℓ) (A ℓ))
    (b : ∀ ℓ, On (S ℓ) (B ℓ)) (w : ∀ ℓ, Within (A ℓ) (B ℓ) (u ℓ) (r ℓ)) (s : Finset Λ) :
    Within (floor s A B) (s.inf B) (∑ ℓ ∈ s, u ℓ) (∑ ℓ ∈ s, r ℓ) ∧ character (floor s A B) (s.inf B) = ∏ ℓ ∈ s, character (A ℓ) (B ℓ) := by
  induction s using Finset.induction with
  | empty => exact ⟨.neutral (Class.bot _) (Class.top _) bot_le, by ext <;> simp [floor]⟩
  | insert ℓ s m ih =>
    have o {j} (k : j ∈ s) := (d (ne_of_mem_of_not_mem k m)).subset_compl_right
    have y : On (S ℓ)ᶜ (s.inf B) := Class.finsetInf _ fun j k => On.mono (b j) (o k)
    have x (j) (k : j ∈ s) := Class.inf _ (On.mono (a j) (o k)) y
    have p := adds_inf (w ℓ).isSubbundlePair₃ ih.1.isSubbundlePair₃ (On.indep_compl (Class.prod _ (a ℓ) (b ℓ)) (Class.prod _ (Class.finsetSup _ x) y))
    have e : floor (insert ℓ s) A B = A ℓ ⊓ s.inf B ⊔ B ℓ ⊓ floor s A B := by
      rw [floor, floor, isProduct_inf.flip.finsetSup fun j k => On.indep_compl (b ℓ) (x j k), sup_insert, inf_insert, ← inf_assoc, inf_eq_left.2 (w ℓ).isSubbundlePair₃.le]
      simp only [inf_left_comm]
    rw [e, inf_insert, sum_insert m, sum_insert m, prod_insert m, ← ih.2]
    refine ⟨⟨p.isSubbundlePair_tensor, p.le (w ℓ).le ih.1.le, (p.ge (w ℓ).ge ih.1.ge).mono (by linarith)⟩, TrivSqZeroExt.ext ?_ ?_⟩
    · have z : On (S ℓ)ᶜ (floor s A B) := Class.finsetSup _ x
      simp only [fst_character, TrivSqZeroExt.fst_mul]
      rw [sup_comm, isProduct_inf.rk_sup (On.indep_compl (a ℓ) y) (On.indep_compl (a ℓ) z) (On.indep_compl (b ℓ) z) (w ℓ).isSubbundlePair₃.le ih.1.isSubbundlePair₃.le,
        (On.indep_compl (b ℓ) y).rk_inf]
      ring
    · simp only [snd_character, DualNumber.snd_mul, fst_character, p.ht_eq]; ring

theorem snd_prod {f : Λ → DualNumber ℝ} {g : Λ → ℝ} (e : ∀ ℓ, (f ℓ).snd = (f ℓ).fst * g ℓ) (s : Finset Λ) :
    (∏ ℓ ∈ s, f ℓ).snd = (∏ ℓ ∈ s, f ℓ).fst * ∑ ℓ ∈ s, g ℓ := by
  induction s using Finset.induction with
  | empty => simp
  | insert ℓ s m ih => rw [prod_insert m, sum_insert m, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, ih, e]; ring

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] (b : WeightedConfiguration.Bond c.spectrum) {F G : Axis c} {D : Z → ℝ}

def reach (x : c.spectrum.N) : ℝ := 2 * WeightedConfiguration.spread (ℝ ∙ x) * ‖x‖ ^ 2

theorem reach_nonneg (x : c.spectrum.N) : 0 ≤ reach x := by have := WeightedConfiguration.spread_nonneg (ℝ ∙ x); unfold reach; positivity

theorem bond_slopes (d : Disjoint F.sites G.sites) (div : c.spectrum.Divisor D) (f : 1 ≤ F.width) (g : 1 + mass D ≤ G.width) {T B : L.Sub Unit}
    (t : T = G.K D ⊓ G.T (1 + mass D)) (e : B = G.Γ (F.K b.ψ) ⊓ (T ⊓ F.T 1)) :
    Within ⊥ B (-comass D) (reach (c.spectrum.classOf D)) ∧ Within B T (-comass D) (reach (c.spectrum.classOf D)) ∧
      ht B = rk B * (comass D + b.a * ‖c.spectrum.classOf D‖ ^ 2 / b.rank) := by
  let m : WeightedConfiguration.Matching Bool := ⟨not, by simp, 1, by simp, by simp⟩
  have fit (s) : WeightedConfiguration.Fits (cond · G F) s m.w (cond · D 0) :=
    ⟨by rintro ⟨⟩ - ⟨⟩ - <;> simp [d, d.symm], by rintro ⟨⟩ -; exacts [.zero, div], by rintro ⟨⟩ - <;> simpa [m]⟩
  have amb : WeightedConfiguration.ambient (cond · G F) univ m.w (cond · D 0) = T ⊓ F.T 1 := by simp [WeightedConfiguration.ambient, m, t]
  have top : WeightedConfiguration.ambient (cond · G F) {true} m.w (cond · D 0) = T := by simp [WeightedConfiguration.ambient, m, t]
  have gas : (b.gas m).along (cond · G F) univ (cond · D 0) = B := by
    rw [e, ← amb]; refine congrArg (· ⊓ _) ?_
    simp [WeightedConfiguration.states, WeightedConfiguration.Bond.gas, m, Axis.symm d b.divisor.smooth.isOpen, b.adj]
  have ge (s) := b.slopesGe (V := ℝ ∙ c.spectrum.classOf D) (fit s) (by rintro ⟨⟩ - <;> simp)
  have ge₁ := (ge univ).1
  have ge₂ := (ge {true}).2
  have q := WeightedConfiguration.subquotient_along_ambient (g := b.gas m) (fit univ)
  have le₁ := WeightedConfiguration.slopesLe_quot (b.room m univ) (fit univ)
  have le₂ := WeightedConfiguration.slopesLe_ambient (fit {true})
  have r := WeightedConfiguration.rk_along (b.room m univ) (fit univ)
  have h := WeightedConfiguration.ht_along (b.room m univ) (fit univ)
  have k := b.chern_bondConfiguration (m := m) (s := univ) (fun _ _ => mem_univ _) (c.spectrum.classOf ∘ (cond · D 0))
  have pos := b.rank_bondConfiguration_pos (m := m) (s := univ) fun _ _ => mem_univ _
  simp only [gas, top, show (b.gas m).w = m.w from rfl, amb, Fintype.sum_bool, Fintype.prod_bool, sum_singleton, cond_true, cond_false, comass_zero, add_zero]
    at ge₁ ge₂ q le₁ le₂ r h
  have bdl : Bdl T := t ▸ G.bundle_kernel_inf_truncation div.smooth _
  have n := c.C.neutral (F.const_T 1)
  have le₃ := (adds_inf (isSubbundlePair_bot bdl) (isSubbundlePair_top n.1) (On.indep (S := G.sites) (T := F.sites) (by rw [t]; in_class) (by in_class) d.symm)).le le₂
    (Within.neutral n (Class.top _) le_top).le
  refine ⟨⟨isSubbundlePair_bot q.1, le₂.sub (q.le.trans inf_le_left), by simpa [m, reach] using ge₁⟩,
    ⟨⟨q.1, bdl, q.le.trans inf_le_left⟩, le₁.trans (by simpa using le₃) q ⟨q.2, bdl, inf_le_left⟩, by simpa [m, reach] using ge₂.quot (X := B) bot_le⟩, ?_⟩
  rw [WeightedConfiguration.chern, Form.smul_apply, inv_mul_eq_iff_eq_mul₀ pos.ne'] at k
  rw [k, ← r] at h
  refine mul_left_cancel₀ (mul_pos G.width_pos F.width_pos).ne' (h.trans ?_)
  simp [m]; ring

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
