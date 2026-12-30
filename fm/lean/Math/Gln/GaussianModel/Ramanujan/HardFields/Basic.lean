import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PartialBitMatrices
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.FourthMoment
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.SiteProjections
import Gln.GaussianModel.Ramanujan.Field.Defs

noncomputable section

namespace RamanujanBound

open GaussianFoundations Lin.Sub

variable {L : Lin} {p : ℕ}

instance HasChar.subquot [h : HasChar L p] {α : Type} [Finite α] (S : Subquot L α) : HasChar S.lin p := ⟨fun x => by
  obtain ⟨t, e⟩ := S.cls_surjective fun _ : Unit => x
  have : p • t = 0 := by ext; exact h.nsmul_eq_zero _
  simpa [e] using congr(S.cls $this ())⟩

instance HasChar.ultraproduct {I : Type} (𝒰 : Ultrafilter I) (K : I → Lin) [∀ i, Ranked (K i)] [h : ∀ i, HasChar (K i) p] :
    HasChar (Ultraproduct 𝒰 K) p :=
  hasChar_iff.2 (by simpa using congrArg (ultra 𝒰 K).lim (funext fun i => hasChar_iff.1 (h i)))

namespace HardFields

open Maass.HardSubspace₂.Scales
open Maass.HardSubspace₂.Copies (ofMatrix)

variable {A P Q ι κ M : Type} [AddCommGroup M] {w : ℝ}

def entries (g : Mat ι ι) : Matrix ι ι ℤ := .of fun k i => g.row k i

@[simp] theorem ofMatrix_entries [Fintype ι] (g : Mat ι ι) : ofMatrix (entries g) = g := Mat.ext fun x k => by
  rw [ofMatrix, Mat.of_app]; simp [entries, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

@[simp] theorem entries_ofMatrix [Fintype ι] (g : Matrix ι ι ℤ) : entries (ofMatrix g) = g := by
  classical ext; simp [entries, ofMatrix, Mat.of, Finsupp.single_apply]

def onPos (e : A ↪ P) (g : Mat (A → Bool) (A → Bool)) : Mat (P → Bool) (P → Bool) :=
  .of (fun v z => g.app (fun u => v (Function.extend e u z)) (z ∘ e)) fun f _ _ => g.app_natural f _ _

theorem onPos_app (e : A ↪ P) (g) (v : _ → M) : (onPos e g).app v = fun z => g.app (fun u => v (Function.extend e u z)) (z ∘ e) := Mat.of_app ..

theorem onPos_onPos (e : A ↪ P) (f : P ↪ Q) (g) : onPos f (onPos e g) = onPos (e.trans f) g := Mat.ext fun v z => by
  have : Function.extend f (z ∘ f) z = z := extend_eq (fun _ => rfl) fun _ _ => rfl
  simp only [onPos_app, extend_extend, this]; rfl

theorem onPos_pull (e : A ↪ P) {h : A → A} {k : P → P} (a : ∀ a, k (e a) = e (h a)) (b : ∀ p, (¬∃ a, e a = p) → k p = p) :
    onPos e (.pull (· ∘ h)) = .pull (· ∘ k) := Mat.ext fun v z => by
  simp only [onPos_app, Mat.pull_app]; congr 1
  exact extend_eq (by simp [a]) fun p n => by simp [b p n]

variable [Ranked L]

theorem whole_eq_disp_univ [Finite P] (y : SubspaceFlag₂ L (P → Bool)) : whole y = exchangeDisplacement y .univ := (congrArg measureRootMeanSquare (Maass.HardSubspace₂.SeparatingFlags₂.Flags.ex_univ y)).symm

theorem whole_rename [Finite ι] [Finite κ] (e : ι ≃ κ) (y : SubspaceFlag₂ L ι) : whole (y.map (rename e)) = whole y := by
  rw [whole, whole, ← gap_rename (e.prodCongr e)]
  congr 2 <;> ext t v <;> simp [e.surjective.forall]

theorem lowers_rename [Finite ι] [Finite κ] (e : ι ≃ κ) {y : SubspaceFlag₂ L ι} {g : Mat ι ι} {g' : Mat κ κ} (h : Lowers y g w)
    (k : ∀ (v : κ → L.M) i, g'.app v (e i) = g.app (fun i => v (e i)) i) : Lowers (y.map (rename e)) g' w := fun t v m => by
  simpa [k] using h t _ (mem_rename.1 m)

end HardFields

end RamanujanBound
