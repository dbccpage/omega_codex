import Gln.Reciprocity.FontaineMazur.Boxes.Defs

noncomputable section

open Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B}

def slope (ι : InfinitePlace B.E) (w : ℕ) (X : ℝ) (a : 𝓞 B.E) : B.Space :=
  Pi.single ι (B.emb a ι / (√X ^ w : ℝ))

def fineDatum (R : L.Reader) (P : Points) (t n : ℕ) (g : Γ) (c : B.Space) : P.Point (L.Reg n × B.Digits t) :=
  R.displaced P t n g fun z => B.toTorus (B.seed z * c)

def fineMark (R : L.Reader) (ι : InfinitePlace B.E) (w : ℕ) (a : Γ → 𝓞 B.E) (S : W.Stage) (t n : ℕ) (X : ℝ)
    (γ : Γ) : S.Point (L.Reg n × B.Digits t) :=
  S.barycentre (fun _ v => fineDatum R S.toPoints t n (γ⁻¹ * S.frob v) (slope ι w X (a (S.frob v)))) 1 1 X

variable (L) in
def markAct (t n : ℕ) : Γ →* Equiv.Perm (L.Reg n × B.Digits t) where
  toFun g := (L.act n g).prodCongr (.refl _)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp] theorem markAct_apply (t n : ℕ) (g : Γ) (x) : markAct L t n g x = (L.rep n g x.1, x.2) := rfl

@[simp] theorem markAct_symm_apply (t n : ℕ) (g : Γ) (x) : (markAct L t n g).symm x = (L.rep n g⁻¹ x.1, x.2) := rfl

variable (W) in
structure HasValues (R : L.Reader) (w : ℕ) (e : L.M) (a : Γ → 𝓞 B.E) : Prop where
  form_eq : ∀ {p φ}, W.IsFrob p φ → ∀ γ, R.form (γ * φ) (L.ρ γ e) = algebraMap _ _ (a φ)
  norm_le : ∃ C > 0, ∀ {p φ}, W.IsFrob p φ → ‖B.emb (a φ)‖ ≤ C * √p ^ w

theorem isBarycentre_fineMark (R : L.Reader) (ι : InfinitePlace B.E) (w : ℕ) (a : Γ → 𝓞 B.E) (S : W.Stage)
    (t n : ℕ) {X : ℝ} (hX : 0 < X) (γ : Γ) : S.IsBarycentre (window 1 X) X
      (fun _ v => fineDatum R S.toPoints t n (γ⁻¹ * S.frob v) (slope ι w X (a (S.frob v))))
      (fineMark R ι w a S t n X γ) := by
  unfold fineMark
  simpa only [one_mul] using S.isBarycentre _ 1 one_pos hX

end FontaineMazurTheory.Fine
