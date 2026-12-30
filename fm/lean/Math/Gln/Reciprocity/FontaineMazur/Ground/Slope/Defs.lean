import Gln.Reciprocity.FontaineMazur.Ground.Embedding

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {f : E.Sub → ℝ} {S' S : E.Sub} {a : ℝ}

class IsDegree (f : E.Sub → ℝ) : Prop where
  supermodular (f) {S T : E.Sub} : S.FinDeg → T.FinDeg → f S + f T ≤ f (S ⊔ T) + f (S ⊓ T)
  isClosed (f) (a : ℝ) : IsClosed {S : E.Sub | S.FinDeg ∧ a ≤ f S}
  exists_le (f) : ∃ C, ∀ S : E.Sub, S.FinDeg → f S ≤ C

structure FinLE (S' S : E.Sub) : Prop where
  le : S' ≤ S
  finDeg_left : S'.FinDeg
  finDeg_right : S.FinDeg

theorem SlopesLE.finLE (h : SlopesLE f S' S a) : FinLE S' S := ⟨h.1, h.2, h.3⟩

theorem SlopesGE.finLE (h : SlopesGE f S' S a) : FinLE S' S := ⟨h.1, h.2, h.3⟩

theorem FinLE.bot (h : S.FinDeg) : FinLE ⊥ S := ⟨bot_le, .bot, h⟩

theorem FinLE.top (h : S.FinDeg) : FinLE S ⊤ := ⟨le_top, h, .top⟩

theorem FinLE.bot_top : FinLE (⊥ : E.Sub) ⊤ := .bot .top

theorem FinLE.refl (h : S.FinDeg) : FinLE S S := ⟨le_rfl, h, h⟩

theorem FinLE.trans {X : E.Sub} (h : FinLE S' X) (h' : FinLE X S) : FinLE S' S :=
  ⟨h.1.trans h'.1, h.2, h'.3⟩

def slopeExcess (f : E.Sub → ℝ) (S' S : E.Sub) (t : ℝ) : ℝ :=
  sSup (insert 0 ((fun X => f X - f S' - t * (val X - val S')) '' {X | X.FinDeg ∧ S' ≤ X ∧ X ≤ S}))

def slopeDeficit (f : E.Sub → ℝ) (S' S : E.Sub) (t : ℝ) : ℝ :=
  sSup (insert 0 ((fun X => t * (val S - val X) - (f S - f X)) '' {X | X.FinDeg ∧ S' ≤ X ∧ X ≤ S}))

def harderNarasimhanStep (f : E.Sub → ℝ) (S' S : E.Sub) (t : ℝ) : E.Sub := sSup {X | X ≤ S ∧ SlopesGE f S' X t}

def Morphism (f g : E.Sub → ℝ) (S K : E.Sub) (c η : ℝ) : Prop :=
  ∀ ⦃X U : E.Sub⦄, X.FinDeg → U.FinDeg → X ≤ S → K ≤ U →
    f X + g U + c * relVal X U ≤ f (X ⊓ U) + g (X ⊔ U) + η

class Tensor.Degrees (t : Tensor E F P) (f : E.Sub → ℝ) (g : F.Sub → ℝ) (h : outParam (P.Sub → ℝ)) :
    Prop where
  out (t f g) : ∃ (Y : E.Lat) (Z : F.Lat), f = Y.deg ∧ g = Z.deg ∧ h = (t.lat Y Z).deg

class Embedding.Degrees (e : Embedding E F) (f : E.Sub → ℝ) (g : outParam (F.Sub → ℝ)) : Prop where
  out (e f) : ∃ Y : E.Lat, f = Y.deg ∧ g = (e.lat Y).deg

theorem Bundle.Sub.deg_eq_o_deg : (Sub.deg : E.Sub → ℝ) = E.o.deg := by
  funext S; simp [Lat.deg, Lat.vol]

section

variable (t : Tensor E F P) (e : Embedding E F) (Y : E.Lat) (Z : F.Lat)

instance : t.Degrees Y.deg Z.deg (t.lat Y Z).deg := ⟨Y, Z, rfl, rfl, rfl⟩

instance : t.Degrees Sub.deg Z.deg (t.lat E.o Z).deg := ⟨E.o, Z, Sub.deg_eq_o_deg, rfl, rfl⟩

instance : t.Degrees Y.deg Sub.deg (t.lat Y F.o).deg := ⟨Y, F.o, rfl, Sub.deg_eq_o_deg, rfl⟩

instance : t.Degrees Sub.deg Sub.deg Sub.deg :=
  ⟨E.o, F.o, Sub.deg_eq_o_deg, Sub.deg_eq_o_deg, t.lat_o ▸ Sub.deg_eq_o_deg⟩

instance : e.Degrees Y.deg (e.lat Y).deg := ⟨Y, rfl, rfl⟩

instance : e.Degrees Sub.deg Sub.deg := ⟨E.o, Sub.deg_eq_o_deg, e.lat_o ▸ Sub.deg_eq_o_deg⟩

end

syntax "fin_deg" : tactic

macro_rules | `(tactic| fin_deg) => `(tactic| with_reducible first
  | assumption | exact Sub.FinDeg.bot | exact Sub.FinDeg.top
  | exact Sub.DegGE.finDeg (by assumption)
  | exact FinLE.finDeg_left (by assumption) | exact FinLE.finDeg_right (by assumption)
  | exact SlopesLE.finDeg_left (by assumption) | exact SlopesLE.finDeg_right (by assumption)
  | exact SlopesGE.finDeg_left (by assumption) | exact SlopesGE.finDeg_right (by assumption)
  | (apply Sub.FinDeg.sup <;> fin_deg) | (apply Sub.FinDeg.inf <;> fin_deg)
  | (apply Tensor.finDeg_left; fin_deg) | (apply Tensor.finDeg_right; fin_deg)
  | (apply Embedding.finDeg_sub; fin_deg)
  | (apply_assumption -exfalso -symm <;> assumption)
  | fail "fin_deg found no reason why this subspace has finite degree")

end FontaineMazurTheory
