import Gln.ZilberPink.UniversalFamily.Words
import Gln.ZilberPink.UniversalFamily.Arithmetic.Part01

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Mx (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def rt {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def qm (S : Matrix (Fin r) (Fin r) ℚ) (m : Mx r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def Sy (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def NBm (𝔲 : Sub r) (X : ℝ) (T T' : Pt (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  HypothesesPart1.Adm 𝔮 (bsum T T') ∧ Sz 𝔮 N ∧
    ∀ T₀ ∈ HypothesesPart1.ws (un g 𝔲) T, ∀ T'' ∈ mixed g r, HypothesesPart1.Adm 𝔮 (bsum T₀ T'') → T'' ∈ HypothesesPart1.ws (mtu 𝔲 T') T'
def IDm (𝔲 : Sub r) (B : ℕ) (T : Pt (g + r)) : Prop := ∃ 𝔫, HypothesesPart1.Nor 𝔫 T ∧ HypothesesPart1.ws 𝔫 T ⊆ HypothesesPart1.ws (mtu 𝔲 T) T ∧
  ¬ HypothesesPart1.ws 𝔫 T ⊆ HypothesesPart1.ws (un g 𝔲) T ∧ Sz 𝔫 B
def Tor (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : Mx r → ℤ) (c : Option (Mx r) → LevelCharacteristic g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * qm S m = 0) ∧
    (∀ o c', O.valuation (HypothesesPart1.co M T (o, c')) ≤ O.valuation (HypothesesPart1.co M T (o, c o))) ∧
    O.valuation (∏ m, (HypothesesPart1.co M T (some m, c (some m)) / HypothesesPart1.co M T (none, c none)) ^ χ m) ≠ 1
def Nm (M : ℕ) (𝔲 : Sub r) (T : Pt (g + r)) : Prop := ∃ (s : Finset (Mx r)) (c : Option (Mx r) → LevelCharacteristic g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => qm S.1 m.1) ∧ HypothesesPart1.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, HypothesesPart1.co M T (some m, c (some m)) = HypothesesPart1.co M T (none, c none)
def NoArc (𝔲 : Sub r) (V : Set (Pt (g + r))) (p : Pt (g + r)) : Prop := ∀ T : ℂ → Pt (g + r), MArc T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → RkLe 1 (ent T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ HypothesesPart1.ws (un g 𝔲) p
def Pts (M : ℕ) (T : Pt (g + r)) (k : Fld) (y : Kx g r M × Kx g r M → k) : Prop :=
  T ∈ mixed g r ∧ zt M ∈ k ∧ ∀ i, (y i : ℂ) = rt (HypothesesPart1.co M T) i

def LIFT : Prop := Ev fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ mixed g r, ∃ T ∈ HypothesesPart1.ws (un g 𝔲) p, Nm M 𝔲 T ∧
  ∀ k : Fld, zt M ∈ k → (∀ i, rt (D.θ p) i ∈ k) → F.DegLe k.toSubfield c (HypothesesPart1.co M T)
def HBm : Prop := Ev fun g r M 𝔲 D => ∀ (E : Fld) [NumberField E] V, F.Closed (mixed g r) (F.formsOver D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : Fld) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → zt M ∈ k →
    (∀ i, rt (D.θ T) i ∈ k) → Pts M T k₁ y → Nm M 𝔲 T → NoArc 𝔲 V T → Wt k (Tor M 𝔲 T) t →
      ht y ≤ C * (lrd k + t + Module.finrank ℚ k)
def RadAt (g r M : ℕ) (P : Pt (g + r) → Pt (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : Fld) [NumberField k] y y', Sy 𝔲 →
    Pts M T k y → Pts M T' k y' →
    (Wt k (fun O => Mov (rt (HypothesesPart1.co M T)) (rt (HypothesesPart1.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ NBm 𝔲 (A ^ c) T T') ∧
    (Wt k (fun O => Mov (rt (HypothesesPart1.co M T)) (rt (HypothesesPart1.co M T')) O ∧ P T T' O ∧
      (T' ∉ orb (stb g r M) (HypothesesPart1.ws (un g 𝔲) T) ∨ Tor M 𝔲 T' O)) (ht y / A + A ^ c) ∨ IDm 𝔲 B T')
def ArithmeticDef8 : Prop := ∀ g, Lev fun M => ∀ r, RadAt g r M fun _ _ _ => True
def LCm : Prop := ∀ g, Lev fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : Fld) [NumberField k] y, Pts M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), HypothesesPart1.Adm 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ HypothesesPart1.mt T) ∧ Sz 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def JC : Prop := Ev fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.Closed (mixed g r) (F.formsOver D.θ E) V → (∀ y ∈ E, σ y = y) → F.Conj (mixed g r) D.θ σ p p' →
    D.Jump V p' → D.Jump V p
def ArithmeticDef3 : Prop :=
  GaloisMarkingExists → UniversalFamilyDef3 → UniversalFamilyDef2 → UniversalFamilyDef1 → UniversalFamilyDef5 → NBC → JC → LIFT → DISC → HBm → ArithmeticDef8 → LCm → HypothesesPart1.ArithmeticDef1 All

def GoodN (M : ℕ) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : SymplecticIndex g → ℤ, ∃ c : LevelCharacteristic g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (HypothesesPart1.co M T (none, c')) ≤ O.valuation (HypothesesPart1.co M T (none, c))
def ArithmeticDef7 : Prop := ∀ g, Lev fun M => ∀ r, RadAt g r M fun _ T' O => GoodN M T' O ∧ ¬ Tor M ⊥ T' O
def ArithmeticDef6 : Prop := ∀ g, Lev fun M => ∀ r, RadAt g r M fun _ T' O => GoodN M T' O

end HypothesesPart1.AR
