import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

structure Split (E : Type) [Field E] (r : ℕ) {k : ℕ} (n : Fin k → ℕ) where
  p : ∀ i, Matrix (Fin (n i)) (Fin r) E
  s : ∀ i, Matrix (Fin r) (Fin (n i)) E
  one : ∀ i, p i * s i = 1
  zero : ∀ i j, i ≠ j → p i * s j = 0
  sum : ∑ i, s i * p i = 1

namespace Split

variable {E : Type} [Field E] {r k : ℕ} {n : Fin k → ℕ} (D : Split E r n)

def IsMatrixDirectSum (M : Matrix (Fin r) (Fin r) E) (Ms : ∀ i, Matrix (Fin (n i)) (Fin (n i)) E) : Prop :=
  ∀ i, D.p i * M = Ms i * D.p i ∧ M * D.s i = D.s i * Ms i

def Rep {G : Type} [Group G] (τ : G →* GL (Fin r) E) (τs : ∀ i, G →* GL (Fin (n i)) E) : Prop :=
  ∀ g, D.IsMatrixDirectSum (τ g).val fun i => (τs i g).val

def WD {x : WeilDeligneTheory.Pt} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) (Vs : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E (n i)) : Prop :=
  D.IsMatrixDirectSum V.N (fun i => (Vs i).N) ∧ ∀ w, D.IsMatrixDirectSum (V.ρ w) fun i => (Vs i).ρ w

end Split

def St_decompose : Prop := ∀ (G E : Type) [Group G] [Field E] (r : ℕ) (τ : G →* GL (Fin r) E), IsSemisimple τ →
  ∃ (k : ℕ) (n : Fin k → ℕ) (D : Split E r n) (τs : ∀ i, G →* GL (Fin (n i)) E), D.Rep τ τs ∧ ∀ i, IsIrreducible (τs i)

def St_assemble : Prop := ∀ (G E : Type) [Group G] [Field E] (r k : ℕ) (n : Fin k → ℕ) (τs : ∀ i, G →* GL (Fin (n i)) E), ∑ i, n i = r →
  ∃ (D : Split E r n) (τ : G →* GL (Fin r) E), D.Rep τ τs

def St_semisimple : Prop := ∀ (G E : Type) [Group G] [Field E] (r k : ℕ) (n : Fin k → ℕ) (D : Split E r n) (τ : G →* GL (Fin r) E)
  (τs : ∀ i, G →* GL (Fin (n i)) E), D.Rep τ τs → (∀ i, IsIrreducible (τs i)) → IsSemisimple τ ∧ (IsIrreducible τ ↔ k = 1)

def St_charpoly : Prop := ∀ (E : Type) [Field E] (r k : ℕ) (n : Fin k → ℕ) (D : Split E r n), ∑ i, n i = r ∧
  ∀ M Ms, D.IsMatrixDirectSum M Ms → M.charpoly = ∏ i, (Ms i).charpoly ∧ M.trace = ∑ i, (Ms i).trace

def BrauerNesbittTheorem : Prop := St_decompose → ∀ (G E : Type) [Group G] [Field E] [CharZero E] (r : ℕ) (τ τ' : G →* GL (Fin r) E),
  IsSemisimple τ → IsSemisimple τ' → (∀ g, (τ g).val.trace = (τ' g).val.trace) → ∃ T : GL (Fin r) E, ∀ g, τ' g = T * τ g * T⁻¹

def FrobeniusSemisimpleDirectSum : Prop := ∀ (x : WeilDeligneTheory.Pt) (E : Type) [Field E] (r k : ℕ) (n : Fin k → ℕ) (D : Split E r n) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r)
  (Vs : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E (n i)), D.WD V Vs → (∀ i, (Vs i).IsFrobeniusSemisimple) → V.IsFrobeniusSemisimple

def St_par : Prop := ∀ (x : WeilDeligneTheory.Pt) (E : Type) [Field E] (σ : E →+* ℂ) (r k : ℕ) (n : Fin k → ℕ) (D : Split E r n) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r)
  (Vs : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E (n i)), D.WD V Vs → (V.map σ).par = ∑ i, ((Vs i).map σ).par

def St_geometric : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r k : ℕ) (n : Fin k → ℕ) (D : Split (PadicAlgCl ℓ) r n)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ρs : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)),
  D.Rep ρ ρs → (IsGeometric ρ ↔ ∀ i, IsGeometric (ρs i))

def St_weights : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r k : ℕ) (n : Fin k → ℕ) (D : Split (PadicAlgCl ℓ) r n)
  (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (Rs : ∀ i, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ)
  (a : Fin k → Multiset ℤ), ∑ i, n i = r → D.Rep R Rs → (∀ i, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (Rs i) e (a i)) → ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e (∑ i, a i)

def St_exists : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → ∀ v, ∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V

def St_away : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r k : ℕ) (n : Fin k → ℕ) (D : Split (PadicAlgCl ℓ) r n)
  (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (Rs : ∀ i, Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)), D.Rep R Rs →
  ∀ (v : HeightOneSpectrum (𝓞 F)) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r), WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V →
    ∃ Vs, D.WD V Vs ∧ ∀ i, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf (Rs i)) (Vs i)

def St_above : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r k : ℕ) (n : Fin k → ℕ) (D : Split (PadicAlgCl ℓ) r n)
  (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
  (ρs : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)), D.Rep ρ ρs → IsGeometric ρ → (∀ j, IsGeometric (ρs j)) → ∑ j, n j = r →
  ∀ (v : HeightOneSpectrum (𝓞 F)) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r),
    IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) V →
    ∃ (D' : Split (PadicAlgCl ℓ) r n) (Vs : _), D'.WD V Vs ∧ ∀ j, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf ((ρs j).comp i.autCongr.toMonoidHom)) (Vs j)

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
