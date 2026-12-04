import Owe200.ForkRecordTelescope

/- The dependent record with fields A : Type and x : A is the context
   extension of the fork's split universe by its decoding family. -/
namespace Owe200.ForkPackedRecord

open ForkPi ForkPi.Codes ForkRecordTelescope
universe u v w

def universalElement : Ty.{v+1,v+1} universeCode.{v} where
  root D := D.root
  leaf _ A := A
  go i D x := D.go i x

def pointedUniverse : Ctx.{v+1} := extend universalElement.{v}

abbrev Record (Γ : Ctx.{u}) := Sub Γ pointedUniverse.{v}

def carrier {Γ : Ctx} (p : Record Γ) : Code Γ := initial (A := universalElement) p

def element {Γ : Ctx} (p : Record Γ) : Tm (decode (carrier p)) := last (A := universalElement) p

def pack {Γ : Ctx} (A : Code Γ) (x : Tm (decode A)) : Record Γ := appendField (A := universalElement) A x

theorem carrier_beta {Γ : Ctx} (A : Code Γ) (x : Tm (decode A)) :
    carrier (pack A x) = A := rfl

theorem element_beta {Γ : Ctx} (A : Code Γ) (x : Tm (decode A)) :
    element (pack A x) = x := rfl

theorem neutral_eta {Γ : Ctx} (p : Record Γ) :
    pack (carrier p) (element p) = p := rfl

theorem dependent_congruence {Γ : Ctx} {p q : Record Γ} (h : p = q) :
    cast (congrArg (fun t => Tm (decode (carrier t))) h) (element p) = element q := by
  cases h
  rfl

theorem carrier_substitution {Γ Δ : Ctx} (σ : Sub Δ Γ) (p : Record Γ) :
    carrier (comp σ p) = comp σ (carrier p) := rfl

/-- Reindex a section of a decoded code at the reindexed code itself. -/
def pullPoint {Γ : Ctx.{u}} {Δ : Ctx.{w}} (σ : Sub Δ Γ) {A : Code Γ}
    (x : Tm (decode A)) : Tm (decode (comp σ A)) := pull (A := universalElement) σ A x

theorem element_substitution {Γ Δ : Ctx} (σ : Sub Δ Γ) (p : Record Γ) :
    element (comp σ p) = pullPoint σ (element p) := rfl

theorem pack_substitution {Γ Δ : Ctx} (σ : Sub Δ Γ) (A : Code Γ) (x : Tm (decode A)) :
    comp σ (pack A x) = pack (comp σ A) (pullPoint σ x) := rfl

/-- Context of an arbitrary parameter γ and a generic record. -/
def withRecord (Γ : Ctx.{u}) : Ctx.{max u (v+1)} where
  root := Γ.root × pointedUniverse.{v}.root
  leaf i := Γ.leaf i × pointedUniverse.{v}.leaf i
  go i t := (Γ.go i t.1, pointedUniverse.go i t.2)

private def arguments {Γ Δ : Ctx} (σ : Sub Δ Γ) (p : Record Δ) : Sub Δ (withRecord Γ) where
  root δ := (σ.root δ, p.root δ)
  leaf i d := (σ.leaf i d, p.leaf i d)
  comm i δ := Prod.ext (σ.comm i δ) (p.comm i δ)

/-- A branch at constructor arguments, natural in both arrows of the fork.
    Its motive is a displayed type over the parameter and the entire record. -/
structure Branch {Γ : Ctx.{u}} (M : Ty.{_,w} (withRecord.{u,v} Γ)) where
  root : (γ : Γ.root) → (D : Ctx.{v}) → (a : D.root) → M.root (γ, ⟨D, a⟩)
  leaf : (i : Bool) → (e : Γ.leaf i) → (A : Type v) → (a : A) → M.leaf i (e, ⟨A, a⟩)
  comm : ∀ i γ D a, M.go i (γ, ⟨D, a⟩) (root γ D a) =
    leaf i (Γ.go i γ) (D.leaf i) (D.go i a)

private def split {Γ : Ctx} {M : Ty (withRecord Γ)} (b : Branch M) : Tm M where
  root t := b.root t.1 t.2.1 t.2.2
  leaf i t := b.leaf i t.1 t.2.1 t.2.2
  comm i t := b.comm i t.1 t.2.1 t.2.2

def eliminate {Γ Δ : Ctx} {M : Ty (withRecord Γ)} (b : Branch M) (σ : Sub Δ Γ) (p : Record Δ) :
    Tm (M.reindex (arguments σ p)) := (split b).reindex (arguments σ p)

theorem eliminate_beta {Γ Δ : Ctx} {M : Ty (withRecord Γ)} (b : Branch M)
    (σ : Sub Δ Γ) (A : Code Δ) (x : Tm (decode A)) :
    (∀ δ, (eliminate b σ (pack A x)).root δ = b.root (σ.root δ) (A.root δ) (x.root δ)) ∧
    (∀ i d, (eliminate b σ (pack A x)).leaf i d = b.leaf i (σ.leaf i d) (A.leaf i d) (x.leaf i d)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem eliminate_substitution {Γ Δ Θ : Ctx} {M : Ty (withRecord Γ)} (b : Branch M)
    (τ : Sub Θ Δ) (σ : Sub Δ Γ) (p : Record Δ) :
    (∀ z, ((eliminate b σ p).reindex τ).root z =
      (eliminate b (comp τ σ) (comp τ p)).root z) ∧
    (∀ i e, ((eliminate b σ p).reindex τ).leaf i e =
      (eliminate b (comp τ σ) (comp τ p)).leaf i e) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

#print axioms carrier_beta
#print axioms element_beta
#print axioms neutral_eta
#print axioms dependent_congruence
#print axioms carrier_substitution
#print axioms element_substitution
#print axioms pack_substitution
#print axioms eliminate_beta
#print axioms eliminate_substitution

end Owe200.ForkPackedRecord
