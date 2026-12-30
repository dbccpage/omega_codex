import Gln.GaussianModel.Varieties.Pascal.Field
import Gln.GaussianModel.Varieties.Transfer.Defs
import Gln.GaussianModel.RankTwo.Planes.Matrices.Defs
import Gln.GaussianModel.Foundations.Statement.Germs

noncomputable section

namespace GaussianVarieties
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianFoundations.Places GaussianCohomology Filter Topology Setting
open RankTwoForms.Planes (Width Frame Adm Entries)
open scoped Kronecker

class Ground extends Setting where
  τ : Maass.Scale
  dvd (n : ℕ+) : ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i
  matrices : Maass.AllFields τ L
  primes_eq : Θ.primes = matrices.splitting.toPrimeDivisors
  scalars_eq {Q} (𝔉 : Frame matrices Q) (x : Qbar) : (𝔉.act fun _ => x • 1).graph = (constants L).incl (scalars x).graph
  hard : RamanujanBound.IsHard (constants L).lin
  exists_curve : ∃ c : Moduli.SmoothCurve L, ∀ z, c.A z = Θ.A (Flow.line.pos z)

def away (d : ℕ) : Subring Qbar := (integralClosure (Algebra.adjoin ℤ {(d : Qbar)⁻¹}) Qbar).toSubring

namespace Ground
variable [Ground] {α β Λ : Type} [Fintype α] [Fintype β] [Fintype Λ] [DecidableEq Λ] {Q : Width τ}

instance : Products L := ⟨hasProducts_iff.2 ⟨hasPackings le_top, (QuaternionForms.Global.exchanges_constants L).mono le_top (Set.subset_univ _)⟩⟩

abbrev Ops := Mirror (Op L)

instance : Algebra Qbar Ops := algebraAlong Qbar (mirror (.ofFEmb Kbar.incl))

def toOps : F →ₒ[Qbar] Ops := ⟨mirror (.ofFEmb Kbar.incl), fun _ => rfl⟩

def toMap : Ops ≃ L.Map Unit Unit where
  toFun x := ⟨fun u _ => Mirror.of.symm x (u ()), (Mirror.of.symm x).graph, by simp [funext_iff, Unique.forall_iff]⟩
  invFun f := Mirror.of (R := Op L) ⟨AddMonoidHom.mk' (fun u => f (fun _ => u) ()) fun _ _ => congrFun (map_add f ..) (), f.graph, fun _ _ => f.rel_graph⟩

def rows (𝔉 : Frame matrices Q) (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) : Ops := toMap.symm (𝔉.act fun i => (a i).transpose)

def number (x : τ → Qbar) : Ops := Classical.epsilon fun y => ∀ (Q) (𝔉 : Frame matrices Q), rows 𝔉 (fun i => x i • 1) = y

structure Legs (n : τ → Λ → ℕ) where
  {width : Width τ}
  frame : Frame matrices width
  {rest : τ → Type}
  [dec (i) : DecidableEq (rest i)]
  equiv (i) : rest i × (∀ l, Fin (n i l)) ≃ Fin (width i)

attribute [instance] Legs.dec

def Legs.jet {n : τ → Λ → ℕ} (P : Legs n) (s : Λ × Qbar × ℝ) : Ops := rows P.frame fun i => (1 ⊗ₖ Line.jet (n i) s).reindex (P.equiv i) (P.equiv i)

variable (v : L.Place)

def value (x : Ops) : (Fib v).Sub (Unit ⊕ Unit) := val v (toMap x).graph

def IntegralAt (x : Ops) : Prop := ∃ f : (Fib v).Map Unit Unit, value v x = f.graph

def VanishesAt (x : Ops) : Prop := value v x = value v 0

def relRank {Ω : Lin} [Ranked Ω] (A : α → β → Ω.Sub (Unit ⊕ Unit)) : ℝ := Fintype.card α -
  rk (Lin.Sub.inter (fun p : α × β => (A p.1 p.2).comap (.pull (Sum.map (fun _ => p.1) fun _ => p))) ⊓ Lin.Sub.ker ((Mat.sumFst α).comp .snd))

def rankAt (A : Matrix α β Ops) : ℝ := relRank fun p q => value v (A p q)

def ActsAt (O : Subring Qbar) : Prop := ∀ ⦃Q⦄ (𝔉 : Frame matrices Q) ⦃a⦄, Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ p q, a i p q ∈ O) → IntegralAt v (rows 𝔉 a)

def IsLargePrimePlace (t : ℝ) : Prop := 0 < t ∧ ∀ h > 0, VanishesAt v (number fun i => (∏ p ∈ Finset.Ioc ⌊(t - h) * τ.N i⌋₊ ⌊(t + h) * τ.N i⌋₊ with p.Prime, p : ℕ))

def frobenius : Filter (PrimePlace L × Z) := (likely Θ.primes).comap Prod.fst ⊓ 𝓟 {x | modulus x.2 = x.1.1 ∧ Fixes x.2 x.1.2}

structure IsGood (γ : Germs F R) (σ : Z → Qbar ≃+* Qbar) (l : Filter (L.Place × Z)) : Prop where
  fixes : ∀ᶠ x in l, Fixes x.2 x.1
  one_le : ∀ᶠ x in l, 1 ≤ modulus x.2
  acts {d : ℕ} : d ≠ 0 → ∀ᶠ x in l, ActsAt x.1 (away d)
  vanishes {d : ℕ} : d ≠ 0 → ∀ᶠ x in l, ∃ m : τ → ℕ, Adm (fun i => (m i : Qbar)) ∧ (∀ i, 0 < m i ∧ (m i).Coprime d) ∧ VanishesAt x.1 (number (m ·))
  lossless {ι : Type} [Finite ι] {X Y : L.Sub ι} : Kbar X → Kbar Y → Tendsto (fun x : L.Place × Z => dist (val x.1 X) (val x.1 Y)) l (𝓝 (dist X Y))
  lines {Λ α β : Type} [Fintype Λ] [DecidableEq Λ] [Fintype α] [Fintype β] (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) (m : Finset Λ) {b ε : ℝ} : 0 < b → 0 < ε →
    ∀ᶠ x in l, let z k := if k ∈ m then x.2 else 1
      ∀ ⦃n⦄ (P : Legs n), (∀ k, (Width.N τ).Ratio (n · k) (b * modulus (z k))) → (∀ p q y, A p q = .inr y → Lies P.frame.sitesᶜ y) →
        |rankAt x.1 (A.map (Sum.elim (fun s => P.jet (s.1, σ (z s.1) s.2.1, s.2.2)) toOps)) - γ.lineRank b A| ≤ ε

end GaussianVarieties.Ground
