import Gln.GaussianModel.SteinbergForms.Theta.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Motives Maass Theta NumberField Filter Topology

@[ext] structure Prime where
  p : Nat.Primes
  ideal : Ideal (𝓞 Qbar)
  [isPrime : ideal.IsPrime]
  mem : (p.1 : 𝓞 Qbar) ∈ ideal

namespace Prime
attribute [instance] isPrime
variable (P : Prime) {F : Type} [Field F] [NumberField F]

def under (i : F →+* Qbar) : Ideles.Place F := ⟨P.ideal.comap (RingOfIntegers.mapRingHom i), inferInstance, fun h =>
  P.p.2.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h ▸ (by simpa using P.mem : (P.p.1 : 𝓞 F) ∈ P.ideal.comap (RingOfIntegers.mapRingHom i)))))⟩

def IsFrob (σ : GalQ) : Prop := ∀ x, σ • x - x ^ P.p.1 ∈ P.ideal

instance : SMul GalQ Prime := ⟨fun γ P => @mk P.p (P.ideal.comap (MulSemiringAction.toRingHom _ (𝓞 Qbar) γ⁻¹)) inferInstance (by
  rw [Ideal.mem_comap, map_natCast]; exact P.mem)⟩

@[simp] theorem smul_p (γ : GalQ) : (γ • P).p = P.p := rfl
@[simp] theorem mem_smul {γ : GalQ} {x} : x ∈ (γ • P).ideal ↔ γ⁻¹ • x ∈ P.ideal := .rfl

instance : MulAction GalQ Prime where
  one_smul P := Prime.ext (smul_p ..) (Ideal.ext fun x => by rw [mem_smul, inv_one, one_smul])
  mul_smul a b P := Prime.ext (by simp only [smul_p]) (Ideal.ext fun x => by rw [mem_smul, mem_smul, mem_smul, mul_inv_rev, mul_smul])
end Prime

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {α ι : Type} [Finite α] [Finite ι]

def Congruent (P : Prime) (Δ : ℝ) (X Y : L.Sub ι) : Prop :=
  Bdl X ∧ Bdl Y ∧ ∃ n, distAt (Δ • W.splitting.part n (P.under (algebraMap _ Qbar))) X Y ≤ 0

variable (L α) in
structure Model where
  sites : Set Site
  countable : sites.Countable
  graph : α → L.Sub (Unit ⊕ Unit)
  on (a) : On sites (graph a)

@[simps] def Model.config (I : Model L α) : Config L α := ⟨I.sites, I.countable, fun a => (I.graph a).comap .inl, fun a => Class.comap _ (I.on a)⟩

def Model.HeightLe (I : Model L α) (H : ℝ) : Prop := ∀ a, Bdl (I.graph a) ∧ ht (I.graph a) ≤ H

def Specialises (P : Prime) (Δ : ℝ) (c : Config L α) (I : Model L α) (ε : ℝ) : Prop :=
  ∃ J : Model L α, c.Below J.config ε ∧ ∀ a, Congruent W P Δ (J.graph a) (I.graph a)

def Reduces {B B' : Type*} (x : B → Config L α) (x' : B' → Config L α) (size : B → ℝ) (R : B → B' → Prime → ℝ → Prop) : Prop :=
  ∀ ε > 0, ∃ C, ∃ h > 0, ∀ b, ∃ I : Model L α, I.config.Below (x b) ε ∧ (x b).Below I.config ε ∧ I.HeightLe (C * size b) ∧
    ∀ b' P s, R b b' P s → C ≤ P.p → Specialises W P (h * s * Real.log P.p) (x' b') I ε

def Precedes {Y : Type*} (x : GalQ → ℝ → Config L α) (x' : Y → GalQ → ℝ → Config L α) (R : Prime → Y → Prop) : Prop :=
  Reduces W x.uncurry (fun b : Y × GalQ × ℝ => x' b.1 b.2.1 b.2.2) (Real.exp ·.2) fun b b' P s => b'.2 = b ∧ s = Real.exp b.2 ∧ R (b.1⁻¹ • P) b'.1

structure IsPoint (x : GalQ → ℝ → Config L α) : Prop where
  level : ∀ᶠ u in 𝓝 (1 : GalQ), ∀ γ t, (x (γ * u) t).Below (x γ t) 0
  continuous : ∀ ε > 0, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ γ t, (x γ (t + s)).Below (x γ t) ε
  up : Reduces W x.uncurry x.uncurry (Real.exp ·.2) fun b b' P s => P.IsFrob (b.1 / b'.1) ∧ b'.2 = b.2 + Real.log P.p ∧ s = Real.exp b.2
  down : Reduces W x.uncurry x.uncurry (Real.exp ·.2) fun b b' P s => P.IsFrob (b'.1 / b.1) ∧ b.2 = b'.2 + Real.log P.p ∧ s = Real.exp b'.2

end SteinbergForms.Legs
