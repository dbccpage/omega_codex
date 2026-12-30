import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.Main

noncomputable section
namespace FormsAsCovers.Blur.Periods
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Powers FormsAsCovers.Blur.True
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late ev od emb)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) {V : Submodule ℚ (Test (Fin n) ℝ)}

local notation "Ω" => Op (Sht (matrices L) n)

variable (L n) in
def scaling : Powers.Flow (Sht.consts (matrices L) n) := ⟨(Sht.scaling _ n).emb, (Sht.scaling _ n).emb_one, (Sht.scaling _ n).emb_mul, 
  fun _ m => ((Sht.scaling _ n).emb_const _ m).symm ▸ m⟩

def total : Compositum (fun _ : Unit => 𝓖.factor) (scaling L n) := ⟨fun _ => .id _, fun _ _ _ _ m => m, fun _ _ _ _ _ _ => rfl⟩

variable (V) in
abbrev exponents : Submodule ℚ (Exponent n) := V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap

variable (V) in
def toFactor : exponents V →+ Unit → 𝓖.factor.E := (AddMonoidHom.single (fun _ : Unit => 𝓖.factor.E) ()).comp (exponents V).subtype.toAddMonoidHom

variable (n) in
def degree (t : ℚ) : Set (Test (Fin n) ℝ) :=
  t • thetas n + (Submodule.span ℚ {(FormsAsCovers.Graph.anomalyExponent (FormsAsCovers.Graph.JointVariety.two n)).val, (FormsAsCovers.Graph.anomalyExponent (FormsAsCovers.Graph.JointVariety.two n)).exponentFieldMirror.val} : Set _)

variable (C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V)

def Narrow (δ : ℝ) (N : Set C.G) : Prop := ∃ (g : Laurent.Sym) (t : Set (exponents V × Ω)), t.Finite ∧
  (g • ·) '' N ⊆ (fun p => C.x ⟨p.1.1.val, p.1.2⟩ * emb Ω C.G p.2) '' t ∧
    ∀ᶠ i in late, (total 𝓖).smallness.TinySet δ ((fun p => ev ((total 𝓖).units (toFactor 𝓖 V) p.1 i) * od p.2) '' t)

def IsTotal (t : ℚ) (σ : UltraPower C.G late) : Prop := ∃ (S : Finset V) (s : ℕ → C.G), (∀ φ ∈ S, φ.1 ∈ degree n t) ∧ .mk late s = σ ∧
  ∀ δ > 0, ∀ᶠ i in late, ∃ N, Narrow 𝓖 C δ N ∧ s i ∈ Submodule.span (Sht.Ground L n)ᵐᵒᵖ (C.x '' convexHull ℚ S * N)

structure Acts {𝔾 : Subgroup (GL (Fin n) 𝔸)} (γ : 𝔾 → C.G →ₒ C.G) : Prop where
  lin : 𝔾 ≤ linearGL n
  det : ∀ g ∈ 𝔾, 𝔸.absDet g = 1
  suits : Suits 𝓖 𝔾
  stable (g : 𝔾) (φ : V) : g.1 • φ.1 ∈ V
  hom_emb (g : 𝔾) (a : Ω) : γ g (emb Ω C.G a) = emb Ω C.G (OpHom.ofFEmb (Sht.act _ g.1) a)
  hom_x (g : 𝔾) (φ : V) : γ g (C.x φ) = C.x ⟨_, stable g φ⟩

def Generates {𝔾 : Type} (γ : 𝔾 → C.G →ₒ C.G) : Prop := ∀ ⦃w t e : ℚ⦄ ⦃ε : ℝ⦄ ⦃σ⦄, 0 ≤ w → 0 < e → e ≤ t → frank n ^ 2 * w < w + t → 0 < ε → IsUnit σ →
  IsTotal 𝓖 C w σ → ∃ g : Fin (frank n) × Fin (frank n) → 𝔾, ∀ φ : V, φ.1 ∈ (w + t - e) • thetas n →
    ∃ (τ : _) (b : _ → _), IsTotal 𝓖 C e τ ∧ 1 - ε ≤ ‖τ‖ ∧ (∀ i, IsTotal 𝓖 C t (b i)) ∧
      ‖UltraPower.diag late (C.x φ) * τ - ∑ i, UltraPower.map late (γ (g i)) σ * b i‖ ≤ ε

end FormsAsCovers.Blur.Periods
