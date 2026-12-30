import Gln.GaussianModel.RankTwo.Planes.Matrices.AdmissibleNumbers

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {α : Type}

class Width.Linear (Q : Width τ) : Prop where
  short : Short Q

def Width.scale (Q : Width τ) : ℝ := limUnder (τ.𝒰 : Filter τ) fun i => (Q i / τ.N i : ℝ)

def Width.len (Q : Width τ) (t : ℝ) (i : τ) : ℕ := ⌊t * Q i⌋₊

def Width.root (Q : Width τ) (c : Qbar) (ε : ℝ) (i : τ) : Qbar[X] := (X - C c) ^ Q.len ε i

def Width.equation (Q : Width τ) (s : Finset α) (c : α → Qbar) (ε : α → ℝ) (i : τ) : Qbar[X] := ∏ j ∈ s, Q.root (c j) (ε j) i

section
variable (R : (τ → Qbar) → Prop)

class PolyClosed : Prop extends RingClosed R where
  choose {n : τ → ℕ} : Short n → ∀ k : τ → ℕ, R fun i => (n i).choose (k i)

def Powers (c : Qbar) : Prop := ∀ ⦃n : τ → ℕ⦄, Short n → R fun i => c ^ n i

def Distinct (c c' : Qbar) : Prop := c ≠ c' ∧ Powers R (c - c')⁻¹

def Coeffs (f : τ → Qbar[X]) : Prop := ∀ n : τ → ℕ, R fun i => (f i).coeff (n i)

structure IsPoly (f : τ → Qbar[X]) : Prop where
  short : Short fun i => (f i).natDegree
  coeffs : Coeffs R f

structure IsOper (T : τ → Qbar[X] → Qbar[X]) : Prop where
  linear (i) : IsLinearMap Qbar (T i)
  poly {f} : IsPoly R f → IsPoly R fun i => T i (f i)

structure IsMonic (Q : Width τ) (m : τ → Qbar[X]) (t : ℝ) : Prop where
  monic (i) : (m i).Monic
  poly : IsPoly R m
  quo : IsOper R fun i p => p /ₘ m i
  ratio : Q.Ratio (fun i => (m i).natDegree) t

def Bezout (f g : τ → Qbar[X]) : Prop := ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * f i + v i * g i = 1

end

def Space.monomials (Q : Width τ) (κ : Type) [Finite κ] : Space Q (fun i => Fin (Nat.card κ * Q i)) κ :=
  ⟨fun _ => finProdFinEquiv.symm.trans ((Finite.equivFin κ).symm.prodCongr (.refl _)), .of_forall fun _ => Equiv.injective _⟩

def operMatrix (m n : τ → ℕ) (T : τ → Qbar[X] → Qbar[X]) (i : τ) : Matrix (Fin (m i)) (Fin (n i)) Qbar := .of fun u v => (T i (X ^ v.1)).coeff u

namespace Acts
variable {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) (κ κ' : Type) [Finite κ] [Finite κ']

def oper (T : τ → Qbar[X] → Qbar[X]) : L.Map κ κ' := 𝒜.op (.monomials Q κ) (.monomials Q κ') (operMatrix _ _ T)

def mul (f : τ → Qbar[X]) : L.Map κ κ := 𝒜.oper κ κ fun i p => f i * p

def rem (m : τ → Qbar[X]) : L.Map κ κ := 𝒜.oper κ κ fun i p => p %ₘ m i

def quo (m : τ → Qbar[X]) : L.Map κ κ := 𝒜.oper κ κ fun i p => p /ₘ m i

def affine (a c : Qbar) : L.Map κ κ := 𝒜.oper κ κ fun _ p => p.comp (C a * X + C c)

def jet (c : Qbar) (ε : ℝ) : L.Map κ κ := 𝒜.oper κ κ fun i p => taylor c p %ₘ X ^ Q.len ε i

abbrev cut (v : ℝ) : L.Map κ κ := 𝒜.jet κ 0 v

def polys (v : ℝ) : L.Sub κ := (𝒜.cut κ v).range

def multiples (v : ℝ) (m : τ → Qbar[X]) : L.Sub κ := 𝒜.polys κ v ⊓ (𝒜.rem κ m).ker

def kernel (v : ℝ) (c : Qbar) (ε : ℝ) : L.Sub κ := 𝒜.polys κ v ⊓ (𝒜.jet κ c ε).ker

structure Coarser (ℬ : Acts Q' R L) (n : ℕ) : Prop where
  width : ∀ᶠ i in τ.𝒰, Q' i = n * Q i
  act_eq (a : τ → ℕ → ℕ → Qbar) : (Entries R fun i => .of fun u v : Fin (Q i) => a i u v) →
    (𝒜.act fun i => .of fun u v => a i u v) = ℬ.act fun i => .of fun u v => if u.1 % n = v.1 % n then a i (u / n) (v / n) else 0

end Acts

structure Levels {L : Lin} [World L] (W : AllFields τ L) where
  width : ℝ → Width τ
  frame (l) : Frame W (width l)
  sites : Set Site
  sites_frame (l) : (frame l).sites = sites
  [linear (l) : (width l).Linear]
  scale_width {l} : 0 < l → (width l).scale = l
  coarser {l} {n : ℕ} : 0 < l → 0 < n → (frame l).Coarser (frame (n * l)).toActs n

attribute [instance] Levels.linear

end RankTwoForms.Planes
