import Gln.GaussianModel.SteinbergForms.Variety.GroundFields

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {U : Finset G} {c n : ℕ}

def Variety.AtMost [Complete Ω] (S : Variety Ω G P) (f : P → ℝ) (r : ℝ) : Prop := ∀ s > r, ∃ᶠ x in S.generic, f x < s

namespace Twin

structure Form (Ω : Lin) [Tensor Ω] (P : Type) [MulAction G P] (U : Finset G) (c n : ℕ) where
  T : Option (Fin c) × Fin 2 → Fin (n + 1) → Frame Ω G P
  R : Fin c → Fin n → Ω.Sub (U × Unit ⊕ Unit)
  image : Fin c → Fin (n + 1) → Ω.Sub Unit
  B : Ω.Sub Unit

namespace Form

variable (Φ : Form Ω P U c n)

def space (i : Fin (n + 1)) : Ω.Sub Unit := univ.inf fun j => (Φ.T j i).space

def unit : ℝ := rk (Φ.space (.last n)) / ∏ k, G.vol (Φ.T (none, k) (.last n)).width

structure Valid : Prop where
  sites {j j'} : j ≠ j' → ∀ i i', Disjoint (Φ.T j i).sites (Φ.T j' i').sites
  unit_eq (j i i') : (Φ.T j i).unit = (Φ.T j i').unit
  own (a k i i') : (Φ.T (some a, k) i).space = (Φ.T (some a, k) i').space
  on_B (j i) : On (Φ.T j i).sitesᶜ Φ.B
  total (a i) : (Φ.R a i).map .fst = (Φ.space i.castSucc).pow _
  into (a i) : (Φ.R a i).map .snd ≤ Φ.space i.succ
  image_le (a i) : Φ.image a i ≤ Φ.space i
  image_succ (a i) : Φ.image a i.succ ≤ (Φ.R a i).relImage ((Φ.image a i.castSucc).map (.pull Prod.snd))

def Normal : Prop := ∀ j, (univ.sup fun i => (Φ.T j i).space) = ⊤

def jetActionDefectLeak (α β : Cell G) (a : Fin c) (i : Fin n) (k : Fin 2) (x : P) : ℝ :=
  exc ((Φ.R a i).relImage (.pi fun u : U => (Φ.T (none, k) i.castSucc).K x β ⊔ (Φ.T (some a, k) i.castSucc).K x (α.about u)))
    ((Φ.T (none, k) i.succ).K x β)

def spill (β ψ : Cell G) (x : P) : ℝ := exc ((Φ.T (none, 1) (.last n)).K x ψ ⊓ (Φ.space (.last n) ⊓ Φ.B))
  ((univ.sup fun a => Φ.image a (.last n)) ⊔ (Φ.T (none, 0) (.last n)).K x β)

structure Over [Complete Ω] {S : Variety Ω G P} (F : S.Ground) : Prop where
  mem (j i) : Φ.T j i ∈ F.frames
  R (a i) : F.const (Φ.R a i)
  image (a i) : F.const (Φ.image a i)
  B : F.const Φ.B

structure Serves (le : (P → ℝ) → ℝ → Prop) (w : Option (Fin c) × Fin 2 → Fin (n + 1) → Width) (α β ψ : Cell G) (b ε : ℝ) : Prop extends Φ.Valid where
  width (j i) : (Φ.T j i).width = w j i
  le_rk : b ≤ rk Φ.B
  leak (a i k) : le (Φ.jetActionDefectLeak α β a i k) 0
  spill : le (Φ.spill β ψ) (ε * β.area ^ 2 * Φ.unit)

end Form

def Uniformly (H : Set G) (p : ∀ (_ : Finset G) (c n : ℕ) (_ : Option (Fin c) × Fin 2 → Fin (n + 1) → Width) (_ _ _ : Cell G) (_ _ : ℝ), Prop) : Prop :=
  ∃ c : ℕ, ∃ b > 0, ∃ᶠ w₀ : ℝ in atTop, ∃ᶠ α in G.thin, ∃ V₀, IsCompact V₀ ∧ V₀ ⊆ H.centralizer ∧ ∀ V ∈ 𝓝ˢ V₀, ∃ U : Finset G, ↑U ⊆ H ∧
    ∀ n > 0, ∃ w₁ : Width, w₁.Pos ∧ ∃ᶠ β in G.thin, ∀ ε > 0, ∃ ψ : Cell G, ψ.supp ⊆ V ∧ ∀ w' : Width, ∃ w : Option (Fin c) × Fin 2 → Fin (n + 1) → Width,
      (∀ a k i, w (some a, k) i = fun _ => w₀) ∧ w₁ ≤ w (none, 0) (.last n) ∧ w' ≤ w (none, 1) (.last n) ∧
        ∀ t : Width, t.Pos → p U c n (t * w · ·) (t • α) (t • β) (t • ψ) b ε

end Twin

def Variety.Ground.HasForms [Complete Ω] {S : Variety Ω G P} (F : S.Ground) (H : Set G) (normal : Prop := True) : Prop :=
  Twin.Uniformly H fun U c n w α β ψ b ε => ∃ Φ : Twin.Form Ω P U c n, Φ.Over F ∧ (normal → Φ.Normal) ∧ Φ.Serves S.AtMost w α β ψ b ε

end SteinbergForms
