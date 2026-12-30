import Mathlib

noncomputable section

open TensorProduct Polynomial

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

structure Setting (p : ℕ) [Fact p.Prime] (Γ A : Type) [CommRing A] [Algebra ℤ_[p] A] where
  σ : Γ → A →+* A
  sigma_algebraMap₂ : ∀ g c, σ g (algebraMap ℤ_[p] A c) = algebraMap ℤ_[p] A c
  χ : Γ → ℤ_[p]ˣ
  I : Ideal A
  σ_mem : ∀ g, ∀ a ∈ I, σ g a ∈ I

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A]

def Setting.J (S : Setting p Γ A) (k n : ℕ) : Ideal A := S.I ^ k ⊔ Ideal.span {(p : A) ^ n}

def Setting.c (S : Setting p Γ A) (g : Γ) (j : ℤ) : A := algebraMap ℤ_[p] A ((S.χ g ^ j : ℤ_[p]ˣ) : ℤ_[p])

def Setting.Small (S : Setting p Γ A) (γ : Γ) : Prop := (p : ℤ_[p]) ^ 2 ∣ (S.χ γ : ℤ_[p]) - 1

def SmallM {ι : Type} [DecidableEq ι] (ψ : Matrix ι ι ℤ_[p]) : Prop := ∀ a b, (p : ℤ_[p]) ^ 2 ∣ (ψ - 1) a b

variable (A) in
def mv {ι : Type} [Fintype ι] {N : Type u} [AddCommGroup N] [Module A N] (ψ : Matrix ι ι ℤ_[p]) (x : ι → N) (a : ι) : N :=
  ∑ b, algebraMap ℤ_[p] A (ψ a b) • x b

structure Setting.AxTate (S : Setting p Γ A) : Prop where
  tf : ∀ a : A, (p : A) * a ∈ S.I → a ∈ S.I
  sat : ∀ c : ℤ_[p], algebraMap ℤ_[p] A c ∈ S.J 1 1 → (p : ℤ_[p]) ∣ c
  ax : ∃ e : ℕ, ∀ (n : ℕ) (a : A), (∀ g, S.σ g a - a ∈ S.J 1 n) → ∃ c : ℤ_[p], (p : A) ^ e * a - algebraMap ℤ_[p] A c ∈ S.J 1 n
  tate : ∃ e : ℕ, ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Γ) (ψ : Matrix ι ι ℤ_[p]) (x : ι → A), S.Small γ → SmallM ψ →
    (∀ h, S.χ h = 1 → ∀ a, S.σ h (x a) - x a ∈ S.J 1 n) → (∀ a, S.σ γ (x a) - mv A ψ x a ∈ S.J 1 n) →
    ∀ a, (p : A) ^ e * mv A (ψ - 1) x a ∈ S.J 1 n
  ex : ∃ γ, S.Small γ ∧ ∀ j : ℤ, j ≠ 0 → S.χ γ ^ j ≠ 1

structure SemilinearOperatorModule (S : Setting p Γ A) where
  X : Type u
  [ag : AddCommGroup X]
  [md : Module A X]
  act : ∀ g, X →ₛₗ[S.σ g] X

attribute [instance] SemilinearOperatorModule.ag SemilinearOperatorModule.md

variable {S : Setting p Γ A}

structure SemilinearOperatorModule.Hom (M : SemilinearOperatorModule.{u} S) (N : SemilinearOperatorModule.{v} S) where
  f : M.X →ₗ[A] N.X
  comm : ∀ g x, f (M.act g x) = N.act g (f x)

section

variable (p) {M : Type u} {N : Type v} {L : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]

def InjUp (e : ℕ) (f : M →ₗ[A] N) : Prop := ∀ x, f x = 0 → (p : A) ^ e • x = 0

def SurjUp (e : ℕ) (f : M →ₗ[A] N) : Prop := ∀ y, ∃ x, f x = (p : A) ^ e • y

def IsoUp (e : ℕ) (f : M →ₗ[A] N) : Prop := InjUp p e f ∧ SurjUp p e f

def ExactUp (e : ℕ) (f : M →ₗ[A] N) (g : N →ₗ[A] L) : Prop :=
  (∀ x, (p : A) ^ e • g (f x) = 0) ∧ ∀ y, g y = 0 → ∃ x, f x = (p : A) ^ e • y

end

def SemilinearOperatorModule.IsHodgeTateTwistUpTo (N : SemilinearOperatorModule.{u} S) (j : ℤ) (e : ℕ) : Prop :=
  ∃ (E : ModuleCat.{0} ℤ_[p]) (f : (A ⧸ S.I) ⊗[ℤ_[p]] E →ₗ[A] N.X), (∃ m : ℕ, ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) ∧ IsoUp p e f ∧
    ∀ g x, N.act g (f (1 ⊗ₜ x)) = S.c g j • f (1 ⊗ₜ x)

def HasTwist (j : ℤ) (N : ℕ → SemilinearOperatorModule.{u} S) : Prop := ∃ e, ∀ n, (N n).IsHodgeTateTwistUpTo j e

def SemilinearOperatorModule.Eig (N : SemilinearOperatorModule.{u} S) {ι : Type} [Fintype ι] (γ : Γ) (ψ : Matrix ι ι ℤ_[p]) (x : ι → N.X) : Prop :=
  (∀ h, S.χ h = 1 → ∀ a, N.act h (x a) = x a) ∧ ∀ a, N.act γ (x a) = mv A ψ x a

def Setting.poly (S : Setting p Γ A) (γ : Γ) (s : Finset ℤ) : ℤ_[p][X] := ∏ j ∈ s, (X - C ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p]))

def HasWeights (s : Finset ℤ) (N : ℕ → SemilinearOperatorModule.{u} S) : Prop :=
  ∃ e : ℕ, ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Γ) (ψ : Matrix ι ι ℤ_[p]) (x : ι → (N n).X), S.Small γ → SmallM ψ →
    (N n).Eig γ ψ x → ∀ a, (p : A) ^ e • mv A (aeval ψ (S.poly γ s)) x a = 0

def SemilinearOperatorModule.twist (N : SemilinearOperatorModule.{u} S) (a : ℤ) : SemilinearOperatorModule.{u} S where
  X := N.X
  act g := S.c g a • N.act g

def SemilinearOperatorModule.pi {ι : Type} (N : ι → SemilinearOperatorModule.{u} S) : SemilinearOperatorModule.{u} S where
  X := ∀ i, (N i).X
  act g :=
    { toFun x i := (N i).act g (x i)
      map_add' _ _ := funext fun _ => map_add _ _ _
      map_smul' _ _ := funext fun i => ((N i).act g).map_smulₛₗ _ _ }

def SemilinearOperatorModule.Stable (N : SemilinearOperatorModule.{u} S) (W : Submodule A N.X) : Prop := ∀ g, ∀ x ∈ W, N.act g x ∈ W

def SemilinearOperatorModule.sq (N : SemilinearOperatorModule.{u} S) (Z B : Submodule A N.X) (hZ : N.Stable Z) (hB : N.Stable B) : SemilinearOperatorModule.{u} S where
  X := Z ⧸ B.submoduleOf Z
  act g := Submodule.mapQ _ _ (((N.act g).domRestrict Z).codRestrict Z fun x => hZ g x x.2) fun x hx => hB g x hx

theorem Setting.σ_J (S : Setting p Γ A) (g : Γ) (k n : ℕ) : S.J k n ≤ (S.J k n).comap (S.σ g) := by
  refine sup_le ?_ ?_
  · refine le_trans ?_ (Ideal.comap_mono le_sup_left)
    exact (Ideal.pow_right_mono (J := S.I.comap (S.σ g)) (fun a h => S.σ_mem g a h) k).trans (Ideal.le_comap_pow _ k)
  · rw [Ideal.span_le]
    rintro _ rfl
    change S.σ g _ ∈ S.J k n
    rw [map_pow, map_natCast]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

def Setting.lat (S : Setting p Γ A) {d : Type} [Fintype d] (ρ : Γ → Matrix d d ℤ_[p]) (k n : ℕ) : SemilinearOperatorModule.{0} S where
  X := d → A ⧸ S.J k n
  act g :=
    { toFun b := mv A (ρ g) fun l => Ideal.quotientMap _ (S.σ g) (S.σ_J g k n) (b l)
      map_add' _ _ := funext fun _ => by simp [mv, Finset.sum_add_distrib]
      map_smul' r b := funext fun _ => by
        simp only [mv, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b l)
        rw [smul_comm, ← hy]
        congr 1
        exact congrArg (Ideal.Quotient.mk _) (map_mul (S.σ g) r y) }

structure Cx (S : Setting p Γ A) where
  X : ℕ → SemilinearOperatorModule.{u} S
  d : ∀ m, (X m).Hom (X (m + 1))
  dd : ∀ m x, (d (m + 1)).f ((d m).f x) = 0

structure Cx.Sub (K : Cx.{u} S) where
  W : ∀ m, Submodule A (K.X m).X
  st : ∀ m, (K.X m).Stable (W m)
  d_mem : ∀ m, ∀ x ∈ W m, (K.d m).f x ∈ W (m + 1)

variable {K : Cx.{u} S}

def Cx.top (K : Cx.{u} S) : K.Sub := ⟨fun _ => ⊤, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

def Cx.bot (K : Cx.{u} S) : K.Sub :=
  ⟨fun _ => ⊥, fun _ _ _ h => by rw [(Submodule.mem_bot _).1 h, map_zero]; exact zero_mem _,
    fun _ _ h => by rw [(Submodule.mem_bot _).1 h, map_zero]; exact zero_mem _⟩

def Cx.Sub.bd (U : K.Sub) : ∀ m, Submodule A (K.X m).X
  | 0 => ⊥
  | m + 1 => (U.W m).map (K.d m).f

theorem Cx.Sub.bd_st (U : K.Sub) : ∀ m, (K.X m).Stable (U.bd m)
  | 0 => K.bot.st 0
  | m + 1 => by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, U.st m g y hy, (K.d m).comm g y⟩

def Cx.QuotientComplexCohomology (U V : K.Sub) (m : ℕ) : SemilinearOperatorModule.{u} S :=
  (K.X m).sq (U.W m ⊓ (V.W (m + 1)).comap (K.d m).f) (V.W m ⊔ U.bd m)
    (fun g x h => ⟨U.st m g x h.1, by
      change (K.d m).f _ ∈ V.W (m + 1)
      rw [(K.d m).comm]
      exact V.st _ g _ h.2⟩)
    fun g x h => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
      rw [map_add]
      exact Submodule.add_mem_sup (V.st m g a ha) (U.bd_st m g b hb)

def Cx.H (K : Cx.{u} S) (m : ℕ) : SemilinearOperatorModule.{u} S := Cx.QuotientComplexCohomology K.top K.bot m

structure DoubleComplexDecalage (S : Setting p Γ A) (k : ℕ) where
  B : Cx.{u} S
  K : ℕ → Cx.{u} S
  ε : ∀ q, (B.X q).Hom ((K 0).X q)
  h : ∀ a q, ((K a).X q).Hom ((K (a + 1)).X q)
  ε_d : ∀ q x, (ε (q + 1)).f ((B.d q).f x) = ((K 0).d q).f ((ε q).f x)
  h_d : ∀ a q x, (h a (q + 1)).f (((K a).d q).f x) = ((K (a + 1)).d q).f ((h a q).f x)
  inj : ∀ q, Function.Injective (ε q).f
  ex₀ : ∀ q, Function.Exact (ε q).f (h 0 q).f
  ex : ∀ a q, Function.Exact (h a q).f (h (a + 1) q).f
  W : ∀ a, ℕ → (K a).Sub
  h_mem : ∀ a j q, ∀ x ∈ (W a j).W q, (h a q).f x ∈ (W (a + 1) j).W q
  W_zero : ∀ a q, (W a 0).W q = ⊤
  W_le : ∀ a j q, (W a (j + 1)).W q ≤ (W a j).W q
  W_last : ∀ a q, (W a k).W q = ⊥

variable (p) in
def Framed (d : ℕ) (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Prop :=
  Algebra.FiniteType ℤ_[p] R ∧ ∃ x : Fin d → Localization.Away (p : R), (MvPolynomial.aeval (R := ℤ_[p]) x).toRingHom.Etale

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
