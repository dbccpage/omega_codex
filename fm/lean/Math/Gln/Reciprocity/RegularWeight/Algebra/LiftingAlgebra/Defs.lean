import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation

def QuasiProjectiveRepresenting (Λ : Type) [CommRing Λ] {I : Type}
    (S : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I → D)) (β : Λ) (G : ℕ) : Prop :=
  (∃ (n : ℕ) (s : Fin n → I → Λ) (ω : Fin n → I →₀ Λ), (∀ i, s i ∈ S Λ) ∧
    ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ S D, ∀ a,
      β • σ a = ∑ i, s i a • (ω i).sum fun b c => c • σ b) ∧
  ∀ (Λ' : Type) [CommRing Λ'] [Algebra Λ Λ'] [Finite Λ'] [IsLocalRing Λ'] [IsPrincipalIdealRing Λ'],
    algebraMap Λ Λ' β ^ 2 ≠ 0 → ∀ (r : ℕ) (s : Fin r → I → Λ'), (∀ i, s i ∈ S Λ') →
    Submodule.span Λ' (Set.range fun a i => s i a) = ⊤ → r ≤ G

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def DerivationsAlong {R₀ R Λ : Type} [CommRing R₀] [CommRing R] [CommRing Λ] (f : R₀ →+* R) (x : R →+* Λ)
    (D : Type) [AddCommGroup D] [Module Λ D] : Set (R → D) :=
  {δ | (∀ a b, δ (a + b) = δ a + δ b) ∧ (∀ a b, δ (a * b) = x a • δ b + x b • δ a) ∧ ∀ r, δ (f r) = 0}
def Unif (ϖ : OE E) : Prop := ‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o
abbrev OPt (A : CompleteNoetherianLocalAlgebra E) : Type := A.R →ₐ[OE E] OE E
def OPt.pt {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) : Pt A := (Algebra.ofId (OE E) (Ql l)).comp y
def spanAlgebraMapPow (ϖ : OE E) (c : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] : Ideal A :=
  Ideal.span {algebraMap (OE E) A ϖ ^ c}
def IsDisc (A : CompleteNoetherianLocalAlgebra E) (u : A.R) : Prop :=
  IsCop (ι := Empty) (fun v => v.elim) 1 A (fun v => v.elim) fun _ => u

def Link (ϖ : OE E) (c N : ℕ) {R₀ A : CompleteNoetherianLocalAlgebra E} (J : Ideal R₀.R) (xb : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R)
    (y y' : OPt R₀ × OPt A) : Prop :=
  ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : R₀.R →ₐ[OE E] B.R) (e : A.R →ₐ[OE E] B.R) (b b' : OPt B),
    IsDomain B.R ∧ (l : B.R) ≠ 0 ∧ J ≤ RingHom.ker φ ∧
    (∀ r a, Ideal.Quotient.mk _ a = xb r → φ r - e a ∈ spanAlgebraMapPow ϖ c B.R) ∧
    b.comp φ = y.1 ∧ b.comp e = y.2 ∧ b'.comp φ = y'.1 ∧ b'.comp e = y'.2
def TanLe {R₀ : CompleteNoetherianLocalAlgebra E} (J : Ideal R₀.R) (d : ℕ) (y : OPt R₀) : Prop :=
  Module.finrank (Ql l) (Tan R₀ J y.pt) ≤ d
def Chain (ϖ : OE E) (c N : ℕ) {R₀ A : CompleteNoetherianLocalAlgebra E} (J : Ideal R₀.R) (d : ℕ)
    (xb : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) : OPt R₀ × OPt A → OPt R₀ × OPt A → Prop :=
  Relation.ReflTransGen fun y y' => TanLe J d y.1 ∧ Link ϖ c N J xb y y'

namespace T
def LiftingAlongPath : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b c N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ₀ ξ₁ : OPt R) (a₀ a₁ : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 3 * b + 3 ≤ c → c ≤ N → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ N (OE E) ∧ ξ₁ r - a₁ a ∈ spanAlgebraMapPow ϖ N (OE E)) →
  TanLe J d (ξ₀.comp f) → Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) (ξ₁.comp f, a₁) →
  𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ₀ → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → 𝔮 ≤ RingHom.ker ξ₁

def HtPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (𝔮 : Ideal A.R) (y : Pt A) (D : ℕ),
  FiniteDimensional ℚ_[l] E → 𝔮.IsPrime → 𝔮 ≤ RingHom.ker y →
  ((D + 1 : ℕ) ≤ quotientKrullDim A 𝔮 ↔ (D : ℕ∞) ≤ ((RingHom.ker y).map (Ideal.Quotient.mk 𝔮)).height)
def FibDim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R Ω : CompleteNoetherianLocalAlgebra E) (g : R.R →ₐ[OE E] Ω.R) (y : Pt Ω)
  (D : ℕ), FiniteDimensional ℚ_[l] E → IsDomain Ω.R → (D + 1 : ℕ) ≤ quotientKrullDim Ω ⊥ →
  (∀ P : Ideal Ω.R, P.IsPrime → P ≤ RingHom.ker y → (RingHom.ker (y.comp g)).map g ≤ P →
    P = RingHom.ker y) → (D + 1 : ℕ) ≤ quotientKrullDim R (RingHom.ker g)
def SmoothPointLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T R : CompleteNoetherianLocalAlgebra E) (I : Ideal T.R)
  (g : T.R →ₐ[OE E] R.R) (ξ : OPt R) (𝔮 : Ideal R.R) (𝔞 : Ideal R.R) (D : ℕ), FiniteDimensional ℚ_[l] E →
  𝔮.IsPrime → 𝔞 ≤ 𝔮 → I.map g ≤ 𝔞 → 𝔮 ≤ RingHom.ker ξ → (D + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → TanLe I D (ξ.comp g) →
  (∀ δ ∈ Tan R 𝔞 ξ.pt, (∀ t, δ (g t) = 0) → δ = 0) →
  ∀ (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l), IsUnit (l : C) →
    IsNilpotent (RingHom.ker π) →
    (∀ ψ : R.R →ₐ[OE E] C, π.comp ψ = ξ.pt → 𝔞 ≤ RingHom.ker ψ → 𝔮 ≤ RingHom.ker ψ) ∧
    ∀ φ : T.R →ₐ[OE E] C, π.comp φ = OPt.pt (ξ.comp g) → I ≤ RingHom.ker φ →
      ∃ ψ : R.R →ₐ[OE E] C, π.comp ψ = ξ.pt ∧ ψ.comp g = φ ∧ 𝔞 ≤ RingHom.ker ψ
def Dilate : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (A : CompleteNoetherianLocalAlgebra E) (𝔭 : Ideal A.R) (z : OPt A)
  (D M : ℕ), FiniteDimensional ℚ_[l] E → Unif ϖ → 𝔭.IsPrime → 𝔭 ≤ RingHom.ker z → (D + 1 : ℕ) ≤ quotientKrullDim A 𝔭 →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[OE E] B.R) (z' : OPt B), IsDomain B.R ∧ z'.comp ι = z ∧ 𝔭 ≤ RingHom.ker ι ∧
    (D + 1 : ℕ) ≤ quotientKrullDim B ⊥ ∧ (∀ a, z a = 0 → ι a ∈ spanAlgebraMapPow ϖ M B.R) ∧
    ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z).map ι ≤ P → P = RingHom.ker z'

end T

def Sol {I κ : Type} (c₀ : I → OE E) (𝒥 : Set (MvPolynomial I (OE E)))
    (𝒥' : κ → Set (MvPolynomial I (OE E))) (A : CompleteNoetherianLocalAlgebra E) : Set (I → A.R) :=
  {x | (∀ i, x i - algebraMap _ _ (c₀ i) ∈ maximalIdeal A.R) ∧ (∀ p ∈ 𝒥, MvPolynomial.aeval x p = 0) ∧
    ∀ K : ℕ, ∃ n, ∀ p ∈ 𝒥' n, MvPolynomial.aeval x p ∈ maximalIdeal A.R ^ K}

namespace T
def Repr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (I κ : Type) [Nonempty κ] (c₀ : I → OE E)
  (𝒥 : Set (MvPolynomial I (OE E))) (𝒥' : κ → Set (MvPolynomial I (OE E))) (h : ℕ),
  FiniteDimensional ℚ_[l] E → (∀ n n', ∃ n'', 𝒥' n'' ⊆ 𝒥' n ∩ 𝒥' n') →
  (∃ A : CompleteNoetherianLocalAlgebra E, (Sol c₀ 𝒥 𝒥' A).Nonempty) →
  (∀ A : CompleteNoetherianLocalAlgebra E, maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ → Nat.card A.R = Nat.card (rs E).range ^ 2 →
    (Sol c₀ 𝒥 𝒥' A).Finite ∧ (Sol c₀ 𝒥 𝒥' A).ncard ≤ Nat.card (rs E).range ^ h) →
  ∃ (R : CompleteNoetherianLocalAlgebra E) (x : I → R.R) (t : Fin h → R.R), x ∈ Sol c₀ 𝒥 𝒥' R ∧
    maximalIdeal R.R = Ideal.span (Set.range t) ⊔ lam R ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E), ∀ y ∈ Sol c₀ 𝒥 𝒥' A, ∃! f : R.R →ₐ[OE E] A.R, ∀ i, f (x i) = y i
end T

structure IsULim (U : Ultrafilter ℕ) (P : CompleteNoetherianLocalAlgebra E) (Rn : ℕ → CompleteNoetherianLocalAlgebra E) (π : ∀ n, P.R →ₐ[OE E] (Rn n).R)
    (R : CompleteNoetherianLocalAlgebra E) (L : (∀ n, (Rn n).R) →ₐ[OE E] R.R) : Prop where
  surjn : ∀ n, Function.Surjective (π n)
  surj : ∀ r, ∃ p : P.R, L (fun n => π n p) = r
  iff : ∀ (K : ℕ) y, L y ∈ maximalIdeal R.R ^ K ↔ ∀ᶠ n in (U : Filter ℕ), y n ∈ maximalIdeal (Rn n).R ^ K

namespace T
def ULimEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (P : CompleteNoetherianLocalAlgebra E) (Rn : ℕ → CompleteNoetherianLocalAlgebra E)
  (π : ∀ n, P.R →ₐ[OE E] (Rn n).R), FiniteDimensional ℚ_[l] E → (∀ n, Function.Surjective (π n)) →
  (∃ R L, IsULim U P Rn π R L) ∧ ∀ R L, IsULim U P Rn π R L →
    (∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ p : P.R,
      L (fun n => π n p) ∈ maximalIdeal R.R ^ K ↔ π n p ∈ maximalIdeal (Rn n).R ^ K) ∧
    ∀ (B : CompleteNoetherianLocalAlgebra E) (Y : Set (∀ n, (Rn n).R)) (v : (∀ n, (Rn n).R) → B.R),
      (∀ K : ℕ, ∃ S ∈ U, ∃ φ : ∀ n ∈ S, (Rn n).R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1),
        ∀ y ∈ Y, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, φ n h (y n) = Ideal.Quotient.mk _ (v y)) →
      ∃ ψ : R.R →ₐ[OE E] B.R, ∀ y ∈ Y, ψ (L y) = v y
end T
end FramedDeformation
end
end
section

open IsLocalRing

namespace FramedDeformation.NilpotentGeneration

theorem nil_step {A : Type} [CommRing A] (C : Subring A) (b : Ideal A)
    (res : ∀ a, ∃ c ∈ C, a - c ∈ b) (g : Set A) (hg : ∀ x ∈ g, x ∈ C ∧ x ∈ b)
    (hb : b ≤ Ideal.span g ⊔ b ^ 2) (j : ℕ) :
    ∀ x ∈ b ^ j, ∃ c ∈ C, c ∈ b ^ j ∧ x - c ∈ b ^ (j + 1) := by
  induction j with
  | zero =>
    intro x _
    obtain ⟨c, hc, h⟩ := res x
    exact ⟨c, hc, by simp, by simpa using h⟩
  | succ j ih =>
    have hQ : ∀ u ∈ Ideal.span g, ∀ n ∈ b ^ j,
        ∃ c ∈ C, c ∈ b ^ (j + 1) ∧ u * n - c ∈ b ^ (j + 1 + 1) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        intro n hn
        obtain ⟨c, hc, hc', hr⟩ := ih n hn
        obtain ⟨h1, h2⟩ := hg u hu
        refine ⟨u * c, C.mul_mem h1 hc, ?_, ?_⟩
        · rw [pow_succ']; exact Ideal.mul_mem_mul h2 hc'
        · rw [← mul_sub, pow_succ' b (j + 1)]; exact Ideal.mul_mem_mul h2 hr
      | zero => exact fun n _ => ⟨0, C.zero_mem, zero_mem _, by simp⟩
      | add u v _ _ hu hv =>
        intro n hn
        obtain ⟨c, hc, hc', hr⟩ := hu n hn
        obtain ⟨d, hd, hd', hs⟩ := hv n hn
        refine ⟨c + d, C.add_mem hc hd, add_mem hc' hd', ?_⟩
        have := add_mem hr hs
        convert this using 1
        ring
      | smul a u _ hu =>
        intro n hn
        obtain ⟨c, hc, hc', hr⟩ := hu (a * n) (Ideal.mul_mem_left _ _ hn)
        refine ⟨c, hc, hc', ?_⟩
        convert hr using 1
        simp only [smul_eq_mul]
        ring
    intro x hx
    rw [pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 (hb hm)
      obtain ⟨c, hc, hc', h⟩ := hQ u hu n hn
      refine ⟨c, hc, hc', ?_⟩
      have h1 : r * n ∈ b ^ (j + 1 + 1) := by
        have := Ideal.mul_mem_mul hr hn
        rwa [← pow_add, show 2 + j = j + 1 + 1 by omega] at this
      convert add_mem h h1 using 1
      ring
    | add x _ y _ hx hy =>
      obtain ⟨c, hc, hc', h⟩ := hx
      obtain ⟨d, hd, hd', h'⟩ := hy
      refine ⟨c + d, C.add_mem hc hd, add_mem hc' hd', ?_⟩
      convert add_mem h h' using 1
      ring

theorem nil_gen {A : Type} [CommRing A] (C : Subring A) (b : Ideal A) {N : ℕ} (hN : b ^ N = ⊥)
    (res : ∀ a, ∃ c ∈ C, a - c ∈ b) (g : Set A) (hg : ∀ x ∈ g, x ∈ C ∧ x ∈ b)
    (hb : b ≤ Ideal.span g ⊔ b ^ 2) (a : A) : a ∈ C := by
  have key : ∀ d j, j + d = N → ∀ x ∈ b ^ j, x ∈ C := by
    intro d
    induction d with
    | zero =>
      intro j hj x hx
      rw [add_zero] at hj
      rw [hj, hN] at hx
      rw [(Ideal.mem_bot.1 hx)]
      exact C.zero_mem
    | succ d ih =>
      intro j hj x hx
      obtain ⟨c, hc, _, h⟩ := nil_step C b res g hg hb j x hx
      have := C.add_mem hc (ih (j + 1) (by omega) _ h)
      simpa using this
  exact key N 0 (by omega) a (by simp)

theorem span_fin {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nonempty ι] (g : ι → V) (h : ℕ) (hh : Module.finrank K V ≤ h) :
    ∃ s : Fin h → ι, ∀ i, g i ∈ Submodule.span K (Set.range (g ∘ s)) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent K (Set.range g)
  have : Fintype b := hl.setFinite.fintype
  have hc : Fintype.card b ≤ h := (hl.fintype_card_le_finrank).trans hh
  let e := (Fintype.equivFin b)
  choose u hu using fun x : b => hb x.2
  refine ⟨fun j => if hj : j.1 < Fintype.card b then u (e.symm ⟨j.1, hj⟩) else Classical.arbitrary ι,
    fun i => ?_⟩
  have h1 : Submodule.span K b ≤ Submodule.span K (Set.range (g ∘ fun j : Fin h =>
      if hj : j.1 < Fintype.card b then u (e.symm ⟨j.1, hj⟩) else Classical.arbitrary ι)) := by
    refine Submodule.span_le.2 fun x hx => Submodule.subset_span ?_
    let m := e ⟨x, hx⟩
    refine ⟨⟨m.1, m.2.trans_le hc⟩, ?_⟩
    simp only [Function.comp, m.2, dite_true]
    simp only [Fin.eta, Equiv.symm_apply_apply, m]
    exact hu ⟨x, hx⟩
  exact h1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩)

theorem form_ex {P : Type} [CommRing P] (mm N : Ideal P) [mm.IsMaximal] (h2 : mm ^ 2 ≤ N) {p : P}
    (hp : p ∈ mm) (hn : p ∉ N) : ∃ f : mm →ₗ[P] (P ⧸ mm),
      (∀ (q : P) (hq : q ∈ mm), q ∈ N → f ⟨q, hq⟩ = 0) ∧ f ⟨p, hp⟩ ≠ 0 := by
  let Z : Submodule P mm := Submodule.comap (Submodule.subtype mm) N
  have tors : Module.IsTorsionBySet P (mm ⧸ Z) mm := by
    intro x a
    induction x using Submodule.Quotient.induction_on with
    | H q =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine Submodule.mem_comap.2 (h2 ?_)
      rw [pow_two]
      exact Ideal.mul_mem_mul a.2 q.2
  let _ := tors.module
  let _ : Field (P ⧸ mm) := Ideal.Quotient.field mm
  have hx : (Submodule.Quotient.mk ⟨p, hp⟩ : mm ⧸ Z) ≠ 0 := fun h =>
    hn (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero Z).1 h))
  have := mt (Module.forall_dual_apply_eq_zero_iff (P ⧸ mm) _).1 hx
  obtain ⟨f, hf⟩ := not_forall.1 this
  refine ⟨(f.restrictScalars P).comp Z.mkQ, fun q hq h => ?_, hf⟩
  have : (Submodule.Quotient.mk ⟨q, hq⟩ : mm ⧸ Z) = 0 :=
    (Submodule.Quotient.mk_eq_zero Z).2 (Submodule.mem_comap.2 h)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, this, map_zero]

end FramedDeformation.NilpotentGeneration
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.UltralimitQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

structure Ser (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ) : Type 1 where
  P : CompleteNoetherianLocalAlgebra E
  ι : R₀.R →ₐ[OE E] P.R
  Y : Fin n → P.R
  D : Fin n → P.R →ₗ[OE E] P.R
  cop : IsCop (ι := Unit) (fun _ => R₀) n P (fun _ => ι) Y
  mul : ∀ j a b, D j (a * b) = a * D j b + b * D j a
  base : ∀ j a, D j (ι a) = 0
  var : ∀ j i, D j (Y i) = if i = j then 1 else 0
structure Pres {R₀ R : CompleteNoetherianLocalAlgebra E} (f : R₀.R →ₐ[OE E] R.R) : Type 1 where
  n : ℕ
  r : ℕ
  S : Ser R₀ n
  g : S.P.R →ₐ[OE E] R.R
  F : Fin r → S.P.R
  surj : Function.Surjective g
  comp : g.comp S.ι = f
  ker : RingHom.ker g = Ideal.span (Set.range F)
def Near (ϖ : OE E) (k N : ℕ) {S A B : Type} [CommRing S] [Algebra (OE E) S] [CommRing A]
    [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] (xb : S →ₐ[OE E] A ⧸ spanAlgebraMapPow ϖ N A)
    (ψ : S →ₐ[OE E] B) (e : A →ₐ[OE E] B) : Prop :=
  ∀ s a, Ideal.Quotient.mk _ a = xb s → ψ s - e a ∈ spanAlgebraMapPow ϖ k B
structure Cht (ϖ : OE E) (b N G : ℕ) {R₀ R : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} (Q : Pres f) (A : CompleteNoetherianLocalAlgebra E)
    (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) : Type where
  Yu : Fin Q.n → A.R
  Jm : Matrix (Fin Q.r) (Fin Q.n) A.R
  sg : Matrix (Fin Q.n) (Fin Q.r) A.R
  Pj : Matrix (Fin Q.n) (Fin Q.n) A.R
  hY : ∀ j, Ideal.Quotient.mk _ (Yu j) = xb (Q.g (Q.S.Y j))
  hJ : ∀ k j, Ideal.Quotient.mk _ (Jm k j) = xb (Q.g (Q.S.D j (Q.F k)))
  idem : Pj * Pj = (algebraMap _ A.R ϖ ^ b) • Pj
  app : ∀ i j, (sg * Jm + Pj - (algebraMap _ A.R ϖ ^ b) • (1 : Matrix (Fin Q.n) (Fin Q.n) A.R) :
    Matrix (Fin Q.n) (Fin Q.n) A.R) i j ∈
    spanAlgebraMapPow ϖ (2 * b + 1) A.R
  rank : ∀ a : OPt A, ∃ r ≤ G, ∃ (V : Matrix (Fin Q.n) (Fin r) (OE E))
    (L : Matrix (Fin r) (Fin Q.n) (OE E)), Pj.map a = V * L

section
variable {ϖ : OE E} {b N G : ℕ} {R₀ R A : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {Q : Pres f}
  {xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} (K : Cht ϖ b N G Q A xb)
  {B : Type} [CommRing B] [Algebra (OE E) B]
def Cht.projectedCoordinate (ψ : Q.S.P.R →ₐ[OE E] B) (e : A.R →ₐ[OE E] B) : Fin Q.n → B :=
  K.Pj.map e *ᵥ fun j => ψ (Q.S.Y j) - e (K.Yu j)
def Cht.Eqn (ψ : Q.S.P.R →ₐ[OE E] B) (e : A.R →ₐ[OE E] B) (X : Fin Q.n → B) : Prop :=
  Near ϖ (2 * b + 1) N (xb.comp Q.g) ψ e ∧ (K.sg.map e *ᵥ fun k => ψ (Q.F k)) + K.projectedCoordinate ψ e = X
end

def SerEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E →
  (∀ (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ), Nonempty (Ser R₀ n)) ∧
  ∀ (R₀ R : CompleteNoetherianLocalAlgebra E) (f : R₀.R →ₐ[OE E] R.R), Nonempty (Pres f)
def TaylorFirstOrderComplete : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ) (S : Ser R₀ n) (B : CompleteNoetherianLocalAlgebra E)
  (ψ ψ' : S.P.R →ₐ[OE E] B.R) (I : Ideal B.R), FiniteDimensional ℚ_[l] E →
  ψ.comp S.ι = ψ'.comp S.ι → (∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I) → ∀ p, ψ' p - ψ p ∈ I ∧
    ψ' p - ψ p - ∑ j, ψ (S.D j p) * (ψ' (S.Y j) - ψ (S.Y j)) ∈ I ^ 2
def TaylorFirstOrderNilpotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ) (S : Ser R₀ n)
  (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l) (ξ : OPt S.P)
  (ψ ψ' : S.P.R →ₐ[OE E] C) (I : Ideal C), FiniteDimensional ℚ_[l] E → IsNilpotent (RingHom.ker π) →
  π.comp ψ = ξ.pt → π.comp ψ' = ξ.pt →
  ψ.comp S.ι = ψ'.comp S.ι → (∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I) → ∀ p, ψ' p - ψ p ∈ I ∧
    ψ' p - ψ p - ∑ j, ψ (S.D j p) * (ψ' (S.Y j) - ψ (S.Y j)) ∈ I ^ 2
def DerivationsAlongPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ) (S : Ser R₀ n)
  (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] (x : S.P.R →ₐ[OE E] Λ) (M : Type) [AddCommGroup M]
  [Module Λ M], FiniteDimensional ℚ_[l] E →
  (Finite Λ ∨ ∃ ξ : OPt S.P, (Algebra.ofId (OE E) Λ).comp ξ = x) →
  ∀ δ ∈ DerivationsAlong (S.ι : R₀.R →+* S.P.R) (x : S.P.R →+* Λ) M, ∀ p, δ p = ∑ j, x (S.D j p) • δ (S.Y j)
def NearnessOnBaseAndVariables : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (k N : ℕ) (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ)
  (S : Ser R₀ n) (A B : CompleteNoetherianLocalAlgebra E) (xP : S.P.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ψ : S.P.R →ₐ[OE E] B.R)
  (e : A.R →ₐ[OE E] B.R) (Yu : Fin n → A.R), Unif ϖ → 1 ≤ k → k ≤ N →
  Near ϖ k N (xP.comp S.ι) (ψ.comp S.ι) e → (∀ j, Ideal.Quotient.mk _ (Yu j) = xP (S.Y j)) →
  (∀ j, ψ (S.Y j) - e (Yu j) ∈ spanAlgebraMapPow ϖ k B.R) → Near ϖ k N xP ψ e

def Newton : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (w : B.R) (I : Type) [Fintype I]
  (Φ : (I → B.R) → I → B.R) (ρ b : ℕ), IsDomain B.R → w ∈ maximalIdeal B.R → w ≠ 0 →
  (∀ k, ρ ≤ k → ∀ y y' : I → B.R, (∀ i, w ^ ρ ∣ y i) → (∀ i, w ^ k ∣ y' i - y i) →
    ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i)) →
  (∀ i, w ^ (ρ + b) ∣ Φ 0 i) → ∃! y, (∀ i, w ^ ρ ∣ y i) ∧ Φ y = 0
def Idem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (w : B.R) (n b M : ℕ)
  (p : Matrix (Fin n) (Fin n) B.R), IsDomain B.R → w ∈ maximalIdeal B.R → w ≠ 0 → 1 ≤ M →
  (∀ i j, w ^ (2 * b + M) ∣ (p * p - w ^ b • p) i j) →
  ∃ p' : Matrix (Fin n) (Fin n) B.R, p' * p' = w ^ b • p' ∧ ∀ i j, w ^ M ∣ (p' - p) i j
def Fix : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (K : Cht ϖ b N G Q A xb)
  (B : CompleteNoetherianLocalAlgebra E) (φ : R₀.R →ₐ[OE E] B.R) (e : A.R →ₐ[OE E] B.R) (X : Fin Q.n → B.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 3 * b + 1 ≤ N → IsDomain B.R → (l : B.R) ≠ 0 →
  Near ϖ (3 * b + 1) N (xb.comp f) φ e → (∀ i, X i ∈ spanAlgebraMapPow ϖ (3 * b + 1) B.R) →
  ∃! ψ : Q.S.P.R →ₐ[OE E] B.R, ψ.comp Q.S.ι = φ ∧ K.Eqn ψ e X

def Disc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (u : A.R),
  FiniteDimensional ℚ_[l] E → IsDisc A u → IsDomain A.R ∧ (l : A.R) ≠ 0 ∧
  ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ∃ a : OPt A, a u = o
def Split : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (n : ℕ) (p : Matrix (Fin n) (Fin n) (OE E))
  (β : OE E), FiniteDimensional ℚ_[l] E → β ≠ 0 → p * p = β • p →
  ∃ (r : ℕ) (V : Matrix (Fin n) (Fin r) (OE E)) (L L' : Matrix (Fin r) (Fin n) (OE E)),
    p = V * L ∧ p * V = β • V ∧ L' * V = 1
def Proj : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (G : ℕ) (R₀ R : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (β : Λ), FiniteDimensional ℚ_[l] E →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) β G →
  ∃ s : Matrix (Fin Q.n) (Fin Q.r) Λ,
    (Matrix.of fun k j => x (Q.g (Q.S.D j (Q.F k)))) *
      (β • (1 : Matrix (Fin Q.n) (Fin Q.n) Λ) - s * Matrix.of fun k j => x (Q.g (Q.S.D j (Q.F k)))) = 0
def ExistsChart : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 6 * b + 6 ≤ N → IsDomain A.R → (l : A.R) ≠ 0 →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  Nonempty (Cht ϖ b N G Q A (j.comp x))

def Jets : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (b₀ : OPt B) (z : B.R),
  IsDomain B.R → z ≠ 0 → ∃ (C : Type) (_ : CommRing C) (_ : Algebra (OE E) C)
    (π : C →ₐ[OE E] Ql l) (τ : B.R →ₐ[OE E] C), IsUnit (l : C) ∧ IsNilpotent (RingHom.ker π) ∧
    π.comp τ = b₀.pt ∧ τ z ≠ 0
def TanAdd : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (n d : ℕ) (S : Ser R₀ n)
  (J : Ideal R₀.R) (ξ : OPt S.P), FiniteDimensional ℚ_[l] E → J.map S.ι ≤ RingHom.ker ξ →
  TanLe J d (ξ.comp S.ι) → TanLe (J.map S.ι) (d + n) ξ
def Lin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (K : Cht ϖ b N G Q A xb)
  (ψ : OPt Q.S.P) (a : OPt A), Unif ϖ → Near ϖ (2 * b + 1) N (xb.comp Q.g) ψ a →
  ∃ U U' : Matrix (Fin Q.n) (Fin Q.n) (OE E), U' * U = 1 ∧
    (ϖ ^ b • (1 : Matrix (Fin Q.n) (Fin Q.n) (OE E)) - K.Pj.map a) *
      (K.sg.map a * (Matrix.of fun k j => ψ (Q.S.D j (Q.F k))) + K.Pj.map a) = ϖ ^ (2 * b) • U
      - ϖ ^ b • K.Pj.map a
def Rigid : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (K : Cht ϖ b N G Q A xb)
  (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l) (ξ : OPt Q.S.P) (a : OPt A)
  (ψ ψ' : Q.S.P.R →ₐ[OE E] C) (e : A.R →ₐ[OE E] C) (X : Fin Q.n → C),
  FiniteDimensional ℚ_[l] E → Unif ϖ → IsUnit (l : C) → IsNilpotent (RingHom.ker π) →
  Near ϖ (2 * b + 1) N (xb.comp Q.g) ξ a → π.comp ψ = ξ.pt → π.comp ψ' = ξ.pt → π.comp e = a.pt →
  ψ.comp Q.S.ι = ψ'.comp Q.S.ι → (K.sg.map e *ᵥ fun k => ψ (Q.F k)) + K.projectedCoordinate ψ e = X →
  K.Pj.map e *ᵥ X = (algebraMap _ C ϖ ^ b) • X → (∀ k, ψ' (Q.F k) = 0) →
  ((K.Pj.map a).map (algebraMap _ C) *ᵥ fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) = 0 → ψ = ψ'
def RelTan : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (K : Cht ϖ b N G Q A xb)
  (𝔞 : Ideal R.R) (ξ : OPt R) (a : OPt A), FiniteDimensional ℚ_[l] E → Unif ϖ →
  Near ϖ (2 * b + 1) N (xb.comp Q.g) (ξ.comp Q.g) a → ∀ δ ∈ Tan R 𝔞 ξ.pt, (∀ r, δ (f r) = 0) →
  ((K.Pj.map a).map (algebraMap _ (Ql l)) *ᵥ fun j => δ (Q.g (Q.S.Y j))) = 0 → δ = 0
def Family : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (K : Cht ϖ b N G Q A xb)
  (J : Ideal R₀.R) (𝔮 : Ideal R.R) (B : CompleteNoetherianLocalAlgebra E) (ψ : Q.S.P.R →ₐ[OE E] B.R) (e : A.R →ₐ[OE E] B.R)
  (X : Fin Q.n → B.R) (b₀ : OPt B) (ξ : OPt R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → IsDomain B.R → K.Eqn ψ e X →
  K.Pj.map e *ᵥ X = (algebraMap _ B.R ϖ ^ b) • X → J ≤ RingHom.ker (ψ.comp Q.S.ι) →
  b₀.comp ψ = ξ.comp Q.g → TanLe J d (ξ.comp f) →
  𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ → (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮 → ∀ p, Q.g p ∈ 𝔮 → ψ p = 0

def TangentSpaceOfQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (f : R₀.R →ₐ[OE E] R.R) (Q : Pres f) (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (_ : Cht ϖ b N G Q A xb)
  (J : Ideal R₀.R) (ξ : OPt R) (a : OPt A), FiniteDimensional ℚ_[l] E → Unif ϖ →
  Near ϖ (2 * b + 1) N (xb.comp Q.g) (ξ.comp Q.g) a → J.map f ≤ RingHom.ker ξ →
  TanLe J d (ξ.comp f) → TanLe (J.map f) (d + G) ξ

end FramedDeformation.UltralimitQuotients

namespace FramedDeformation.T
def PrimeDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (b N d G : ℕ) (R₀ R A : CompleteNoetherianLocalAlgebra E)
  (u : A.R) (J : Ideal R₀.R) (f : R₀.R →ₐ[OE E] R.R) (Λ : Type) [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ]
  (x : R.R →ₐ[OE E] Λ) (j : Λ →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (ξ₀ : OPt R) (a₀ : OPt A) (𝔮 : Ideal R.R),
  FiniteDimensional ℚ_[l] E → Unif ϖ → 6 * b + 6 ≤ N → IsDisc A u →
  QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ)) (algebraMap _ Λ ϖ ^ b) G →
  (∀ r a, Ideal.Quotient.mk _ a = j (x r) → ξ₀ r - a₀ a ∈ spanAlgebraMapPow ϖ N (OE E)) →
  TanLe J d (ξ₀.comp f) → 𝔮.IsPrime → J.map f ≤ 𝔮 → 𝔮 ≤ RingHom.ker ξ₀ →
  TanLe (J.map f) (d + G) ξ₀ ∧ quotientKrullDim R 𝔮 ≤ (d + G + 1 : ℕ)
end FramedDeformation.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter

namespace FramedDeformation.UltrafilterLimit
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_ultrafilter_adic_limit (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) {ι : Type} (W : Ultrafilter ι) (a : ι → A.R) :
    ∃ L, ∀ n, ∀ᶠ i in (W : Filter ι), L - a i ∈ maximalIdeal A.R ^ n := by
  have h : ∀ n, ∃ b, ∀ᶠ i in (W : Filter ι), b - a i ∈ maximalIdeal A.R ^ n := fun n => by
    have := PolarisedDeformation.ca2.fin_pow fd A n
    obtain ⟨c, hc⟩ := (W.map fun i =>
      Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a i)).eq_pure_of_finite
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : {Ideal.Quotient.mk (maximalIdeal A.R ^ n) b} ∈ W.map fun i =>
      Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a i) := by rw [hc]; simp
    exact ⟨b, Filter.mem_of_superset (Ultrafilter.mem_map.1 h1) fun i hi =>
      Ideal.Quotient.eq.1 (Eq.symm hi)⟩
  choose b hb using h
  have := A.complete
  obtain ⟨L, hL⟩ := prec_ex (I := maximalIdeal A.R) b fun m n h => by
    obtain ⟨i, h1, h2⟩ := ((hb m).and (hb n)).exists
    simpa using sub_mem h1 (Ideal.pow_le_pow_right h h2)
  exact ⟨L, fun n => (hb n).mono fun i h => by simpa using sub_mem h (hL n)⟩

theorem mem_iff_sub {C : Type} [CommRing C] (I : Ideal C) {a b : C} (h : a - b ∈ I) : a ∈ I ↔ b ∈ I :=
  ⟨fun ha => by simpa using sub_mem ha h, fun hb => by simpa using add_mem h hb⟩

theorem pow_map {A C : Type} [CommRing A] [CommRing C] [IsLocalRing A] [IsLocalRing C] (f : A →+* C)
    (hf : Function.Surjective f) (K : ℕ) :
    (maximalIdeal A ^ K).map f = maximalIdeal C ^ K := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ hf]

theorem phi_mem (B : CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [IsLocalRing C] [Algebra (OE E) C] (K : ℕ)
    (φ : C →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1)) {x : C} (hx : x ∈ maximalIdeal C) :
    ∃ b ∈ maximalIdeal B.R, φ x = Ideal.Quotient.mk _ b := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ x)
  obtain ⟨o, ho⟩ := B.res b
  by_cases h : ‖(o : Ql l)‖ < 1
  · exact ⟨b, by simpa using add_mem ho (B.lam o h), hb.symm⟩
  · exfalso
    have ou : IsUnit (algebraMap (OE E) C o) := (unit_iff.2 h).map _
    have u : IsUnit (x - algebraMap (OE E) C o) := by
      by_contra c
      have c' : x - algebraMap (OE E) C o ∈ maximalIdeal C := c
      have : algebraMap (OE E) C o ∈ maximalIdeal C := by simpa using sub_mem hx c'
      exact this ou
    have e : φ (x - algebraMap (OE E) C o) =
        Ideal.Quotient.mk (maximalIdeal B.R ^ (K + 1)) (b - algebraMap (OE E) B.R o) := by
      rw [map_sub, map_sub, ← hb, AlgHom.commutes]; rfl
    have z : Ideal.Quotient.mk (maximalIdeal B.R ^ (K + 1)) (b - algebraMap (OE E) B.R o) ^ (K + 1) = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow ho _)
    have u2 := (u.map φ).pow (K + 1)
    rw [e, z, isUnit_zero_iff] at u2
    have h1 : (1 : B.R) ∈ maximalIdeal B.R ^ (K + 1) := by
      have : Ideal.Quotient.mk (maximalIdeal B.R ^ (K + 1)) 1 = 0 := by rw [map_one]; exact u2.symm
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal B.R).ne_top
      (Ideal.pow_le_self (Nat.succ_ne_zero K) h1)

theorem phi_pow (B : CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [IsLocalRing C] [Algebra (OE E) C] (K : ℕ)
    (φ : C →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1)) {x : C} (hx : x ∈ maximalIdeal C ^ (K + 1)) :
    φ x = 0 := by
  have h1 : maximalIdeal C ≤ ((maximalIdeal B.R).map
      (Ideal.Quotient.mk (maximalIdeal B.R ^ (K + 1)))).comap (φ : C →+* _) := fun x hx => by
    obtain ⟨b, hb, e⟩ := phi_mem B K φ hx
    rw [Ideal.mem_comap]
    change φ x ∈ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hb
  have h2 := (Ideal.pow_right_mono h1 (K + 1)).trans (Ideal.le_comap_pow _ _) hx
  rw [Ideal.mem_comap, ← Ideal.map_pow, Ideal.map_quotient_self] at h2
  simpa using h2

theorem descend {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] [Algebra S A]
    [Algebra S B] [Algebra S C] (u : A →ₐ[S] B) (v : A →ₐ[S] C) (hu : Function.Surjective u)
    (h : ∀ a, u a = 0 → v a = 0) : ∃ w : B →ₐ[S] C, ∀ a, w (u a) = v a := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hu
  let w0 : (A ⧸ RingHom.ker u) →ₐ[S] C := Ideal.Quotient.liftₐ _ v fun a ha => h a ha
  refine ⟨w0.comp (e.symm : B →ₐ[S] (A ⧸ RingHom.ker u)), fun a => ?_⟩
  have : e.symm (u a) = Ideal.Quotient.mk _ a := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  change w0 (e.symm (u a)) = v a
  rw [this]; rfl

theorem limAlgW (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) {T : Type} [CommRing T] [Algebra (OE E) T]
    {ι : Type} (W : Ultrafilter ι) (k : ι → ℕ) (hk : ∀ J, ∀ᶠ i in (W : Filter ι), J ≤ k i)
    (good : ι → Prop) (hg : ∀ᶠ i in (W : Filter ι), good i)
    (G : ∀ i, good i → T →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ k i) :
    ∃ F : T →ₐ[OE E] B.R, ∀ t J, ∀ᶠ i in (W : Filter ι), ∀ (h : good i) (b : B.R),
      G i h t = Ideal.Quotient.mk _ b → F t - b ∈ maximalIdeal B.R ^ J := by
  classical
  have hc : ∀ i t, ∃ b : B.R, ∀ h : good i, G i h t = Ideal.Quotient.mk _ b := fun i t => by
    by_cases h : good i
    · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (G i h t)
      exact ⟨b, fun _ => hb.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  choose F hF using fun t => exists_ultrafilter_adic_limit fd B W fun i => c i t
  have := B.complete
  have cong : ∀ {J i} {a b : B.R}, J ≤ k i → Ideal.Quotient.mk (maximalIdeal B.R ^ k i) a =
      Ideal.Quotient.mk _ b → a - b ∈ maximalIdeal B.R ^ J := fun hJ e =>
    Ideal.pow_le_pow_right hJ (Ideal.Quotient.eq.1 e)
  have hcom : ∀ o, F (algebraMap (OE E) T o) = algebraMap (OE E) B.R o := fun o =>
    haus_eq (I := maximalIdeal B.R) fun J => by
      obtain ⟨i, h1, h2, h3⟩ := ((hF (algebraMap (OE E) T o) J).and ((hk J).and hg)).exists
      have e : c i (algebraMap (OE E) T o) - algebraMap (OE E) B.R o ∈ maximalIdeal B.R ^ J :=
        cong h2 (by rw [← hc i _ h3, AlgHom.commutes]; rfl)
      simpa using add_mem h1 e
  have hadd : ∀ s t, F (s + t) = F s + F t := fun s t =>
    haus_eq (I := maximalIdeal B.R) fun J => by
      obtain ⟨i, h1, h2, h3, h4, h5⟩ :=
        ((hF (s + t) J).and ((hF s J).and ((hF t J).and ((hk J).and hg)))).exists
      have e : c i (s + t) - (c i s + c i t) ∈ maximalIdeal B.R ^ J :=
        cong h4 (by rw [← hc i _ h5, map_add, map_add, ← hc i _ h5, ← hc i _ h5])
      have := add_mem (sub_mem (sub_mem h1 h2) h3) e
      convert this using 1; ring
  have hmul : ∀ s t, F (s * t) = F s * F t := fun s t =>
    haus_eq (I := maximalIdeal B.R) fun J => by
      obtain ⟨i, h1, h2, h3, h4, h5⟩ :=
        ((hF (s * t) J).and ((hF s J).and ((hF t J).and ((hk J).and hg)))).exists
      have e : c i (s * t) - c i s * c i t ∈ maximalIdeal B.R ^ J :=
        cong h4 (by rw [← hc i _ h5, map_mul, map_mul, ← hc i _ h5, ← hc i _ h5])
      have := add_mem (sub_mem (sub_mem h1 (Ideal.mul_mem_right (F t) _ h2))
        (Ideal.mul_mem_left _ (c i s) h3)) e
      convert this using 1; ring
  refine ⟨{ toFun := F, map_one' := by simpa using hcom 1, map_mul' := hmul,
            map_zero' := by simpa using hcom 0, map_add' := hadd, commutes' := hcom }, fun t J => ?_⟩
  filter_upwards [hF t J, hk J] with i h1 h2 h b e
  have e2 : c i t - b ∈ maximalIdeal B.R ^ J := cong h2 (by rw [← hc i t h, e])
  simpa using add_mem h1 e2

end FramedDeformation.UltrafilterLimit
end
