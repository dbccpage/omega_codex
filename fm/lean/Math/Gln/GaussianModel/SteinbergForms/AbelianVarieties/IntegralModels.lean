import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroupLaw

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Module
open scoped Pointwise NNReal

structure QPlace where
  p : ℕ
  prime : p.Prime
  v : Valuation Qbar ℝ≥0
  v_lt : v p < 1
  K : Finset Qbar

namespace QPlace
variable (P : QPlace)

instance : Fact P.p.Prime := ⟨P.prime⟩

structure Inertia (σ : Qbar →+* Qbar) : Prop where
  fix : ∀ x ∈ P.K, σ x = x
  near (x : Qbar) : P.v x ≤ 1 → P.v (σ x - x) < 1

def ring : Subring Qbar := P.v.integer ⊓ ⨅ (σ) (_ : P.Inertia σ), σ.eqLocus (.id _)

theorem mem_ring {x} : x ∈ P.ring ↔ P.v x ≤ 1 ∧ ∀ σ, P.Inertia σ → σ x = x := by
  simp [ring, Subring.mem_iInf, Valuation.mem_integer_iff, RingHom.mem_eqLocus]

theorem v_le (x : P.ring) : P.v x ≤ 1 := (P.mem_ring.1 x.2).1

theorem isUnit_iff {x : P.ring} : IsUnit x ↔ P.v x = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, e⟩ := h.exists_right_inv
    have : P.v x * P.v y = 1 := by rw [← map_mul, ← Subring.coe_mul, e]; simp
    exact (P.v_le x).antisymm (this ▸ mul_le_of_le_one_right' (P.v_le y))
  · have : x.1 ≠ 0 := fun e => by simp [e] at h
    exact .of_mul_eq_one ⟨x.1⁻¹, P.mem_ring.2 ⟨by simp [h], fun σ i => by simp [(P.mem_ring.1 x.2).2 σ i]⟩⟩ (Subtype.ext (mul_inv_cancel₀ this))

theorem not_isUnit_iff {x : P.ring} : ¬IsUnit x ↔ P.v x < 1 := by rw [isUnit_iff, (P.v_le x).lt_iff_ne]

instance : IsLocalRing P.ring := .of_nonunits_add fun _ _ a b =>
  P.not_isUnit_iff.2 (P.v.map_add_lt (P.not_isUnit_iff.1 a) (P.not_isUnit_iff.1 b))

abbrev Res := IsLocalRing.ResidueField P.ring

abbrev res : P.ring →+* P.Res := IsLocalRing.residue _

def Unramified : Prop := IsLocalRing.maximalIdeal P.ring = .span {(P.p : P.ring)}

def Frobenius (k : ℕ) (σ : Qbar →+* Qbar) : Prop := ∀ x, P.v x ≤ 1 → P.v (σ x - x ^ P.p ^ k) < 1

end QPlace

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {p : ℕ}

def tame (Λ : Submodule ℤ V) (p : ℕ) : AddSubgroup (V ⧸ Λ) where
  carrier := {a | ∃ k : ℕ, k.Coprime p ∧ k • a = 0}
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := fun ⟨k, c, e⟩ => ⟨k, c, by simp [e]⟩
  add_mem' := fun ⟨k, c, e⟩ ⟨l, d, f⟩ => ⟨k * l, c.mul_left d, by rw [nsmul_add, mul_nsmul, e, mul_nsmul', f]; simp⟩

def LeAt (p : ℕ) (Λ Λ' : Submodule ℤ V) : Prop := ∀ a ∈ Λ, Λ'.mkQ a ∈ tame Λ' p

section Jets
variable {T T' σ : Type}

def pullJets (φ : T → T') (ψ : Germ σ κ R) : (T' → MvPowerSeries κ R) →ₐ[R] T → MvPowerSeries σ R :=
  AlgHom.pi fun a => ψ.pull.comp (Pi.evalAlgHom R _ (φ a))

@[simp] theorem pullJets_apply (φ : T → T') (ψ : Germ σ κ R) (f a) : pullJets φ ψ f a = ψ.pull (f (φ a)) := rfl

abbrev pullSys (φ : T → T') (ψ : Germ σ κ R) (S : Submodule R (T' → MvPowerSeries κ R)) : Submodule R (T → MvPowerSeries σ R) :=
  S.map (pullJets φ ψ).toLinearMap

def Below (S S' : Submodule R (T → MvPowerSeries σ R)) : Prop :=
  ∀ s : Finset T, ∃ u : T → MvPowerSeries σ R, (∀ a ∈ s, IsUnit (u a)) ∧ ∀ f ∈ S, u * f ∈ S'

end Jets

open Classical in
structure Scheme (A : Torus V ι) (Λ : Submodule ℤ V) (p : ℕ) (R : Type) [CommRing R] where
  Θ : Matrix ι ι ℂ → Submodule R (tame Λ p → MvPowerSeries ι R)
  law : Law ι R
  mul_le {H H' : Matrix ι ι ℂ} : A.Ample Λ H → A.Ample Λ H' → Θ H * Θ H' ≤ Θ (H + H')
  le_mul {r : ℕ} (H : Fin r → Matrix ι ι ℂ) : (∀ i, A.Ample Λ (H i)) →
    ∃ c : ℕ, ∀ k : Fin r → ℕ, ∀ j, c ≤ k j → Θ (∑ i, k i • H i + H j) ≤ Θ (∑ i, k i • H i) * Θ (H j)
  exists_basis {H : Matrix ι ι ℂ} : A.Ample Λ H → ∃ (r : ℕ) (b : Basis (Fin r) R (Θ H)) (a : Fin r → tame Λ p),
    r = A.vol Λ H ∧ ∀ i j, constantCoeff ((b i).1 (a j)) = if i = j then 1 else 0
  exists_unit {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ s : Finset (tame Λ p), ∃ f ∈ Θ H, ∀ a ∈ s, IsUnit (f a)
  separates {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ a b, a ≠ b → ∃ f ∈ Θ H, constantCoeff (f a) = 0 ∧ IsUnit (f b)
  exists_coords {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ a i, ∃ f ∈ Θ H, constantCoeff (f a) = 0 ∧ ∀ j, coeff (.single j 1) (f a) = if i = j then 1 else 0
  exists_retraction {H : Matrix ι ι ℂ} : A.Ample Λ H → ∃ c : ℕ, ∀ k > 0, ∀ a,
    ∃ ρ : ({d : ι →₀ ℕ // d.degree < c * k} → R) →ₗ[R] Θ (k • H), ∀ f : Θ (k • H), ρ (fun d => coeff d.1 (f.1 a)) = f
  square {H : Matrix ι ι ℂ} : A.Ample Λ H → ∃ u : tame Λ p × tame Λ p → MvPowerSeries (ι ⊕ ι) R, IsUnit u ∧
    u • (pullSys (fun a : tame Λ p × tame Λ p => a.1 + a.2) law.add (Θ H) * pullSys (fun a : tame Λ p × tame Λ p => a.1 - a.2) law.sub (Θ H)) ≤
      pullSys Prod.fst (.proj .inl) (Θ (2 • H)) * pullSys Prod.snd (.proj .inr) (Θ (2 • H))
  pull_mul {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ k : ℕ, 0 < k → ∃ u : tame Λ p → MvPowerSeries ι R, IsUnit u ∧
    u • pullSys (fun a : tame Λ p => k • a) (law.mul k) (Θ H) ≤ Θ (k ^ 2 • H) ∧
    ∃ H', A.Ample Λ H' ∧ Θ (k ^ 2 • H + H') ≤ u • pullSys (fun a : tame Λ p => k • a) (law.mul k) (Θ H) * Θ H'

variable {A : Torus V ι} {B : Torus W κ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W}

namespace Scheme

def IsAsymptoticallyLeClass (X : Scheme A Λ p R) (S S' : Submodule R (tame Λ p → MvPowerSeries ι R)) : Prop :=
  ∀ H, A.Ample Λ H → ∀ j : ℕ, ∃ k > 0, Below ((S ^ j) ^ k) ((S' ^ j) ^ k * X.Θ (k • H))

@[ext] structure Hom (X : Scheme A Λ p R) (Y : Scheme B Λ' p R) where
  addr : tame Λ p →+ tame Λ' p
  germ : Germ ι κ R
  isHom : X.law.IsHom Y.law germ
  regular {H' : Matrix κ κ ℂ} : B.Ample Λ' H' → ∃ H, A.Ample Λ H ∧ Below (pullSys addr germ (Y.Θ H')) (X.Θ H)

namespace Hom
variable {X : Scheme A Λ p R} {Y : Scheme B Λ' p R} (φ : X.Hom Y)

abbrev pull : (tame Λ' p → MvPowerSeries κ R) →ₐ[R] tame Λ p → MvPowerSeries ι R := pullJets φ.addr φ.germ

abbrev sys (H' : Matrix κ κ ℂ) : Submodule R (tame Λ p → MvPowerSeries ι R) := pullSys φ.addr φ.germ (Y.Θ H')

def Pulls (H' : Matrix κ κ ℂ) (H : Matrix ι ι ℂ) : Prop := ∃ u : tame Λ p → MvPowerSeries ι R, IsUnit u ∧
  (A.Ample Λ H → u • φ.sys H' ≤ X.Θ H) ∧ ∃ G, A.Ample Λ G ∧ A.Ample Λ (H + G) ∧ u • φ.sys H' * X.Θ G = X.Θ (H + G)

def IsBasis {r : ℕ} (e : Fin r → tame Λ p → MvPowerSeries ι R) (b : tame Λ' p) : Prop :=
  Function.Bijective fun (c : Fin r → MvPowerSeries κ R) (a : {a // φ.addr a = b}) => ∑ i, e i a * φ.germ.pull (c i)

def Degree (r : ℕ) : Prop := 0 < r ∧ ∃ H, A.Ample Λ H ∧ ∀ s : Finset (tame Λ' p),
  ∃ e : Fin r → tame Λ p → MvPowerSeries ι R, (∀ i, e i ∈ X.Θ H) ∧ ∀ b ∈ s, φ.IsBasis e b

end Hom
end Scheme

open Classical in
structure Model (A : Torus V ι) (Λ : Submodule ℤ V) (P : QPlace) extends Scheme A Λ P.p P.ring where
  log : Germ ι ι Qbar
  isUnit_jacobian : IsUnit (jacobian log)
  log_add (i : ι) : (law.add.map P.ring.subtype).pull (log i) = (Germ.proj .inl).pull (log i) + (Germ.proj .inr).pull (log i)
  log_field (i : ι) : OverNumberField (log i)
  triv : Matrix ι ι ℂ → V → MvPowerSeries ι Qbar
  triv_add {H H' : Matrix ι ι ℂ} : A.Ample Λ H → A.Ample Λ H' → triv (H + H') = triv H * triv H'
  triv_field (H : Matrix ι ι ℂ) (a : V) : OverNumberField (triv H a)
  triv_unit (H : Matrix ι ι ℂ) (a : V) : ∃ u : P.ringˣ, constantCoeff (triv H a) = u.1.1
  exists_generic {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ f ∈ Θ H, ∃ F ∈ A.Θ Λ H,
    ∀ a (h : Λ.mkQ a ∈ tame Λ P.p), (f ⟨_, h⟩).map P.ring.subtype = triv H a * log.pull (F a)

namespace Model
variable {P : QPlace} (X : Model A Λ P) (Y : Model B Λ' P)

def Rel (H : Matrix ι ι ℂ) (f : tame Λ P.p → MvPowerSeries ι P.ring) (F : V → MvPowerSeries ι Qbar) : Prop :=
  ∀ a (h : Λ.mkQ a ∈ tame Λ P.p), (f ⟨_, h⟩).map P.ring.subtype = X.triv H a * X.log.pull (F a)

structure Extends (φ : A.Hom B) (ψ : X.Hom Y.toScheme) : Prop where
  addr (a : V) (h : Λ.mkQ a ∈ tame Λ P.p) : (ψ.addr ⟨_, h⟩).1 = Λ'.mkQ (φ.map a)
  log : Y.log.comp (ψ.germ.map P.ring.subtype) = (Germ.ofMatrix φ.mat).comp X.log
  pulls {H : Matrix κ κ ℂ} : B.Ample Λ' H → ψ.Pulls H (φ.cls H)

end Model
end SteinbergForms.Abelian
