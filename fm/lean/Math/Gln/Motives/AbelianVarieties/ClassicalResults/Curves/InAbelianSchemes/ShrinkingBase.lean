import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre
open AppellHumbert₂ (E Period)

namespace Shrink

section Base
variable {R R' S T : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing T] {g n : ℕ} {M : Pre R n} (ι : R →+* R')

theorem maps_of_baseChange {α : S →+* T} {φ : R' →+* S} {χ : R' →+* T} {P : (M.bc ι).Pt φ} {P' : (M.bc ι).Pt χ}
    (h : (M.bc ι).Maps α P P') : M.Maps α (φ := φ.comp ι) (χ := χ.comp ι) P P' :=
  ⟨by rw [← h.1]; rfl, h.2⟩

theorem on_baseChange_iff {φ : R' →+* S} {p : V n S} : (M.bc ι).IsOnCone φ p ↔ M.IsOnCone (φ.comp ι) p :=
  forall_congr' fun a => by
    change eval₂ φ p (MvPolynomial.map ι (M.G a)) = 0 ↔ _
    rw [eval₂_map]

theorem mem_tangent_baseChange {φ : R' →+* S} {p v : V n S} : v ∈ (M.bc ι).tangent φ p ↔ v ∈ M.tangent (φ.comp ι) p := by
  rw [mem_tangent, mem_tangent]
  refine forall_congr' fun a => ?_
  change ∑ i, eval₂ φ p (pderiv i (MvPolynomial.map ι (M.G a))) * v i = 0 ↔ _
  simp only [pderiv_map, eval₂_map]

theorem pencilAt_baseChange {K : Type} [Field K] {φ : R' →+* K} {σ τ : V n R} {υ : Fin (g - 1) → V n R}
    (h : M.PencilAt (φ.comp ι) σ τ υ) : (M.bc ι).PencilAt φ (ι ∘ σ) (ι ∘ τ) fun k => ι ∘ υ k := by
  intro p h0 h1 h2
  obtain ⟨a, ⟨i, k, b⟩, c⟩ := h p h0 ((on_baseChange_iff ι).1 h1) h2
  refine ⟨a, ⟨i, k, fun v hv e1 e2 e3 => b v ((mem_tangent_baseChange ι).1 hv) ?_ ?_ e3⟩,
    fun e v hv e1 e2 e3 => c e v ((mem_tangent_baseChange ι).1 hv) e1 e2 e3⟩
  · rw [lin_single] at e1 ⊢; exact e1
  · rw [lin_single] at e2 ⊢; exact e2

theorem has_zero_baseChange (hM : M.IsModel g) {p : V n R} (h : M.Has (0 : M.Pt (RingHom.id R)) p) :
    (M.bc ι).Has (0 : (M.bc ι).Pt (RingHom.id R')) (ι ∘ p) :=
  hM.has_map (Maps.zero (α := ι) (χ := (RingHom.id R').comp ι) rfl) h

theorem lin_baseChange (l p : V n R) : lin (RingHom.id R') (ι ∘ l) (ι ∘ p) = ι (lin (RingHom.id R) l p) := by
  simp [lin]

def setup (hM : M.IsModel g) (s : M.Setup g) : (M.bc ι).Setup g where
  o := ι ∘ s.o
  σ := ι ∘ s.σ
  τ := ι ∘ s.τ
  υ k := ι ∘ s.υ k
  origin := ⟨has_zero_baseChange ι hM s.origin.1, by rw [lin_baseChange, s.origin.2.1, map_one], fun k => by rw [lin_baseChange, s.origin.2.2, map_zero]⟩
  zero := by rw [lin_baseChange, s.zero, map_zero]
  pencil K _ φ := pencilAt_baseChange ι (s.pencil K _)

def unif {φ : R' →+* ℂ} {Ω : Period g} (u : M.Unif (φ.comp ι) Ω) : (M.bc ι).Unif φ Ω :=
  ⟨u.e, u.surj, u.θ, u.has, u.spans, u.principal⟩

theorem exists_norm (hM : M.IsModel g) (s : M.Setup g) {φ : R →+* ℂ} {Ω : Period g} (u : M.Unif φ Ω) :
    ∃ u' : M.Unif φ Ω, u'.e = u.e ∧ s.Norm u' := by
  obtain ⟨c, hc⟩ := (hM.has_iff (u.has 0) (hM.origin_fits s φ).1.1).1 (map_zero _)
  refine ⟨⟨u.e, u.surj, fun i z => c * u.θ i z, fun z => hM.has_smul (u.has z) c, ⟨fun i => ⟨?_, fun a z => ?_⟩, fun ψ hψ => ?_⟩,
    u.principal⟩, rfl, fun i => (congrFun hc i).symm⟩
  · exact (u.spans.1 i).differentiable.const_mul _
  · have := (u.spans.1 i).shift a z
    simp only at this ⊢
    rw [this]; ring
  · obtain ⟨b, hb⟩ := u.spans.2 ψ hψ
    refine ⟨fun i => b i * (c⁻¹ : ℂˣ), fun z => ?_⟩
    rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Units.inv_mul_cancel_left]

end Base

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {W : Family ℓ g}

structure Loc (k : Link W) (h : k.R) : Type 1 where
  R : Type
  [ring : CommRing R]
  ι : k.R →+* R
  unit : IsUnit (ι h)
  lift (φ : k.R →+* Qbar) : φ h ≠ 0 → ∃ φ' : R →+* Qbar, φ'.comp ι = φ
  f : MvPolynomial (Fin W.m) ℤ
  c : R
  surj : Function.Surjective (aeval (R := ℤ) fun o : Option (Fin W.m) => o.elim c fun i => ι (k.co (some i)))
  inv : c * aeval (fun i => ι (k.co (some i))) f = 1
  ne (x : Fin W.m → Qbar) : aeval x f ≠ 0 → aeval x k.f ≠ 0 ∧ ∀ φ : k.R →+* Qbar, φ ∘ k.co ∘ some = x → φ h ≠ 0

attribute [instance] Loc.ring

theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) :
    φ (aeval x p) = aeval (φ ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem clear (k : Link W) (h : k.R) : ∃ (m : ℕ) (H : MvPolynomial (Fin W.m) ℤ),
    h * aeval (k.co ∘ some) k.f ^ m = aeval (k.co ∘ some) H := by
  obtain ⟨p, rfl⟩ := k.surj h
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, A, hA⟩ := hp
    obtain ⟨b, B, hB⟩ := hq
    refine ⟨a + b, A * k.f ^ b + B * k.f ^ a, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hA, ← hB]
    ring
  | mul_X p i hp =>
    obtain ⟨a, A, hA⟩ := hp
    cases i with
    | none =>
      refine ⟨a + 1, A, ?_⟩
      rw [← hA, map_mul, aeval_X]
      linear_combination aeval k.co p * aeval (k.co ∘ some) k.f ^ a * k.inv
    | some i =>
      refine ⟨a, A * X i, ?_⟩
      rw [map_mul, map_mul, ← hA, aeval_X, aeval_X, Function.comp_apply]
      ring

theorem exists_loc (k : Link W) (h : k.R) (B : Type) [CommRing B] [Algebra k.R B] [IsLocalization.Away h B] :
    Nonempty (Loc k h) := by
  obtain ⟨m, H, hH⟩ := clear k h
  let ι := algebraMap k.R B
  have hu : IsUnit (ι h) := IsLocalization.Away.algebraMap_isUnit h
  obtain ⟨y, hy⟩ := hu.exists_left_inv
  have e1 : ι (k.co none) * aeval (fun i => ι (k.co (some i))) k.f = 1 := by
    have := congrArg ι k.inv
    rwa [map_mul, map_one, map_aeval_int] at this
  have e2 : ι h * aeval (fun i => ι (k.co (some i))) k.f ^ m = aeval (fun i => ι (k.co (some i))) H := by
    have := congrArg ι hH
    rwa [map_mul, map_pow, map_aeval_int, map_aeval_int] at this
  have e3 (j : ℕ) : ι (k.co none) ^ j * aeval (fun i => ι (k.co (some i))) k.f ^ j = 1 := by rw [← mul_pow, e1, one_pow]
  refine ⟨⟨B, ι, hu, fun φ hφ => ⟨_, IsLocalization.Away.lift_comp h (Ne.isUnit hφ)⟩, k.f * H,
    y * ι (k.co none) ^ (m + 1), ?_, ?_, fun x hx => ?_⟩⟩
  · set A := aeval (R := ℤ) fun o : Option (Fin W.m) => o.elim (y * ι (k.co none) ^ (m + 1)) fun i => ι (k.co (some i)) with hA
    have a0 : y * ι (k.co none) ^ (m + 1) ∈ A.range := ⟨X none, by simp [hA]⟩
    have a1 (p : MvPolynomial (Fin W.m) ℤ) : aeval (fun i => ι (k.co (some i))) p ∈ A.range :=
      ⟨rename some p, by rw [hA]; exact aeval_rename _ _ _⟩
    have a2 : y ∈ A.range := by
      have := mul_mem a0 (pow_mem (a1 k.f) (m + 1))
      rwa [mul_assoc, e3, mul_one] at this
    have a3 : ι (k.co none) ∈ A.range := by
      have := mul_mem a0 (a1 H)
      rw [← e2] at this
      convert this using 1
      linear_combination -ι (k.co none) * hy - ι (k.co none) * y * ι h * e3 m
    have a4 (r : k.R) : ι r ∈ A.range := by
      obtain ⟨p, rfl⟩ := k.surj r
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul, aeval_X]
        refine mul_mem hp ?_
        cases i with
        | none => exact a3
        | some i => simpa using a1 (X i)
    intro z
    obtain ⟨j, a, ha⟩ := IsLocalization.Away.surj h z
    have := mul_mem (a4 a) (pow_mem a2 j)
    change z * ι h ^ j = ι a at ha
    rwa [← ha, mul_assoc, ← mul_pow, mul_comm (ι h), hy, one_pow, mul_one] at this
  · rw [map_mul, ← e2]
    linear_combination hy + y * ι h * e3 (m + 1)
  · rw [map_mul] at hx
    refine ⟨left_ne_zero_of_mul hx, fun φ hφ h0 => right_ne_zero_of_mul hx ?_⟩
    rw [← hφ, ← map_aeval_int, ← hH, map_mul, h0, zero_mul]

def Loc.link (hB : ModelBaseChange₂) {k : Link W} {h : k.R} (L : Loc k h) : Link W where
  R := L.R
  n := k.n
  M := k.M.bc L.ι
  model := hB _ _ _ _ k.model _ _
  f := L.f
  co o := o.elim L.c fun i => L.ι (k.co (some i))
  surj := L.surj
  inv := L.inv
  on φ := k.on (φ.comp L.ι)
  lifts x hx hf := by
    obtain ⟨h1, h2⟩ := L.ne x hf
    obtain ⟨φ, hφ⟩ := k.lifts x hx h1
    obtain ⟨φ', rfl⟩ := L.lift φ (h2 φ hφ)
    exact ⟨φ', hφ⟩
  tor φ := k.tor (φ.comp L.ι)
  tate φ := k.tate (φ.comp L.ι)
  red φ φ' ω ω' hp hl e e' K _ ρ h0 h1 a P P' hP hP' := by
    obtain ⟨P₀, H, H'⟩ := k.red (φ.comp L.ι) (φ'.comp L.ι) (ω.comp L.ι) (ω'.comp L.ι) hp hl (by rw [← e]; rfl) (by rw [← e']; rfl)
      K ρ h0 (by rw [← RingHom.comp_assoc, h1]; rfl) a P P' (maps_of_baseChange _ hP) (maps_of_baseChange _ hP')
    exact ⟨P₀, ⟨rfl, H.2⟩, h1.symm, H'.2⟩
  unif φ := unif L.ι (k.unif (φ.comp L.ι))
  betti φ e a j := ⟨rfl, (k.betti (φ.comp L.ι) e a j).2⟩

def LiesOnModelWith (x : Fin W.m → Qbar) (p : Link W → Prop) : Prop := ∃ (k : Link W) (φ : k.R →+* Qbar), φ ∘ k.co ∘ some = x ∧ p k

theorem LiesOnModelWith.loc (hB : ModelBaseChange₂) {x : Fin W.m → Qbar} {p q : Link W → Prop} (h : LiesOnModelWith x p)
    (H : ∀ (k : Link W) (φ : k.R →+* Qbar), p k → ∃ f, φ f ≠ 0 ∧ ∀ L : Loc k f, q (L.link hB)) : LiesOnModelWith x q := by
  obtain ⟨k, φ, rfl, hk⟩ := h
  obtain ⟨f, hf, hq⟩ := H k φ hk
  obtain ⟨L⟩ := exists_loc k f (Localization.Away f)
  obtain ⟨φ', rfl⟩ := L.lift φ hf
  exact ⟨L.link hB, φ', rfl, hq L⟩

end Shrink
open _root_.AbelianMotives.ClassicalResults₂.Cv.Shrink

theorem lShrink_of (ℓ : ℕ) [Fact ℓ.Prime] (hB : ModelBaseChange₂) (h₁ : All Bertini) (h₂ : All PencilOpen) (h₃ : All PencilCount)
    (h₄ : All HasDoubling) : LShrink ℓ := by
  intro g W k₀ φ₀
  have a0 : LiesOnModelWith (φ₀ ∘ k₀.co ∘ some) fun _ => True := ⟨k₀, φ₀, rfl, trivial⟩
  have a1 := a0.loc hB (q := fun k => ∃ p, k.M.Has (0 : k.M.Pt (RingHom.id _)) p) fun k φ _ => by
    obtain ⟨h, hh, H⟩ := k.model.cover (0 : k.M.Pt (RingHom.id _)) (RingHom.ker φ) (RingHom.ker_isPrime φ)
    exact ⟨h, hh, fun L => H L.R L.ι ((RingHom.id _).comp L.ι) 0 L.unit (Maps.zero rfl)⟩
  have a2 := a1.loc hB (q := fun k => ∃ p i, k.M.Has (0 : k.M.Pt (RingHom.id _)) p ∧ p i = 1) fun k φ ⟨p, hp⟩ => by
    have : ∃ i, φ (p i) ≠ 0 := by
      by_contra! H
      apply (RingHom.ker_isPrime φ).ne_top
      rw [eq_top_iff, ← (k.model.has_on hp).1, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact H i
    obtain ⟨i, hi⟩ := this
    exact ⟨p i, hi, fun L => ⟨_, i, (L.link hB).model.has_smul (has_zero_baseChange L.ι k.model hp) L.unit.unit⁻¹, L.unit.val_inv_mul⟩⟩
  have a3 := a2.loc hB (q := fun k => Nonempty (k.M.Setup g)) fun k φ ⟨o, i, ho, hi⟩ => by
    obtain ⟨σ, τ, υ, b1, b2, b3, b4⟩ := h₁ _ _ _ _ k.model o i φ ho hi
    obtain ⟨f, hf, H⟩ := h₂ _ _ _ _ k.model φ σ τ υ b4
    refine ⟨f * lin (RingHom.id _) σ o, by rw [map_mul]; exact mul_ne_zero hf b1, fun L => ?_⟩
    have hu := L.unit
    rw [map_mul, IsUnit.mul_iff] at hu
    have e (l : V k.n k.R) : lin (RingHom.id L.R) (L.ι ∘ l) (hu.2.unit⁻¹ • L.ι ∘ o) =
        hu.2.unit⁻¹.1 * L.ι (lin (RingHom.id _) l o) := by rw [Units.smul_def, lin_smul, lin_baseChange]
    exact ⟨⟨hu.2.unit⁻¹ • L.ι ∘ o, L.ι ∘ σ, L.ι ∘ τ, fun j => L.ι ∘ υ j,
      ⟨(L.link hB).model.has_smul (has_zero_baseChange L.ι k.model ho) _, (e σ).trans hu.2.val_inv_mul,
        fun j => (e _).trans (by rw [b3, map_zero, mul_zero]; rfl)⟩, (e τ).trans (by rw [b2, map_zero, mul_zero]; rfl),
      fun K _ ψ => pencilAt_baseChange L.ι (H K _ (hu.1.map ψ).ne_zero)⟩⟩
  have a4 : LiesOnModelWith (φ₀ ∘ k₀.co ∘ some) fun k => ∃ s : k.M.Setup g, ∀ φ, s.Norm (k.unif φ) := by
    obtain ⟨k, φ, hφ, ⟨s⟩⟩ := a3
    choose u hu hu' using fun ψ => exists_norm k.model s (k.unif ψ)
    exact ⟨{ k with unif := u, betti := fun ψ e a j => by rw [hu]; exact k.betti ψ e a j }, φ, hφ, s, hu'⟩
  have a5 := a4.loc hB (q := fun k => ∃ (s : k.M.Setup g) (d : ℕ), (∀ φ, s.Count φ d) ∧ (∀ φ, s.Norm (k.unif φ)) ∧
      s.Doubling k.unif 1) fun k φ ⟨s, hs⟩ => by
    let e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
    obtain ⟨f, d, hf, H⟩ := h₃ _ _ _ _ k.model s φ
    obtain ⟨f', hf', m, Q, G, hQ, hG, H'⟩ := h₄ _ _ _ _ k.model s _ k.unif (e.comp φ) hs
    refine ⟨f * f', by rw [map_mul]; exact mul_ne_zero hf fun h => hf' (by simp [h]), fun L => ?_⟩
    have hu := L.unit
    rw [map_mul, IsUnit.mul_iff] at hu
    obtain ⟨y, hy⟩ := hu.2.exists_left_inv
    refine ⟨setup L.ι k.model s, d, fun ψ => ?_, fun ψ => hs (ψ.comp L.ι), m, fun i => C y * MvPolynomial.map L.ι (Q i),
      fun i j => C y * MvPolynomial.map L.ι (G i j), fun i => ((hQ i).map _).C_mul _, fun i j => ((hG i j).map _).C_mul _,
      fun (ψ : L.R →+* ℂ) _ i z => ?_⟩
    · have : (k.M.bc L.ι).poles ψ (L.ι ∘ s.σ) (L.ι ∘ s.τ) (fun j => L.ι ∘ s.υ j) = k.M.poles (ψ.comp L.ι) s.σ s.τ s.υ :=
        Set.ext fun p => and_congr (on_baseChange_iff L.ι) Iff.rfl
      exact (congrArg (fun t : Set _ => Nat.card t) this).trans (H (ψ.comp L.ι) (hu.1.map ψ).ne_zero)
    · obtain ⟨c1, c2⟩ := H' (ψ.comp L.ι) (hu.2.map ψ).ne_zero i z
      have hy' : ψ y * (ψ.comp L.ι) f' = 1 := by rw [RingHom.comp_apply, ← map_mul, hy, map_one]
      let Θ := fun z => s.Y (ψ.comp L.ι) ((k.unif (ψ.comp L.ι)).θ · z)
      change ψ 1 * Θ (2 • z) i = eval₂ ψ (Θ z) (C y * MvPolynomial.map L.ι (Q i)) ∧
        ψ 1 * Θ z i ^ (m + 4) = ∑ j, eval₂ ψ (Θ z) (C y * MvPolynomial.map L.ι (G i j)) * Θ (2 • z) j
      change _ * Θ (2 • z) i = eval₂ _ (Θ z) _ at c1
      change _ * Θ z i ^ (m + 4) = ∑ j, eval₂ _ (Θ z) (G i j) * Θ (2 • z) j at c2
      simp only [eval₂_mul, eval₂_C, eval₂_map, map_one, mul_assoc, ← Finset.mul_sum, ← c1, ← c2]
      rw [← mul_assoc, ← mul_assoc, hy']
      exact ⟨rfl, rfl⟩
  obtain ⟨k, φ, hφ, s, d, c1, c2, c3⟩ := a5
  exact ⟨⟨k, s, d, c1, c2, c3⟩, φ, hφ⟩

end AbelianMotives.ClassicalResults₂.Cv
