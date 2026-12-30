import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.Algebra.Colimit.Ring

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace Lim

theorem rep_alg {S T L : Type} [CommRing S] [CommRing T] [Algebra S T] {φ : R →+* S} {l} {μ : L → V n R} {N : ℕ}
    (B : M.Rep φ l μ N) {Q : M.Pt ((algebraMap S T).comp φ)} {p} (h : M.Fits l μ (N • Q) p) :
    ∃ α : B.B →ₐ[S] T, M.Maps α.toRingHom B.Q Q := by
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := B.univ T (algebraMap S T) _ Q p rfl h
  exact ⟨{ α with commutes' := fun c => congr($h1 c) }, h2⟩

theorem rep_up {S L : Type} [CommRing S] {φ : R →+* S} {l} {μ : L → V n R} {N N' : ℕ} (m : ℕ) (B : M.Rep φ l μ N)
    (B' : M.Rep φ l μ N') (h : N' = N * m) : ∃ α : B.B →ₐ[S] B'.B, M.Maps α.toRingHom B.Q (m • B'.Q) :=
  rep_alg B (p := B'.p) (by rw [← mul_nsmul', ← h]; exact B'.fits)

theorem pow_step {G : Type} [AddCommGroup G] {ℓ : ℕ} {Q : ℕ → G} (h : ∀ j, ℓ • Q (j + 1) = Q j) (j k : ℕ) :
    ℓ ^ k • Q (j + k) = Q j := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_nsmul', ← add_assoc, h, ih]

theorem pow_step_zero {G : Type} [AddCommGroup G] {ℓ : ℕ} {Q : ℕ → G} (h : ∀ j, ℓ • Q (j + 1) = Q j) (j : ℕ) :
    ℓ ^ j • Q j = Q 0 := by
  simpa using pow_step h 0 j

theorem isUnit_pow (ℓ : ℕ) [Fact ℓ.Prime] (j : ℕ) : IsUnit ((ℓ ^ j : ℕ) : Qbar) :=
  (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)).isUnit

variable {s : M.Setup g} {φ : R →+* Qbar} {A : Type} [CommRing A] [Algebra Qbar A]
  {Q : ℕ → M.Pt ((algebraMap Qbar A).comp φ)} {p : V n A}

omit [Fact ℓ.Prime] in
theorem exists_hom (h : s.IsLim ℓ φ Q p) (j : ℕ) (B : M.Rep φ s.σ s.υ (ℓ ^ j)) :
    ∃ α : B.B →ₐ[Qbar] A, M.Maps α.toRingHom B.Q (Q j) :=
  rep_alg B (p := p) (by rw [pow_step_zero h.step]; exact h.fits)

omit [Fact ℓ.Prime] in
theorem ext (hM : M.IsModel g) (h : s.IsLim ℓ φ Q p) {T : Type} [CommRing T] {α β : A →+* T} {χ : R →+* T} {Q' : ℕ → M.Pt χ}
    (e : α.comp (algebraMap Qbar A) = β.comp (algebraMap Qbar A)) (hα : ∀ j, M.Maps α (Q j) (Q' j))
    (hβ : ∀ j, M.Maps β (Q j) (Q' j)) : α = β :=
  (h.univ T _ χ Q' _ (hα 0).1 (fun j => ((hα (j + 1)).nsmul ℓ).unique (by rw [h.step]; exact hα j))
    (hM.fits_map (hα 0) h.fits)).unique ⟨rfl, hα⟩ ⟨e.symm, hβ⟩

open Ring.DirectLimit in
theorem exists_limit (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, Function.Injective (f i j h)) :
    ∃ (A : Type) (_ : CommRing A) (ι : ∀ i, G i →+* A), (∀ i j h, (ι j).comp (f i j h) = ι i) ∧
      (∀ i, Function.Injective (ι i)) ∧ (∀ x, ∃ i y, ι i y = x) ∧ ∀ (T : Type) [CommRing T] (γ : ∀ i, G i →+* T),
        (∀ i j h, (γ j).comp (f i j h) = γ i) → ∃ α : A →+* T, ∀ i, α.comp (ι i) = γ i :=
  ⟨Ring.DirectLimit G fun i j h => f i j h, inferInstance, of _ _,
    fun _ _ h => RingHom.ext fun x => of_f (f := fun i j h => f i j h) h x, of_injective f hf, exists_of,
    fun T _ γ hγ => ⟨lift _ _ T γ fun i j h x => congr($(hγ i j h) x), fun i => RingHom.ext fun x => by
      rw [RingHom.comp_apply, lift_of]⟩⟩

end Lim

open Lim in
theorem hasLim_of (hM : M.IsModel g) (hB : RepBasic M) : HasLim M g ℓ := by
  intro s φ
  have B (j : ℕ) : M.Rep φ s.σ s.υ (ℓ ^ j) := (hB.nonempty φ s.σ s.υ _ (isUnit_pow ℓ j)).some
  have hp {i j : ℕ} (h : i ≤ j) : ℓ ^ j = ℓ ^ i * ℓ ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  choose f hf using fun (i j : ℕ) (h : i ≤ j) => rep_up (ℓ ^ (j - i)) (B i) (B j) (hp h)
  let f' (i j : ℕ) (h : i ≤ j) : (B i).B →+* (B j).B := (f i j h).toRingHom
  have fc (i j : ℕ) (h : i ≤ j) (c) : f' i j h (algebraMap Qbar _ c) = algebraMap Qbar _ c := (f i j h).commutes c
  have : DirectedSystem (fun j => (B j).B) fun i j h => f' i j h := by
    refine ⟨fun i x => ?_, fun k j i hij hjk x => ?_⟩
    · have : f' i i le_rfl = RingHom.id _ :=
        hM.rep_ext (B i) (RingHom.ext (fc i i _)) (by simpa [f'] using hf i i le_rfl) (Maps.id _)
      exact congr($this x)
    · have : (f' j k hjk).comp (f' i j hij) = f' i k (hij.trans hjk) := by
        refine hM.rep_ext (B i) (RingHom.ext fun c => by simp [fc]) ((hf i j hij).comp ((hf j k hjk).nsmul _)) ?_
        rw [← mul_nsmul', ← pow_add, show j - i + (k - j) = k - i by omega]
        exact hf i k _
      exact congr($this x)
  obtain ⟨A, _, ι, ιf, ιinj, ιsurj, ιlift⟩ := exists_limit (fun j => (B j).B) f'
    fun i j h => (hB.cover _ (B i) (B j) (f i j h) (hp h) (isUnit_pow ℓ _) (hf i j h)).2.2.injective
  let _ : Algebra Qbar A := ((ι 0).comp (algebraMap Qbar _)).toAlgebra
  have ιc (j) : (ι j).comp (algebraMap Qbar _) = algebraMap Qbar A := RingHom.ext fun c => by
    rw [RingHom.comp_apply, ← fc 0 j j.zero_le]
    exact congr($(ιf 0 j j.zero_le) (algebraMap Qbar _ c))
  let Q (j : ℕ) : M.Pt ((algebraMap Qbar A).comp φ) := M.map (ι j) (by rw [← ιc j]; rfl) (B j).Q
  have hQ (j) : M.Maps (ι j) (B j).Q (Q j) := maps_map _ _
  have key (j) (B' : M.Rep φ s.σ s.υ (ℓ ^ j)) (α : B'.B →ₐ[Qbar] A) (hα : M.Maps α.toRingHom B'.Q (Q j)) :
      Function.Injective α ∧ ∀ x, ι j x ∈ α.range := by
    obtain ⟨u, hu⟩ := rep_alg B' (B j).fits
    obtain ⟨w, hw⟩ := rep_alg (B j) B'.fits
    have h1 : w.toRingHom.comp u.toRingHom = RingHom.id _ :=
      hM.rep_ext B' (RingHom.ext fun c => by simp) (hu.comp hw) (Maps.id _)
    have h2 : α.toRingHom.comp w.toRingHom = ι j :=
      hM.rep_ext (B j) (by rw [ιc]; exact RingHom.ext fun c => by simp) (hw.comp hα) (hQ j)
    refine ⟨fun x y e => ?_, fun x => ⟨w x, congr($h2 x)⟩⟩
    have hx (x) : w (u x) = x := congr($h1 x)
    have hy (x) : α (w x) = ι j x := congr($h2 x)
    rw [← hx x, ← hx y, hy, hy] at e
    rw [← hx x, ← hx y, ιinj j e]
  refine ⟨A, inferInstance, inferInstance, Q, ι 0 ∘ (B 0).p, fun j => ?_, ?_, ?_, fun j B' α hα => (key j B' α hα).1,
    fun x => ?_⟩
  · have := ((hf j (j + 1) j.le_succ).comp ((hQ (j + 1)).nsmul _)).congr (ιf j (j + 1) j.le_succ)
    simpa using this.unique (hQ j)
  · simpa using hM.fits_map ((hQ 0).nsmul _) (B 0).fits
  · intro T _ ψ χ Q' p' hψ hs hp'
    have hu (j) := (B j).univ T ψ χ (Q' j) p' hψ (by rw [pow_step_zero hs]; exact hp')
    choose γ hγ using fun j => (hu j).exists
    have γf (i j : ℕ) (h : i ≤ j) : (γ j).comp (f' i j h) = γ i := by
      refine (hu i).unique ⟨?_, ?_⟩ (hγ i)
      · rw [← (hγ j).1]; exact RingHom.ext fun c => by simp [fc]
      · have := (hf i j h).comp ((hγ j).2.nsmul (ℓ ^ (j - i)))
        have e := pow_step hs i (j - i)
        rw [Nat.add_sub_cancel' h] at e
        rwa [e] at this
    obtain ⟨α, hα⟩ := ιlift T γ γf
    refine ⟨α, ⟨?_, fun j => (hQ j).of_comp ((hγ j).2.congr (hα j).symm)⟩, fun β hβ => RingHom.ext fun x => ?_⟩
    · rw [← ιc 0, ← RingHom.comp_assoc, hα, (hγ 0).1]
    · obtain ⟨j, y, rfl⟩ := ιsurj x
      have : β.comp (ι j) = γ j := (hu j).unique ⟨by rw [RingHom.comp_assoc, ιc, hβ.1], (hQ j).comp (hβ.2 j)⟩ (hγ j)
      exact congr($(this.trans (hα j).symm) y)
  · obtain ⟨i, y, rfl⟩ := ιsurj x
    refine ⟨i, fun j hj B' α hα => ?_⟩
    have := (key j B' α hα).2 (f' i j hj y)
    rwa [show ι j (f' i j hj y) = ι i y from congr($(ιf i j hj) y)] at this

end AbelianMotives.ClassicalResults₂.Cv
