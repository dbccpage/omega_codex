import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.DirectLimit

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre
open scoped PowerSeries

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace Lim
variable {s : M.Setup g} {φ : R →+* Qbar} {A : Type} [CommRing A] [Algebra Qbar A]
  {Q : ℕ → M.Pt ((algebraMap Qbar A).comp φ)} {p : V n A}

omit [Fact ℓ.Prime] in
theorem lim_alg (h : s.IsLim ℓ φ Q p) {T : Type} [CommRing T] [Algebra Qbar T] {Q' : ℕ → M.Pt ((algebraMap Qbar T).comp φ)} {p'}
    (hs : ∀ j, ℓ • Q' (j + 1) = Q' j) (hp : M.Fits s.σ s.υ (Q' 0) p') :
    ∃ α : A →ₐ[Qbar] T, ∀ j, M.Maps α.toRingHom (Q j) (Q' j) := by
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := h.univ T (algebraMap Qbar T) _ Q' p' rfl hs hp
  exact ⟨{ α with commutes' := fun c => congr($h1 c) }, h2⟩

theorem maps_comp {α β : A →ₐ[Qbar] A} {P : M.Pt ((algebraMap Qbar A).comp φ)} {x y : M.Pt φ}
    (hα : M.Maps α.toRingHom P (P + M.map (algebraMap Qbar A) rfl x))
    (hβ : M.Maps β.toRingHom P (P + M.map (algebraMap Qbar A) rfl y)) :
    M.Maps (α.toRingHom.comp β.toRingHom) P (P + M.map (algebraMap Qbar A) rfl (x + y)) := by
  rw [map_add, ← add_assoc]
  exact hβ.comp (hα.add ((maps_map rfl y).of_comp ((maps_map rfl y).congr (RingHom.ext fun c => (α.commutes c).symm))))

theorem div_add (a b : HomologyBasisIndex g → ℤ_[ℓ]) (j : ℕ) : (fun i => ((a + b) i : ℚ_[ℓ]) / ℓ ^ j) =
    (fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) + fun i => (b i : ℚ_[ℓ]) / ℓ ^ j := by
  ext i; simp [add_div]

theorem exists_taylor (hM : M.IsModel g) (hB : RepBasic M) (hE : PencilExpand M g) (h : s.IsLim ℓ φ Q p) :
    ∃ b : A →ₐ[Qbar] Qbar⟦X⟧, b (lin ((algebraMap Qbar A).comp φ) s.τ p) = .X ∧
      ∀ j, M.Maps (PowerSeries.constantCoeff.comp b.toRingHom) (Q j) (0 : M.Pt φ) := by
  have B (j : ℕ) : M.Rep φ s.σ s.υ (ℓ ^ j) := (hB.nonempty φ s.σ s.υ _ (isUnit_pow ℓ j)).some
  have ho (j : ℕ) : M.Fits s.σ s.υ (ℓ ^ j • (0 : M.Pt φ)) (φ ∘ s.o) := by rw [nsmul_zero]; exact (hM.origin_fits s φ).1
  choose χ hχ using fun j => ((B j).univ Qbar (RingHom.id _) φ 0 _ rfl (ho j)).exists
  have χc (j c) : χ j (algebraMap Qbar _ c) = c := congr($((hχ j).1) c)
  have hu (j) := ((hE s.σ s.τ s.υ s.pencil Qbar φ (ℓ ^ j) (isUnit_pow ℓ j) Qbar).2 (B j)).1 (χ j)
    (by rw [hM.rep_fn (B j) (hχ j).2 (ho j).1 (ho j).2.1, (hM.origin_fits s φ).2])
  choose b hb using fun j => (hu j).exists
  let Q' (j : ℕ) : M.Pt ((algebraMap Qbar Qbar⟦X⟧).comp φ) := M.map (b j)
    (RingHom.ext fun r => by simp [(hb j).2.2, χc]) (B j).Q
  have hQ (j) : M.Maps (b j) (B j).Q (Q' j) := maps_map _ _
  have hs (j) : ℓ • Q' (j + 1) = Q' j := by
    obtain ⟨f, hf⟩ := rep_up ℓ (B j) (B (j + 1)) (pow_succ ℓ j)
    refine ((hf.comp ((hQ (j + 1)).nsmul ℓ)).congr ((hu j).unique ⟨?_, ?_, fun c => ?_⟩ (hb j))).unique (hQ j)
    · rw [← RingHom.comp_assoc, (hb (j + 1)).1]
      refine hM.rep_ext (B j) (RingHom.ext fun c => by simp [χc]) ?_ (hχ j).2
      simpa using hf.comp ((hχ (j + 1)).2.nsmul ℓ)
    · have e : M.Fits s.σ s.υ (ℓ ^ j • ℓ • (B (j + 1)).Q) (B (j + 1)).p := by
        rw [← mul_nsmul', ← pow_succ]; exact (B (j + 1)).fits
      rw [RingHom.comp_apply, hM.rep_fn (B j) hf e.1 e.2.1]
      exact (hb (j + 1)).2.1
    · simp [(hb (j + 1)).2.2, χc]
  have hp : M.Fits s.σ s.υ (Q' 0) (b 0 ∘ (B 0).p) := hM.fits_map (hQ 0) (by simpa using (B 0).fits)
  obtain ⟨α, hα⟩ := lim_alg h hs hp
  refine ⟨α, ?_, fun j => (hα j).comp ((hQ j).of_comp ((hχ j).2.congr (hb j).1.symm))⟩
  have hp' := hM.fits_map (hα 0) h.fits
  refine (map_lin (hα 0).1 s.τ p).trans ?_
  rw [hM.coords_unique hp'.1 hp.1 hp'.2.1 hp.2.1, ← map_lin (hQ 0).1]
  exact (hb 0).2.1

theorem exists_deck (hM : M.IsModel g) (h : s.IsLim ℓ φ Q p) {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ} (ht : M.IsTate tor)
    (a : HomologyBasisIndex g → ℤ_[ℓ]) : ∃ e : A ≃ₐ[Qbar] A,
      ∀ j, M.Maps e.toAlgHom.toRingHom (Q j) (Q j + M.map (algebraMap Qbar A) rfl (tor fun i => a i / ℓ ^ j)) := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have H (a : HomologyBasisIndex g → ℤ_[ℓ]) : ∃ α : A →ₐ[Qbar] A,
      ∀ j, M.Maps α.toRingHom (Q j) (Q j + M.map (algebraMap Qbar A) rfl (tor fun i => a i / ℓ ^ j)) := by
    refine lim_alg h (p' := p) (fun j => ?_) ?_
    · rw [nsmul_add, h.step, ← map_nsmul, ← map_nsmul]
      congr 3
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, pow_succ]
      field_simp
    · rw [(ht.1 _).2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa using (a i).norm_le_one), map_zero, add_zero]
      exact h.fits
  choose α hα using H
  have inv (a b) (e : a + b = 0) : (α a).comp (α b) = AlgHom.id _ _ := by
    have : (α a).toRingHom.comp (α b).toRingHom = RingHom.id A := by
      refine ext hM h (RingHom.ext fun c => by simp) (fun j => maps_comp (hα a j) (hα b j)) fun j => ?_
      rw [← map_add tor, ← div_add, e, show (fun i => ((0 : HomologyBasisIndex g → ℤ_[ℓ]) i : ℚ_[ℓ]) / ℓ ^ j) = 0 by ext i; simp,
        map_zero, map_zero, add_zero]
      exact Maps.id _
    exact AlgHom.ext fun x => congr($this x)
  exact ⟨AlgEquiv.ofAlgHom (α a) (α (-a)) (inv _ _ (add_neg_cancel a)) (inv _ _ (neg_add_cancel a)), hα a⟩

end Lim

theorem hasReal_of (hM : M.IsModel g) (hB : RepBasic M) (hE : PencilExpand M g) (hL : HasLim M g ℓ) : HasReal M g ℓ := by
  intro s φ tor ht
  obtain ⟨A, _, _, Q, p, h⟩ := hL s φ
  obtain ⟨b, hb, hb'⟩ := Lim.exists_taylor hM hB hE h
  choose e he using Lim.exists_deck hM h ht
  exact ⟨{ A := A, y := fun i => s.Y ((algebraMap Qbar A).comp φ) p (some i), taylor := b, deck := e },
    ⟨⟨Q, p, h, ht, fun _ => rfl, hb, hb', he⟩⟩⟩

end AbelianMotives.ClassicalResults₂.Cv
