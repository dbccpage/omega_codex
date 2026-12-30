import Gln.Reciprocity.FontaineMazur.Local.Kernel.Defs
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Schwarz
import Gln.Reciprocity.FontaineMazur.Local.Kernel.DepthsOverPrime
import Gln.Reciprocity.FontaineMazur.Local.Kernel.ThinPairLimits.Main
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Quotient

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q : Form K} {κ : (Pt K → ℝ) → Λ} {E f D : Pt K → ℝ}

theorem exists_isKernel [G.SplitPlaces] (h : G.HasCurve V Q) : ∃ κ, IsKernel G V Q κ := ⟨_, Value.isKernel_value h⟩

theorem exists_tame (h : G.HasCurve V Q) (hD : IsTestDivisor D) : ∃ C, Tame Q C D := (eventually_tame h hD).exists

namespace IsKernel

variable (h : IsKernel G V Q κ)
include h

theorem comap {K' : Type} [Group K'] [SheetGroup K'] {law' : FrobeniusLaw K'} {V' : Places P law'} {Q' : Form K'}
    {κ' : (Pt K' → ℝ) → Λ} (h' : IsKernel G V' Q' κ') (ϖ : K →* K') (cont : Continuous ϖ)
    (onto : Function.Surjective ϖ)
    (agree : ∀ᶠ p in atTop, ∀ A, MeasurableSet A → V'.above p A = V.above p (ϖ ⁻¹' A)) {f : Pt K' → ℝ}
    (hf : Off f) : κ (fun x => f ⟨x.u, ϖ x.sheet⟩) = κ' f := by
  have := h.split
  let o : Onto K K' := ⟨ϖ, cont, onto⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (agree.and (Nat.cofinite_eq_atTop ▸ law.bad.eventually_cofinite_notMem))
  obtain ⟨W, eW⟩ := exists_placesFrom V' n
  obtain ⟨R, eR⟩ := o.exists_form Q
  have down {d} {S : (Pt K → ℝ) → G.Sub} (c : IsCurve V Q d S) : IsCurve W R d fun D => S (o.up D) :=
    o.isCurve eR (fun good => by
      obtain ⟨good, le⟩ := good_lawFrom.1 good
      exact ⟨⟨good.1, (hn _ le).2⟩, eW _ le ▸ (hn _ le).1⟩) c
  obtain ⟨κ₁, h₁⟩ := exists_isKernel (G := G) (h'.hasCurve.imp fun _ => isCurve_from eW)
  obtain ⟨κ₂, h₂⟩ := exists_isKernel (G := G) ⟨_, down h.hasCurve.choose_spec⟩
  obtain ⟨χ, hχ, above⟩ := hf.exists_exceeds
  change κ (o.up f) = _
  refine le_antisymm (le_trans (b := κ₂ f) ?_ ?_) (le_trans (b := κ₁ f) ?_ ?_)
  · exact h₂.le_of_red_le hf (h.nonneg (o.off hf)) fun E D hE hD _ lt =>
      (Germs.frequently h (h.schwarz (o.isBump hE.1) (o.off hf) (o.isBump hD) (o.exceeds lt) Q)).mono
        fun _ ⟨_, c, le⟩ => ⟨_, down c, le⟩
  · exact h'.le_of_red_le hf (h₂.nonneg hf) fun E D hE hD _ lt =>
      Germs.frequently h' ((h₂.schwarz hE.1 hf hD lt Q').mono fun _ H _ c => H (isCurve_from eW c))
  · exact h₁.le_of_red_le hf (h'.nonneg hf) fun E D hE hD _ lt =>
      (Germs.frequently h' (h'.schwarz hE.1 hf hD lt Q')).mono fun _ ⟨_, c, le⟩ => ⟨_, isCurve_from eW c, le⟩
  · refine h.le_of_forall_add (o.off hf) (o.off hχ) fun t ht => ?_
    obtain ⟨hE, D, hD, pos, lt⟩ := above t ht
    exact h.le_of_germ (o.off hE) (o.isBump hD) (by simpa [Onto.up] using pos) (h₁.nonneg hf)
      (Germs.frequently h ((h₁.schwarz hE.1 hf hD lt R).mono fun _ H _ c => H (down c)))

end IsKernel

end FontaineMazurTheory.Local.Kernel
