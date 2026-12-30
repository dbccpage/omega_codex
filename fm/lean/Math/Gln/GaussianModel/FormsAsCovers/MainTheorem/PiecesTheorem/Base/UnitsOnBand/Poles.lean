import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.Main
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands
open Grand (Arith thetaCode)
variable {L L₁ L₂ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] [World L₂] [Sheaves L₂] [Places L₂] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y}
  {S : Realisation M L₁} {φ : Y → ℝ}

theorem FactorDiagonalFamily.eventually_poles (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich) {D u} (h : FormsAsCovers.Cover.AreEquations S D u) (v) (c : Continuous (D v).1) (i : Integrable (D v).1)
    (nice : Nice φ) (heavy : 0 < mass φ) (le : φ ≤ (D v).1 ⊔ 0) : ∀ᶠ p in S.ext.copies, ∀ γ > 0, ∀ᶠ i in atTop, ∃ a, Grand.matrixClass a = u p v i ∧ ∀ s : Sight kit p,
      s.b.ψ ≤ s.g.scale • φ ∘ s.g.q → ∃ x y : (s.D.residues s.z le_rfl).ring, OpHom.ofFEmb s.emb (Grand.Volume.ofMap a.1) * x = y ∧
        1 - γ ≤ ‖(s.D.box le_rfl s.b).ρ x‖ ∧ ‖(s.D.box le_rfl s.b).ρ y‖ ≤ γ :=
  (kit.units_vanish rich h v c i nice heavy le).mono fun p h γ pos => (h γ pos).mono fun _ => .imp fun a => .imp_right fun h s deep => by
    obtain ⟨q, x, y, eq, one, sub⟩ := s.D.exists_terms s.z (OpHom.ofFEmb s.emb (Grand.Volume.ofMap a.1))
    have small : ‖(s.D.box le_rfl s.b).ρ y‖ ≤ γ := (rank_smul ..).trans_le ((rk_mono (sub s.b)).trans (by simpa [Sight.ideal, Grand.Volume.graph_ofMap] using h s s.b.profile le_rfl deep))
    have := congrArg (‖(s.D.box le_rfl s.b).ρ ·‖) one |>.ge
    simp only [_root_.map_one, norm_one, map_sub, map_mul] at this; grw [norm_sub_le, rank_mul_le_right] at this
    exact ⟨x, y, eq, by linarith, small⟩

end FormsAsCovers.Summit.Prime
