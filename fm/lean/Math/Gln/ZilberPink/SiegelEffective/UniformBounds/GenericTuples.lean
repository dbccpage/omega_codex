import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.ProductDimension

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.GenericTupleIndependence
open SiegelZilberPink

theorem gen_of (f : SiegelBackgroundResults) : FibrePowerGenericOfParts := fun blk g j M W K l1 l2 _ _ hW => by
  have m1 := f.firstAuxiliaryFact g M _ l1.1
  have m2 := f.firstAuxiliaryFact _ M _ l2.1
  have n1 := (f.fN1 _ _ _ (f.fKR _ _ _ _ _ m1).1).2.2.2.2
  have n2 := (f.fN1 _ _ _ (f.fKR _ _ _ _ _ m2).1).2.2.2
  have H : Hy (siegel g) (thetaNull₂ M) (siegel (j * g)) (thetaNull₂ M) (F.Subvariety (siegel g) (F.fm (thetaNull₂ M)))
      (F.dim (siegel g) (F.fm (thetaNull₂ M))) (F.Subvariety (siegel (j * g)) (F.fm (thetaNull₂ M)))
      (F.dim (siegel (j * g)) (F.fm (thetaNull₂ M))) bl fun c i => c ∘ Sum.map (sl i) (sl i) := by
    refine ⟨fun W K a b => ((f.fP2 _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.fK2 _ _ _ _ _ m2).1, fun W W' a => (n2.2 W a).2 W',
      fun τ h => ⟨((blk g j).1 τ h).1, ((blk g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, sl,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.main hW K
  exact ⟨p, h1, h2, h4.trans (n2.1 _ _ h3)⟩

end SiegelEffective.U.GenericTupleIndependence
