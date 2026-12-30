import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.ElementaryDivisors
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.DeepPoint
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.GeneralPlace
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.SteinbergForms.Adic.Prime

noncomputable section
namespace SteinbergForms.Theta
open Filter GaussianFoundations Maass SteinbergRankThree

variable {τ : Scale} {ι : τ → Type} {L : Lin} [World L] {W : AllFields τ L} (𝒱 : Ultrafilter ℕ)

def outerChart (R : Chart ι) : Chart fun i : τ.outer 𝒱 => ι i.2 := ⟨R.sites, fun i => R.Copy i.2, fun i => R.emb i.2, R.inj⟩

section
variable [SteinbergRankThree.Datum] (K : Lin) [Tensor K] [AdicAction (τ.outer 𝒱) K]

theorem ordinary_outer {a : ∀ i, Matrix (ι i) (ι i) Half.Cl} (h : Ordinary a) : Ordinary fun i : τ.outer 𝒱 => a i.2 :=
  ⟨h.1.imp fun _ h => Scale.eventually_outer.2 (.of_forall fun _ => h), h.2.imp fun _ h => Scale.eventually_outer.2 (.of_forall fun _ => h)⟩

@[reducible] def innerAction : AdicAction τ K :=
  let 𝓜 := AdicAction.matrices (K := K)
  { matrices :=
    { act k := 𝓜.act fun i => k i.2
      act_unit := 𝓜.act_unit
      act_congr R _ _ a b e := 𝓜.act_congr (outerChart 𝒱 R) (ordinary_outer 𝒱 a) (ordinary_outer 𝒱 b) (Scale.eventually_outer.2 (.of_forall fun _ => e))
      act_add R _ _ a b := 𝓜.act_add (outerChart 𝒱 R) (ordinary_outer 𝒱 a) (ordinary_outer 𝒱 b)
      act_mul R _ _ a b := 𝓜.act_mul (outerChart 𝒱 R) (ordinary_outer 𝒱 a) (ordinary_outer 𝒱 b)
      act_tens R R' d _ _ a b := 𝓜.act_tens (outerChart 𝒱 R) (outerChart 𝒱 R') d (ordinary_outer 𝒱 a) (ordinary_outer 𝒱 b)
      perm_act R g _ a := 𝓜.perm_act (outerChart 𝒱 R) g (ordinary_outer 𝒱 a) }
    act_null R _ a n := AdicAction.act_null (outerChart 𝒱 R) (ordinary_outer 𝒱 a) fun C => Scale.eventually_outer.2 (.of_forall fun _ => n C) }

variable {𝒱 K} in
def AdicEmb.ofFaithful (F : Faithful W 𝒱 K) : @AdicEmb _ _ _ W _ K _ (innerAction 𝒱 K) :=
  @AdicEmb.mk _ _ _ W _ K _ (innerAction 𝒱 K) F.emb F.num fun j _ R a h => by
    rw [← F.hat_const, ← ulim_const_eq_ultrapowerDiagonal]
    have o := ordinary_map (F.num.comp j) h
    rw [@ordMap_eq _ _ _ K _ (innerAction 𝒱 K) R _ o]
    exact (F.hat_act j (outerChart 𝒱 R) (a ·.2) (fun _ => h) (ordinary_outer 𝒱 o).1).trans (congrArg _ (ordMap_eq _ (ordinary_outer 𝒱 o)))
end

theorem hasAdic_of_swaps (W : AllFields τ L) (s : (Neutral : Class L).HasSwaps) : HasAdic W := by
  let _ := atPrime 2
  obtain ⟨K, _, _, _, hat, d⟩ := Adic.exists_isDeep (𝒱 := hyperfilter ℕ) W.rat ellSpot s
  let e := (hat.comp (udiag _ L).toPoint).toSitedFieldEmbedding fun _ _ X Y => by simpa [Lin.Sub.sup_eq_map] using d.rk_map (.fst + .snd) (X.prod Y)
  obtain ⟨_, D, rfl⟩ := Place.IsDeep.exists_deep (W := W) (hat := hat) ⟨Nat.hyperfilter_le_atTop, d.bounded, d.null⟩ fun _ _ => e.map_sup ..
  exact ⟨⟨_, K, _, ‹_›, ‹_›, innerAction _ K, ⟨.ofFaithful ⟨D, e, fun _ => rfl⟩⟩⟩, s⟩

instance (O : Origin) : HasAdic O.W := hasAdic_of_swaps _ O.swaps

instance {O : Origin} (S : O.Stretch) : HasAdic S.W := hasAdic_of_swaps _ S.swaps

end SteinbergForms.Theta
