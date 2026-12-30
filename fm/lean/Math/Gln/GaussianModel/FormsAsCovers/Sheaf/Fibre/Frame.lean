import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.InvariantBand
import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.FibreCokernel

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open Formula (lift liftIso)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] (L : Line P) (W : P ⥤ C) {θ ε : ℝ}

@[simps] def Line.nat (f : L.S) : W ⟶ L.τ ⋙ W := ⟨fun V => W.map (L.sec V f), fun _ _ k => by simpa using W.congr_map (L.natural k f)⟩

structure Pole where
  O : P ⥤ C
  [additive : O.Additive]
  p : L.τ ⋙ W ⟶ O
  zero : L.nat W L.x ≫ p = 0
  epi (V) : Epi (p.app V)
  desc {V Z} (u : _ ⟶ Z) : (L.nat W L.x).app V ≫ u = 0 → ∃ v, p.app V ≫ v = u
  koszul (V) : Epi ((L.nat W L.y ≫ p).app (L.τ.obj V))

attribute [instance] Pole.additive Pole.epi Pole.koszul

variable {L W} [W.Additive] [HasFiniteBiproducts P] (O : Pole L W) {A A' : Formula P}

theorem exists_desc (T : P ⥤ C) [T.Additive] (k : A' ⟶ A) {Z} (u : (lift T).obj A ⟶ Z) (z : (lift T).map k ≫ u = 0) : ∃ v, (lift T).map (cokernel.π k) ≫ v = u :=
  ⟨(PreservesCokernel.iso (lift T) k).hom ≫ cokernel.desc _ u z, by rw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]⟩

namespace Pole

abbrev ρ (A : Formula P) := (liftNat (L.nat W L.y ≫ O.p)).app A

structure Clean (A : Formula P) : Prop where
  gen : ∃ (V : P) (q : (Formula.of P).obj V ⟶ A), Epi q
  epi : Epi (O.ρ A)
  desc {Z} (u : _ ⟶ Z) : (liftNat (L.nat W L.x)).app A ≫ u = 0 → ∃ v, (liftNat O.p).app A ≫ v = u

theorem clean_of (V : P) : O.Clean ((Formula.of P).obj (L.τ.obj V)) := ⟨⟨_, 𝟙 _, inferInstance⟩, epi_liftNat_of .., fun u z => by
  obtain ⟨v, h⟩ := O.desc ((liftIso (L.τ ⋙ W)).inv.app _ ≫ u) (zero_of_epi_comp ((liftIso W).hom.app _) (by simpa only [liftNat_of, Category.assoc] using z))
  exact ⟨(liftIso O.O).hom.app _ ≫ v, by simp [liftNat_of, h]⟩⟩

variable {O}

theorem Clean.exists_desc (h : O.Clean A) (i : A ⟶ A') {Z} {u : _ ⟶ Z} (z : (liftNat (L.nat W L.x)).app A' ≫ u = 0) :
    ∃ v, (liftNat O.p).app A ≫ v = (lift (L.τ ⋙ W)).map i ≫ u := h.desc _ (by rw [← NatTrans.naturality_assoc, z, comp_zero])

theorem Clean.sum (h : O.Clean A) (k : O.Clean A') : O.Clean (A ⊞ A') where
  gen := by
    obtain ⟨⟨U, p, _⟩, V, q, _⟩ := And.intro h.gen k.gen
    have := hasBinaryBiproducts_of_finite_biproducts P; have := preservesBinaryBiproducts_of_preservesBiproducts (Formula.of P)
    exact ⟨_, ((Formula.of P).mapBiprod U V).hom ≫ biprod.map p q, epi_comp ..⟩
  epi := Preadditive.epi_of_cancel_zero _ fun u z => by
    have n {X} (i : X ⟶ A ⊞ A') (_ : Epi (O.ρ X)) : (lift O.O).map i ≫ u = 0 := zero_of_epi_comp (O.ρ X) (by rw [← NatTrans.naturality_assoc, z, comp_zero])
    rw [← Category.id_comp u, ← (lift O.O).map_id, ← biprod.total]
    simp [-biprod.total, n _ h.epi, n _ k.epi]
  desc u z := by
    obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (h.exists_desc biprod.inl z) (k.exists_desc biprod.inr z)
    refine ⟨(lift O.O).map biprod.fst ≫ a + (lift O.O).map biprod.snd ≫ b, ?_⟩
    rw [Preadditive.comp_add, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, p, q, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Preadditive.add_comp, ← Functor.map_add, biprod.total]; simp

theorem Clean.quot (h : O.Clean A) {N : P} (k : (Formula.of P).obj N ⟶ A) : O.Clean (cokernel k) := by
  have := h.epi; have := epi_liftNat_of O.p N
  obtain ⟨V, q, _⟩ := h.gen
  refine ⟨⟨V, q ≫ cokernel.π k, epi_comp ..⟩, epi_of_epi_fac ((liftNat (L.nat W L.y ≫ O.p)).naturality (cokernel.π k)), fun u z => ?_⟩
  obtain ⟨a, p⟩ := h.exists_desc (cokernel.π k) z
  obtain ⟨v, e⟩ := Fibre.exists_desc O.O k a <| zero_of_epi_comp ((liftNat O.p).app ((Formula.of P).obj N)) <| by
    rw [← NatTrans.naturality_assoc, p, ← Functor.map_comp_assoc]; simp
  exact ⟨v, by rw [← cancel_epi ((lift (L.τ ⋙ W)).map (cokernel.π k)), NatTrans.naturality_assoc, e, p]⟩

end Pole

structure Frame {G : C} (b : L.S → (G ⟶ G)) where
  A : Formula P
  clean : O.Clean A
  u : (lift W).obj A ⟶ G
  v : (lift (L.τ ⋙ W)).obj A ⟶ G
  comm (f) : (liftNat (L.nat W f)).app A ≫ v = u ≫ b f

namespace Frame

variable {O} {G G' : C} {b : L.S → (G ⟶ G)} {b' : L.S → (G' ⟶ G')} (F F' : Frame O b)

abbrev push (s : G ⟶ G') (h : ∀ f, s ≫ b' f = b f ≫ s) : Frame O b' := ⟨F.A, F.clean, F.u ≫ s, F.v ≫ s, fun f => by rw [reassoc_of% F.comm, Category.assoc, h]⟩

abbrev sum : Frame O b := ⟨_, F.clean.sum F'.clean, (lift W).map biprod.fst ≫ F.u + (lift W).map biprod.snd ≫ F'.u,
  (lift (L.τ ⋙ W)).map biprod.fst ≫ F.v + (lift (L.τ ⋙ W)).map biprod.snd ≫ F'.v, fun f => by
    rw [Preadditive.comp_add, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, F.comm, F'.comm]; simp⟩

theorem exists_quot [SemiLength C] (thick : L.Thick W) (pos : 0 < ε) :
    ∃ (H : Frame O b) (q : F.A ⟶ H.A), Epi q ∧ (lift W).map q ≫ H.u = F.u ∧ len ((lift W).obj H.A) ≤ rank H.u + ε := by
  obtain ⟨V, q, _⟩ := F.clean.gen
  have l := rank_of_epi ((lift W).map q)
  obtain ⟨s, N, k, span, z, near⟩ := thick.dense ((liftIso W).inv.app V ≫ (lift W).map q ≫ F.u) pos
  have big := rank_sylvester ((lift W).map ((Formula.of P).map k)) ((lift W).map q)
  rw [rank_lift_of, len_lift_of, ← Functor.map_comp] at big
  replace z : (lift W).map ((Formula.of P).map k ≫ q) ≫ F.u = 0 :=
    zero_of_epi_comp ((liftIso W).inv.app N) (by rw [Functor.map_comp_assoc]; exact ((liftIso W).inv.naturality_assoc k _).symm.trans z)
  generalize (Formula.of P).map k ≫ q = t at z big
  obtain ⟨u, hu⟩ := exists_desc W t _ z
  obtain ⟨v, hv⟩ := exists_desc (L.τ ⋙ W) t F.v <| zero_of_epi_comp ((liftIso (L.τ ⋙ W)).inv.app N) <| span _ fun f _ => by
    have : (liftNat (L.nat W f)).app _ ≫ (lift (L.τ ⋙ W)).map t ≫ F.v = 0 := by rw [← NatTrans.naturality_assoc, F.comm, reassoc_of% z, zero_comp]
    simp only [liftNat_of, Category.assoc] at this
    exact zero_of_epi_comp ((liftIso W).hom.app N) this
  refine ⟨⟨_, F.clean.quot t, u, v, fun f => ?_⟩, cokernel.π t, inferInstance, hu, ?_⟩
  · rw [← cancel_epi ((lift W).map (cokernel.π t)), NatTrans.naturality_assoc, hv, reassoc_of% hu, F.comm]
  · dsimp only
    rw [← rank_epi_comp ((lift W).map (cokernel.π t)) u, hu, len_congr (PreservesCokernel.iso (lift W) t), len_cokernel]
    linarith [(rank_comp_le_right ((liftIso W).inv.app V) _).trans (rank_comp_le_right ((lift W).map q) F.u)]

end Frame

omit [HasFiniteBiproducts P] in
theorem Pole.x_ρ (N : P) : W.map (L.sec N L.x) ≫ (L.nat W L.y ≫ O.p).app (L.τ.obj N) = 0 := by
  have : W.map (L.sec _ L.x) ≫ O.p.app (L.τ.obj N) = 0 := NatTrans.congr_app O.zero _
  change _ ≫ W.map (L.sec _ L.y) ≫ _ = 0
  rw [← W.map_comp_assoc, L.comm, W.map_comp_assoc, this, comp_zero]

end FormsAsCovers.Sheaf.Fibre
