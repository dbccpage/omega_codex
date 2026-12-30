import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.QuasiInversePairBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {T T' : Type} [CommRing T] [CommRing T']
  {σ : T →+* T'}

def Pair (n : ℕ) (u : NaiveModuliObject i T) (v : NaiveModuliObject j T) (φ : Hom u.X v.X) (ψ : Hom v.X u.X) : Prop :=
  IsOrderLinearHom u.ι v.ι φ ∧ IsOrderLinearHom v.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧ Hom.comp φ ψ = n • Hom.id _

theorem hom_ext_of_baseChange (bcH : HomBaseChange) {g g' : ℕ} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {a b}
    (hX : IsBC σ X X' a) (hY : IsBC σ Y Y' b) {Φ₁ Φ₂ : Hom X' Y'} (Φ : Hom X Y) (h₁ : Hom.m Φ₁ ≫ b = a ≫ Hom.m Φ)
    (h₂ : Hom.m Φ₂ ≫ b = a ≫ Hom.m Φ) : Φ₁ = Φ₂ := by
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ X X' a Y Y' b hX hY
  rw [(hβ Φ).2 _ h₁, (hβ Φ).2 _ h₂]

theorem nsmul_id_baseChange (bcH : HomBaseChange) {g : ℕ} {X : AbS T g} {X' : AbS T' g} {a} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ X X' a X X' a hX hX
  have h1 : β (Hom.id X) = Hom.id X' := ((hβ _).2 (Hom.id X') (by
    show 𝟙 _ ≫ a = a ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])).symm
  rw [← h1, ← map_nsmul]
  exact (hβ _).1

theorem hom_comp_baseChange {g g' g'' : ℕ} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {Z : AbS T g''}
    {Z' : AbS T' g''} {a b c} {φ : Hom X Y} {φ' : Hom X' Y'} {ψ : Hom Y Z} {ψ' : Hom Y' Z'}
    (h₁ : Hom.m φ' ≫ b = a ≫ Hom.m φ) (h₂ : Hom.m ψ' ≫ c = b ≫ Hom.m ψ) :
    Hom.m (Hom.comp ψ' φ') ≫ c = a ≫ Hom.m (Hom.comp ψ φ) := by
  simp only [Hom.comp_m, Category.assoc]
  rw [h₂, reassoc_of% h₁]

theorem pair_down (bcH : HomBaseChange) {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {v : NaiveModuliObject j T} {v' : NaiveModuliObject j T'} {a b n φ ψ}
    (hu : LevelBaseChange σ u u' a) (hv : LevelBaseChange σ v v' b) (h : Pair n u v φ ψ) :
    ∃ φ' ψ', Pair n u' v' φ' ψ' ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧ Hom.m ψ' ≫ a = b ≫ Hom.m ψ := by
  obtain ⟨l₁, l₂, e₁, e₂⟩ := h
  obtain ⟨β, hβ⟩ := bcH _ _ σ _ _ u.X u'.X a v.X v'.X b hu.bc hv.bc
  obtain ⟨γ, hγ⟩ := bcH _ _ σ _ _ v.X v'.X b u.X u'.X a hv.bc hu.bc
  have c₁ := (hβ φ).1
  have c₂ := (hγ ψ).1
  refine ⟨β φ, γ ψ, ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩, c₁, c₂⟩
  · refine hom_ext_of_baseChange bcH hu.bc hv.bc (Hom.comp φ (End.h (u.ι c))) (hom_comp_baseChange (hu.lin c) c₁) ?_
    rw [l₁ c]; exact hom_comp_baseChange c₁ (hv.lin c)
  · refine hom_ext_of_baseChange bcH hv.bc hu.bc (Hom.comp ψ (End.h (v.ι c))) (hom_comp_baseChange (hv.lin c) c₂) ?_
    rw [l₂ c]; exact hom_comp_baseChange c₂ (hu.lin c)
  · refine hom_ext_of_baseChange bcH hu.bc hu.bc (n • Hom.id u.X) ?_ (nsmul_id_baseChange bcH hu.bc n)
    rw [← e₁]; exact hom_comp_baseChange c₁ c₂
  · refine hom_ext_of_baseChange bcH hv.bc hv.bc (n • Hom.id v.X) ?_ (nsmul_id_baseChange bcH hv.bc n)
    rw [← e₂]; exact hom_comp_baseChange c₂ c₁

theorem pair_up (bcH : HomBaseChange) {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {v : NaiveModuliObject j T} {v' : NaiveModuliObject j T'} {a b n φ' ψ'}
    (hu : LevelBaseChange σ u u' a) (hv : LevelBaseChange σ v v' b)
    (h₁ : ∀ Φ' : Hom u'.X v'.X, ∃ Φ : Hom u.X v.X, Hom.m Φ' ≫ b = a ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom u.X v.X, Hom.m Φ' ≫ b = a ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₂ : ∀ Φ' : Hom v'.X u'.X, ∃ Φ : Hom v.X u.X, Hom.m Φ' ≫ a = b ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom v.X u.X, Hom.m Φ' ≫ a = b ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₃ : ∀ Φ' : Hom u'.X u'.X, ∃ Φ : Hom u.X u.X, Hom.m Φ' ≫ a = a ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom u.X u.X, Hom.m Φ' ≫ a = a ≫ Hom.m Φ₂ → Φ₂ = Φ)
    (h₄ : ∀ Φ' : Hom v'.X v'.X, ∃ Φ : Hom v.X v.X, Hom.m Φ' ≫ b = b ≫ Hom.m Φ ∧
      ∀ Φ₂ : Hom v.X v.X, Hom.m Φ' ≫ b = b ≫ Hom.m Φ₂ → Φ₂ = Φ) (h : Pair n u' v' φ' ψ') :
    ∃ φ ψ, Pair n u v φ ψ ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧ Hom.m ψ' ≫ a = b ≫ Hom.m ψ := by
  obtain ⟨l₁, l₂, e₁, e₂⟩ := h
  obtain ⟨φ, c₁, -⟩ := h₁ φ'
  obtain ⟨ψ, c₂, -⟩ := h₂ ψ'
  have uq₁ : ∀ (Φ' : Hom u'.X v'.X) (A B : Hom u.X v.X), Hom.m Φ' ≫ b = a ≫ Hom.m A →
      Hom.m Φ' ≫ b = a ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₁ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₂ : ∀ (Φ' : Hom v'.X u'.X) (A B : Hom v.X u.X), Hom.m Φ' ≫ a = b ≫ Hom.m A →
      Hom.m Φ' ≫ a = b ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₂ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₃ : ∀ (Φ' : Hom u'.X u'.X) (A B : Hom u.X u.X), Hom.m Φ' ≫ a = a ≫ Hom.m A →
      Hom.m Φ' ≫ a = a ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₃ Φ'
    rw [hΦ A hA, hΦ B hB]
  have uq₄ : ∀ (Φ' : Hom v'.X v'.X) (A B : Hom v.X v.X), Hom.m Φ' ≫ b = b ≫ Hom.m A →
      Hom.m Φ' ≫ b = b ≫ Hom.m B → A = B := fun Φ' A B hA hB => by
    obtain ⟨Φ, -, hΦ⟩ := h₄ Φ'
    rw [hΦ A hA, hΦ B hB]
  refine ⟨φ, ψ, ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩, c₁, c₂⟩
  · refine uq₁ (Hom.comp φ' (End.h (u'.ι c))) _ _ (hom_comp_baseChange (hu.lin c) c₁) ?_
    rw [l₁ c]; exact hom_comp_baseChange c₁ (hv.lin c)
  · refine uq₂ (Hom.comp ψ' (End.h (v'.ι c))) _ _ (hom_comp_baseChange (hv.lin c) c₂) ?_
    rw [l₂ c]; exact hom_comp_baseChange c₂ (hu.lin c)
  · refine uq₃ (n • Hom.id u'.X) _ _ ?_ (nsmul_id_baseChange bcH hu.bc n)
    rw [← e₁]; exact hom_comp_baseChange c₁ c₂
  · refine uq₄ (n • Hom.id v'.X) _ _ ?_ (nsmul_id_baseChange bcH hv.bc n)
    rw [← e₂]; exact hom_comp_baseChange c₂ c₁
end IwahoriModel.SG.QuasiInversePairBaseChange
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG.LevelIsoBaseChangeTransport
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf _root_.IwahoriModel.IsogenyCorrespondence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {T T' T'' : Type} [CommRing T] [CommRing T']
  [CommRing T''] {σ : T →+* T'} {τ : T' →+* T''}

theorem lbc_of_nbc {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {a} (h : IsBaseChangeUpToLocallyTrivial σ u u' a) : LevelBaseChange σ u u' a :=
  ⟨h.1, h.2.1, fun _ _ _ e y z => Obj.pairing_baseChange h.1 _ _ h.2.2.1 e y z, h.2.2.2.1, h.2.2.2.2⟩

theorem objBaseChange_of_baseChange {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {a} (h : u.IsNaiveObjectBaseChange σ u' a) : IsBaseChangeUpToLocallyTrivial σ u u' a :=
  ⟨h.1, h.2.1, Cl.locIso_of_iso _ h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem objBaseChange_id_of_iso {u u' : NaiveModuliObject i T} (h : u.Iso u') : ∃ a, IsBaseChangeUpToLocallyTrivial (RingHom.id T) u' u a := by
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Hom.m θ, isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h2 b), h3, fun l => ?_, fun s => ?_⟩
  · rw [specMap_ringHom_id₅, Category.id_comp]; exact h4 l
  · rw [specMap_ringHom_id₅, Category.id_comp]; exact h5 s

theorem objBaseChange_comp {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {u'' : NaiveModuliObject i T''} {a a'} (h : IsBaseChangeUpToLocallyTrivial σ u u' a) (h' : IsBaseChangeUpToLocallyTrivial τ u' u'' a') :
    IsBaseChangeUpToLocallyTrivial (τ.comp σ) u u'' (a' ≫ a) := by
  obtain ⟨b₁, l₁, p₁, P₁, Q₁⟩ := h
  obtain ⟨b₂, l₂, p₂, P₂, Q₂⟩ := h'
  refine ⟨AbelianSchemeRigidity.IsBC.comp' b₁ b₂, fun b => ?_, ?_, fun l => ?_, fun s => ?_⟩
  · rw [reassoc_of% (l₂ b), l₁, Category.assoc]
  · exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ((ReductionValuativeLifting.pullback_pullback_iso a' a _ rfl u.u.pol_isInvertible).map Iso.symm))
      (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_pb_of_lIso a' (spm τ) b₂.pb.w p₁) p₂)
  · exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ a) (P₂ l)).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (spm τ ≫ ·) (P₁ l)).trans (by rw [DvrValuativeLifting.specMap_comp_eq₃, Category.assoc]; rfl)
  · rw [← Category.assoc, Q₂ s, Category.assoc, Q₁ s, ← Category.assoc, ← DvrValuativeLifting.specMap_comp_eq₃]

theorem objBaseChange_unique {u : NaiveModuliObject i T} {u₁ u₂ : NaiveModuliObject i T'} {a₁ a₂} (h₁ : IsBaseChangeUpToLocallyTrivial σ u u₁ a₁) (h₂ : IsBaseChangeUpToLocallyTrivial σ u u₂ a₂) :
    ∃ a, IsBaseChangeUpToLocallyTrivial (RingHom.id T') u₂ u₁ a ∧ a ≫ a₂ = a₁ := by
  obtain ⟨a, ha, e⟩ := LevelBaseChange.exists_factor_of_levelBaseChange (lbc_of_nbc h₁) (lbc_of_nbc h₂)
  refine ⟨a, ⟨ha.bc, ha.lin, ?_, ha.P, ha.Q⟩, e⟩
  exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_symmetric (ReductionValuativeLifting.lIso_pb_of_lIso a (spm (RingHom.id T')) ha.bc.pb.w h₂.2.2.1))
    (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso (ReductionValuativeLifting.pullback_pullback_iso a a₂ a₁ e u.u.pol_isInvertible)) h₁.2.2.1)

theorem isIso_of_objBaseChange_id {u u' : NaiveModuliObject i T} {a} (h : IsBaseChangeUpToLocallyTrivial (RingHom.id T) u u' a) : IsIso a := by
  have : IsIso (spm (RingHom.id T)) := by rw [specMap_ringHom_id₅]; infer_instance
  exact h.1.pb.isIso_fst_of_isIso

theorem objBaseChange_of_pt_eq (ob : ObjectBaseChange₂) {R : Type} [CommRing R] (S : Mod i R) (s : R →+* T) (u : NaiveModuliObject i T) (u' : NaiveModuliObject i T')
    (h : S.pt (σ.comp s) u' = spm σ ≫ S.pt s u) : ∃ a, IsBaseChangeUpToLocallyTrivial σ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' σ).1 i u
  obtain ⟨b, hb⟩ := objBaseChange_id_of_iso ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s σ u v a ha).symm))
  have := objBaseChange_comp (objBaseChange_of_baseChange ha) hb
  rw [RingHom.id_comp] at this
  exact ⟨_, this⟩

theorem isLevelImageBy_transport (bcH : HomBaseChange) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s} {v v₂ : NaiveModuliObject i Ω}
    {c : v₂.X.A ⟶ v.X.A} (hc : IsBaseChangeUpToLocallyTrivial (RingHom.id Ω) v v₂ c) {θ : Hom p.X v.X} (hθ : IsLevelImageBy i p v θ) :
    ∃ θ₂ : Hom p.X v₂.X, IsLevelImageBy i p v₂ θ₂ ∧ Hom.m θ₂ ≫ c = Hom.m θ := by
  have := isIso_of_objBaseChange_id hc
  obtain ⟨β, hβ⟩ := bcH _ _ (RingHom.id Ω) _ _ v.X v₂.X c v.X v.X (𝟙 _) hc.1 (isBaseChange_refl v.X)
  have hC : Hom.m (β (Hom.id v.X)) = c := by
    have := (hβ (Hom.id v.X)).1
    rwa [Category.comp_id] at this
  have : IsIso (Hom.m (β (Hom.id v.X))) := by rw [hC]; infer_instance
  obtain ⟨C', hC'⟩ := DvrValuativeLifting.hom_inv (β (Hom.id v.X))
  have eC : Hom.m C' = inv c := by
    apply IsIso.eq_inv_of_hom_inv_id
    have := congrArg Hom.m hC'
    rw [Hom.comp_m, hC] at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5⟩ := hθ
  have := h1
  have ec : Hom.m C' ≫ c = 𝟙 _ := by rw [eC, IsIso.inv_hom_id]
  have ec2 : c ≫ Hom.m C' = 𝟙 _ := by rw [eC, IsIso.hom_inv_id]
  refine ⟨Hom.comp C' θ, ⟨?_, fun b => ?_, ?_, fun l => ?_, fun r => ?_⟩, ?_⟩
  · rw [Hom.comp_m, eC]; infer_instance
  · apply Hom.ext'
    simp only [Hom.comp_m]
    have A := congrArg Hom.m (h2 b)
    simp only [Hom.comp_m] at A
    have B := hc.2.1 b
    have B' : Hom.m (End.h (v.ι b)) ≫ Hom.m C' = Hom.m C' ≫ Hom.m (End.h (v₂.ι b)) := by
      rw [← cancel_mono c, Category.assoc, ec, Category.comp_id, Category.assoc, B, reassoc_of% ec]
    rw [← Category.assoc, A, Category.assoc, B', Category.assoc]
  · rw [Hom.comp_m]
    have w₁ : Hom.m C' ≫ v₂.X.f = v.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have w₂ : Hom.m θ ≫ v.X.f = p.X.f ≫ 𝟙 _ := by rw [Hom.over, Category.comp_id]
    have hM := v.u.pol_isInvertible
    have hM₂ := v₂.u.pol_isInvertible
    obtain ⟨e₁⟩ := ReductionValuativeLifting.pullback_pullback_iso (Hom.m C') c (𝟙 _) ec hM
    have B : LocallyIsomorphicOnBase v.X v.u.pol (pb (Hom.m C') v₂.u.pol) :=
      ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ⟨((Scheme.Modules.pullbackId _).app _).symm ≪≫ e₁.symm⟩)
        (ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m C') (𝟙 _) w₁ hc.2.2.1)
    exact ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_of_nonempty_iso ((ReductionValuativeLifting.pullback_pullback_iso (Hom.m θ) (Hom.m C') _ rfl hM₂).map Iso.symm))
      (ReductionValuativeLifting.lIso_transitive (ReductionValuativeLifting.lIso_symmetric (ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m θ) (𝟙 _) w₂ B)) h3)
  · have h := hc.2.2.2.1 l
    rw [specMap_ringHom_id₅, Category.id_comp] at h
    have X := (congrArg (· ≫ Hom.m C') h).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ec2).trans (Category.comp_id _)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m C') (h4 l)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) X)))
  · have h := hc.2.2.2.2 r
    rw [specMap_ringHom_id₅, Category.id_comp] at h
    have X := (congrArg (· ≫ Hom.m C') h).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ec2).trans (Category.comp_id _)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.m C') (h5 r)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) X)))
  · rw [Hom.comp_m, Category.assoc, ec, Category.comp_id]

theorem omega_tr (bcH : HomBaseChange) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint D s} {v v₂ : NaiveModuliObject i Ω}
    {v' v₂' : NaiveModuliObject j Ω} {c : v₂.X.A ⟶ v.X.A} {c' : v₂'.X.A ⟶ v'.X.A} (hc : IsBaseChangeUpToLocallyTrivial (RingHom.id Ω) v v₂ c)
    (hc' : IsBaseChangeUpToLocallyTrivial (RingHom.id Ω) v' v₂' c') {φΩ : Hom v.X v'.X} {φ₂ : Hom v₂.X v₂'.X}
    (e : Hom.m φ₂ ≫ c' = c ≫ Hom.m φΩ) {θ : Hom p.X v.X} {θ' : Hom p'.X v'.X} (hθ : IsLevelImageBy i p v θ)
    (hθ' : IsLevelImageBy j p' v' θ') (δ : D.G) (m : ℕ)
    (hid : ∀ (θ₂ : Hom p.X v₂.X) (θ₂' : Hom p'.X v₂'.X), IsLevelImageBy i p v₂ θ₂ → IsLevelImageBy j p' v₂' θ₂' →
      ∀ y, Hom.app φ₂ _ (Hom.app θ₂ _ (p.μ.η (δ • y))) = Hom.app θ₂' _ (p'.μ.η (m • y))) (y : D.V) :
    Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y)) := by
  obtain ⟨θ₂, h₂, e₂⟩ := isLevelImageBy_transport bcH hc hθ
  obtain ⟨θ₂', h₂', e₂'⟩ := isLevelImageBy_transport bcH hc' hθ'
  have h := congrArg (fun z => z.1 ≫ c') (hid θ₂ θ₂' h₂ h₂' y)
  simp only [Hom.app_val, Category.assoc] at h
  rw [e, e₂', reassoc_of% e₂] at h
  exact Subtype.ext (by simpa only [Hom.app_val, Category.assoc] using h)
end IwahoriModel.SG.LevelIsoBaseChangeTransport
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG.Hf _root_.IwahoriModel.IsogenyCorrespondence QuasiInversePairBaseChange LevelIsoBaseChangeTransport DvrValuativeLifting
theorem isogeny_extension_of_hom_spread (ob : ObjectBaseChange₂) (bcH : HomBaseChange) (hs : HomSpread) : IsogExtU := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hN hM sm sm' h₁ h₂
  obtain ⟨m, n, hm, hn, hmn, hun, HN⟩ := hN
  refine ⟨m, n, hm, hn, hmn, hun, ?_⟩
  intro T _ x s u u' U hU htop hx hx'
  obtain ⟨hs₀, o, o', hcK, mu, mu', g, g', hp, -⟩ := hd
  have := S'.cl
  have := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj S'.qp).1
  have : LocallyOfFiniteType S'.f := inferInstance
  have : IsLocallyNoetherian S'.X := LocallyOfFiniteType.isLocallyNoetherian S'.f
  have : IsNoetherianRing Γ(S'.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨sC, hsC⟩ := _root_.UnitaryShimuraModels.Hf.exists_ringHom_spm_eq (hU.fromSpec ≫ S'.f)
  have smC : Smooth (spm sC) := by rw [hsC]; infer_instance
  obtain ⟨uC, huC⟩ := S'.pt_surj sC (hU.fromSpec ≫ S'.c) (by rw [Category.assoc]; exact hsC.symm)
  obtain ⟨vC, hvC⟩ := S.pt_surj sC (hU.fromSpec ≫ a ≫ S.c) (by
    rw [hsC, ← h₁]; simp only [Sh.f, Category.assoc])
  have hr : Set.range x ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact htop (show p ∈ (⊤ : (Sp T).Opens) from trivial)
  obtain ⟨ρ, hρ⟩ := _root_.UnitaryShimuraModels.Hf.exists_ringHom_spm_eq (IsOpenImmersion.lift hU.fromSpec x hr)
  have ex : spm ρ ≫ hU.fromSpec = x := by rw [hρ, IsOpenImmersion.lift_fac]
  have hsr : s = ρ.comp sC := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by
    rw [DvrValuativeLifting.specMap_comp_eq₃, hsC, ← Category.assoc, ex, Sh.f, ← Category.assoc, hx, S'.pt_over])
  subst hsr
  have p1 : S'.pt (ρ.comp sC) u = spm ρ ≫ S'.pt sC uC := by rw [huC, ← hx, ← ex, Category.assoc]
  have p2 : S.pt (ρ.comp sC) u' = spm ρ ≫ S.pt sC vC := by rw [hvC, ← hx', ← ex, Category.assoc]
  obtain ⟨a₁, ha₁⟩ := objBaseChange_of_pt_eq ob S'.toMod sC uC u p1
  obtain ⟨b₁, hb₁⟩ := objBaseChange_of_pt_eq ob S.toMod sC vC u' p2
  let CK := Localization ((nonZeroDivisors R).map sC)
  let lam : Γ(S'.X, U) →+* CK := algebraMap _ CK
  have hunit : ∀ y : nonZeroDivisors R, IsUnit ((lam.comp sC) y) := fun y =>
    IsLocalization.map_units CK (⟨sC y, Submonoid.mem_map_of_mem sC y.2⟩ : (nonZeroDivisors R).map sC)
  let sK : K →+* CK := IsLocalization.lift (M := nonZeroDivisors R) hunit
  have hsK : sK.comp (algebraMap R K) = lam.comp sC := IsLocalization.lift_comp hunit
  have hw : (spm lam ≫ hU.fromSpec) ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
    rw [Category.assoc, ← hsC, ← DvrValuativeLifting.specMap_comp_eq₃, ← DvrValuativeLifting.specMap_comp_eq₃, hsK]
  let xK : Sp CK ⟶ S'K.X := g'.1.lift (spm lam ≫ hU.fromSpec) (spm sK) hw
  have hxK1 : xK ≫ j' = spm lam ≫ hU.fromSpec := g'.1.lift_fst _ _ _
  have hxK2 : xK ≫ S'K.f = spm sK := g'.1.lift_snd _ _ _
  have : IsAffineHom j' := MorphismProperty.of_isPullback g'.1.flip inferInstance
  have hUK : IsAffineOpen (j' ⁻¹ᵁ U) := hU.preimage j'
  have htopK : ⊤ ≤ xK ⁻¹ᵁ (j' ⁻¹ᵁ U) := fun p _ => by
    show j' (xK p) ∈ U
    rw [← Scheme.Hom.comp_apply, hxK1, Scheme.Hom.comp_apply]
    exact hU.range_fromSpec.subset ⟨_, rfl⟩
  obtain ⟨uK, gK, hgK⟩ := (ob k D Γ(S'.X, U) CK lam).1 i' uC
  obtain ⟨vK, gK', hgK'⟩ := (ob k D Γ(S'.X, U) CK lam).1 i vC
  have q1 : xK ≫ S'K.c = S'K.pt sK uK := by
    obtain ⟨w, hw'⟩ := S'K.pt_surj sK (xK ≫ S'K.c) (by rw [Category.assoc]; exact hxK2)
    have e1 : S'.pt (sK.comp (algebraMap R K)) w = S'.pt (sK.comp (algebraMap R K)) uK := by
      rw [← g'.2.2, hw', Category.assoc, ← g'.2.1, ← Category.assoc, hxK1, hsK, S'.pt_bc sC lam uC uK gK hgK, huC,
        Category.assoc]
    rw [← hw']
    exact (S'K.pt_iff sK w uK).2 ((S'.pt_iff _ w uK).1 e1)
  have q2 : xK ≫ aK ≫ SK.c = SK.pt sK vK := by
    obtain ⟨w, hw'⟩ := SK.pt_surj sK (xK ≫ aK ≫ SK.c) (by
      have := hp.1
      rw [Category.assoc, Category.assoc]
      show xK ≫ aK ≫ SK.f = _
      rw [this]; exact hxK2)
    have e1 : S.pt (sK.comp (algebraMap R K)) w = S.pt (sK.comp (algebraMap R K)) vK := by
      have a1 : S.pt (sK.comp (algebraMap R K)) w = (xK ≫ aK ≫ SK.c) ≫ jM := by rw [← g.2.2, hw']
      have a2 : (xK ≫ aK ≫ SK.c) ≫ jM = spm lam ≫ hU.fromSpec ≫ a ≫ S.c := by
        simp only [Category.assoc]; rw [← g.2.1, ← reassoc_of% h₂, reassoc_of% hxK1]
      have a3 : S.pt (sK.comp (algebraMap R K)) vK = spm lam ≫ hU.fromSpec ≫ a ≫ S.c := by
        rw [hsK, S.pt_bc sC lam vC vK gK' hgK', hvC]
      exact a1.trans (a2.trans a3.symm)
    rw [← hw']
    exact (SK.pt_iff sK w vK).2 ((S.pt_iff _ w vK).1 e1)
  obtain ⟨φK, ψK, l1, l2, c1, c2, Hω⟩ := HN CK xK sK uK vK (j' ⁻¹ᵁ U) hUK htopK q1 q2
  have pK : Pair n uK vK φK ψK := ⟨l1, l2, c1, c2⟩
  have HS := hs R Γ(S'.X, U) sC smC
  obtain ⟨φC, ψC, pC, cφ, cψ⟩ := pair_up bcH (LevelBaseChange.of_baseChange₂ hgK) (LevelBaseChange.of_baseChange₂ hgK')
    (HS _ _ _ _ _ _ _ _ hgK.1 hgK'.1) (HS _ _ _ _ _ _ _ _ hgK'.1 hgK.1) (HS _ _ _ _ _ _ _ _ hgK.1 hgK.1)
    (HS _ _ _ _ _ _ _ _ hgK'.1 hgK'.1) pK
  obtain ⟨φ, ψ, pT, dφ, dψ⟩ := pair_down bcH (lbc_of_nbc ha₁) (lbc_of_nbc hb₁) pC
  refine ⟨φ, ψ, pT.1, pT.2.1, pT.2.2.1, pT.2.2.2, ?_⟩
  intro Ω _ _ _ σ v v' gg gg' φΩ p p' θ θ' hinj hb hb' hc hr' hL hL' y
  have hu2 : ∀ y : (nonZeroDivisors R).map sC, IsUnit ((σ.comp ρ) y) := by
    rintro ⟨_, r, hmem, rfl⟩
    have : (σ.comp (ρ.comp sC)) r ≠ 0 := fun h => nonZeroDivisors.ne_zero hmem (hinj (h.trans (map_zero _).symm))
    exact isUnit_iff_ne_zero.2 this
  let σ' : CK →+* Ω := IsLocalization.lift (M := (nonZeroDivisors R).map sC) hu2
  have hσ' : σ'.comp lam = σ.comp ρ := IsLocalization.lift_comp hu2
  obtain ⟨v₂, g₂, hg₂⟩ := (ob k D CK Ω σ').1 i' uK
  obtain ⟨v₂', g₂', hg₂'⟩ := (ob k D CK Ω σ').1 i vK
  have L1 : IsBaseChangeUpToLocallyTrivial (σ.comp ρ) uC v (gg ≫ a₁) := objBaseChange_comp ha₁ (objBaseChange_of_baseChange hb)
  have L2 : IsBaseChangeUpToLocallyTrivial (σ.comp ρ) uC v₂ (g₂ ≫ gK) := hσ' ▸ objBaseChange_comp (objBaseChange_of_baseChange hgK) (objBaseChange_of_baseChange hg₂)
  have L1' : IsBaseChangeUpToLocallyTrivial (σ.comp ρ) vC v' (gg' ≫ b₁) := objBaseChange_comp hb₁ (objBaseChange_of_baseChange hb')
  have L2' : IsBaseChangeUpToLocallyTrivial (σ.comp ρ) vC v₂' (g₂' ≫ gK') := hσ' ▸ objBaseChange_comp (objBaseChange_of_baseChange hgK') (objBaseChange_of_baseChange hg₂')
  obtain ⟨c₁, hc₁, ec₁⟩ := objBaseChange_unique L2 L1
  obtain ⟨c₂, hc₂, ec₂⟩ := objBaseChange_unique L2' L1'
  obtain ⟨β, hβ⟩ := bcH _ _ σ' _ _ uK.X v₂.X g₂ vK.X v₂'.X g₂' hg₂.1 hg₂'.1
  have hφ₂ := (hβ φK).1
  have w₁ : c₁ ≫ v.X.f = v₂.X.f := by
    have := hc₁.1.pb.w
    rwa [specMap_ringHom_id₅, Category.comp_id] at this
  have w₂ : c₂ ≫ v'.X.f = v₂'.X.f := by
    have := hc₂.1.pb.w
    rwa [specMap_ringHom_id₅, Category.comp_id] at this
  have e : Hom.m (β φK) ≫ c₂ = c₁ ≫ Hom.m φΩ := by
    refine L1'.1.pb.hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [ec₂, reassoc_of% hφ₂, cφ, reassoc_of% hc, dφ, reassoc_of% ec₁]
    · rw [Category.assoc, Category.assoc, w₂, Hom.over, Hom.over, w₁]
  have key : ∀ (f : 𝓞 k →+* Ω) (_ : f = (σ'.comp sK).comp ((algebraMap R K).comp s₀)) (q q' : InfiniteLevelPoint D f)
      (t : Hom q.X v₂.X) (t' : Hom q'.X v₂'.X), Rel δ q q' → IsLevelImageBy i' q v₂ t → IsLevelImageBy i q' v₂' t' →
      ∀ y, Hom.app (β φK) _ (Hom.app t _ (q.μ.η (δ • y))) = Hom.app t' _ (q'.μ.η (m • y)) := by
    intro f hf
    subst hf
    intro q q' t t' h1 h2 h3 y
    exact Hω Ω σ' v₂ v₂' g₂ g₂' (β φK) q q' t t' (σ'.comp sK).injective hg₂ hg₂' hφ₂ h1 h2 h3 y
  have hf : (σ.comp (ρ.comp sC)).comp s₀ = (σ'.comp sK).comp ((algebraMap R K).comp s₀) := by
    have : (σ'.comp sK).comp (algebraMap R K) = σ.comp (ρ.comp sC) := by
      rw [RingHom.comp_assoc, hsK, ← RingHom.comp_assoc, hσ', RingHom.comp_assoc]
    rw [← this, RingHom.comp_assoc]
  exact omega_tr bcH hc₁ hc₂ e hL hL' δ m (fun t t' h2 h3 y => key _ hf p p' t t' hr' h2 h3 y) y
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace UnitOfPrimes
theorem unit_of_primes (R : Type) [CommRing R] {B N : ℕ} (hB : IsUnit (B : R)) (hN : 0 < N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ B) : IsUnit (N : R) := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime p hp => exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (h p hp dvd_rfl)) hB
  | mul a b ha hb =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_right hN
    have hb0 : 0 < b := Nat.pos_of_mul_pos_left hN
    rw [Nat.cast_mul]
    exact (ha ha0 fun p hp hd => h p hp (hd.mul_right b)).mul (hb hb0 fun p hp hd => h p hp (hd.mul_left a))
end UnitOfPrimes
theorem isogeny_extension_over_ring (ip : IsogPtsN) (ob : ObjectBaseChange₂) (bcH : HomBaseChange) (hs : HomSpread) : IsogExtR := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂
  obtain ⟨M, hM0, hMu, hMδ⟩ := id hM
  obtain ⟨hs₀, o, o', hcK, mu, mu', g, g', hp, -⟩ := id hd
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap inj
  have hK : Function.Injective ((algebraMap R K).comp s₀) := inj.comp hs₀
  have hk : IsHeckeMap S'K SK δ aK :=
    ⟨hp.1, fun Ω _ _ _ s p p' u u' x h1 h2 h3 h4 => hp.2 Ω s p p' u u' x s.injective h1 h2 h3 h4⟩
  obtain ⟨N, m, hN, hm, hpr, hmN, HN⟩ := ip k D i i' δ K _ SK S'K aK hK hcK hk M hM0 hMδ
  have hB : IsUnit ((M * (i.n * i.m) * (i'.n * i'.m) : ℕ) : R) := by
    push_cast
    exact (hMu.mul (o.1.mul mu)).mul (o'.1.mul mu')
  have hNu := UnitOfPrimes.unit_of_primes R hB hN hpr
  exact isogeny_extension_of_hom_spread ob bcH hs k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd
    ⟨m, N ^ 2, hm, pow_pos hN 2, hmN, by push_cast; exact hNu.pow 2, HN⟩ hM sm sm' h₁ h₂
end IwahoriModel.SG
end
end
