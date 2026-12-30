import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorLocalisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorChains
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ModificationMapPullback
open NearbyCycles NearbyCycles.IntegralModel₂
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty)

include hA hl hL Δ in
theorem exists_comp_over {μ μ' μ'' : ModelModification Λ A} (o : μ'.Over μ) (o' : μ''.Over μ') : ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r ∧
    ∀ s s' s'', s'.TruncationPieceLeOver o.r s → s''.TruncationPieceLeOver o'.r s' → ∀ b z, o''.pul s s'' b z = o'.pul s' s'' b (o.pul s s' b z) := by
  obtain ⟨o'', h, hp⟩ := ((hA.mo O K hl hL ν A Empty Δ).2.1 μ' μ o).2.2.2.2.1 μ'' o'
  exact ⟨o'', h, fun s s' s'' h₁ h₂ b z => by rw [hp s s' s'' h₁ h₂ b]; rfl⟩

include hA hl hL Δ in
theorem bijective_pullback_pre {μ μ' : ModelModification Λ A} (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (b : ℤ) : Function.Bijective (o.pul s (s.pre o.r) b) :=
  ((hA.mo O K hl hL ν A Empty Δ).2.1 μ' μ o).2.2.2.2.2.1 s b

include hA hl hL Δ in
theorem refine (μ μ₁ : ModelModification Λ A) : ∃ μ' : ModelModification Λ A, Nonempty (μ'.Over μ) ∧ Nonempty (μ'.Over μ₁) := by
  obtain ⟨μ', h, h', -⟩ := ((hA.mo O K hl hL ν A Empty Δ).2.2.2.1 μ).2 μ₁
  exact ⟨μ', h, h'⟩

omit [CharZero K] [Trait O K] in
theorem to_refl (a : AbstractPiece A.Pt) : a.HasPieceMap a := by
  rintro y' y rfl
  exact ⟨id, fun h _ => ⟨h, id, id⟩⟩

include h1 hl hL in
theorem represents_preimage_of_over {μ μ' : ModelModification Λ A} (o : μ'.Over μ) {s : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a) :
    μ'.Reps (s.pre o.r) a := (h1 O K hl hL A).2.2.2.2.2.1 μ' μ o s a hs

include h1 hl hL in
theorem reps_piece_unique {μ : ModelModification Λ A} {s s' : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a) (hs' : μ.Reps s' a) : s = s' :=
  (h1 O K hl hL A).2.2.2.2.1 μ s s' a hs hs'

include h1 hl hL in
theorem repLe {μ μ' : ModelModification Λ A} (o : μ'.Over μ) {s : TruncationPiece μ.B.M} {s' : TruncationPiece μ'.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a)
    (hs' : μ'.Reps s' a) : s'.TruncationPieceLeOver o.r s :=
  (h1 O K hl hL A).2.2.2.2.2.2.1 μ' μ o s s' a a hs hs' (to_refl a)

include hA hl hL Δ in
theorem pullback_eq_of_subset_specialFibre (hP : A.HasProperBaseChange Λ) {μ μ' : ModelModification Λ A} (o o' : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (h : s'.TruncationPieceLeOver o.r s)
    (h' : s'.TruncationPieceLeOver o'.r s) (hT : s'.t.T ⊆ μ'.B.sp) (b : ℤ) : o.pul s s' b = o'.pul s s' b := by
  obtain ⟨γ, -, hk, hop⟩ := ((hA.mo O K hl hL ν A Empty Δ).2.1 μ' μ o).2.2.2.2.2.2
  obtain ⟨γ', -, hk', hop'⟩ := ((hA.mo O K hl hL ν A Empty Δ).2.1 μ' μ o').2.2.2.2.2.2
  have hsur := ((hA.md O K hl hL).2.2.1 A μ).2.1.2
  have he : γ.hk = γ'.hk := ModificationOperatorEquality.lhom_eq _ _ fun y' => by
    obtain ⟨y, hy⟩ := hsur (y'.map μ'.a μ'.ov)
    rw [hk y y' hy, hk' y y' hy]
  rw [← (hop s s').2 h b, ← (hop' s s').2 h' b]
  exact ModificationOperatorEquality.op_eq hl hL hA γ γ' (ModificationOperatorEquality.modelModification_pb hl hL hA hP μ) he ((hop s s').1.2 h) ((hop' s s').1.2 h') hT b

end EichlerShimuraIwahori.ModificationMapPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.TwistedModelPoints
open NearbyCycles NearbyCycles.IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem specMap_comp_eq₂ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMapOfRingHom₂ a ≫ specMapOfRingHom₂ b = specMapOfRingHom₂ (a.comp b) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem specMap_symm_comp_self {R : Type} [CommRing R] (e : R ≃+* R) : specMapOfRingHom₂ e.symm.toRingHom ≫ specMapOfRingHom₂ e.toRingHom = 𝟙 _ := by
  rw [specMap_comp_eq₂]
  have : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext fun x => e.symm_apply_apply x
  rw [this]; exact Spec.map_id _

theorem specMap_comp_symm_self {R : Type} [CommRing R] (e : R ≃+* R) : specMapOfRingHom₂ e.toRingHom ≫ specMapOfRingHom₂ e.symm.toRingHom = 𝟙 _ := by
  rw [specMap_comp_eq₂]
  have : e.toRingHom.comp e.symm.toRingHom = RingHom.id R := RingHom.ext fun x => e.apply_symm_apply x
  rw [this]; exact Spec.map_id _

instance spm_iso {R : Type} [CommRing R] (e : R ≃+* R) : IsIso (specMapOfRingHom₂ e.toRingHom) :=
  ⟨specMapOfRingHom₂ e.symm.toRingHom, specMap_comp_symm_self e, specMap_symm_comp_self e⟩

variable (K) in
def fractionFieldAut₂ (e : O ≃+* O) : K ≃+* K :=
  haveI := (inferInstance : Trait O K).dom
  haveI := (inferInstance : Trait O K).fr
  IsFractionRing.ringEquivOfRingEquiv e

theorem fractionFieldAut_algebraMap (e : O ≃+* O) (x : O) : fractionFieldAut₂ K e (algebraMap O K x) = algebraMap O K (e x) := by
  have := (inferInstance : Trait O K).dom
  have := (inferInstance : Trait O K).fr
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e x

theorem sq_e (e : O ≃+* O) : specMapOfRingHom₂ (algebraMap O K) ≫ specMapOfRingHom₂ e.toRingHom = specMapOfRingHom₂ (fractionFieldAut₂ K e).toRingHom ≫ specMapOfRingHom₂ (algebraMap O K) := by
  rw [specMap_comp_eq₂, specMap_comp_eq₂]
  have : (algebraMap O K).comp e.toRingHom = (fractionFieldAut₂ K e).toRingHom.comp (algebraMap O K) :=
    RingHom.ext fun x => (fractionFieldAut_algebraMap (K := K) e x).symm
  rw [this]

abbrev twistedModel (X : IntegralModel₂ O K) (e : O ≃+* O) : IntegralModel₂ O K where
  M := X.M
  f := X.f ≫ specMapOfRingHom₂ e.toRingHom
  lft := by infer_instance
  G := X.G
  g := X.g
  fG := X.fG ≫ specMapOfRingHom₂ (fractionFieldAut₂ K e).toRingHom
  sq := X.sq.paste_vert (IsPullback.of_vert_isIso ⟨sq_e e⟩)
  dense := X.dense

variable (X : IntegralModel₂ O K) (e : O ≃+* O)

def twPt (y : X.Pt) : (twistedModel X e).Pt := ⟨specMapOfRingHom₂ e.symm.toRingHom ≫ y.1, by
  show (specMapOfRingHom₂ e.symm.toRingHom ≫ y.1) ≫ X.f ≫ specMapOfRingHom₂ e.toRingHom = 𝟙 _
  rw [Category.assoc, ← Category.assoc y.1, y.2, Category.id_comp, specMap_symm_comp_self]⟩

def untwistPoint (y : (twistedModel X e).Pt) : X.Pt := ⟨specMapOfRingHom₂ e.toRingHom ≫ y.1, by
  have h : (y.1 ≫ X.f) ≫ specMapOfRingHom₂ e.toRingHom = 𝟙 _ := by rw [Category.assoc]; exact y.2
  have h2 : y.1 ≫ X.f = specMapOfRingHom₂ e.symm.toRingHom := by
    have := congrArg (· ≫ specMapOfRingHom₂ e.symm.toRingHom) h
    simpa only [Category.assoc, specMap_comp_symm_self, Category.comp_id, Category.id_comp] using this
  rw [Category.assoc, h2, specMap_comp_symm_self]⟩

theorem untwistPoint_twistPoint (y : X.Pt) : untwistPoint X e (twPt X e y) = y := Subtype.ext (by
  show specMapOfRingHom₂ e.toRingHom ≫ specMapOfRingHom₂ e.symm.toRingHom ≫ y.1 = y.1
  rw [← Category.assoc, specMap_comp_symm_self, Category.id_comp])

theorem twistPoint_untwistPoint (y : (twistedModel X e).Pt) : twPt X e (untwistPoint X e y) = y := Subtype.ext (by
  show specMapOfRingHom₂ e.symm.toRingHom ≫ specMapOfRingHom₂ e.toRingHom ≫ y.1 = y.1
  rw [← Category.assoc, specMap_symm_comp_self, Category.id_comp])

def twEqv : X.Pt ≃ (twistedModel X e).Pt := ⟨twPt X e, untwistPoint X e, untwistPoint_twistPoint X e, twistPoint_untwistPoint X e⟩

theorem res_comm (e : O ≃+* O) :
    specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ e.toRingHom = specMapOfRingHom₂ (ResidueField.mapEquiv e).toRingHom ≫ specMapOfRingHom₂ (residue O) := by
  rw [specMap_comp_eq₂, specMap_comp_eq₂]
  have : (residue O).comp e.toRingHom = (ResidueField.mapEquiv e).toRingHom.comp (residue O) :=
    RingHom.ext fun x => rfl
  rw [this]

theorem pt_pre {Y : SmallScheme₂} (u : Sp (ResidueField O) ⟶ Sp (ResidueField O)) (x : Sp (ResidueField O) ⟶ Y) :
    (u ≫ x) (closedPoint _) = x (closedPoint _) := by
  show x.base (u.base (closedPoint _)) = x.base (closedPoint _)
  congr 1
  exact Subsingleton.elim _ _

theorem red_tw (y : X.Pt) : (twPt X e y).red.pt = y.red.pt := by
  show (specMapOfRingHom₂ (residue O) ≫ specMapOfRingHom₂ e.symm.toRingHom ≫ y.1) (closedPoint _) = (specMapOfRingHom₂ (residue O) ≫ y.1) (closedPoint _)
  rw [← Category.assoc, res_comm (K := K), Category.assoc, pt_pre (K := K)]

theorem untwistPoint_reduction_pt (y : (twistedModel X e).Pt) : (untwistPoint X e y).red.pt = y.red.pt := by
  rw [← red_tw X e (untwistPoint X e y), twistPoint_untwistPoint]

theorem gen_tw (y : X.Pt) : (twPt X e y).gen = specMapOfRingHom₂ (fractionFieldAut₂ K e.symm).toRingHom ≫ y.gen := by
  have := PullbackConnectingCompatibility.g_mono X
  rw [← cancel_mono X.g]
  have h1 : (twPt X e y).gen ≫ X.g = specMapOfRingHom₂ (algebraMap O K) ≫ specMapOfRingHom₂ e.symm.toRingHom ≫ y.1 :=
    IsPullback.lift_fst _ _ _ _
  have h2 : y.gen ≫ X.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := IsPullback.lift_fst _ _ _ _
  rw [h1, Category.assoc, h2, ← Category.assoc, ← Category.assoc, sq_e]

end EichlerShimuraIwahori.TwistedModelPoints
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.TwistedModificationMap₂
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A)

theorem isIso_twist_genericFibre (hmd : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) : IsIso θ.τG := by
  have h := ((hmd O K hl hL).2.2.2.1 (twistedModel A θ.σ) A θ.τ θ.τG θ.w).2 θ.ov
  exact h.1.isIso_snd_of_isIso

theorem inv_twist_comp_structureMap : inv θ.τ ≫ A.f = A.f ≫ specMapOfRingHom₂ θ.σ.symm.toRingHom := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, θ.ov, Category.assoc, specMap_comp_symm_self, Category.comp_id]

theorem preimage_twist_specialFibre (hmd : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) : θ.τ.base ⁻¹' A.sp = A.sp :=
  ((hmd O K hl hL).2.2.2.1 (twistedModel A θ.σ) A θ.τ θ.τG θ.w).2 θ.ov |>.2

variable (hG : IsIso θ.τG)

theorem inv_w : inv θ.τG ≫ A.g = A.g ≫ inv θ.τ := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, θ.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (Λ) in
abbrev twistedModification (μ : ModelModification Λ A) : ModelModification Λ A where
  B := twistedModel μ.B θ.σ.symm
  a := μ.a ≫ inv θ.τ
  ov := by
    show (μ.a ≫ inv θ.τ) ≫ A.f = μ.B.f ≫ specMapOfRingHom₂ θ.σ.symm.toRingHom
    rw [Category.assoc, inv_twist_comp_structureMap, ← Category.assoc, μ.ov]
  pr := by infer_instance
  pbc := UniversalPushforwardBaseChange.comp μ.pbc (universalPushforwardBaseChange_integral _)
  d := μ.d ≫ inv θ.τG
  w := by
    show (μ.d ≫ inv θ.τG) ≫ A.g = μ.B.g ≫ μ.a ≫ inv θ.τ
    rw [Category.assoc, inv_w θ hG, ← Category.assoc, μ.w, Category.assoc]
  iso := by infer_instance

theorem pt_map (μ : ModelModification Λ A) (y : μ.B.Pt) :
    θ.pt ((twPt μ.B θ.σ.symm y).map (twistedModification Λ θ hG μ).a (twistedModification Λ θ hG μ).ov) = y.map μ.a μ.ov := by
  rcases y with ⟨y1, hy⟩
  apply Subtype.ext
  show specMapOfRingHom₂ θ.σ.symm.toRingHom ≫ (specMapOfRingHom₂ θ.σ.symm.symm.toRingHom ≫ y1) ≫ (μ.a ≫ inv θ.τ) ≫ θ.τ = y1 ≫ μ.a
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, specMap_comp_symm_self, Category.id_comp]

theorem rep_iff (μ : ModelModification Λ A) (T : Set μ.B.M) (S : Set A.Pt) (hS : ∀ y, θ.pt y ∈ S ↔ y ∈ S) :
    (twistedModification Λ θ hG μ).Rep T S ↔ μ.Rep T S := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h y => ?_, fun h y => ?_⟩)
  · have := h (twPt μ.B θ.σ.symm y)
    erw [red_tw, ← hS, pt_map] at this
    exact this
  · obtain ⟨y0, rfl⟩ : ∃ y0, twPt μ.B θ.σ.symm y0 = y := ⟨_, twistPoint_untwistPoint _ _ y⟩
    have := h y0
    erw [red_tw]
    refine this.trans ?_
    rw [← pt_map θ hG μ y0]
    exact hS _

theorem reps_iff (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (ha : θ.Inv a) :
    (twistedModification Λ θ hG μ).Reps s a ↔ μ.Reps s a :=
  and_congr (rep_iff θ hG μ _ _ fun y => (ha y).1) (and_congr (rep_iff θ hG μ _ _ fun y => (ha y).2.1)
    (and_congr (rep_iff θ hG μ _ _ fun y => (ha y).2.2.1) (rep_iff θ hG μ _ _ fun y => (ha y).2.2.2)))

omit [CharZero K] in
theorem graph_cl {X Y : IntegralModel₂ O K} (r : X.M ⟶ Y.M) (h : r ≫ Y.f = X.f) :
    IsClosedImmersion (pullback.lift (𝟙 X.M) r ((Category.id_comp X.f).trans h.symm)) := by
  have e : pullback.lift (𝟙 X.M) r ((Category.id_comp X.f).trans h.symm) ≫ pullback.fst X.f Y.f = 𝟙 X.M :=
    pullback.lift_fst _ _ _
  have : IsClosedImmersion (pullback.lift (𝟙 X.M) r ((Category.id_comp X.f).trans h.symm) ≫
      pullback.fst X.f Y.f) := by rw [e]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst X.f Y.f)

theorem comp_twistedModification_eq (μ' μ : ModelModification Λ A) (r : μ'.B.M ⟶ μ.B.M) (h : r ≫ μ.a = μ'.a ≫ θ.τ) : r ≫ (twistedModification Λ θ hG μ).a = μ'.a := by
  show r ≫ μ.a ≫ inv θ.τ = μ'.a
  rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (Λ) in
def overTwistedModification (μ' μ : ModelModification Λ A) (hP : μ'.B.HasProperBaseChange Λ) (r : μ'.B.M ⟶ μ.B.M) (d : μ'.B.G ⟶ μ.B.G) (hw : d ≫ μ.B.g = μ'.B.g ≫ r)
    (h : r ≫ μ.a = μ'.a ≫ θ.τ) : μ'.Over (twistedModification Λ θ hG μ) where
  r := r
  w := comp_twistedModification_eq θ hG μ' μ r h
  pbc := by
    have hw' := comp_twistedModification_eq θ hG μ' μ r h
    have hf : r ≫ (twistedModification Λ θ hG μ).B.f = μ'.B.f := by
      have e := (twistedModification Λ θ hG μ).ov
      calc r ≫ (twistedModification Λ θ hG μ).B.f = r ≫ (twistedModification Λ θ hG μ).a ≫ A.f := by rw [e]
        _ = μ'.B.f := by rw [← Category.assoc, hw', μ'.ov]
    have : IsProper (r ≫ (twistedModification Λ θ hG μ).a) := by rw [hw']; infer_instance
    have : IsProper r := IsProper.of_comp r (twistedModification Λ θ hG μ).a
    exact hP (twistedModification Λ θ hG μ).B.f (𝟙 _) r ((Category.id_comp _).trans hf.symm)
      (graph_cl (Y := (twistedModification Λ θ hG μ).B) r hf) this
  d := d
  wd := hw

end EichlerShimuraIwahori.TwistedModificationMap₂
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.UntwistedCorrespondence
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {X : IntegralModel₂ O K} {u : O ≃+* O}

theorem comp_structureMap_eq_twistedModel_symm {C : IntegralModel₂ O K} (c : C.M ⟶ X.M) (h : c ≫ (twistedModel X u).f = C.f) : c ≫ X.f = (twistedModel C u.symm).f := by
  show c ≫ X.f = C.f ≫ specMapOfRingHom₂ u.symm.toRingHom
  rw [← h]
  show c ≫ X.f = (c ≫ X.f ≫ specMapOfRingHom₂ u.toRingHom) ≫ specMapOfRingHom₂ u.symm.toRingHom
  rw [Category.assoc, Category.assoc, specMap_comp_symm_self, Category.comp_id]

theorem pmap_mono {P Q : SmallScheme₂} {S : SmallScheme₂} (f : P ⟶ S) (g : Q ⟶ S) (v : S ⟶ S) [IsIso v] :
    Mono (pullback.map f g (f ≫ v) (g ≫ v) (𝟙 _) (𝟙 _) v (by simp) (by simp)) := by
  constructor
  intro Z a b h
  apply pullback.hom_ext
  · have := congrArg (· ≫ pullback.fst (f ≫ v) (g ≫ v)) h
    simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id] at this
    exact this
  · have := congrArg (· ≫ pullback.snd (f ≫ v) (g ≫ v)) h
    simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id] at this
    exact this

theorem cl_back (G : WeightedCorrespondence (twistedModel X u) (twistedModel X u)) (h : G.c₁ ≫ X.f = G.c₂ ≫ X.f) :
    IsClosedImmersion (pullback.lift G.c₁ G.c₂ h) := by
  have hm := pmap_mono X.f X.f (specMapOfRingHom₂ u.toRingHom)
  have e : pullback.lift G.c₁ G.c₂ h ≫
      pullback.map X.f X.f (X.f ≫ specMapOfRingHom₂ u.toRingHom) (X.f ≫ specMapOfRingHom₂ u.toRingHom) (𝟙 _) (𝟙 _) (specMapOfRingHom₂ u.toRingHom)
        (by simp) (by simp) = pullback.lift (f := (twistedModel X u).f) (g := (twistedModel X u).f) G.c₁ G.c₂ (G.o₁.trans G.o₂.symm) := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
  generalize pullback.map X.f X.f (X.f ≫ specMapOfRingHom₂ u.toRingHom) (X.f ≫ specMapOfRingHom₂ u.toRingHom) (𝟙 _) (𝟙 _) (specMapOfRingHom₂ u.toRingHom)
    (by simp) (by simp) = m at hm e
  have : IsClosedImmersion (pullback.lift G.c₁ G.c₂ h ≫ m) := by rw [e]; exact G.cl
  exact IsClosedImmersion.of_comp _ m

def untwistCorrespondence (G : WeightedCorrespondence (twistedModel X u) (twistedModel X u)) : WeightedCorrespondence X X where
  C := twistedModel G.C u.symm
  c₁ := G.c₁
  c₂ := G.c₂
  o₁ := comp_structureMap_eq_twistedModel_symm (X := X) (u := u) (C := G.C) G.c₁ G.o₁
  o₂ := comp_structureMap_eq_twistedModel_symm (X := X) (u := u) (C := G.C) G.c₂ G.o₂
  cl := cl_back G _
  pr₁ := G.pr₁
  pr₂ := G.pr₂
  d₁ := G.d₁
  d₂ := G.d₂
  w₁ := G.w₁
  w₂ := G.w₂
  E := G.E
  e := G.e
  sur := G.sur
  fin₁ := G.fin₁
  et₁ := G.et₁
  fin₂ := G.fin₂
  et₂ := G.et₂
  w := G.w

end EichlerShimuraIwahori.UntwistedCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.UntwistedCorrespondenceOperator
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.UntwistedCorrespondence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem untwistCorrespondence_op {X : IntegralModel₂ O K} {u : O ≃+* O} (Λ : Type) [CommRing Λ] (G : WeightedCorrespondence (twistedModel X u) (twistedModel X u)) (s : TruncationPiece X.M) (b : ℤ) :
    (untwistCorrespondence G).op Λ s s b = G.op Λ s s b := rfl

end EichlerShimuraIwahori.UntwistedCorrespondenceOperator
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.UntwistedCorrespondencePoints
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.UntwistedCorrespondence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {X : IntegralModel₂ O K} {u : O ≃+* O} (G : WeightedCorrespondence (twistedModel X u) (twistedModel X u))

def untwistedCorrespondencePoint (z : G.C.Pt) : (untwistCorrespondence G).C.Pt := twPt G.C u.symm z
def twistedCorrespondencePoint (z : (untwistCorrespondence G).C.Pt) : G.C.Pt := untwistPoint G.C u.symm z
theorem untwistedPoint_twistedPoint (z : (untwistCorrespondence G).C.Pt) : untwistedCorrespondencePoint G (twistedCorrespondencePoint G z) = z := twistPoint_untwistPoint _ _ z
theorem twistedPoint_untwistedPoint (z : G.C.Pt) : twistedCorrespondencePoint G (untwistedCorrespondencePoint G z) = z := untwistPoint_twistPoint _ _ z

theorem map_un₁ (z : (untwistCorrespondence G).C.Pt) :
    (twistedCorrespondencePoint G z).map G.c₁ G.o₁ = twPt X u (z.map (untwistCorrespondence G).c₁ (untwistCorrespondence G).o₁) := by
  rcases z with ⟨z1, hz⟩
  apply Subtype.ext
  show (specMapOfRingHom₂ u.symm.toRingHom ≫ z1) ≫ G.c₁ = specMapOfRingHom₂ u.symm.toRingHom ≫ z1 ≫ G.c₁
  exact Category.assoc _ _ _

theorem map_un₂ (z : (untwistCorrespondence G).C.Pt) :
    (twistedCorrespondencePoint G z).map G.c₂ G.o₂ = twPt X u (z.map (untwistCorrespondence G).c₂ (untwistCorrespondence G).o₂) := by
  rcases z with ⟨z1, hz⟩
  apply Subtype.ext
  show (specMapOfRingHom₂ u.symm.toRingHom ≫ z1) ≫ G.c₂ = specMapOfRingHom₂ u.symm.toRingHom ≫ z1 ≫ G.c₂
  exact Category.assoc _ _ _

theorem comp_apply_closedPoint {Y : SmallScheme₂} (v : Sp K ⟶ Sp K) (x : Sp K ⟶ Y) : (v ≫ x) (closedPoint K) = x (closedPoint K) := by
  show x.base (v.base (closedPoint _)) = x.base (closedPoint _)
  congr 1
  exact Subsingleton.elim _ _

def fibreEquivOfAut {E Z : SmallScheme₂} (e : E ⟶ Z) (g₀ : Sp K ⟶ Z) (κ : K ≃+* K) :
    {x : Sp K ⟶ E // x ≫ e = specMapOfRingHom₂ κ.toRingHom ≫ g₀} ≃ {x : Sp K ⟶ E // x ≫ e = g₀} where
  toFun x := ⟨specMapOfRingHom₂ κ.symm.toRingHom ≫ x.1, by rw [Category.assoc, x.2, ← Category.assoc, specMap_symm_comp_self, Category.id_comp]⟩
  invFun x := ⟨specMapOfRingHom₂ κ.toRingHom ≫ x.1, by rw [Category.assoc, x.2]⟩
  left_inv x := Subtype.ext (by simp only; rw [← Category.assoc, specMap_comp_symm_self, Category.id_comp])
  right_inv x := Subtype.ext (by simp only; rw [← Category.assoc, specMap_symm_comp_self, Category.id_comp])

theorem untwistCorrespondence_weight (z : G.C.Pt) : (untwistCorrespondence G).wt (untwistedCorrespondencePoint G z) = G.wt z := by
  have hg : (twPt G.C u.symm z).gen = specMapOfRingHom₂ (fractionFieldAut₂ K u.symm.symm).toRingHom ≫ z.gen := gen_tw G.C u.symm z
  show (∑ᶠ x : {x : Sp K ⟶ G.E // x ≫ G.e = (twPt G.C u.symm z).gen}, G.w (x.1 (closedPoint K))) =
    ∑ᶠ x : {x : Sp K ⟶ G.E // x ≫ G.e = z.gen}, G.w (x.1 (closedPoint K))
  rw [hg, ← finsum_comp_equiv (fibreEquivOfAut G.e z.gen (fractionFieldAut₂ K u.symm.symm)).symm]
  refine finsum_congr fun x => ?_
  show G.w ((specMapOfRingHom₂ (fractionFieldAut₂ K u.symm.symm).toRingHom ≫ x.1) (closedPoint K)) = G.w (x.1 (closedPoint K))
  rw [comp_apply_closedPoint]

def untwistCorrespondenceFibreEquiv (y : X.Pt) : {z : (untwistCorrespondence G).C.Pt // z.map (untwistCorrespondence G).c₂ (untwistCorrespondence G).o₂ = y} ≃
    {z : G.C.Pt // z.map G.c₂ G.o₂ = twPt X u y} where
  toFun z := ⟨twistedCorrespondencePoint G z.1, by rw [map_un₂, z.2]⟩
  invFun z := ⟨untwistedCorrespondencePoint G z.1, by
    apply (twEqv X u).injective
    show twPt X u _ = twPt X u y
    rw [← map_un₂, twistedPoint_untwistedPoint, z.2]⟩
  left_inv z := Subtype.ext (untwistedPoint_twistedPoint _ _)
  right_inv z := Subtype.ext (twistedPoint_untwistedPoint _ _)

theorem mapDomain_hk_untwistCorrespondence (y : X.Pt) :
    ((untwistCorrespondence G).hk (Finsupp.single y 1)).mapDomain (twPt X u) = G.hk (Finsupp.single (twPt X u y) 1) := by
  have hinj : Function.Injective (twPt X u) := (twEqv X u).injective
  simp only [WeightedCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
  have key : ∀ v : X.Pt →₀ ℤ, v.mapDomain (twPt X u) = Finsupp.mapDomain.addMonoidHom (twPt X u) v := fun _ => rfl
  rw [key, AddMonoidHom.map_finsum_of_injective _ (Finsupp.mapDomain_injective hinj)]
  conv_rhs => rw [← finsum_comp_equiv (untwistCorrespondenceFibreEquiv G y)]
  refine finsum_congr fun z => ?_
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  show Finsupp.single (twPt X u (z.1.map (untwistCorrespondence G).c₁ (untwistCorrespondence G).o₁)) ((untwistCorrespondence G).wt z.1) =
    Finsupp.single ((twistedCorrespondencePoint G z.1).map G.c₁ G.o₁) (G.wt (twistedCorrespondencePoint G z.1))
  rw [map_un₁, ← untwistCorrespondence_weight G (twistedCorrespondencePoint G z.1), untwistedPoint_twistedPoint]

end EichlerShimuraIwahori.UntwistedCorrespondencePoints
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.TwistedHeckeAction
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.UntwistedCorrespondence EichlerShimuraIwahori.UntwistedCorrespondencePoints
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG)

theorem phiMap_comp_untwistCorrespondence_hecke {I : Type} {U : I → ModelCorrespondence A A} (hE : θ.Eqv U) (μ : ModelModification Λ A) (g : I)
    (G : WeightedCorrespondence (twistedModification Λ θ hG μ).B (twistedModification Λ θ hG μ).B) (hGl : IsLift (U g) (twistedModification Λ θ hG μ) (twistedModification Λ θ hG μ) G) :
    ModificationOperatorEquality.phiMap μ ∘ₗ (untwistCorrespondence G).hk = (U g).hk ∘ₗ ModificationOperatorEquality.phiMap μ := by
  refine ModificationOperatorEquality.lhom_eq _ _ fun y => ?_
  simp only [LinearMap.comp_apply, ModificationOperatorEquality.phiMap_single]
  have hf : (fun p : μ.B.Pt => p.map μ.a μ.ov) =
      θ.pt ∘ (fun p => p.map (twistedModification Λ θ hG μ).a (twistedModification Λ θ hG μ).ov) ∘ twPt μ.B θ.σ.symm :=
    funext fun p => (pt_map θ hG μ p).symm
  rw [ModificationOperatorEquality.phiMap, Finsupp.lmapDomain_apply, hf, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, mapDomain_hk_untwistCorrespondence G y,
    hGl.2.1 (twPt μ.B θ.σ.symm y), ← hE g, pt_map]

theorem admissible_untwistCorrespondence (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {I : Type} {U : I → ModelCorrespondence A A} (μ : ModelModification Λ A)
    (g : I) (G : WeightedCorrespondence (twistedModification Λ θ hG μ).B (twistedModification Λ θ hG μ).B) (hGl : IsLift (U g) (twistedModification Λ θ hG μ) (twistedModification Λ θ hG μ) G)
    (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (hs : μ.Reps s a) (hst : a.IsStablePiece U) (ha : θ.Inv a) : (untwistCorrespondence G).Adm s s := by
  refine (h1 O K hl hL A).2.2.2.2.2.2.2.2.1 A μ μ (untwistCorrespondence G) s s a a hs hs
    (fun p' p => ∃ q' q, θ.pt q' = p' ∧ θ.pt q = p ∧ (U g).Rel q' q) ?_ ?_
  · rintro y' y ⟨z, h₁, h₂⟩
    refine ⟨(twPt μ.B θ.σ.symm y').map (twistedModification Λ θ hG μ).a (twistedModification Λ θ hG μ).ov,
      (twPt μ.B θ.σ.symm y).map (twistedModification Λ θ hG μ).a (twistedModification Λ θ hG μ).ov, pt_map θ hG μ y', pt_map θ hG μ y,
      (hGl.1 _ _).1 ⟨twistedCorrespondencePoint G z, ?_, ?_⟩⟩
    · rw [map_un₁, h₁]
    · rw [map_un₂, h₂]
  · rintro p' p ⟨q', q, rfl, rfl, hr⟩
    have := hst g q' q hr
    rw [(ha q).1, (ha q').1, (ha q).2.1, (ha q).2.2.1, (ha q).2.2.2, (ha q').2.1, (ha q').2.2.1, (ha q').2.2.2]
    exact this

theorem act_tw (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {I : Type} {U : I → ModelCorrespondence A A}
    (hF : Fam Λ U) (hE : θ.Eqv U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a)
    (hst : a.IsStablePiece U) (ha : θ.Inv a) (ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)) (hρ : IsAct U μ s b ρ) :
    IsAct U (twistedModification Λ θ hG μ) s b ρ := by
  intro g G hGl
  obtain ⟨G₁, hG₁⟩ := HeckeOperatorLift.lift_ex hl hL hA (U g) μ μ
  have hk : G₁.hk = (untwistCorrespondence G).hk := LinearMap.ext fun x => ModificationOperatorEquality.phiMap_inj hl hL hA μ
    (LinearMap.congr_fun ((ModificationOperatorEquality.hecke_comm_of_isLift hG₁).trans (phiMap_comp_untwistCorrespondence_hecke θ hG hE μ g G hGl).symm) x)
  have hadm₁ : G₁.Adm s s := (h1 O K hl hL A).2.2.2.2.2.2.2.2.1 A μ μ G₁ s s a a hs hs (U g).Rel
    (fun y' y r => (hG₁.1 y' y).1 r) (hst g)
  exact (hρ g G₁ hG₁).trans ((ModificationOperatorEquality.op_eq hl hL hA G₁ (untwistCorrespondence G) (ModificationOperatorEquality.modelModification_pb hl hL hA hF.pb μ) hk hadm₁
    (admissible_untwistCorrespondence θ hG h1 hl hL μ g G hGl s a hs hst ha) hs.2.2.1.2.1 b).trans (UntwistedCorrespondenceOperator.untwistCorrespondence_op Λ G s b))

end EichlerShimuraIwahori.TwistedHeckeAction
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ModificationTwistCharacterisation
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

omit [CharZero K] [Trait O K] in
theorem le_pre {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} (h : s'.TruncationPieceLeOver g s) : s'.TruncationPieceLeOver (𝟙 _) (s.pre g) :=
  fun y => ⟨fun hy => (h y).1 hy, fun hy hF => (h y).2 hy hF⟩

variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG) (hP : A.HasProperBaseChange Λ)

theorem over_twistedModification_comp {μ μ₁ : ModelModification Λ A} (o₂ : μ₁.Over (twistedModification Λ θ hG μ)) : o₂.r ≫ μ.a = μ₁.a ≫ θ.τ := by
  have h : o₂.r ≫ μ.a ≫ inv θ.τ = μ₁.a := o₂.w
  rw [← h, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

include h1 hl hL in
theorem th_char (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a) (ha : θ.Inv a)
    (T : Module.End Λ (HS Λ μ.B s b)) (hT : θ.IsTh μ s b T) (μ₁ : ModelModification Λ A) (o₁ : μ₁.Over μ)
    (o₂ : μ₁.Over (twistedModification Λ θ hG μ)) (z : HS Λ μ.B s b) :
    o₁.pul s (s.pre o₁.r) b (T z) = o₂.pul s (s.pre o₁.r) b z :=
  hT μ₁ o₁ o₂.r o₂.d o₂.wd (over_twistedModification_comp θ hG o₂) (s.pre o₁.r) (repLe h1 hl hL o₁ hs (represents_preimage_of_over h1 hl hL o₁ hs))
    (repLe h1 hl hL o₂ ((reps_iff θ hG μ s a ha).2 hs) (represents_preimage_of_over h1 hl hL o₁ hs)) z

end EichlerShimuraIwahori.ModificationTwistCharacterisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ModificationTwistAction
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback EichlerShimuraIwahori.ModificationTwistCharacterisation
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG) (hP : A.HasProperBaseChange Λ)

include hA h1 hl hL Δ hP in
theorem th_of (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a) (ha : θ.Inv a)
    (μ₁ : ModelModification Λ A) (o₁ : μ₁.Over μ) (o₂ : μ₁.Over (twistedModification Λ θ hG μ)) (T : Module.End Λ (HS Λ μ.B s b))
    (hT : ∀ z, o₁.pul s (s.pre o₁.r) b (T z) = o₂.pul s (s.pre o₁.r) b z) : θ.IsTh μ s b T := by
  intro μ'' o r d w hr s' h₁ h₂ z
  have hsT : (twistedModification Λ θ hG μ).Reps s a := (reps_iff θ hG μ s a ha).2 hs
  let orr := overTwistedModification Λ θ hG μ'' μ (ModificationOperatorEquality.modelModification_pb hl hL hA hP μ'') r d w hr
  have hs₀ : μ''.Reps (s.pre o.r) a := represents_preimage_of_over h1 hl hL o hs
  have e₀ : s.pre r = s.pre o.r := reps_piece_unique h1 hl hL (represents_preimage_of_over h1 hl hL orr hsT) hs₀
  have hs₁ : μ₁.Reps (s.pre o₁.r) a := represents_preimage_of_over h1 hl hL o₁ hs
  have s1 : o.pul s s' b (T z) = dgo Λ μ''.B (s.pre o.r) s' b (o.pul s (s.pre o.r) b (T z)) :=
    LinearMap.congr_fun (PieceAnnihilationDescent.pullback_dgo Λ l hA.mo hl hL Δ μ'' μ o s (s.pre o.r) s'
      (repLe h1 hl hL o hs hs₀) (le_pre h₁) b) (T z)
  have h₂' : s'.TruncationPieceLeOver (𝟙 _) (s.pre o.r) := by rw [← e₀]; exact le_pre h₂
  have s2 : orr.pul s s' b z = dgo Λ μ''.B (s.pre o.r) s' b (orr.pul s (s.pre o.r) b z) :=
    LinearMap.congr_fun (PieceAnnihilationDescent.pullback_dgo Λ l hA.mo hl hL Δ μ'' (twistedModification Λ θ hG μ) orr s (s.pre o.r) s'
      (repLe h1 hl hL orr hsT hs₀) h₂' b) z
  have e2 : (TruncationPiece.lo s' s (psi Λ r d w)).act z b = orr.pul s s' b z := rfl
  rw [s1, e2, s2]
  obtain ⟨μ₃, ⟨p⟩, ⟨q⟩⟩ := refine hA hl hL Δ μ'' μ₁
  have hs₃ : μ₃.Reps ((s.pre o.r).pre p.r) a := represents_preimage_of_over h1 hl hL p hs₀
  have hT3 := hs₃.2.2.1.2.1
  obtain ⟨A1, -, hA1⟩ := exists_comp_over hA hl hL Δ o p
  obtain ⟨A2, -, hA2⟩ := exists_comp_over hA hl hL Δ o₁ q
  obtain ⟨B1, -, hB1⟩ := exists_comp_over hA hl hL Δ orr p
  obtain ⟨B2, -, hB2⟩ := exists_comp_over hA hl hL Δ o₂ q
  suffices key : o.pul s (s.pre o.r) b (T z) = orr.pul s (s.pre o.r) b z by rw [key]
  apply (bijective_pullback_pre hA hl hL Δ p (s.pre o.r) b).1
  rw [← hA1 s _ _ (repLe h1 hl hL o hs hs₀) (repLe h1 hl hL p hs₀ hs₃) b (T z),
    pullback_eq_of_subset_specialFibre hA hl hL Δ hP A1 A2 s _ (repLe h1 hl hL A1 hs hs₃) (repLe h1 hl hL A2 hs hs₃) hT3 b,
    hA2 s (s.pre o₁.r) _ (repLe h1 hl hL o₁ hs hs₁) (repLe h1 hl hL q hs₁ hs₃) b (T z), hT z,
    ← hB2 s (s.pre o₁.r) _ (repLe h1 hl hL o₂ hsT hs₁) (repLe h1 hl hL q hs₁ hs₃) b z,
    pullback_eq_of_subset_specialFibre hA hl hL Δ hP B2 B1 s _ (repLe h1 hl hL B2 hsT hs₃) (repLe h1 hl hL B1 hsT hs₃) hT3 b,
    hB1 s _ _ (repLe h1 hl hL orr hsT hs₀) (repLe h1 hl hL p hs₀ hs₃) b z]

end EichlerShimuraIwahori.ModificationTwistAction
end
end
