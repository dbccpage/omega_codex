import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NearlyRegularModule
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NarrowObjectRegular

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive Real poly

section
variable {P H : Type*} [Category* P] [Preadditive P] [Category* H] [Abelian H] {F G : P ⥤ H} (d : F ⟶ G) {X Y Z : H}

structure IsCoker (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  epi : Epi g
  desc {W : H} (h : Y ⟶ W) : f ≫ h = 0 → ∃ k, g ≫ k = h

theorem isCoker_iff {f : X ⟶ Y} {g : Y ⟶ Z} : IsCoker f g ↔ Epi g ∧ ∃ z, (ShortComplex.mk f g z).Exact :=
  ⟨fun h => ⟨h.2, h.1, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ((h.3 _ (cokernel.condition f)).elim fun _ e => by simp [← e])⟩,
    fun ⟨e, z, h⟩ => ⟨z, e, fun k w => h.desc' k w⟩⟩

theorem IsCoker.map {C : Type*} [Category* C] [Abelian C] {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsCoker f g) (F : H ⥤ C) [F.Additive] [F.PreservesHomology] :
    IsCoker (F.map f) (F.map g) :=
  have ⟨_, _, e⟩ := isCoker_iff.1 h; have := F.preservesFiniteColimits_of_preservesHomology; isCoker_iff.2 ⟨inferInstance, _, e.map F⟩

theorem IsCoker.biprod {X' Y' Z' : H} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h : IsCoker f g) (k : IsCoker f' g') :
    IsCoker (biprod.map f f') (biprod.map g g') := by
  refine have := h.2; have := k.2; ⟨by ext <;> simp [h.1, k.1], inferInstance, fun u e => ?_⟩
  obtain ⟨a, p⟩ := h.3 (biprod.inl ≫ u) (by simpa using biprod.inl ≫= e)
  obtain ⟨b, q⟩ := k.3 (biprod.inr ≫ u) (by simpa using biprod.inr ≫= e)
  exact ⟨biprod.desc a b, by ext <;> simpa⟩

variable (F G) in
@[reducible] def pairs : P ⥤ H where
  obj X := F.obj X ⊞ G.obj X
  map u := biprod.map (F.map u) (G.map u)

instance [F.Additive] [G.Additive] : (pairs F G).Additive where

@[reducible] def cokernels : P ⥤ H where
  obj X := cokernel (d.app X)
  map u := cokernel.map _ _ (F.map u) (G.map u) (d.naturality u).symm

instance [G.Additive] : (cokernels d).Additive where

theorem isCoker_cokernels {X Y Z : P} {u : X ⟶ Y} {v : Y ⟶ Z} (h : IsCoker (G.map u) (G.map v)) (_ : Epi (F.map v)) :
    IsCoker ((cokernels d).map u) ((cokernels d).map v) := by
  refine have := h.2; ⟨by ext; simp [reassoc_of% h.1], epi_of_epi_fac (cokernel.π_desc ..), fun f e => ?_⟩
  obtain ⟨k, w⟩ := h.3 (cokernel.π _ ≫ f) (by simpa using cokernel.π _ ≫= e)
  exact ⟨cokernel.desc _ k (zero_of_epi_comp (F.map v) (by simp [w])), by ext; simpa⟩

variable [SemiLength H]

theorem isoError_cokernels {X Y : P} (u : X ⟶ Y) : isoError ((cokernels d).map u) ≤ isoError (F.map u) + 3 * isoError (G.map u) := by
  have a := rank_sylvester (F.map u) (d.app Y)
  have b := rank_sylvester (G.map u) (cokernel.π (d.app Y))
  have c : rank ((cokernels d).map u) = rank (G.map u ≫ cokernel.π (d.app Y)) := by rw [← rank_epi_comp (cokernel.π _), cokernel.π_desc]
  grw [d.naturality, rank_comp_le_left] at a
  rw [rank_of_epi (cokernel.π _), len_cokernel] at b
  simp only [isoError_eq, c, len_cokernel]
  linarith [rank_le_src (F.map u), rank_le_src (G.map u), rank_le_tgt (G.map u)]

theorem len_pushout (f : X ⟶ Y) (g : X ⟶ Z) : len (cokernel (biprod.lift f g)) = len (cokernel (kernel.ι g ≫ f)) + len (cokernel g) := by
  have := rank_comp_eq (biprod.lift f g) biprod.snd
  rw [biprod.lift_snd, show kernel.ι g ≫ biprod.lift f g = (kernel.ι g ≫ f) ≫ biprod.inl by ext <;> simp, rank_comp_mono] at this
  simp only [len_cokernel, len_biprod]; linarith

end

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {r : ℕ} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {δ M : ℝ}

namespace Sector.Line

variable {S : Sector D r} (L : S.Line C M)

abbrev _root_.SteinbergForms.Lifting.Sector.Middle (S : Sector D r) := S.σ.Heart (-(π / 2))

theorem _root_.SteinbergForms.Lifting.Sector.len_middle (X : S.Middle) : len X = (S.σ.Z X.obj).re := by simp [heart_len, Stability.proj]

@[reducible] def here : C ⥤ S.Middle where
  obj W := ⟨L.O.obj W, (L.between W).mono⟩
  map f := ObjectProperty.homMk (L.O.map f)

@[reducible] def before : C ⥤ S.Middle where
  obj W := ⟨S.τ.objPreimage (L.O.obj W),
    S.σ.above_iff.2 fun _ b => (Perp.map_iff S.τ).1 ((S.turns.below b).perp ((L.between W).1.of_iso (S.τ.objObjPreimageIso _).symm)),
    S.σ.below_iff.2 fun _ b => (Perp.map_iff S.τ).1 (((L.between W).2.of_iso (S.τ.objObjPreimageIso _).symm).perp (S.turns.above b))⟩
  map f := ObjectProperty.homMk (S.τ.preimage ((S.τ.objObjPreimageIso _).hom ≫ L.O.map f ≫ (S.τ.objObjPreimageIso _).inv))
  map_comp _ _ := ObjectProperty.hom_ext _ (S.τ.map_injective (by simp))

instance : L.here.Additive := ⟨ObjectProperty.hom_ext _ L.O.map_add⟩
instance : L.before.Additive := ⟨ObjectProperty.hom_ext _ (S.τ.map_injective (.trans (by simp) S.τ.map_add.symm))⟩

theorem exact_here : PreservesFiniteLimits L.here ∧ PreservesFiniteColimits L.here :=
  (L.here.exact_tfae.out 1 4).1 fun _ h => Heart.shortExact_iff.2 (L.exact h)

theorem exact_before : PreservesFiniteLimits L.before ∧ PreservesFiniteColimits L.before :=
  (L.before.exact_tfae.out 1 4).1 fun _ h => Heart.shortExact_iff.2 <| (isTri_map_iff S.τ).1 <|
    (L.exact h).of_iso (S.τ.objObjPreimageIso _).symm (S.τ.objObjPreimageIso _).symm (S.τ.objObjPreimageIso _).symm

instance : PreservesFiniteLimits L.here := L.exact_here.1
instance : PreservesFiniteColimits L.here := L.exact_here.2
instance : PreservesFiniteLimits L.before := L.exact_before.1
instance : PreservesFiniteColimits L.before := L.exact_before.2

theorem len_here (W) : len (L.here.obj W) ≤ M * len W := (abs_proj_le_mass ..).2.trans (L.mass_le W)

theorem len_before (W) : len (L.before.obj W) ≤ M * M * len W := (abs_proj_le_mass ..).2.trans <| by
  have := L.pos; grw [L.untwist, S.σ.mass_iso (S.τ.objObjPreimageIso _), L.mass_le, mul_assoc]

def step (W : C) : L.before.obj (⨁ fun _ : Fin r => W) ⟶ L.here.obj W := ObjectProperty.homMk (S.τ.preimage ((S.τ.objObjPreimageIso _).hom ≫ L.times W))

@[reducible] def sources : (poly r).Mod C ⥤ S.Middle where
  obj P := L.before.obj (⨁ fun _ : Fin r => P.obj 0)
  map u := L.before.map (biproduct.map fun _ => u.app 0)
  map_id := (Degrees.Mod.eval _ C 0 ⋙ copies C (Fin r) ⋙ L.before).map_id
  map_comp := (Degrees.Mod.eval _ C 0 ⋙ copies C (Fin r) ⋙ L.before).map_comp

abbrev targets : (poly r).Mod C ⥤ S.Middle := pairs (Degrees.Mod.eval _ C 0 ⋙ L.here) (Degrees.Mod.eval _ C 1 ⋙ L.before)

@[reducible] def presentation : L.sources ⟶ L.targets where
  app P := biprod.lift (L.step _) (L.before.map (biproduct.desc (net P 0)))
  naturality P Q u := by
    apply biprod.hom_ext <;> simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc, biprod.lift_snd, biprod.map_snd,
      biprod.lift_snd_assoc]
    · refine ObjectProperty.hom_ext _ (S.τ.map_injective ?_)
      suffices L.O.map (biproduct.map fun _ => u.app 0) ≫ L.times _ = L.times _ ≫ S.τ.map (L.O.map (u.app 0)) by simpa [step]
      exact hom_ext.2 fun i => by rw [← L.O.map_comp_assoc, biproduct.ι_map]; simp [← S.comp_x]
    · exact (L.before.map_comp ..).symm.trans ((L.before.congr_map (by ext i; simp [u.comm (mem_X 0 i)])).trans (L.before.map_comp ..))

abbrev present : (poly r).Mod C ⥤ S.Middle := cokernels L.presentation

variable {P Q N : (poly r).Mod C}

theorem isCoker_present {u : P ⟶ Q} {v : Q ⟶ N} (h : ∀ a, IsCoker (u.app a) (v.app a)) : IsCoker (L.present.map u) (L.present.map v) :=
  isCoker_cokernels _ (((h 0).map L.here).biprod ((h 1).map L.before)) (have := (h 0).2; L.before.map_epi (biproduct.map _))

theorem isIso_present (u : P ⟶ Q) (_ : IsIso (u.app 0)) (_ : IsIso (u.app 1)) : IsIso (L.present.map u) :=
  (cokernel.mapIso _ _ (L.before.mapIso (biproduct.mapIso fun _ : Fin r => asIso (u.app 0)))
    (biprod.mapIso (L.here.mapIso (asIso (u.app 0))) (L.before.mapIso (asIso (u.app 1)))) (L.presentation.naturality u).symm).isIso_hom

theorem len_present (P) : len (L.present.obj P) ≤ M * len (P.obj 0) + M * M * len (P.obj 1) := by
  grw [len_le_of_epi (cokernel.π _), len_biprod]; exact add_le_add (L.len_here _) (L.len_before _)

theorem isoError_present (u : P ⟶ Q) (l : ∀ a < 2, isoError (u.app a) ≤ δ) : isoError (L.present.map u) ≤ ((r + 3) * (M * M) + 3 * M) * δ := by
  have key {H : Type _} [Category H] [Abelian H] [SemiLength H] (F : C ⥤ H) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {c}
      (h : ∀ W, len (F.obj W) ≤ c * len W) {V W} (f : V ⟶ W) : isoError (F.map f) ≤ c * isoError f := by
    grw [isoError, ← len_congr (PreservesKernel.iso F f), ← len_congr (PreservesCokernel.iso F f), h, h, isoError, mul_add]
  have : isoError (biproduct.map fun _ : Fin r => u.app 0) = r * isoError (u.app 0) := by simp [isoError_eq, rank_biproduct_map]; ring
  have pos := L.pos
  have sum : isoError (L.targets.map u) = isoError (L.here.map (u.app 0)) + isoError (L.before.map (u.app 1)) := by
    have this {X Y X' Y' : S.Middle} (f : X ⟶ Y) (g : X' ⟶ Y') : isoError (biprod.map f g) = isoError f + isoError g := by
      simp only [isoError_eq, rank_biprod_map, len_biprod]; ring
    exact this ..
  grw [isoError_cokernels, sum, key L.here L.len_here, key L.before L.len_before (u.app 1),
    show isoError (L.sources.map u) ≤ _ from key L.before L.len_before _, this, l 0 (by simp), l 1 (by simp)]
  linarith

theorem Near.len_present [Linear ℚ C] {z X} {φ : _ ⟶ X} (h : L.Near P z δ φ) :
    |len (L.present.obj P) - z.re| ≤ 2 * δ + M * M * len (cokernel (biproduct.desc (net P 0))) := by
  set m := biproduct.desc (net P 0)
  obtain ⟨f, hf⟩ : ∃ f, L.before.map (kernel.ι m) ≫ L.step _ = f := ⟨_, rfl⟩
  have zero {Z : S.Middle} (ψ : _ ⟶ Z) : f ≫ ψ = 0 ↔ L.O.map (kernel.ι m) ≫ L.times _ ≫ S.τ.map ψ.hom = 0 := by
    rw [← ((S.σ.heart _).ι ⋙ S.τ).map_eq_zero_iff]; simp [← hf, step]
  obtain ⟨K, _, c, b⟩ := h.fibre
  let Q : S.Middle := ⟨_, ((c.isExt.below₃ b (L.between _).2).between_hi (-(π / 2))).mono⟩
  let p : L.here.obj (P.obj 0) ⟶ Q := ObjectProperty.homMk (φ ≫ S.σ.hiπ _ X)
  have : Epi p := ⟨fun {Z} _ _ e => ObjectProperty.hom_ext _ <| Z.2.1.hom_ext <| c.cancel_right ((b.shift (θ := -3) 1).perp Z.2.1) <| by
    simpa [p] using congr(($e).hom)⟩
  have e₁ : len (cokernel f) = len Q := by
    obtain ⟨u, e⟩ := h.desc _ (cokernel f).2.1.mono ((zero _).1 (cokernel.condition f))
    have a := rank_comp_le_mid p (ObjectProperty.homMk ((cokernel f).2.1.desc u))
    have b := rank_comp_le_mid (cokernel.π f) (cokernel.desc f p ((zero p).2 (by simp [p, m, reassoc_of% h.kills])))
    rw [show p ≫ _ = cokernel.π f from ObjectProperty.hom_ext _ (by simpa [p]), rank_of_epi] at a
    rw [cokernel.π_desc, rank_of_epi] at b
    exact a.antisymm b
  have e₂ : len (cokernel (kernel.ι (L.before.map m) ≫ L.step _)) = len (cokernel f) := by
    rw [len_cokernel, len_cokernel, ← rank_epi_comp (kernelComparison m L.before), kernelComparison_comp_ι_assoc, hf]
  have e₃ := congrArg Complex.re (S.σ.additive (S.σ.isExt (-(π / 2)) X))
  have l₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans h.charge)
  have l₂ := abs_le.1 ((Complex.abs_re_le_norm _).trans ((S.σ.norm_Z_le _).trans ((S.σ.monotone_mass_lo X (show -(π / 2) ≤ _ by angles)).trans h.low)))
  simp only [Complex.add_re, Complex.sub_re] at e₃ l₁
  rw [show len (L.present.obj P) = _ from len_pushout (L.step _) (L.before.map m), e₂, e₁, len_middle Q, ← len_congr (PreservesCokernel.iso L.before m), abs_le]
  constructor <;> linarith [L.len_before (cokernel m), len_nonneg (L.before.obj (cokernel m))]

end Sector.Line
end SteinbergForms.Lifting
