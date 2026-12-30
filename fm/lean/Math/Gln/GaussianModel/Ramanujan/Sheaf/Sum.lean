import Gln.GaussianModel.Ramanujan.Sheaf.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Sheaf.RayOfDegrees

namespace RamanujanBound.GrMod
open CategoryTheory Limits Variety Filter
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {C : Type} [SmallCategory C] [Abelian C] {ι : Type} [Fintype ι] {E : ι → X.Sheaf C} (S : Bicone E)
  (t : ∑ i, S.π i ≫ S.ι i = 𝟙 S.pt) {g h : X.G}
include t

theorem bijective_sum : Function.Bijective (Mod.piLift fun i => Hom.el (S.π i)).hom := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun m => ∑ i, Hom.el (S.ι i) (m i), fun m => ?_, fun m => funext fun j => ?_⟩
  · simpa [t] using (map_sum (AddMonoidHom.mk' (fun f : S.pt ⟶ S.pt => f.el m) (by simp)) (fun i => S.π i ≫ S.ι i) .univ).symm
  · have e i : Hom.el (S.π j) (Hom.el (S.ι i) (m i)) = Hom.el (S.ι i ≫ S.π j) (m i) := by simp only [Hom.el, modMap_comp]; rfl
    refine (map_sum (Hom.el (S.π j)).hom ..).trans ((Fintype.sum_eq_single j fun i n => ?_).trans ?_)
    · rw [e, bicone_ι_π_ne _ n]; simp
    · rw [e, bicone_ι_π_self]; simp

theorem good_sum : S.pt.el.Good g ↔ ∀ i, (E i).el.Good g := (Mod.good_congr _ (bijective_sum S t)).trans Mod.good_pi
theorem regular_sum (r : ∀ i, (E i).el.Regular h g) : S.pt.el.Regular h g := fun n => (good_sum S t).2 (r · n)
theorem isRegular_sum [∀ i, (E i).IsRegular] : S.pt.IsRegular := ⟨(eventually_all.2 fun i => (E i).isRegular).mono fun _ => (good_sum S t).2⟩

theorem deep_sum {d : ℕ} (r : ∀ i, (E i).el.Deep d h g) : S.pt.el.Deep d h g :=
  fun j l n => (H_eq_bot_iff_of_isoOn (.of_bijective (bijective_sum S t)) j).2 (Mod.H_pi_eq_bot.2 (r · j l n))

variable [X.Projective]

theorem regularNear_sum {Z : Set X.Point} [r : ∀ i, (E i).RegularNear Z] : S.pt.RegularNear Z := ⟨fun V _ l =>
  have this (i) : (((tensorF C V).obj ∘ E) i).IsRegular := (r i).out V l
  isRegular_sum ((tensorF C V).mapBicone S) <| (Finset.sum_congr rfl fun i _ => (rTensor_comp V (S.π i) (S.ι i)).symm).trans <|
    ((tensorF C V).map_sum ..).symm.trans (((tensorF C V).congr_map t).trans (rTensor_id V))⟩

theorem total_sec (V : X.Mod) [Module.Finite X.A V] [HasSat .univ (S.pt.tensor V)] [∀ i, HasSat .univ ((E i).tensor V)] :
    ∑ i, Hom.sec (S.π i) V ≫ Hom.sec (S.ι i) V = 𝟙 _ := by
  simpa [t, Hom.sec] using (map_sum (AddMonoidHom.mk' (fun f : S.pt ⟶ S.pt => f.sec V) (by simp [Hom.sec])) (fun i => S.π i ≫ S.ι i) .univ).symm

namespace Colouring
variable [SemiLength C] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  (c : ∀ i, (E i).Colouring π 𝒞)

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem exists_colouring_sum : ∃ K : S.pt.Colouring π 𝒞, ∀ V B, (∀ a, rank ((K.e V B).app a) = ∑ i, rank (((c i).e V B).app a)) ∧ ∀ i,
    K.e V B ≫ Hom.sec (S.π i) V.V = Hom.sec (S.π i) V.V ≫ (c i).e V B ∧ Hom.sec (S.ι i) V.V ≫ K.e V B = (c i).e V B ≫ Hom.sec (S.ι i) V.V := by
  have this (i) := (c i).regular
  have := regularNear_sum S t (Z := π.Z)
  have (V : π.Compact) : ∃ e : S.pt.sec V.V ≅ ⨁ fun i => (E i).sec V.V, ∀ i,
      Hom.sec (S.π i) V.V = e.hom ≫ biproduct.π _ i ∧ Hom.sec (S.ι i) V.V = biproduct.ι (fun i => (E i).sec V.V) i ≫ e.inv := by
    refine ⟨⟨biproduct.lift fun i => Hom.sec (S.π i) V.V, biproduct.desc fun i => Hom.sec (S.ι i) V.V, biproduct.lift_desc.trans (total_sec S t V.V),
      biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_⟩, by simp⟩
    obtain rfl | n := eq_or_ne i j <;> simp [Hom.sec, ← satMap_comp, ← rTensor_comp, *]
  choose j p q using this
  let e V B := (j V).hom ≫ biproduct.map (fun i => (c i).e V B) ≫ (j V).inv
  have x V B i : e V B ≫ Hom.sec (S.π i) V.V = Hom.sec (S.π i) V.V ≫ (c i).e V B := by simp [e, p]
  have y V B i : Hom.sec (S.ι i) V.V ≫ e V B = (c i).e V B ≫ Hom.sec (S.ι i) V.V := by simp [e, q]
  have r V B a : rank ((e V B).app a) = ∑ i, rank (((c i).e V B).app a) := by
    let _ : SemiLength (X.Sheaf C) := .comap (eval _ C a)
    have k {F H : X.Sheaf C} (f : F ⟶ H) : rank (f.app a) = rank f := (len_image_obj f a).symm
    simp [k, e]
  refine ⟨⟨e, fun V => (SetRules.biproduct fun i => (c i).rules V).of_mono (j V).hom (by simp [e]),
    fun V a => ⟨∑ i, ((c i).space V a).density, fun B => ?_⟩, fun {γ V V' u g} B m d map => ?_⟩, fun V B => ⟨r V B, fun i => ⟨x .., y ..⟩⟩⟩
  · rw [r, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => ((c i).space V a).rank_le B
  clear_value e
  replace y V B i m : (e V B).el ((Hom.sec (S.ι i) V.V).el m) = (Hom.sec (S.ι i) V.V).el (((c i).e V B).el m) := by
    simpa using congr(modMap (FreydMitchellEmbedding C) $(y V B i) m)
  have s : m = ∑ i, (Hom.sec (S.ι i) V.V).el ((Hom.sec (S.π i) V.V).el m) := by
    simpa using congrArg (AddMonoidHom.mk' (fun f : S.pt.sec V.V ⟶ S.pt.sec V.V => f.el m) (by simp)) (total_sec S t V.V).symm
  rw [s]; simp only [map_sum, y, secLin_sec, (c _).natural B _ d map]

def sum : S.pt.Colouring π 𝒞 := (exists_colouring_sum S t c).choose

variable (V : π.Compact) (B : 𝒞)

theorem rank_sum (a) : rank (((sum S t c).e V B).app a) = ∑ i, rank (((c i).e V B).app a) := ((exists_colouring_sum S t c).choose_spec V B).1 a

@[reassoc] theorem sum_π (i) : (sum S t c).e V B ≫ Hom.sec (S.π i) V.V = Hom.sec (S.π i) V.V ≫ (c i).e V B :=
  (((exists_colouring_sum S t c).choose_spec V B).2 i).1

@[reassoc] theorem ι_sum (i) : Hom.sec (S.ι i) V.V ≫ (sum S t c).e V B = (c i).e V B ≫ Hom.sec (S.ι i) V.V :=
  (((exists_colouring_sum S t c).choose_spec V B).2 i).2

theorem euler_sum : (sum S t c).euler V B = ∑ i, (c i).euler V B :=
  ((IsHilbert.sum _ fun i => (c i).isHilbert V B).congr (.of_forall fun a => by simp [rank_sum])).hilbert_eq

theorem density_sum_le (a) : ((sum S t c).space V a).density ≤ ∑ i, ((c i).space V a).density := Coloured.density_le fun B =>
  (rank_sum S t c V B a).trans_le (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => ((c i).space V a).rank_le B)

end Colouring
end
end RamanujanBound.GrMod
