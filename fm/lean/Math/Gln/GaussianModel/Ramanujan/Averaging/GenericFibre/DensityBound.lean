import Gln.GaussianModel.Ramanujan.Sheaf.Class
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage

namespace RamanujanBound.GrMod
open CategoryTheory Function Variety Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] {π : X.Covering Γ}

theorem exists_good_sec (V : X.Mod) [Module.Finite X.A V] : ∃ A : Finset X.G, ∀ {C : Type} [SmallCategory C] [Abelian C] (E : X.Sheaf C)
    [HasSat .univ (E.tensor V)], X.FlatOn (X.supp V) E.el → ∀ g, (∀ a ∈ A, ∀ i, (E.el.H (i + 1)).deg (g + a) = ⊥) → (E.sec V).el.Good g := by
  refine (Mod.exists_good_tensor V).imp fun A good C _ _ E _ flat g h => good_sat.2 fun i => ?_
  have same {M N : X.Mod} (f : M ⟶ N) (h : X.IsoOn .univ f.hom) : (M.H (i + 1)).deg g = ⊥ ↔ (N.H (i + 1)).deg g = ⊥ := by
    simp only [← Submodule.subsingleton_iff_eq_bot]
    exact (Mod.partEquiv (Mod.isoOfBijective (Mod.mapH f _) (Mod.mapH_bijective h _)) g).subsingleton_congr
  have iso {M N : X.Mod} (e : M ≅ N) := same e.hom (.of_bijective (Mod.equiv e).bijective)
  rw [← iso (E.tensorIso V), iso (Mod.tensorComm V E.el), same (Mod.tensorMap E.el.toH (𝟙 V)) (E.el.isoOn_univ_toH_hom.rTensor V)]
  refine (good (E.el.H 0) (fun x => (em (x ∈ X.supp V)).imp (fun m => ?_) fun n => ?_) g fun a m => Mod.good_H.2 (h a m)).higher i
  · have := flat x m
    exact .of_linearEquiv (LinearEquiv.ofBijective _ (E.el.isoOn_univ_toH_hom x trivial)).symm
  · have := notMem_supp_iff_stalk.1 n; infer_instance

theorem exists_euler_le (d : X.Point → X.Mod → ℝ) (W : π.Compact) (a : X.G) :
    ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : X.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω}
      [𝒞.Invariant Γ] (c : E.Colouring π 𝒞), X.FlatOn π.Z E.el → (∀ x ∈ π.Z, ∀ V : X.Mod, V.Over x → ∀ A, c.cls x V A ≤ d x V * 𝒞.mass A) →
      ∀ A, c.euler W A a ≤ M * 𝒞.mass A := by
  obtain @⟨T, V, fin, l⟩ := W
  have map {γ : Γ} {V W : π.Compact} (u : V.V →ₗ[X.A] W.V) (l : γ • V.piece ≤ W.piece) : V.IsMap γ W u :=
    Covering.Compact.isMap_of_supp u (by simpa [inf_of_le_left l] using V.supp_le)
  refine V.devissage (P := fun V => ∀ (_ : Module.Finite X.A V) (l : X.supp V ⊆ T.base), ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C]
    [SemiLength C] {E : X.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞),
    X.FlatOn π.Z E.el → (∀ x ∈ π.Z, ∀ V : X.Mod, V.Over x → ∀ A, c.cls x V A ≤ d x V * 𝒞.mass A) → ∀ A, c.euler ⟨T, V, l⟩ A a ≤ M * 𝒞.mass A)
    (fun N _ n _ l => ⟨0, fun c _ _ A => by simp [c.euler_null (V := ⟨T, N, l⟩) A n]⟩) (fun x m g fin l' => ?_)
    (fun U N Q _ _ _ u v i s e p q _ l => ?_) fin l
  · obtain ⟨γ, m⟩ := l m
    have o : ((X.O.quot x.ideal).twist g).Over x := ⟨fin, fun a h => (Submodule.Quotient.mk_surjective x.ideal).forall.2 fun b =>
      (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right b h)⟩
    refine ⟨d x (((X.O.quot x.ideal).twist g).twist a), fun c _ h A => ?_⟩
    have := h x (T.mem_Z m) (((X.O.quot x.ideal).twist g).twist a) ⟨o.1, o.2⟩ (γ⁻¹ • A)
    rwa [c.cls_twist (T.mem_Z m) o, c.euler_congr (V := π.onClosure (T.mem_Z m) o) (W := ⟨T, _, l'⟩) (u := .id) (g := 0) (γ := γ) _
      (fun _ _ h => by rwa [add_zero]) (map _ (by simpa)) (.of_bijective bijective_id), smul_inv_smul, add_zero, Colours.mass_smul] at this
  · have lU := (supp_subset_of_injective u.hom i).trans l
    have lQ := (supp_subset_of_surjective v.hom s).trans l
    obtain ⟨⟨M, p⟩, M', q⟩ := And.intro (p ‹_› lU) (q ‹_› lQ)
    refine ⟨M + M', fun c flat h A => ?_⟩
    rw [c.euler_add (U := ⟨T, U, lU⟩) (V := ⟨T, N, l⟩) (W := ⟨T, Q, lQ⟩) A flat (map _ (one_smul Γ _).le) (map _ (one_smul Γ _).le)
      (.of_injective i) (.of_exact e) (.of_surjective s), add_mul]
    exact add_le_add (p c flat h A) (q c flat h A)

end RamanujanBound.GrMod
