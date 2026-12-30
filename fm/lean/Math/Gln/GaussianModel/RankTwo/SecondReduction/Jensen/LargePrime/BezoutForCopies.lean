import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Statement

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Leaf
open Lattices (G)

variable {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} {S T T' : Set Site} {ε v l r D : ℝ} {V R : Fld → K.Sub Unit}
  {jets jets' : G → K.Mod Unit → K.Mod Unit → ℝ}

theorem Interpolates.copy {C X} (h : Interpolates p S ε v C X V) (σ : Equiv.Perm Site) :
    Interpolates p (σ '' S) ε v (move σ C) (perm σ X) fun a => perm σ (V a) := fun j a B w U i far u deg => by
  obtain ⟨H, l, k⟩ := h j a B w U i far u deg
  exact ⟨move σ H, Lies.image l σ, by simpa only [← move_sub, ← move_twist, ← Hom.map_sup, move_le_move_iff] using k⟩

theorem Absorbs.copy {P} (σ : Equiv.Perm Site) :
    Absorbs S ε v P V l R → Absorbs (σ '' S) ε v (fun w => perm σ (P w)) (fun a => perm σ (V a)) l fun a => perm σ (R a)
  | ⟨U, o, r, h⟩ => ⟨perm σ U, σ.image_compl S ▸ On.image o σ, by simpa, fun w s a b => by simpa using (perm σ).mono (h w s a b)⟩

theorem Bezout.copy {𝒰} (h : Bezout p 𝒰 𝓕 T jets r D) (σ : Equiv.Perm Site) (eq : ∀ g M M', jets' g (move σ M) (move σ M') = jets g M M') :
    Bezout p 𝒰 𝓕 (σ '' T) jets' r D := Frequently.mono h fun v h δ pos => (h δ pos).mono fun ε ⟨E, d, β, small, bound⟩ => by
  refine ⟨{
    sites := σ '' E.sites, countable := E.countable.image _, disjoint := (Set.disjoint_image_iff σ.injective).2 E.disjoint
    C := move σ E.C, P w := perm σ (E.P w), V a := perm σ (E.V a), Z g := perm σ (E.Z g), unit := E.unit, pos := E.pos, lies := Lies.image E.lies σ
    lattice := by simpa using And.intro (E.lattice.1.move σ) (E.lattice.2.move σ)
    on_P w := On.image (E.on_P w) σ
    on_V a := On.image (E.on_V a) σ
    on_Z aff := Set.image_union .. ▸ On.image (E.on_Z aff) σ
    interpolates le := (E.interpolates le).copy σ
    absorbs π f off := by
      simpa [← perm_mul] using (E.absorbs (σ⁻¹ * π) f fun a => by rw [perm_mul]; exact On.mono (On.image (off a) σ⁻¹) (by simp [Set.subset_def])).copy σ
    le aff := (perm σ).mono (E.le aff)
    len_eq {g M M'} aff o o' w := ?_ }, d, β, small, fun Λ A good inj => le_of_eq_of_le ?_ (bound Λ A good inj)⟩
  · have off {M : K.Mod Unit} (o : Lies (σ '' E.sites)ᶜ M) : Lies E.sitesᶜ (move σ⁻¹ M) := Lies.mono (Lies.image o σ⁻¹) (by simp [Set.subset_def])
    have := E.len_eq aff (off o) (off o') (w.move _)
    rw [← eq, ← len_move σ] at this; simpa [-len_move, ← move_mul] using this
  · rw [← (perm σ).excess_hom_eq (E.P v)]; simp [-Emb.excess_hom_eq]

theorem _root_.RankTwoForms.Leaf.Place.Algebraic.copy {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {X Y : Marked 𝓛} {D}
    {σ : Equiv.Perm Site} (h : V.Algebraic Y r D) (fix : ∀ s ∈ 𝒜.sites, σ s = s) (sites : σ '' Y.sites = X.sites) (jet : ∀ g m, perm σ (Y.jet g m) = X.jet g m) :
    V.Algebraic X r D := fun m m0 t t0 𝒰 u => sites ▸ (h m m0 t t0 𝒰 u).copy σ fun g M M' => by
  rw [Place.meanJets, Place.meanJets, ← len_move σ (M • _)]; simp [-len_move, ← jet, Lies.fixed (V.lies_polyLat m t) fix]

end RankTwoForms.Integers.Jensen
