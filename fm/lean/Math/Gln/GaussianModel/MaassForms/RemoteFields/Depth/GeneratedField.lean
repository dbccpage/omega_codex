import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

noncomputable section
namespace Maass.Remote.Depth
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {K N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def exprs (ρ : Lax K N) (P : Class K) : Class N where
  Mem {ι} _ Z := ∃ (κ μ : Type) (_ : Finite κ) (_ : Finite μ) (X : K.Sub κ) (f : Mat κ μ) (g : Mat κ ι), P X ∧ (ρ X ⊓ ker f).map g = Z
  top {ι} _ := ⟨ι, ι, ‹_›, ‹_›, ⊤, 0, 1, P.top, by ext; simp⟩
  inf := by
    rintro _ _ _ _ ⟨_, _, _, _, X, f, g, x, rfl⟩ ⟨_, _, _, _, Y, f', g', y, rfl⟩
    refine ⟨_, _, inferInstance, inferInstance, _, .pair (.pair (f.comp .fst) (f'.comp .snd)) (g.comp .fst - g'.comp .snd), g.comp .fst, P.prod x y, ?_⟩
    ext z
    refine ⟨fun ⟨w, h, e⟩ => ⟨⟨fun i => w (.inl i), ?_⟩, fun i => w (.inr i), ?_⟩, fun ⟨⟨u, h, e⟩, w, k, e'⟩ => ⟨Sum.elim u w, ?_⟩⟩ <;>
      simp_all [← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero]
  map := by rintro _ _ _ _ h _ ⟨_, _, _, _, X, f, g, x, rfl⟩; exact ⟨_, _, _, _, X, f, _, x, (Lin.Sub.map_map ..).symm⟩
  comap := by
    rintro ι _ _ _ h _ ⟨_, _, _, _, X, f, g, x, rfl⟩
    refine ⟨_, _, inferInstance, inferInstance, _, .pair (f.comp .snd) (h.comp .fst - g.comp .snd), .fst, P.prod P.top x, ?_⟩
    ext z
    refine ⟨fun ⟨w, h, e⟩ => ⟨fun i => w (.inr i), ?_⟩, fun ⟨w, k, e⟩ => ⟨Sum.elim z w, ?_⟩⟩ <;> simp_all [← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero]

variable [Sited K]

def Generates [Sited N] (ρ : Point K N) : Prop := ∀ F : SubField N, (∀ (ι : Type) [Finite ι] (X : K.Sub ι), F (ρ X)) → F = ⊤

theorem exists_generates [Sited N] [Complete N] (ρ : Point K N) (mul : ∀ {ι κ : Type} [Finite ι] [Finite κ] {S} {Z : N.Sub ι} {Z' : N.Sub κ},
    exprs ρ.toLax (On S) Z → exprs ρ.toLax (On Sᶜ) Z' → rk (Z.tens Z') = rk Z * rk Z') :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (red : Point K Ω), Generates red ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι), rk ((red X).map f) = rk ((ρ X).map f) := by
  have move {ι : Type} [Finite ι] {P Q : Class K} (g) {Z : N.Sub ι} (l : P ≤ Q.preimage (perm g).toHom) (z : (exprs ρ.toLax P).closure Z) :
      (exprs ρ.toLax Q).closure (perm g Z) :=
    map_mem_closure (perm g).continuous z fun _ ⟨_, _, _, _, X, f, k, x, e⟩ => ⟨_, _, ‹_›, ‹_›, perm g X, f, k, l x, by simp [← e]⟩
  let C := (exprs ρ.toLax ⊤).closure
  have stable {ι : Type} [Finite ι] (g) {Z : N.Sub ι} : C Z → C (perm g Z) := move g fun _ _ _ _ => trivial
  let _ := C.stableClassSited @stable
  let _ : Tensor C.lin := .ofRepresentatives (fun S Z => (exprs ρ.toLax (On S)).closure (C.incl Z))
    (fun Z => by
      obtain ⟨Y, m, t⟩ := Class.closure_iff_seq.1 (C.incl_mem Z)
      have (n : ℕ) : ∀ᶠ S in Site.large, exprs ρ.toLax (On S) (Y n) :=
        let ⟨_, _, _, _, X, f, g, _, e⟩ := m n; (eventually_on X).mono fun S o => ⟨_, _, _, _, X, f, g, o, e⟩
      exact Site.exists_large ((eventually_countable_forall.2 this).mono fun S m => Class.closure_iff_seq.2 ⟨Y, m, t⟩))
    (fun g => move g fun _ _ _ o => On.image o g)
    fun {_ _ _ _ S T Z Z'} _ _ d z z' => by
      have := map_mem_closure₂ (f := fun Z Z' => rk (tens Z Z') - rk Z * rk Z') (u := {0}) (by fun_prop) z z' fun _ z _ ⟨_, _, _, _, X, f, g, o, e⟩ =>
        sub_eq_zero.2 (mul z ⟨_, _, _, _, X, f, g, On.mono o d.subset_compl_left, e⟩)
      simp only [← C.rk_incl, tens, Hom.map_inf, Lax.map_left, Lax.map_right]
      rwa [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at this
  obtain ⟨φ, e⟩ : ∃ φ : ∀ {ι : Type} [Finite ι], K.Sub ι → C.lin.Sub ι, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), C.incl (φ X) = ρ X :=
    ⟨fun {ι} _ X => C.toLin (ρ X) (Class.le_closure _ ⟨ι, ι, ‹_›, ‹_›, X, 0, 1, trivial, by ext; simp⟩), fun _ => rfl⟩
  refine ⟨C.lin, inferInstance, C.complete_lin (Class.closed_closure _), ⟨⟨⟨φ, C.incl_eq_iff.1 (by simp [e]), C.incl_eq_iff.1 (by simp [e]),
    fun l => C.incl_le_iff.1 (by simpa [e] using ρ.le_comap l)⟩, fun X => by rw [← C.rk_incl, e, ρ.rk_eq]⟩,
    fun g X => C.incl_eq_iff.1 (by rw [C.incl_perm @stable, e, e, ρ.map_perm])⟩, fun F h => top_unique fun _ _ Z _ => F.closed.of_dist fun ε p => ?_,
    fun f X => by rw [← C.rk_incl, Hom.map_map, e]⟩
  obtain ⟨_, ⟨_, _, _, _, X, f, g, -, rfl⟩, d⟩ := Class.closure_iff.1 (C.incl_mem Z) ε p
  exact ⟨(φ X ⊓ ker f).map g, F.map (F.inf (h _ X) (F.comap F.bot)), by rwa [← C.dist_incl, Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_bot, e]⟩

end Maass.Remote.Depth
