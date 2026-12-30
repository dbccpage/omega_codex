import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Function TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {f : Map Y X} {M : X.Mod} {N : Y.Mod} {g : X.G} {i : ℕ}

namespace Map

theorem eq_bot_of_bijOn {u : M →ₛₗ[f.ring] N} {h : Y.G} (b : Set.BijOn u (M.deg g) (N.deg h)) : N.deg h = ⊥ ↔ M.deg g = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot]
  exact (b.equiv u).symm.subsingleton_congr

theorem rank_of_bijOn (σ : k →+* k') (hσ : Bijective σ) (e : ∀ c, f.ring (algebraMap k X.A c) = algebraMap k' Y.A (σ c)) {u : M →ₛₗ[f.ring] N}
    {h : Y.G} (b : Set.BijOn u (M.deg g) (N.deg h)) : Module.rank k' (N.deg h) = Module.rank k (M.deg g) :=
  .symm <| rank_eq_of_equiv_equiv σ (⟨b.equiv u, fun _ _ => Subtype.ext (u.map_add ..)⟩ : M.deg g ≃+ N.deg h) hσ fun c m =>
    Subtype.ext (show u (c • m.1) = σ c • u m by rw [← algebraMap_smul X.A, map_smulₛₗ, e, algebraMap_smul])

variable (f M N) in
structure Same : Prop where
  tight : f.Tight N
  out : ∃ u : M →ₛₗ[f.ring] N, ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g))

theorem Tight.same (t : f.Tight N) (hd : Injective f.deg) (u : M →ₛₗ[f.ring] N) (b : Bijective u)
    (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) : f.Same M N :=
  ⟨t, u, fun g => ⟨h g, b.1.injOn, fun n hn => by
    obtain ⟨m, rfl⟩ := b.2 n
    exact ⟨_, M.proj_mem g m, by rw [← M.proj_comm N u hd h, N.proj_of_mem hn]⟩⟩⟩

theorem Tight.same_push (t : f.Tight N) : f.Same (f.push N) N := ⟨t, _, f.bijOn_fromPush N⟩

namespace Same
variable (S : f.Same M N)
include S

theorem H_eq_bot : (N.H i).deg (f.deg g) = ⊥ ↔ (M.H i).deg g = ⊥ :=
  S.out.elim fun u h => eq_bot_of_bijOn (M := M.H i) (N := N.H i) (S.tight.bijOn u h i g)

theorem good : N.Good (f.deg g) ↔ M.Good g := by
  obtain ⟨u, h⟩ := S.out
  have b := S.tight.bijOn u h 0 g
  refine ⟨fun G => ⟨⟨fun _ => M.toH.map_mem, fun x hx y hy e => (h g).injOn hx hy <| G.bijOn.injOn ((h g).1 hx) ((h g).1 hy) ?_, fun c hc => ?_⟩,
    fun i => S.H_eq_bot.1 (G.higher i)⟩, fun G => ⟨?_, fun i => S.H_eq_bot.2 (G.higher i)⟩⟩
  · rw [← f.mapH_toH, e, f.mapH_toH]
  · obtain ⟨m, hm, e⟩ := (G.bijOn.comp (h g)).surjOn (b.1 hc)
    exact ⟨m, hm, b.injOn (M.toH.map_mem hm) hc ((f.mapH_toH u m).trans e)⟩
  · rw [← (h g).image_eq, ← Set.bijOn_comp_iff (h g).injOn]
    simpa only [comp_def, Map.mapH_toH] using b.comp G.bijOn

theorem h_eq' (σ : k →+* k') (hσ : Bijective σ) (e : ∀ c, f.ring (algebraMap k X.A c) = algebraMap k' Y.A (σ c)) (i : ℕ) (g : X.G) :
    N.h i (f.deg g) = M.h i g :=
  S.out.elim fun u h => congrArg Cardinal.toNat (rank_of_bijOn (M := M.H i) (N := N.H i) σ hσ e (S.tight.bijOn u h i g))

theorem euler' (σ : k →+* k') (hσ : Bijective σ) (e : ∀ c, f.ring (algebraMap k X.A c) = algebraMap k' Y.A (σ c)) (g : X.G) :
    N.euler (f.deg g) = M.euler g := by simp only [Mod.euler, S.h_eq' σ hσ e]

omit S
variable {Y : Variety k} {f : Map Y X} [f.Linear] {N : Y.Mod}

theorem h_eq (S : f.Same M N) (i : ℕ) (g : X.G) : N.h i (f.deg g) = M.h i g := S.h_eq' (.id k) bijective_id Linear.commutes i g
theorem euler (S : f.Same M N) (g : X.G) : N.euler (f.deg g) = M.euler g := S.euler' (.id k) bijective_id Linear.commutes g

end Same
end Map

variable (X) (I : Ideal X.A) [X.Homog I]

theorem tight_cut (N : Type) [AddCommGroup N] [Module (X.cut I).A N] : (X.cutMap I).Tight N := Map.tight_of_le _ Ideal.le_radical

theorem same_cut : (X.cutMap I).Same (X.O.quot I) (X.cut I).O :=
  Map.Tight.same (M := X.O.quot I) (N := (X.cut I).O) (X.tight_cut I (X.cut I).A) injective_id
    (⟨AddHom.id (X.A ⧸ I), by rintro a ⟨m⟩; rfl⟩ : X.A ⧸ I →ₛₗ[(X.cutMap I).ring] (X.cut I).A) bijective_id fun _ _ h => h

variable {X}

theorem good_cut : (X.cut I).O.Good g ↔ (X.O.quot I).Good g := (X.same_cut I).good
theorem H_cut_eq_bot : ((X.cut I).O.H i).deg g = ⊥ ↔ ((X.O.quot I).H i).deg g = ⊥ := (X.same_cut I).H_eq_bot
theorem h_cut (i : ℕ) (g : X.G) : (X.cut I).O.h i g = (X.O.quot I).h i g := (X.same_cut I).h_eq i g
theorem euler_cut (g : X.G) : (X.cut I).O.euler g = (X.O.quot I).euler g := (X.same_cut I).euler g

theorem Mod.same_cut (M : X.Mod) : (X.cutMap I).Same (M.modIdeal I) ((X.cutMap I).pull M) := by
  have key (A : Algebra X.A (X.A ⧸ I)) (h : A = Ideal.Quotient.algebra X.A) :
      letI := A.toModule; ∃ e : M.modIdeal I ≃+ (X.A ⧸ I) ⊗[X.A] M, ∀ m, e (Submodule.Quotient.mk m) = 1 ⊗ₜ m := by
    subst h
    exact ⟨(quotTensorEquivQuotSMul M I).symm.toAddEquiv, quotTensorEquivQuotSMul_symm_mk I⟩
  obtain ⟨e, h⟩ : ∃ e : M.modIdeal I ≃+ (X.cutMap I).Pull M, ∀ m, e (Submodule.Quotient.mk m) = (X.cutMap I).toPull M m :=
    key (Ideal.Quotient.mk I).toAlgebra (Algebra.algebra_ext _ _ fun _ => rfl)
  refine (X.tight_cut I _).same injective_id ⟨e.toAddHom, fun a m => ?_⟩ e.bijective ?_
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact (h (a • m)).trans (by rw [map_smulₛₗ, ← h]; rfl)
  · rintro g _ ⟨m, hm, rfl⟩
    exact Submodule.subset_span ⟨0, g, 1, one_mem _, m, hm, zero_add _, (one_smul ..).trans (h m).symm⟩

end RamanujanBound.Variety
