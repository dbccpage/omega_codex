import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.UnitRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLatticeRelation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory QuaternionForms Grand.Limit RamanujanBound Submodule
open scoped ENNReal NNReal

theorem Sub.IsFinite.exists_near {G B S R V V' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
    [BigLength R] [Gauged R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {φ : B →+* Module.End R V} {φ' : B →+* Module.End R V'} {u} {A C : Sub 𝒜 φ}
    {A' C' : Sub 𝒜 φ'} (h : A.IsFinite) (m : IsMap φ φ' u) (top : ∀ a, (A.row a).map u = A'.row a) (bot : ∀ a, C.row a = A.row a ⊓ (C'.row a).comap u) :
    ∃ f : A.sp C ⟶ A'.sp C', ∀ a, isoError (f.app a) = 0 := by
  have k : A'.IsFinite := fun a => top a ▸ h.map m a
  refine (h.exists_hom k m (top · |>.le) fun a => map_le_iff_le_comap.2 ((bot a).trans_le inf_le_right)).imp fun f e a => ?_
  rw [isoError_eq, e, h.len_sp_obj_eq_toReal, k.len_sp_obj_eq_toReal, ← top, bot, Gauge.self_inf, Gauge.map_left]; ring

namespace Join.Side
variable {P R : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} [Ring R] (A B : Side X H R)

def both : X.self.Fn →+* Module.End R (A.V × B.V) := (LinearMap.prodMapRingHom ..).comp (A.y.prod B.y)

variable {A B} in
@[simps] def pair (S : Lattice H A.y) (T : Lattice H B.y) : Lattice H (A.both B) := ⟨fun a => (S.row a).prod (T.row a), fun _ _ _ m _ v => ⟨S.stable m v.1, T.stable m v.2⟩⟩

abbrev top := pair A.G B.G

abbrev ker (k : Bool) := pair (cond k A.N A.G) (cond k B.G B.N)

variable {A B}

theorem ker_sup (a : A.N ≤ A.G) (b : B.N ≤ B.G) : A.ker B false ⊔ A.ker B true = A.top B :=
  Sub.ext (funext fun D => (prod_sup_prod ..).trans (by simp only [cond, sup_of_le_left (a D), sup_of_le_right (b D)]; rfl))

theorem len_prod {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (G : Gauge R) (U : Submodule R V) (T : Submodule R W) : G (U.prod T) ⊥ = G U ⊥ + G T ⊥ := by
  rw [← G.prod, prod_bot]

variable [BigLength R] [Gauged R]

theorem finite_top (a : A.G.IsFinite) (b : B.G.IsFinite) : (A.top B).IsFinite := fun D => (len_prod ..).trans_ne (ENNReal.add_ne_top.2 ⟨a D, b D⟩)

theorem exists_fst (fin : (A.top B).IsFinite) (le : A.N ≤ A.G) : ∃ f : (A.top B).sp (A.ker B true) ⟶ A.G.sp A.N, ∀ a, isoError (f.app a) = 0 :=
  fin.exists_near (u := .fst R A.V B.V) (fun _ _ => rfl) (fun _ => le_antisymm (map_le_iff_le_comap.2 fun _ => And.left) fun v m => ⟨(v, 0), ⟨m, zero_mem _⟩, rfl⟩)
    fun a => le_antisymm (fun _ m => ⟨⟨le a m.1, m.2⟩, m.1⟩) fun _ m => ⟨m.2, m.1.2⟩

theorem exists_snd (fin : (A.top B).IsFinite) (le : B.N ≤ B.G) : ∃ f : (A.top B).sp (A.ker B false) ⟶ B.G.sp B.N, ∀ a, isoError (f.app a) = 0 :=
  fin.exists_near (u := .snd R A.V B.V) (fun _ _ => rfl) (fun _ => le_antisymm (map_le_iff_le_comap.2 fun _ => And.right) fun v m => ⟨(0, v), ⟨zero_mem _, m⟩, rfl⟩)
    fun a => le_antisymm (fun _ m => ⟨⟨m.1, le a m.2⟩, m.2⟩) fun _ m => ⟨m.1.1, m.2⟩

variable {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {A B : Side X H 𝕋.base.Cᵐᵒᵖ} {g : Grid n} {p υ : Deg H} {am : Transport.IsAmple (X.self.all.rich H) p}

theorem isWide {D k K b s Φ} {m : ℝ≥0} (x : A.IsTame 𝕋 p D k K n (5 * g.θ) b (g.δ / 2) g.η) (y : B.IsTame 𝕋 p D k K n (5 * g.θ) b (g.δ / 2) g.η)
    (regular : B.IsRegular 𝕋 am n g.ξ s g.η) (pos : 0 ≤ p.1) (bounded : Rk (A.G.row ((2 * n + 3 : ℝ) • p)) ⊥ + Rk (B.G.row ((2 * n + 3 : ℝ) • p)) ⊥ ≤ m)
    (ties : ∀ t ∈ g.𝓢, Compare.IsNearIsoToQuotients ((A.top B).row (t • p + t • υ)) (Φ t t) (A.ker B · |>.row (t • p + t • υ)) g.η)
    (full : ∀ t ∈ g.𝓢, ∀ b ∈ g.𝓢, (⟨_, _, A.both B⟩ : Diagonal.Native X).Full (Φ t b) ∧ Rk (Φ t b) ⊥ ≤ m) : IsWide g (A := ⟨_, _, A.both B⟩) (A.top B) (A.ker B) Φ p υ m := by
  refine ⟨pos, ?_, fun k => (k.rec le_sup_left le_sup_right : A.ker B k ≤ _).trans (ker_sup x.le y.le).le, fun t i => ?_, fun _ _ u v w => ?_, ?_, ties, ?_⟩ <;>
    simp only [fam_eq]
  · exact finite_top x.finite y.finite
  · exact (Rk.prod ..).trans_le ((add_le_add (x.jump t i) (y.jump t i)).trans (by rw [← ENNReal.coe_add, add_halves]))
  · simp only [pair_row, cond, prod_sup_prod, prod_inf_prod, Gauge.prod]
    refine (regular.dense u v w).imp ?_ ?_ <;> rw [Gauge.eq_zero (M := A.V) _ (by order), zero_add] <;> exact id
  exacts [(len_prod ..).trans_le bounded, full]

end Join.Side
end FormsAsCovers.Summit.Robustness
