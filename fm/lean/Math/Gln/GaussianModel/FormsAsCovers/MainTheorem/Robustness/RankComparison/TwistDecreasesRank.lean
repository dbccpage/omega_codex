import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.MovedLatticeQuotients

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P K ι : Type} [Divisors P] [OpField K] {d : ℕ} [NeZero d] {X : Summit.Model P d} (m : Mover X) (θ : Twister X)

section

variable {H : (convex P).Convex} (M : GradedRightModule K X H)

theorem exists_moved [HasLengths M] : ∃ f : spaces (m.obj M) ⟶ m.moved.obj (spaces M), ∀ a, isoError (f.app a) ≤ 0 := by
  obtain ⟨j, null⟩ : ∃ j : M ⟶ (rowModuleFunctor _ _).obj (spaces M), _ := Exact.exists_points (.refl (spaces M))
  refine ⟨onSpaces (m.map j), fun a => (isoError_eq ((onSpaces (m.map j)).app a)).trans_le ?_⟩
  obtain ⟨p, q⟩ := add_eq_zero.1 (null a)
  have p : dm (j.app a).hom.ker = 0 := congrArg ENNReal.toReal p; have q : ex ⊤ (j.app a).hom.range = 0 := congrArg ENNReal.toReal q
  have := Products.Rough.dim_map_eq_sub_dim_inf_ker (j.app a).hom ⊤
  rw [Products.Rough.ex_of_le le_top] at q; rw [Submodule.map_top, top_inf_eq] at this
  rw [Mover.len_obj, Mover.len_obj, Mover.rank_map]; linarith only [p, q, this]

def Mover.act (a b : Deg H) (s) := (M.act a b (X.self.all.of (b - a) (m.ring s))).hom

variable {M} {a b c : Deg H} {s t : X.self.Ring}

theorem Mover.act_act (p : s ∈ X.self.all.sec ↑(b - a)) (q : t ∈ X.self.all.sec ↑(c - b)) (v) : m.act M b c t (m.act M a b s v) = m.act M a c (t * s) v := by
  unfold act; rw [map_mul, ← act_of _ (m.mem p) (m.mem q)]; rfl

theorem Mover.act_sub (p : s ∈ X.self.all.sec ↑(b - a)) (q : t ∈ X.self.all.sec ↑(b - a)) (v) : m.act M a b (s - t) v = m.act M a b s v - m.act M a b t v := by
  rw [eq_sub_iff_add_eq]; conv_rhs => rw [← sub_add_cancel s t, act, map_add, of_add (m.mem (sub_mem p q)) (m.mem q), map_add]
  rfl

theorem Mover.isFlag {n e} (flag : IsFlag n e) : IsFlag n fun k => (m.reindexSites.map (ModuleCat.ofHom (m.act M a a (oddConst X (e k))))).hom := by
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_, fun p q => LinearMap.ext fun v => (m.act_act (M := M) (odd_mem ..) (odd_mem ..) v).trans (by rw [← map_mul, flag.mul]; rfl)⟩
  · exact show m.act M a a _ v = 0 by rw [flag.zero, map_zero, ← sub_self (0 : X.self.Ring), m.act_sub (zero_mem _) (zero_mem _), sub_self]
  exact show M.act a a _ v = v by rw [flag.last, map_one, map_one, sub_self, show X.self.all.of (0 : Deg H) 1 = 1 from of_one, GrMod.act_one]; rfl

theorem Mover.out_act (k : s ∈ X.self.all.sec ↑(b - a)) (v) : m.out _ ((m.obj M).act a b (X.self.all.of (b - a) s) v) = m.act M a b s (m.out _ v) := by rw [m.act_obj k]; rfl

variable (M) in
theorem Mover.exists_end (k : Mover X) (z) (comm : ∀ s, Commute (m.ring (oddConst X z)) (k.ring s)) :
    ∃ e : k.obj M ⟶ k.obj M, ∀ a, e.app a = k.reindexSites.map (ModuleCat.ofHom (m.act M a a (oddConst X z))) := by
  refine ⟨⟨fun a => k.reindexSites.map (M.act a a (X.self.all.of (a - a) (m.ring (oddConst X z)))), fun a b x => ?_⟩, fun _ => rfl⟩
  obtain ⟨s, o, eq⟩ := Summit.Model.exists_part a b x
  rw [eq (k.obj M), k.act_obj o, ← Functor.map_comp, ← Functor.map_comp, act_of M (k.mem o) (m.mem (odd_mem ..)), act_of M (m.mem (odd_mem ..)) (k.mem o), (comm s).eq]

variable (M a) in
theorem Mover.exists_equiv (k : Mover X) (e : m.γ = k.γ) : ∃ j : (m.obj M).obj a ≃ₗ[Kᵐᵒᵖ] (k.obj M).obj a, ∀ v, k.out _ (j v) = m.out _ v := by
  obtain ⟨_, _, γ⟩ := m; cases k
  obtain rfl : γ = _ := e
  exact ⟨.refl .., fun _ => rfl⟩

theorem exists_flag : ∃ n, ∀ {K : Type} [OpField K] {H} (M : GradedRightModule K X H), ∃ (e : ℕ → (m.turn.obj M ⟶ m.turn.obj M)) (j : ∀ a, ((m.turn θ).obj M).obj a ≃ₗ[Kᵐᵒᵖ] (m.turn.obj M).obj a),
    (∀ a, IsFlag n fun k => (((e k).app a).hom : Module.End ..)) ∧ ∀ k a b x v, (e k).app a (j a v) = 0 →
      (e (k + 1)).app b (j b (((m.turn θ).obj M).act a b x v)) = (e (k + 1)).app b ((m.turn.obj M).act a b x (j a v)) := by
  obtain ⟨n, e, flag, tri⟩ := θ.flag
  have comm (z s) : Commute (oddConst X z) ((Twister.even X).ring s) := commute_odd z s
  rw [show evenRing X = (Twister.even X).ring from rfl] at tri
  unfold Mover.turn
  generalize Twister.even X = φ at tri comm
  refine ⟨n, fun M => ?_⟩
  choose f app using fun k => m.exists_end M ((m.trans φ.mover).trans φ.mover) (e k) fun s => (comm _ (φ.ring s)).map m.ring
  choose j out using fun a => Mover.exists_equiv ((m.trans θ.mover).trans φ.mover) M a ((m.trans φ.mover).trans φ.mover) rfl
  refine ⟨f, j, fun a => by simpa only [app] using! Mover.isFlag (M := M) (a := a) ⟨m.ring, m.mem, reorder * (reorder * m.γ)⟩ flag, fun k a b x v z => ?_⟩
  replace app (k a v) : Mover.out _ _ ((f k).app a v) = m.act M a a (oddConst X (e k)) (Mover.out _ _ v) := by rw [app]; rfl
  replace z : Mover.out _ (M.obj a) ((f k).app a (j a v)) = 0 := z
  obtain ⟨s, o, eq⟩ := Summit.Model.exists_part a b x
  apply show Function.Injective (((m.trans φ.mover).trans φ.mover).out (M.obj b)) from fun _ _ => id
  have act (θ : Twister X) : ((m.trans θ.mover).trans φ.mover).act M a b s = m.act M a b (θ.ring (φ.ring s)) := rfl
  rw [app, out] at z
  rw [app, app, out, eq, eq, Mover.out_act _ o, Mover.out_act _ o, out, act, act]
  replace o : φ.ring s ∈ _ := φ.mem o
  have even : φ.ring (φ.ring s) ∈ _ := φ.mem o
  have p := sub_mem (θ.mem o) even
  rw [← sub_eq_zero, ← map_sub, ← m.act_sub (θ.mem o) even, m.act_act p (odd_mem ..), sub_eq_zero.1 ((mul_one_sub ..).symm.trans (tri k _)),
    ← m.act_act (odd_mem ..) (X.self.all.mul_mem_sub p (odd_mem _ b)), z, map_zero]

end

variable {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {am : ∀ i, IsAmple (X.self.all.rich (H i)) (h i)} {n : ℕ} {σ : Ground H 𝕋 → ℝ}

theorem rank_turn (r : Ranks.IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) n σ) {M : ∀ i, GradedRightModule (𝕋 i).base.C X (H i)} [∀ i, HasLengths (M i)]
    (fit : Ranks.IsFit 𝒰 (L := fun i => stage (𝕋 i) (am i) (kind _ (H i) ∅)) n (spaces <| M ·)) :
    σ (fun i => spaces ((m.turn θ).obj (M i))) ≤ σ (fun i => spaces (m.turn.obj (M i))) ∧ σ (fun i => spaces (m.turn.obj (M i))) = σ fun i => m.turn.moved.obj (spaces (M i)) := by
  have fit' := fit_of_length_le (M' := fun i => spaces (m.turn.obj (M i))) (fun _ => rfl) fit (.of_forall fun _ _ => ((Mover.len_obj _).trans len_spaces.symm).le)
  choose f null using fun i => exists_moved m.turn (M i)
  obtain ⟨k, flag⟩ := exists_flag m θ
  choose e j flag same using fun i => flag (M i)
  exact ⟨rank_triangular r (fun _ => rfl) j (fun k i => e i k) flag fit' fun k i => same i k,
    rank_congr r f fit' (fit_of_length_le (fun _ => rfl) fit (.of_forall fun _ _ => (Mover.len_moved ..).le)) (.of_forall fun i _ _ => null i _)⟩

end FormsAsCovers.Summit.Robustness.Compare
