import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.LocalSummand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Localization
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwistSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.RegularSubquotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Matrix Tests.Filtration
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K P ι : Type} [OpField K₀] [OpField K] [Fintype ι] [DecidableEq ι] {𝓡 : Subring K₀} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ}
  {a b : Deg H} {S : Acts 𝓡 𝕐 n} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {u : ι → Deg H}

variable (S u) in
def Acts.sum : Acts 𝓡 𝕐 fun a : Deg H => Fintype.card (Σ j, Fin (n (a + u j))) := fun a b s => (blockDiagonal' fun j => S (a + u j) (b + u j) s).submatrix (label _) (label _)

theorem Acts.map_sum (ψ : 𝓡 →+* K) (s) : (S.sum u a b s).map ψ = diagOf fun j => (S (a + u j) (b + u j) s).map ψ := by
  rw [Acts.sum, ← submatrix_map, blockDiagonal'_map _ ψ ψ.map_zero]; rfl

def flatten {k : ι → ℕ} : (∀ j, Fin (k j) → K) →ₗ[Kᵐᵒᵖ] Fin (Fintype.card (Σ j, Fin (k j))) → K := ⟨⟨fun v r => v (label k r).1 (label k r).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem flatten_apply {k : ι → ℕ} (v : ∀ j, Fin (k j) → K) (j r) : flatten v ((label k).symm ⟨j, r⟩) = v j r :=
  congrArg (fun q : Σ j, Fin (k j) => v q.1 q.2) ((label k).apply_symm_apply ⟨j, r⟩)

theorem mul_flatten {k l : ι → ℕ} (x : ∀ j, Matrix (Fin (l j)) (Fin (k j)) K) (v) : diagOf x *ᵥ flatten v = flatten fun j => x j *ᵥ v j :=
  funext ((label l).symm.surjective.forall.2 fun ⟨j, r⟩ => by simp only [diagOf_mulVec, flatten_apply])

def Chart.sum (J : Chart S 𝓡.subtype M) (cv : ∀ j, Cvx (u j).1) : Chart (S.sum u) 𝓡.subtype (twists M u) where
  ι {a} p := flatten ∘ₗ .piMap fun j => J.ι (a := a + u j) (p.add (cv j))
  inj {a} p v w e := funext fun j => J.inj (a := a + u j) (p.add (cv j)) <| funext fun r => by
    simpa only [LinearMap.comp_apply, flatten_apply] using! congrFun e ((label fun j => n (a + u j)).symm ⟨j, r⟩)
  comm {a b} p q x m v := by
    rw [Acts.map_sum, LinearMap.comp_apply, LinearMap.comp_apply, mul_flatten]
    exact congrArg _ (funext fun j => J.comm (a := a + u j) (b := b + u j) (p.add (cv j)) (q.add (cv j)) (by rwa [add_sub_add_right_eq_sub]) (v j))

set_option maxHeartbeats 800000 in
theorem Chart.exists_slot (J : Chart S 𝓡.subtype M) (cv : ∀ j, Cvx (u j).1) {o} (zero : u o = 0) : ∃ f f', J.IsLocal (J.sum cv) f ∧ (J.sum cv).IsLocal J f' ∧
    (∀ a v, (f'.app a).hom ((f.app a).hom v) = v) ∧ ∀ Y : Generic.Part M, (Y.map f).row = fun a => (Y.row (a + u o)).map ((Summit.Strong.Defect.single M u o).app a).hom := by
  have one {a b : Deg H} (e : a = b) : 1 ∈ 𝕐.all.deg H (b - a) := by rw [e, sub_self]; exact SetLike.one_mem_graded _
  have eq (a : Deg H) : a + u o = a := by rw [zero, add_zero]
  have inv {a b : Deg H} (e : a = b) (v) : (M.act b a 1).hom ((M.act a b 1).hom v) = v := by subst e; simp
  have comm {a b a' b' : Deg H} (x : a = a') (y : b = b') (s) : M.act a b s ≫ M.act b b' 1 = M.act a a' 1 ≫ M.act a' b' s := by subst x y; simp
  refine ⟨(⟨fun a => M.act a _ 1, fun a b => comm (eq a).symm (eq b).symm⟩ : M ⟶ M.twist (u o)) ≫ Summit.Strong.Defect.single M u o,
    ⟨fun a => ModuleCat.ofHom ((M.act (a + u o) a 1).hom ∘ₗ .proj o), fun a b s => ModuleCat.hom_ext (LinearMap.ext fun v => congr($(comm (eq a) (eq b) s) (v o)))⟩,
    fun {a} p => ⟨.of fun r c => if (label _ r).1 = o then S a (a + u (label _ r).1) 1 (label _ r).2 c else 0, fun v => funext fun r => ?_⟩,
    fun {a} p => ⟨S (a + u o) a 1 * (.of fun r c => if (label _).symm ⟨o, r⟩ = c then 1 else 0 : Matrix (Fin (n (a + u o))) (Fin (Fintype.card (Σ j, Fin (n (a + u j))))) 𝓡), fun v => ?_⟩,
    fun a v => (congrArg _ (Pi.single_eq_same (M := fun i => M.obj (a + u i)) o _)).trans (inv (eq a).symm v), fun Y => ?_⟩
  · change J.ι (a := a + u (label _ r).1) _ (Pi.single (M := fun i => M.obj (a + u i)) o ((M.act a _ 1).hom v) _) (label _ r).2 = _
    simp only [mulVec, map_apply, of_apply]
    generalize label _ r = q
    obtain rfl | ne := eq_or_ne q.1 o
    exacts [by simp [J.comm (b := a + u q.1) p (p.add (cv _)) (one (eq a).symm), mulVec], by simp [ne]]
  · refine (J.comm (a := a + u o) (p.add (cv o)) p (one (eq a)) (v o)).trans ?_
    rw [Matrix.map_mul, ← mulVec_mulVec, _root_.map_one]
    refine congrArg _ (funext fun r => .trans (b := (J.sum cv).ι p v ((label _).symm ⟨o, r⟩)) 
      (flatten_apply (fun j => J.ι (a := a + u j) (p.add (cv j)) (v j)) o r).symm (by simp [mulVec, dotProduct, apply_ite Subtype.val]))
  exact funext fun a => (Submodule.map_comp ..).trans (congrArg _ (le_antisymm (Submodule.map_le_iff_le_comap.2 (Y.keeps (one (eq a).symm)))
    fun v m => ⟨_, Y.keeps (one (eq a)) m, inv (eq a) v⟩))

theorem Chart.exists_local_retraction (J : Chart S 𝓡.subtype M) {h : Deg H} {j k} (cv : ∀ i, Cvx (slots h j k i).1) : ∃ f f', J.IsLocal (J.sum cv) f ∧ (J.sum cv).IsLocal J f' ∧
    (∀ a v, (f'.app a).hom ((f.app a).hom v) = v) ∧ ∀ Y : Generic.Part M, Y.map f = home h j k Y :=
  let ⟨f, g, x, y, back, e⟩ := J.exists_slot cv (o := (0, true, 0)) (zero_smul ℕ h); ⟨f, g, x, y, back, fun Y => (Generic.Part.mk.injEq ..).mpr (e Y)⟩

end FormsAsCovers.Summit.Prime.Strong
