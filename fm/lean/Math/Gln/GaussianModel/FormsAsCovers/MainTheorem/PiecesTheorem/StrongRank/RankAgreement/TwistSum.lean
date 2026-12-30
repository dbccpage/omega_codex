import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.SheafCellProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound Matrix
open Grand.Limit (Divisors)

section
variable {K L ι : Type} [OpField K] [OpField L] [Fintype ι] [DecidableEq ι] {k l n : ι → ℕ} (x y : ∀ j, Matrix (Fin (l j)) (Fin (k j)) K)

abbrev label (k : ι → ℕ) := (Fintype.equivFin (Σ j, Fin (k j))).symm

def diagOf := (blockDiagonal' x).submatrix (label l) (label k)

theorem diagOf_add : diagOf (fun j => x j + y j) = diagOf x + diagOf y := congrArg (submatrix · _ _) (blockDiagonal'_add x y)

theorem diagOf_mul (z : ∀ j, Matrix (Fin (n j)) (Fin (l j)) K) : diagOf z * diagOf x = diagOf fun j => z j * x j := by rw [diagOf, diagOf, submatrix_mul_equiv, ← blockDiagonal'_mul, diagOf]

theorem diagOf_map {f : K → L} (z : f 0 = 0) : (diagOf x).map f = diagOf (x · |>.map f) := congrArg (submatrix · _ _) (blockDiagonal'_map x f z)

theorem rk_diagOf : Mx.rk (diagOf x) = ∑ j, Mx.rk (x j) :=
  ((Mx.rk_submatrix_le ..).antisymm (by simpa [diagOf] using Mx.rk_submatrix_le (diagOf x) (label l).symm (label k).symm)).trans (Yoneda.rk_blocks x)

theorem diagOf_mulVec (v j r) : (diagOf x *ᵥ v) ((label l).symm ⟨j, r⟩) = (x j *ᵥ fun c => v ((label k).symm ⟨j, c⟩)) r := by
  rw [diagOf, submatrix_mulVec_equiv, Function.comp_apply, Equiv.apply_symm_apply, Yoneda.blockDiagonal'_mulVec]; rfl

variable {x} in
theorem diagOf_entry (p : K → Prop) (z : p 0) (h : ∀ j r c, p (x j r c)) (r c) : p (diagOf x r c) := by rw [diagOf, submatrix_apply, blockDiagonal'_apply]; split; exacts [h .., z]

end

namespace Inner
variable {B : Ground} {P ι : Type} [Divisors P] [Fintype ι] [DecidableEq ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b : Deg H} (R : Inner Y H A)
  (h : B.SplitsAt tripleUltrafilter) {u : ι → Deg H} (cv : ∀ j, Grand.Limit.IsConvex (u j).1)

theorem _root_.FormsAsCovers.Summit.Prime.Joins.twist {s} {u : Deg H} (k : Joins (Y := Y) a b s) (c : Grand.Limit.IsConvex u.1) : Joins (a + u) (b + u) s :=
  ⟨k.1.add c, k.2.add c, add_sub_add_right_eq_sub b a u ▸ k.3⟩

abbrev sum : Inner Y H A := { R with
  n a := Fintype.card (Σ j, Fin (R.n (a + u j)))
  act a b s := diagOf fun j => R.act (a + u j) (b + u j) s
  add p q := by simp only [R.add (p.twist (cv _)) (q.twist (cv _)), diagOf_add]
  mul p q := by simp only [diagOf_mul, R.mul (p.twist (cv _)) (q.twist (cv _))]
  null p z := Matrix.ext (diagOf_entry (· = 0) rfl fun j => congrFun₂ (R.null (p.twist (cv j)) z))
  isLocal p := diagOf_entry (B.IsLocal <| A.ι ·) (h.ring.comap A.ι.toRingHom).zero_mem fun j => R.isLocal (p.twist (cv j))
  smul {_ _ _ _ g} p x y := by simp only [R.smul (p.twist (cv _)) x y]; exact (diagOf_map _ (smul_zero g)).symm
  const {a} c p := by simp only [R.const (a := a + u _) c (p.add (cv _))]; exact (diagOf_map _ (mul_zero _)).symm
  one {a} r c p := diagOf_entry (∃ c, Lies R.own c ∧ R.κ c = ·) ⟨0, .of_fixed smul_zero, map_zero _⟩ (fun j r c => R.one (a := a + u j) r c (p.add (cv j))) r c
  fixed p := diagOf_entry (fun x => ∃ u, A.ι x = UltraPower.mk tripleUltrafilter u ∧ ∀ q, ∀ g ∈ R.group, B.act g (u q) = u q) ⟨0, by simp⟩ fun j => R.fixed (p.twist (cv j)) }

theorem rk_sum (s) : Mx.rk ((R.sum h cv).act a b s) = ∑ j, Mx.rk (R.act (a + u j) (b + u j) s) := rk_diagOf _

theorem on_sum (c m s) : (R.sum h cv).on c m a b s = diagOf fun j => R.on c m (a + u j) (b + u j) s := diagOf_map _ ((congrArg _ (map_zero A.ι)).trans (h.loc c m).map_zero)

theorem rk_on_sum (c m s) : Mx.rk ((R.sum h cv).on c m a b s) = ∑ j, Mx.rk (R.on c m (a + u j) (b + u j) s) := by rw [on_sum, rk_diagOf]

theorem rk_matrix_sum {α β : Type} [Fintype α] [Fintype β] (c m) (a : β → Deg H) (b : α → Deg H) (s : α → β → _) :
    Mx.rk (of fun (p : Σ i, Fin ((R.sum h cv).n (b i))) (q : Σ k, Fin ((R.sum h cv).n (a k))) => (R.sum h cv).on c m (a q.1) (b p.1) (s p.1 q.1) p.2 q.2) =
      ∑ j, Mx.rk (of fun (p : Σ i, Fin (R.n (b i + u j))) (q : Σ k, Fin (R.n (a k + u j))) => R.on c m (a q.1 + u j) (b p.1 + u j) (s p.1 q.1) p.2 q.2) := by
  let f {α : Type} (b : α → Deg H) (p : Σ j i, Fin (R.n (b i + u j))) : Σ i, Fin ((R.sum h cv).n (b i)) := ⟨p.2.1, (label _).symm ⟨p.1, p.2.2⟩⟩
  have onto {α : Type} (b : α → Deg H) : (f b).Surjective := fun ⟨i, r⟩ => ⟨⟨_, i, (label _ r).2⟩, congrArg (Sigma.mk i) ((label _).symm_apply_apply r)⟩
  refine .trans (le_antisymm ?_ (Mx.rk_submatrix_le _ (f b) (f a))) (.trans (congrArg _ (Matrix.ext fun ⟨j, p⟩ ⟨k, q⟩ => ?_)) (Yoneda.rk_blocks _))
  · refine le_trans (le_of_eq ?_) (Mx.rk_submatrix_le _ (Function.surjInv (onto b)) (Function.surjInv (onto a)))
    rw [submatrix_submatrix, (Function.rightInverse_surjInv _).id, (Function.rightInverse_surjInv _).id, submatrix_id_id]
  simp only [submatrix_apply, of_apply, f, on_sum, diagOf, Equiv.apply_symm_apply]
  obtain rfl | n := eq_or_ne j k
  · simp only [blockDiagonal'_apply_eq, of_apply]
  simp only [blockDiagonal'_apply_ne _ _ _ n]

variable {R}

theorem IsThick.sum (thick : R.IsThick) : (R.sum h cv).IsThick := fun c e ε p => by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [eventually_all.2 fun j => thick c (e + u j) η z] with θ all m a b s ends eq joins unit
  rw [rk_on_sum, rk_sum, rk_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul _ _ η fun j _ => all j m _ _ s (by simpa using ends) (by rw [eq, add_right_comm]) (joins.twist (cv j)) unit).trans (by simpa using small.le)

theorem IsBased.sum {f} (based : R.IsBased f) : (R.sum h cv).IsBased f := ⟨based.mem, based.same, based.range, fun {κ _} _ _ _ _ _ v joins const =>
  let ⟨θ, y, mem, comm, turn⟩ := based.conj v (fun p : κ × ι => (joins p.1).twist (cv p.2)) const
  ⟨θ, y, mem, fun i => diagOf_entry (Commute _ <| A.ι ·) (by simp) fun j => comm (i, j), turn⟩⟩

def Poles.sum (p : R.Poles h) : (R.sum h cv).Poles h := { p with
  inv {a v y} m c := by
    choose W mem x y using fun j => add_right_comm a (u j) v ▸ p.inv (a := a + u j) m (c.add (cv j))
    exact ⟨diagOf W, diagOf_entry (· ∈ R.ring h) (zero_mem _) mem, (diagOf_mul ..).trans (congrArg diagOf (funext x)), (diagOf_mul ..).trans (congrArg diagOf (funext y))⟩ }

set_option maxHeartbeats 800000 in
theorem isRegular_sum (reg : R.genericCone.IsRegular) : (R.sum h cv).genericCone.IsRegular := fun g c v mem null => by
  have key (j) (G : Finset (Fin (d + 1)) → Deg H) (e : (fun T => g + u j + T.card • Tests.Space.polar H) = G) (v : ∀ T, Fin (R.n (G T)) → Op A.L) :
      letI D (v : ∀ T, Fin (R.n (G T)) → Op A.L) T := ∑ i ∈ T, Koszul.sign i T • R.act _ (G T) (fun _ => Y.all.value ((Y.all.axes H).x i)) *ᵥ v (T.erase i)
      (∀ T, v T ∈ Mx.img (R.act (G T) _ 1)) → (∀ T, D v T = 0) → ∃ w : ∀ T, _, (∀ T, w T ∈ Mx.img (R.act (G T) _ 1)) ∧ ∀ T, D w T = v T := by
    subst e
    have k := reg (g + u j) (c.add (cv j)) v
    simp only [funext_iff (α := Finset (Fin (d + 1))), Near.koszulOf_apply, Pi.zero_apply] at k; exact k
  choose w m e using fun j => key j (fun T => g + T.card • Tests.Space.polar H + u j) (funext fun _ => add_right_comm ..) (fun T r => v T ((label _).symm ⟨j, r⟩))
    (fun T => let ⟨x, e⟩ := mem T; ⟨_, funext fun r => (diagOf_mulVec _ x j r).symm.trans (congrFun e _)⟩) fun T => funext fun r => by
      simpa only [Near.koszulOf_apply, Finset.sum_apply, Pi.smul_apply, diagOf_mulVec, Pi.zero_apply] using congrFun (congrFun null T) ((label _).symm ⟨j, r⟩)
  choose x k using m
  refine ⟨fun T => Sigma.uncurry (w · T) ∘ label _, fun T => ⟨Sigma.uncurry (x · T) ∘ label _, funext <| (label _).symm.surjective.forall.2 fun ⟨j, r⟩ => (diagOf_mulVec ..).trans ?_⟩,
    funext fun T => funext <| (label _).symm.surjective.forall.2 fun ⟨j, r⟩ => ?_⟩
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]; exact congrFun (k j T) r
  simpa only [Near.koszulOf_apply, Finset.sum_apply, Pi.smul_apply, diagOf_mulVec, Function.comp_apply, Equiv.apply_symm_apply] using! congrFun (e j T) r

end FormsAsCovers.Summit.Prime.Inner
