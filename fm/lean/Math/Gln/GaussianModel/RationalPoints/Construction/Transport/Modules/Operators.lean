import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.RankPreservation

noncomputable section
namespace GaussianFoundations.Points.Construction.Modules
open Lin.Sub Variety
variable {k : Type} [Field k] {ι X : Type} [Finite ι] {L : Lin} [Module k L.M] [Linear k L] {K K' : Class L} [K.HasScalars k] [K'.HasScalars k]
  {f g : Module.End k L.M}

variable (k K) in
def ops : Subalgebra k (Module.End k L.M) where
  carrier := {f | ∃ F : L.Map Unit Unit, K.HasMap F ∧ ∀ x, F x = fun i => f (x i)}
  mul_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F.comp G, a.comp c, by simp [b, d]⟩
  add_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F + G, a.add c, by simp [b, d, funext_iff]⟩
  algebraMap_mem' a := ⟨.ofScalar a, by simp, by simp [funext_iff]⟩

theorem ops_mono (h : f ∈ ops k K) (l : K ≤ K') : f ∈ ops k K' := h.imp fun _ h => ⟨l h.1, h.2⟩

theorem ops_top (h : f ∈ ops k K) : f ∈ ops k ⊤ := ops_mono h le_top

theorem exists_inverse [Ranked L] (h : f ∈ ops k K) (j : ∀ x, f x = 0 → x = 0) : ∃ g ∈ ops k K, f * g = 1 ∧ g * f = 1 := by
  obtain ⟨F, m, e⟩ := h
  have i : Function.Injective F := fun x y h => funext fun i => (injective_iff_map_eq_zero f).2 j (by simpa [e] using congrFun h i)
  have b : Function.Bijective F := ⟨i, (F.injective_iff_surjective rfl).1 i⟩
  have r (x i) : f (F.inv b x i) = x i := by simpa only [e] using congrFun (F.apply_inv_apply b x) i
  let u := LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 j, fun x => ⟨_, r (fun _ => x) ()⟩⟩
  exact ⟨u.symm, ⟨F.inv b, m.inv b, fun x => funext fun i => u.eq_symm_apply.2 (r x i)⟩, LinearMap.ext u.apply_symm_apply,
    LinearMap.ext u.symm_apply_apply⟩

theorem exists_matrix {κ : Type} [Fintype κ] {c : ι → κ → Module.End k L.M} (h : ∀ i j, c i j ∈ ops k K) :
    ∃ F : L.Map κ ι, K.HasMap F ∧ ∀ x, F x = fun i => ∑ j, c i j (x j) := by
  choose F m e using h
  exact ⟨(Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.matrix F).comp (.ofMat (.pull Prod.fst))),
    .comp (by simp) (.comp (.matrix m) (by simp)), by simp [e]⟩

theorem exists_diagonal {c : ι → Module.End k L.M} (h : ∀ i, c i ∈ ops k K) : ∃ F : L.Map ι ι, K.HasMap F ∧ ∀ x, F x = fun i => c i (x i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨F, m, e⟩ := exists_matrix (K := K) (c := fun i j => if i = j then c i else 0) fun i j => by split <;> simp [h]
  exact ⟨F, m, by simp [e, DFunLike.ite_apply]⟩

def kept (g : Module.End k L.M) : Class L where
  Mem A := ∀ x ∈ A, (fun i => g (x i)) ∈ A
  top := by simp
  inf a b x m := ⟨a x m.1, b x m.2⟩
  map a := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, a x m, funext (Mat.app_natural _ g.toAddMonoidHom x)⟩
  comap {_ _ _ _ f _} a x m := by
    rw [mem_comap]; convert a _ m using 2; exact Mat.app_natural _ g.toAddMonoidHom x _

instance : (kept g).HasScalars k := ⟨fun a x m => by simp_all⟩

theorem commute_of_kept (h : f ∈ ops k (kept g)) : Commute g f := by
  obtain ⟨F, m, e⟩ := h
  ext x
  have := m (Sum.elim (fun _ => x) fun _ => f x) (by simp [Lin.Map.mem_graph, e])
  simpa [Lin.Map.mem_graph, e, funext_iff, eq_comm] using this

variable [Ground k] [Variety k X]

open scoped IsMulCommutative in
theorem exists_point (x y : Idx X → Module.End k L.M) (mx : ∀ j, x j ∈ ops k (⊤ : Class L)) (my : ∀ j, y j ∈ ops k (⊤ : Class L))
    (xx : ∀ j l, Commute (x j) (x l)) (xy : ∀ j l, Commute (x j) (y l)) (yy : ∀ j l, Commute (y j) (y l)) (e : ∀ j, y j ^ 2 = x j ^ 3 - x j) :
    ∃ P : LPoint X L, P.Full ∧ (∀ j v, v ∈ P.lines j ↔ ∃ w, v = ![w, x j w, x j (x j w), y j w]) ∧
      ∀ j, ∀ a ∈ P fun p => perp (line (proj p j)), a 0 + x j (a 1) + x j (x j (a 2)) + y j (a 3) = 0 := by
  let A := Algebra.adjoin k (Set.range x ∪ Set.range y)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin k (by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) _ (⟨l, rfl⟩ | ⟨l, rfl⟩) -
    exacts [xx j l, xy j l, (xy l j).symm, yy j l])
  let z : Coords (Idx X) A := ⟨1, fun j => ⟨x j, Algebra.subset_adjoin (by simp)⟩, fun j => ⟨y j, Algebra.subset_adjoin (by simp)⟩,
    fun j => Subtype.ext (by simpa using e j), fun _ => isCoprime_one_left⟩
  have m j v : v ∈ z.point L.M (fun p : X => line (proj p j)) ↔ ∃ w, v = ![w, x j w, x j (x j w), y j w] := z.mem_line
  obtain ⟨P, f, p⟩ := LPoint.exists_toV (z.point L.M) ⊤ (by simp) fun j => by
    obtain ⟨F, -, e⟩ := exists_matrix (K := ⊤) (c := fun i (_ : Unit) => ![1, x j, x j * x j, y j] i) fun i _ => by
      fin_cases i; exacts [one_mem _, mx j, mul_mem (mx j) (mx j), my j]
    have s v : F v = ![v (), x j (v ()), x j (x j (v ())), y j (v ())] := by ext i; fin_cases i <;> simp [e]
    refine ⟨F.image ⊤, fun v => ?_⟩
    simp only [m, Lin.Map.mem_image, mem_top, true_and, s]
    exact ⟨fun ⟨w, h⟩ => ⟨fun _ => w, h.symm⟩, fun ⟨w, h⟩ => ⟨_, h.symm⟩⟩
  refine ⟨P, ⟨f⟩, fun j v => by rw [← m, ← p]; rfl, fun j a h => ?_⟩
  rw [← LPoint.mem_toV, p, z.mem_point (Subbundle.lineOf j).perp] at h
  refine Coords.values_induction h (by simp) (fun a b s t => ?_) fun d u w s t => ?_
  · simp only [Pi.add_apply, map_add]; linear_combination (norm := abel) s + t
  · have : ∑ i, z.ev (.single j 2) (fun p : X => coord (proj p j) i) * z.ev d (u · i) = 0 := by
      simp only [← z.ev_mul (.coord j _) (s _), ← map_sum]
      convert map_zero (z.ev (.single j 2 + d))
      ext q; simpa [dotProduct] using mem_perp.1 (t q) _ (Submodule.mem_span_singleton_self _)
    simp only [z.ev_coord, Fin.sum_univ_four] at this
    exact congr($this • w).trans (zero_smul ..)

end GaussianFoundations.Points.Construction.Modules
