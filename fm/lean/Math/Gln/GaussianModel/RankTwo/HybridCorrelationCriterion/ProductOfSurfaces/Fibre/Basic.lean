import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.FixedClassBundles
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.UltrapowerClasses
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProductMaps

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Multi
variable {A B C : Multi} {n : ℕ} {u : ℕ → ℕ} {X Y : ℕ → Sys (MultiSurfaceFunctions n A.k)} {j : Fin n} {α q q' : (A.S j).SystemClass₂}

namespace Fibre

theorem rest_slice (A : Multi) (j : Fin n) : (rest (A.scaled u n) fun i : Fin 2 => (j, i)) = ∏ i with i.1 ≠ j, ((A.scaled u n).ruling i).toChow :=
  rest_eq _ _ fun ⟨i, a⟩ => by fin_cases a <;> simp [eq_comm]

theorem slice_map {I : Type} {𝒰 : Ultrafilter I} {σ τ} {Z : (MultiSurfaceFunctions n A.k).Sub Unit} (g : A.Hom B) (a : IsSlice (A.diag 𝒰) j σ) (b : IsSlice (B.diag 𝒰) j τ)
    (h : ∀ {ι : Type} [Finite ι] {Y : (Fun A.k).Sub ι} {i : Fin n}, i ≠ j → (A.S i).V.field Y →
      τ (Fun.value B.k i (Fun.map g.emb Y)) = Fun.map (g.emb.upow 𝒰) (σ (Fun.value A.k i Y))) (z : A.field n Z) :
    τ (MultiSurfaceFunctions.map n g.emb Z) = Fun.map (g.emb.upow 𝒰) (σ Z) := by
  have m {ι : Type} [Finite ι] {Z : (MultiSurfaceFunctions n A.k).Sub ι} : PartialFieldEmb.equalizer (τ.comp ((MultiSurfaceFunctions.map n g.emb).toPartialFieldEmb (A.field n)) fun _ _ _ => g.field) ((Fun.map (g.emb.upow 𝒰)).compPartialFieldEmb σ) Z ↔
      A.field n Z ∧ τ (MultiSurfaceFunctions.map n g.emb Z) = Fun.map (g.emb.upow 𝒰) (σ Z) := PartialFieldEmb.equalizer_apply.trans (and_congr_left' and_self_iff)
  refine (m.1 (field_le (fun _ _ X => m.2 ⟨field_const X, ?_⟩) (fun i _ _ Y y => m.2 ⟨field_value y, ?_⟩) z)).2
  · rw [MultiSurfaceFunctions.map_const, a.const, b.const]; simp
  rw [MultiSurfaceFunctions.map_value]
  obtain rfl | e := eq_or_ne i j
  · rw [a.same y, b.same ((g.change i).toChange_apply Y ▸ (g.change i).toChange.field y), Fun.map_map rfl]
    exact (Fun.map_map (by simp) Y).symm
  · exact h e y

variable (p : ∀ i, 0 < u i)
include p

theorem inter_slice {f : A.Hom B} {σ} {ξ : ((A.S j).V.family.scale u).Cl} {c : (A.scaled u n).Chow} (h : IsSlice f j σ) (l : IsLine α ξ) (e : (A.pull u j).chow ξ = num _ c)
    (x : (A.scaled u n).Rational X) : (A.scaled u n).inter (c * ((A.scaled u n).cls X).toChow * rest (A.scaled u n) fun i : Fin 2 => (j, i)) =
      dot (f.cl j α) (project u _ (((B.S j).V.family.scale u).cls fun i => (X i).map σ.toPPoint)) := by
  have : NeZero n := j.neZero
  obtain ⟨_, _, a, b, rfl⟩ := ξ.exists_sub
  obtain ⟨Y, y, rfl⟩ := a.exists_cls
  obtain ⟨Z, z, rfl⟩ := b.exists_cls
  let v (Y : ℕ → Sys (Fun A.k)) := (A.scaled u n).cls fun i => (Fun.value A.k j).sysMap (Y i)
  let w (Y : ℕ → Sys (Fun A.k)) := ((B.S j).V.family.scale u).cls fun i => (Fun.map f.emb).sysMap (Y i)
  have m : IsLine (f.cl j α) (w Y - w Z) := isLine_of_sq p (by simp only [← l.eq, w, map_sub, project_map p (f.change j) y, project_map p (f.change j) z]) <| by
    rw [IsChange.dot_cl, ← congrArg (dot α) l.eq, ← l.inter]
    simpa only [rest_id, mul_one] using ((f.change j).arrow u).inter (c := (Varieties.cls _ Y - Varieties.cls _ Z).toChow * (Varieties.cls _ Y - Varieties.cls _ Z).toChow)
      (c' := ↑(w Y - w Z) * ↑(w Y - w Z)) (by simp [w, y, z])
  have k {Y} (y : ((A.S j).V.family.scale u).Rational Y) : (h.arrow u).chow (v Y) = num _ (w Y).toChow := by
    refine ((h.arrow u).chow_cls ((A.pull u j).rational y)).trans (congrArg _ (congrArg _ (Varieties.cls_congr (Eventually.mono y.over fun i o => ?_))))
    have s := (A.S j).V.le o.source
    exact (Sys.map_sys _ (field_value s) (field_value o.kernel)).trans (congrArg₂ sys (h.same s) (h.same o.kernel))
  have := (h.arrow u).inter (c := ↑(v Y - v Z) * ((A.scaled u n).cls X).toChow) (c' := (w Y - w Z).toChow * (((B.S j).V.family.scale u).cls fun i => (X i).map σ.toPPoint).toChow)
    (by simp [k y, k z, x])
  rw [rest_id, mul_one, m.inter] at this
  exact (inter_congr (by simp [← e, y, z, v])).trans this.symm

theorem exists_isFibre (x : (A.scaled u n).Rational X) (j) : ∃ q, Nef q ∧ A.IsFibre u X j q := by
  have : NeZero n := j.neZero
  have := Unbounded.of_tendsto (Fun.tendsto_tuples j)
  obtain ⟨σ, a, a'⟩ := A.exists_slice j
  have r := (a.arrow u).rational x
  obtain ⟨q, nef, d, h⟩ := exists_down (A := A.ground j) (nef_project p (.cls fun i => (X i).map σ.toPPoint))
  refine ⟨q, nef, fun i => ?_, fun {B} g Y y => ?_⟩
  · rw [d, Varieties.degree_cls x]
    exact ((project_fst ..).trans ((Varieties.degree_cls r i).trans ((a.arrow u).deg x i))).symm
  obtain ⟨τ, b, b'⟩ := B.exists_slice j
  rw [← rest_slice, inter_slice p b (isLine_cls p y) (by simp [rational_line y u]) ((g.arrow u n).rational x)]
  refine .trans (congrArg _ (.trans (congrArg _ (Varieties.cls_congr (Eventually.mono x.over fun i o => ?_))) (project_map p ((g.upow _).change j) r))) (h (g.ground j) _)
  have k {Z : (MultiSurfaceFunctions n A.k).Sub Unit} (z : A.field n Z) := slice_map g a b (fun {_ _ Y i} e y => by
    rw [a' e y, b' e ((g.change i).toChange_apply Y ▸ (g.change i).toChange.field y), Fun.map_const, MultiSurfaceFunctions.map_value]) z
  have s : A.field n (X i).source := A.var_field n ▸ (A.var n).le o.source
  have t : A.field n (X i).kernel := A.var_field n ▸ o.kernel
  exact (Sys.map_sys _ (g.field s) (g.field t)).trans ((congrArg₂ sys (k s) (k t)).trans (SitedFieldEmbedding.sysMap_sys ..).symm)

omit p in
theorem dot_isFibre {Y} (h : A.IsFibre u X j q) (y : (A.S j).Fixed Y) : dot ((A.S j).cls Y) q =
    (A.scaled u n).inter ((A.line u ((Fun.value A.k j).sysMap Y)).toChow * ((A.scaled u n).cls X).toChow * rest (A.scaled u n) fun i : Fin 2 => (j, i)) := by
  rw [← cl_refl (.refl _) q, rest_slice]
  simpa only [Hom.sys, id_emb, sysMap_id] using! (h.inter A.id y).symm

end Fibre

namespace Multi
open Fibre

theorem fibre_of_not (x : ¬(A.scaled u n).Rational X) (j) : A.fibre u X j = 0 := by unfold fibre; simp [x]

variable (p : ∀ i, 0 < u i)
include p

theorem isFibre (x : (A.scaled u n).Rational X) (j) : A.IsFibre u X j (A.fibre u X j) := by
  unfold fibre; simpa only [x, ite_true] using Classical.epsilon_spec ((exists_isFibre p x j).imp fun _ => And.right)

theorem IsFibre.eq (h : A.IsFibre u X j q) (x : (A.scaled u n).Rational X) : A.fibre u X j = q :=
  ext_fixed fun _ y => (dot_isFibre (isFibre p x j) y).trans (dot_isFibre h y).symm

theorem nef_fibre (X) (j : Fin n) : Nef (A.fibre u X j) := by
  by_cases x : (A.scaled u n).Rational X
  · obtain ⟨q, n, h⟩ := exists_isFibre p x j; rwa [h.eq p x]
  · simp [fibre_of_not x]

theorem dot_cls_fibre {Y} (y : (A.S j).Fixed Y) (X) : dot ((A.S j).cls Y) (A.fibre u X j) =
    (A.scaled u n).inter ((A.line u ((Fun.value A.k j).sysMap Y)).toChow * ((A.scaled u n).cls X).toChow * rest (A.scaled u n) fun i : Fin 2 => (j, i)) := by
  by_cases x : (A.scaled u n).Rational X
  exacts [dot_isFibre (isFibre p x j) y, by simp [fibre_of_not x, Varieties.cls_of_not x]]

theorem exists_fibre (A : Multi) (j : Fin n) : ∃ q : (A.scaled u n).Cl →ₗ[ℝ] (A.S j).SystemClass₂, (∀ X, q ((A.scaled u n).cls X) = A.fibre u X j) ∧ ∀ ξ η, ξ ≤ η → q ξ ≼ q η := by
  have : NeZero n := j.neZero
  obtain ⟨q, h⟩ := exists_linear (S := A.S j) (fun Y => (A.line u ((Fun.value A.k j).sysMap Y)).toChow * rest (A.scaled u n) fun i : Fin 2 => (j, i))
    fun X _ => ⟨A.fibre u X j, fun Y y => by rw [dot_cls_fibre p y, mul_right_comm]⟩
  refine ⟨q, fun X => ext_fixed fun Y y => by rw [← h _ Y y, dot_cls_fibre p y, mul_right_comm], fun ξ η l => ?_⟩
  have k {γ} (n : Nef γ) : dot γ (q ξ) ≤ dot γ (q η) := n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => by
    rw [← h _ Y y, ← h _ Y y, mul_comm, mul_comm _ η.toChow, rest_slice]
    exact Varieties.inter_mul_mono l (.mul (.of (.cls _)) (.prod fun _ _ => .of (.cls _)))
  exact ⟨Fin.forall_fin_two.2 ⟨by simpa using k ((A.S j).nef_rulings (Pi.single_nonneg (i := 1) |>.2 zero_le_one)),
    by simpa using k ((A.S j).nef_rulings (Pi.single_nonneg (i := 0) |>.2 zero_le_one))⟩, k⟩

theorem fibre_mul (x : (A.scaled u n).Rational X) (y : (A.scaled u n).Rational Y) (j) : A.fibre u (X * Y) j = A.fibre u X j + A.fibre u Y j := by
  obtain ⟨q, h, -⟩ := exists_fibre p A j
  simp only [← h, Varieties.cls_mul x y, map_add]

theorem fibre_map (f : A.Hom B) (x : (A.scaled u n).Rational X) (j : Fin n) : B.fibre u (fun i => f.sys (X i)) j = f.cl j (A.fibre u X j) :=
  ext_fixed fun _ y => by rw [dot_cls_fibre p y, rest_slice, (isFibre p x j).inter f y]

theorem fibre_value {X} (x : ((A.S j).V.family.scale u).Rational X) :
    A.fibre u (fun i => (Fun.value A.k j).sysMap (X i)) j = project u _ (((A.S j).V.family.scale u).cls X) := ext_fixed fun Y y => by
  rw [dot_cls_fibre p y, dot_project p y]
  exact ((A.pull u j).inter (c := (Varieties.cls _ fun i => Y ^ u i).toChow * (Varieties.cls _ X).toChow) (by simp [x, rational_line y u])).trans (by simp)

theorem fibre_eq_zero (h : ∀ i, (A.scaled u n).deg X (j, i) = 0) : A.fibre u X j = 0 := by
  have : NeZero n := j.neZero
  by_cases x : (A.scaled u n).Rational X
  exacts [by simpa [← (isFibre p x j).degree, Varieties.degree_cls x, h] using (nef_fibre p X j).norm_le, fibre_of_not x j]

theorem IsSlice.dot_fibre {f : A.Hom B} {σ} (h : IsSlice f j σ) (x : (A.scaled u n).Rational X) (α) :
    dot (f.cl j α) (project u _ (((B.S j).V.family.scale u).cls fun i => (X i).map σ.toPPoint)) = dot α (A.fibre u X j) :=
  dot_of_fixed _ (fun Y y => by rw [dot_cls_fibre p y, inter_slice p h (isLine_cls p y) (by simp [rational_line y u]) x]) α

theorem inter_fibre {ξ : ((A.S j).V.family.scale u).Cl} {c : (A.scaled u n).Chow} (l : IsLine α ξ) (e : (A.pull u j).chow ξ = num _ c) (X : ℕ → Sys (MultiSurfaceFunctions n A.k)) :
    (A.scaled u n).inter (c * ((A.scaled u n).cls X).toChow * rest (A.scaled u n) fun i : Fin 2 => (j, i)) = dot α (A.fibre u X j) := by
  obtain ⟨σ, h, -⟩ := A.exists_slice j
  by_cases x : (A.scaled u n).Rational X
  exacts [(inter_slice p h l e x).trans (h.dot_fibre p x α), by simp [fibre_of_not x, Varieties.cls_of_not x]]

theorem dot_fibre_curryLast {X} (x : (A.scaled u (n + 1)).Rational X) (j : Fin n) (α) :
    dot ((A.diag (hyperfilter ℕ)).cl j α) ((A.upow _).fibre u (fun i => (MultiSurfaceFunctions.front n A.k).sysMap (X i)) j) = dot α (A.fibre u X j.castSucc) := by
  have : NeZero n := j.neZero
  refine dot_of_fixed _ (fun Y y => .trans ?_ (dot_cls_fibre (j := j.castSucc) p y X).symm) α
  have e : (MultiSurfaceFunctions.front n A.k).sysMap ((Fun.value A.k j.castSucc).sysMap Y) = (Fun.value _ j).sysMap ((Fun.map (Fun.const A.k)).sysMap Y) := by
    obtain ⟨N, M, rfl⟩ := Y.exists_rep; simp only [SitedFieldEmbedding.sysMap_sys, MultiSurfaceFunctions.curryLast_value_castSucc]
  rw [← cls_map _ y, dot_cls_fibre p (fixed_map ((A.diag _).change j) y), rest_slice, rest_slice]
  have k {c c'} (e : (A.front u n).chow c = num _ c') := (congrArg _ (mul_one c')).symm.trans (rest_id ((A.upow (hyperfilter ℕ)).scaled u n) ▸ (A.front u n).inter e)
  refine (k (c := (A.line u ((Fun.value A.k j.castSucc).sysMap Y)).toChow * (Varieties.cls _ X).toChow *
    ∏ i : Fin n × Fin 2 with i.1 ≠ j, (Varieties.ruling _ (i.1.castSucc, i.2)).toChow) ?_).trans (congrArg _ ?_)
  · simp only [map_mul, map_prod, (A.front u n).chow_ruling, Arrow.chow_cls _ x, Arrow.chow_cls _ (rational_line (fixed_value (j := j.castSucc) y) u), map_pow, e]; rfl
  rw [mul_assoc, rest_eq _ {i | i.1 = Fin.last n} fun ⟨i, a⟩ => by induction i using Fin.lastCases <;> fin_cases a <;> simp]
  simp only [Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_castSucc (n := n)]
  simp [(Fin.castSucc_ne_last j).symm]

end Multi
end RankTwoForms.Hybrid
