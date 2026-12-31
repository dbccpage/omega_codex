import Gln.GaussianModel.SteinbergForms.Frames.Width.SystemWidth
import Gln.GaussianModel.SteinbergForms.Frames.LeftFractions
import Gln.GaussianModel.SteinbergForms.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.RationalFieldWeights

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.Pads

section
variable {K L M : Lin} [Tensor K] [Tensor L] [Tensor M] (j : SitedFieldEmbedding K L) {X Y : Sys K} {k F : SubField K} {k' F' : SubField L} {ε : ℝ}

private theorem sys_image (N A : K.Sub Unit) : sys (j (sys N A).source) (j (sys N A).kernel) = sys (j N) (j A) := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  simpa [s, k] using sys_perm g (j N) (j A)

def push : Sys K →* Sys L where
  toFun X := sys (j X.source) (j X.kernel)
  map_one' := by simp [Sys.one_def, sys_image]
  map_mul' X Y := by
    obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := X.exists_pair Y
    rw [sys_mul n a n' a', sys_image, sys_image, sys_image, sys_mul (S := R)] <;> simp [*]

@[simp] theorem push_sys (N A : K.Sub Unit) : push j (sys N A) = sys (j N) (j A) := sys_image j N A

@[simp] theorem rank_push (X : Sys K) : (push j X).rank = X.rank := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

theorem push_comp (i : SitedFieldEmbedding L M) (X) : push (i.comp j) X = push i (push j X) := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

theorem push_full (x : X ∈ fullSystems F) (h : ∀ A : K.Sub Unit, F' (j A)) : push j X ∈ fullSystems F' := by
  obtain ⟨A, -, p, rfl⟩ := x
  exact ⟨j A, h A, by simpa [exc] using p, by simp⟩

theorem into_push (h : Into k ε X Y) (c : ∀ {ι : Type} [Finite ι] {A : K.Sub ι}, k A → k' (j A)) (x : X.Over k ⊤) (y : Y.Over k ⊤) :
    Into k' ε (push j X) (push j Y) := h.map (j.toPartialFieldEmb ⊤) le_top c x y

variable (K) in
abbrev FullSys := fullSystems (⊤ : SubField K)

end

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]

namespace Functions
variable (𝓕 : Functions G Φ E Fn) {X Y : Sys Fn} {A : Fn.Sub Unit} {ε Λ : ℝ}

def conj (φ : Φ) : FullSys Fn →* FullSys Fn := ((push (𝓕.act φ)).comp (FullSys Fn).subtype).codRestrict _ fun X => push_full _ X.2 fun _ => trivial

abbrev level (X : FullSys Fn) (s : ℝ) : FullSys Fn := 𝓕.conj (𝓕.flow fun _ => s) X

omit [Complete Fn] in
@[simp] theorem coe_conj (φ) (X : FullSys Fn) : (𝓕.conj φ X).1 = push (𝓕.act φ) X := rfl

omit [Complete Fn] in
@[simp] theorem flow_one : (𝓕.flow fun _ => 1) = 1 := by simpa [flow, Pi.zero_def, Pi.add_def] using 𝓕.Fr_add 0 0

omit [Complete Fn] in
theorem hull_conj (x : X.Over 𝓕.const.range ⊤) (φ Λ) : (push (𝓕.act φ) X).hull 𝓕.const.range Λ = X.hull 𝓕.const.range Λ := by
  refine Sys.hull_map ((𝓕.act φ).toPartialFieldEmb ⊤) le_top (fun K => ⟨?_, ?_⟩) x Λ
  · rintro ⟨K, -, rfl⟩
    exact ⟨_, SitedFieldEmbedding.range_self _ (𝓕.base φ⁻¹ K), (𝓕.act_const ..).trans (by simp [← Action.mul_apply])⟩
  · rintro ⟨_, ⟨K, -, rfl⟩, rfl⟩
    exact ⟨_, trivial, (𝓕.act_const ..).symm⟩

namespace Realisation
variable {𝓕} (ρ : 𝓕.Realisation)

theorem const_emb {ι : Type} [Finite ι] {A : Fn.Sub ι} : 𝓕.const.range A → ρ.v.const (ρ.emb A) := fun ⟨_, _, e⟩ => e ▸ ρ.const_mem _

theorem over_push (x : X.Over 𝓕.const.range ⊤) : (push ρ.emb X).Over ρ.v.const ρ.v.field :=
  Sys.over_sys.2 ⟨ρ.const_emb x.source, ρ.mem _, by simpa [Sys.rank] using x.pos⟩

theorem over_full (X : FullSys Fn) : (push ρ.emb X.1).Over ρ.v.const ρ.v.field := ρ.over_push (over_of_full X.2 _)

theorem into_push (h : Into 𝓕.const.range ε X Y) (x : X.Over 𝓕.const.range ⊤) (y : Y.Over 𝓕.const.range ⊤) :
    Into ρ.v.const ε (push ρ.emb X) (push ρ.emb Y) := SteinbergForms.into_push _ h ρ.const_emb x y

theorem hull_push (x : X.Over 𝓕.const.range ⊤) (l : 0 ≤ Λ) : (push ρ.emb X).hull ρ.v.const Λ = X.hull 𝓕.const.range Λ := by
  refine Eq.trans ?_ (Sys.hull_map (k' := ρ.rational) (ρ.emb.toPartialFieldEmb ⊤) le_top
    (fun K => ⟨fun ⟨K, _, e⟩ => ⟨_, SitedFieldEmbedding.range_self _ K, e⟩, fun ⟨_, ⟨K, _, a⟩, e⟩ => ⟨K, trivial, by subst a; exact e⟩⟩) x Λ)
  change (sys _ _).hull _ _ = (sys (ρ.emb _) (ρ.emb _)).hull _ _
  rw [Sys.hull_sys, Sys.hull_sys, ρ.rawHull_rational (ρ.emb.range_self _) (ρ.emb.range_self _) l]

end Realisation
end Functions
end SteinbergForms
