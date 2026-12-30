import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.LieAlgebra

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Module ComplexConjugate
open Complex (I)
open scoped ComplexInnerProductSpace
variable {K V : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {X Y : V →L[ℂ] V}
  {W : Submodule ℂ V} {v : V} {k : K}

theorem exists_other (n : IsStarNormal X) (s : ∀ v ∈ W, X v ∈ W) {x} (h : ¬W ≤ space X x) : ∃ y, ∃ v ∈ W, X v = y • v ∧ v ≠ 0 ∧ y ≠ x := by
  contrapose! h; exact le_space n s h

theorem exists_eigen (n : IsStarNormal X) (s : ∀ v ∈ W, X v ∈ W) (m : v ∈ W) (z : v ≠ 0) : ∃ y : ℂ, ∃ v ∈ W, X v = y • v ∧ v ≠ 0 :=
  (em (W ≤ space X 0)).elim (fun h => ⟨0, v, m, mem_space.1 (h m), z⟩) fun h => let ⟨y, v, a, b, c, _⟩ := exists_other n s h; ⟨y, v, a, b, c⟩

namespace Rep
variable (τ : Rep K V)

def Flat (X : V →L[ℂ] V) (W : Submodule ℂ V) : Prop := ∀ k, ∃ c, ∀ u ∈ W, ∀ v ∈ W, ⟪τ k u, X (τ k v)⟫ = c * ⟪u, v⟫

def Keeps (k : K) (W : Submodule ℂ V) : Prop := ∀ v ∈ W, τ k v ∈ W

structure Face (X : V →L[ℂ] V) (W : Submodule ℂ V) : Prop where
  lie : τ.Lie X
  pos : X.IsPositive
  ker {v : V} : X v = 0 ↔ v ∈ W

structure Cubic : Prop where
  scalars : τ.Scalars
  irreducible : τ.Irreducible
  three (k : K) : #(eig (τ k)) ≤ 3

variable {τ}

theorem Keeps.orthogonal (h : τ.Keeps k W) : τ.Keeps k Wᗮ := fun v m u i => by
  obtain ⟨u, j, rfl⟩ := (LinearMap.injOn_iff_surjOn (f := (τ k).1) h).1 (Function.LeftInverse.injective (τ.inv_apply k)).injOn i
  simpa using m u j

theorem Irreducible.mem (h : τ.Irreducible) (z : v ≠ 0) (m : ∀ k, τ k v ∈ W) (u) : u ∈ W := by
  simpa using (Submodule.mem_iInf _).1 ((h (⨅ k, W.comap (τ k).1) (fun k v m => (Submodule.mem_iInf _).2 fun l => by
    simpa using (Submodule.mem_iInf _).1 m (l * k)) ((Submodule.ne_bot_iff _).2 ⟨v, by simpa, z⟩)).ge (Submodule.mem_top (x := u))) 1

theorem Cubic.card_le (h : τ.Cubic) (a : τ.Lie X) (t k) : #(eig (flow X t * τ k)) ≤ 3 := (a.2 t).elim fun l e => by simpa [e] using h.three (l * k)

variable [CompactSpace K] [Nontrivial V]

theorem Lie.flat (a : τ.Lie X) {g} (h : ∀ k, ∃ᶠ s in 𝓝[≠] 0, #(eig (flow (τ k⁻¹ * X * τ k) s * τ g)) ≤ #(eig (τ g))) {x} (le : W ≤ space (τ g) x) :
    τ.Flat X W := fun k => by
  obtain ⟨c, e⟩ := compress ((hasDerivAt_flow (τ k⁻¹ * X * τ k)).mul_const (τ g))
    (fun s => isStarNormal_of_mem_unitary (mul_mem (flow_mem (a.conjugate k).1 s) (τ.mem g))) (by simpa only [flow_zero, one_mul] using h k) x
  refine ⟨(x * I)⁻¹ * c, fun u i v j => ?_⟩
  replace j := mem_space.1 (le j)
  by_cases z : x = 0
  · simp [show v = 0 by simpa [z] using j]
  rw [mul_assoc, ← e u v (by simpa using le i) (by simpa), eq_inv_mul_iff_mul_eq₀ (by simpa)]
  simp [j, inner_inv]; ring

omit [Nontrivial V] in
theorem Face.line (f : τ.Face X W) (h : τ.Irreducible) (flat : τ.Flat X W) (s : ∀ k, τ.Keeps k W → ∃ c, W ≤ space (τ k) c) : finrank ℂ W ≤ 1 := by
  have key {u v} (i : u ∈ W) (j : v ∈ W) (o : ⟪u, v⟫ = 0) (l) : ⟪u, τ l v⟫.re ≤ 0 := by
    have cont := τ.continuous
    obtain ⟨k, -, max⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩ (f := fun k => ⟪u, τ k v⟫.re) (by fun_prop)
    suffices ⟪u, τ k v⟫ = 0 by simpa [this] using max (Set.mem_univ l)
    obtain ⟨c, e⟩ := flat k
    have fix t : flow X t v = v := by simpa using flow_apply (A := X) (v := v) (x := 0) (by simpa [f.ker]) t
    have := inner_eq_zero_of_im (u := τ k⁻¹ u) (v := τ k⁻¹ (X (τ k v)) - c • v) (c := -(c * ⟪u, τ k v⟫).im) f.pos
      (fun w m => by simp [inner_inv, e w (f.ker.1 m) v j]) fun t => by
        have := IsLocalMax.hasDerivAt_eq_zero (.of_forall fun s => by
          obtain ⟨a, p⟩ := f.lie.2 t; obtain ⟨b, q⟩ := f.lie.2 s
          simpa [p, q, fix] using max (Set.mem_univ (k * a * k⁻¹ * b * k)))
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_entry ((hasDerivAt_flow X).const_mul (τ k * flow X t * τ k⁻¹)) u (τ k v)))
        rw [← inner_inv]; simp [fix] at this ⊢; linarith
    rw [← inner_inv, inv_inv, map_sub, apply_inv, inner_sub_right, ← f.pos.inner_left_eq_inner_right, f.ker.2 i] at this
    obtain rfl | z : c = 0 ∨ ⟪u, τ k v⟫ = 0 := by simpa using this
    swap; exact z
    obtain ⟨x, le⟩ := s k fun w m => f.ker.1 (by
      obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (X.nonneg_iff_isPositive.2 f.pos)
      simp [show B (τ k w) = 0 by simpa [ContinuousLinearMap.star_eq_adjoint, B.adjoint_inner_right] using e w m w m])
    simp [mem_space.1 (le j), o]
  rcases eq_or_ne W ⊥ with rfl | n
  · simp
  obtain ⟨v, j, z⟩ := W.ne_bot_iff.1 n
  suffices (ℂ ∙ v)ᗮ ⊓ W = ⊥ by
    rw [← Submodule.finrank_add_inf_finrank_orthogonal ((Submodule.span_singleton_le_iff_mem ..).2 j), finrank_span_singleton z, this, finrank_bot]
  refine (Submodule.eq_bot_iff _).2 fun u ⟨o, i⟩ => ?_
  have o := Submodule.mem_orthogonal_singleton_iff_inner_left.1 o
  refine inner_self_eq_zero.1 (h.mem (W := LinearMap.ker (innerₛₗ ℂ u)) z (fun k => ?_) u)
  have := key (W.smul_mem ⟪u, τ k v⟫ i) j (by simp [o]) k
  rw [inner_smul_left, Complex.conj_mul'] at this; norm_cast at this; simpa using this

theorem Face.average (f : τ.Face X W) (s : τ.Keeps k W) :
    ∃ Y, τ.Lie Y ∧ (∀ v ∈ W, Y v = 0) ∧ (∀ v ∈ Wᗮ, Y v = 0 → v = 0) ∧ ∀ v, Y (τ k v) = τ k (Y v) := by
  obtain ⟨ε, p, low⟩ := ((isCompact_sphere (0 : V) 1).inter_left W.isClosed_orthogonal).exists_forall_le' (f := fun v => ⟪v, X v⟫.re) (a := 0)
    (by fun_prop) fun v ⟨m, o⟩ => by
      obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (X.nonneg_iff_isPositive.2 f.pos)
      refine lt_of_lt_of_eq (re_inner_self_pos (𝕜 := ℂ) (x := B v) |>.2 fun z => ?_) (congrArg Complex.re (B.adjoint_inner_right ..).symm)
      simp [inner_self_eq_zero.1 (m v (f.ker.1 (by simp [z])))] at o
  obtain ⟨Y, ⟨-, a, b, c⟩, e⟩ := exists_fixed (x := X)
    (S := Metric.closedBall 0 ‖X‖ ∩ ({Y | τ.Lie Y} ∩ ({Y | ∀ v ∈ W, Y v = 0} ∩ {Y | ∀ v ∈ Wᗮ, ‖v‖ = 1 → ε ≤ ⟪v, Y v⟫.re})))
    ((isCompact_closedBall ..).inter_right ((τ.isClosed_lie f.lie).inter (by
      simp only [Set.ofPred_forall]
      exact (isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_biInter fun _ _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)))))
    ((convex_closedBall ..).inter fun Y ⟨a, b, c⟩ Z ⟨a', b', c'⟩ r t p q e => ⟨(a.smul r).add (a'.smul t), fun v m => by simp [b v m, b' v m],
      fun v m o => by simpa [inner_smul_right_eq_smul] using convex_Ici ε (c v m o) (c' v m o) p q e⟩)
    (.mulLeftRight ℝ _ (τ k⁻¹) (τ k))
    (fun Y ⟨n, a, b, c⟩ => ⟨by simpa [CStarRing.norm_mul_mem_unitary _ (τ.mem _), CStarRing.norm_mem_unitary_mul _ (τ.mem _)] using n, a.conjugate k,
      fun v m => by simp [b _ (s v m)], fun v m o => by
        simpa [inner_inv] using c _ (s.orthogonal v m) ((ContinuousLinearMap.norm_map_of_mem_unitary (τ.mem k) v).trans o)⟩)
    ⟨by simp, f.lie, fun _ => f.ker.2, fun v m o => low v ⟨m, by simpa⟩⟩
  refine ⟨Y, a, b, fun v m z => by_contra fun n => ?_, fun v => by simpa using congr(τ k ($e v))⟩
  simpa [z, p.not_ge] using c _ (Wᗮ.smul_mem _ m) (norm_smul_inv_norm (𝕜 := ℂ) n)

theorem Face.split (f : τ.Face X W) (h : τ.Cubic) (n : Wᗮ ≠ ⊥) (s : τ.Keeps k W) (two : ¬∃ c, W ≤ space (τ k) c) :
    (∃ c, Wᗮ ≤ space (τ k) c) ∧ ∃ Y, τ.Face Y Wᗮ ∧ τ.Flat Y Wᗮ := by
  obtain ⟨Y, a, zero, inj, comm⟩ := f.average s
  obtain ⟨x₁, v₁, m₁, e₁, z₁, -⟩ := exists_other (τ.normal k) s (not_exists.1 two 0)
  obtain ⟨x₂, v₂, m₂, e₂, z₂, ne⟩ := exists_other (τ.normal k) s (not_exists.1 two x₁)
  have keep v (_ : v ∈ Wᗮ) : Y v ∈ Wᗮ := fun u m => (a.1.isSymmetric u v).symm.trans (by simp [zero u m])
  have joint (y : ℂ) v (m : v ∈ Wᗮ) (e : Y v = y • v) (z : v ≠ 0) := exists_eigen (W := Wᗮ ⊓ space Y y) (τ.normal k)
    (fun v m => ⟨s.orthogonal v m.1, mem_space.2 (by simp [comm, mem_space.1 m.2])⟩) ⟨m, mem_space.2 e⟩ z
  obtain ⟨v, m, z⟩ := Wᗮ.ne_bot_iff.1 n
  obtain ⟨y, v, m, e, z⟩ := exists_eigen a.1.isStarNormal keep m z
  obtain ⟨x₃, v₃, m₃, e₃, z₃⟩ := joint y v m e z
  have y0 : 0 ≠ y := fun r => z (inj v m (by simp [e, ← r]))
  let S : Finset (ℂ × ℂ) := {(x₂, 0), (x₁, 0), (x₃, y)}
  have card : #S = 3 := by simp [S, ne, y0]
  have all : ∀ p ∈ S, ∃ v, τ k v = p.1 • v ∧ Y v = p.2 • v ∧ v ≠ 0 := by
    simp only [S, forall_mem_insert, mem_singleton, forall_eq, zero_smul]
    exact ⟨⟨v₂, e₂, zero _ m₂, z₂⟩, ⟨v₁, e₁, zero _ m₁, z₁⟩, v₃, e₃, mem_space.1 m₃.2, z₃⟩
  have uniq {x r : ℂ} {v} (m : v ∈ Wᗮ ⊓ space Y r) (e : τ k v = x • v) (z : v ≠ 0) : x = x₃ ∧ r = y := by
    have r0 : r ≠ 0 := fun r => z (inj v m.1 (by simp [mem_space.1 m.2, r]))
    obtain ⟨t, l⟩ := (τ.card_joint k (insert (x, r) S) ((forall_mem_insert ..).2 ⟨⟨v, e, mem_space.1 m.2, z⟩, all⟩)).exists
    have : (x, r) ∈ S := by_contra fun n => by have := h.card_le a t k; rw [card_insert_of_notMem n] at l; omega
    simpa [S, r0] using this
  have scalar : Wᗮ ≤ space Y y := le_space a.1.isStarNormal keep fun r v m e z => let ⟨_, _, m, e, z⟩ := joint r v m e z; (uniq m e z).2
  have le : Wᗮ ≤ space (τ k) x₃ := le_space (τ.normal k) s.orthogonal fun x v m e z => (uniq ⟨m, scalar m⟩ e z).1
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 (a.1.isSymmetric.conj_eigenvalue_eq_self (End.hasEigenvalue_of_hasEigenvector ⟨mem_space.2 e, z⟩))
  have lie : τ.Lie W.starProjection := by
    convert h.scalars.lie.add (a.smul (-r⁻¹)); ext v
    have := mem_space.1 (scalar (W.sub_starProjection_mem_orthogonal v))
    rw [map_sub, zero _ (W.starProjection_apply_mem v), sub_zero] at this
    simp [this, show r ≠ 0 from mod_cast y0.symm]
  obtain ⟨t, l⟩ := (τ.card_joint k S all).exists
  obtain ⟨g, e⟩ := a.2 t
  exact ⟨⟨_, le⟩, _, ⟨lie, .of_isStarProjection isStarProjection_starProjection, W.starProjection_apply_eq_zero_iff⟩,
    lie.flat (g := g * k) (x := x₃ * Complex.exp (t * (I * r))) (fun _ => .of_forall fun _ => (h.card_le (lie.conjugate _) ..).trans (by simpa [e, card] using l))
      fun v m => by simp [e, mem_space.1 (le m), flow_apply (mem_space.1 (scalar m)), mul_smul]⟩

theorem Face.finrank_le (f : τ.Face X W) (h : τ.Cubic) (flat : τ.Flat X W) : finrank ℂ W ≤ 1 ∨ finrank ℂ Wᗮ ≤ 1 := by
  by_cases n : Wᗮ = ⊥
  · exact .inr (by rw [n]; simp)
  refine or_iff_not_imp_right.2 fun big => f.line h.irreducible flat fun k s => by_contra fun two => ?_
  obtain ⟨⟨c, le⟩, Y, g, flat⟩ := f.split h n s two
  refine big (g.line h.irreducible flat fun l t => by_contra fun other => ?_)
  have t' := W.orthogonal_orthogonal ▸ t.orthogonal
  obtain ⟨c', le'⟩ := W.orthogonal_orthogonal ▸ (g.split h (fun e => two ⟨0, by rw [← W.orthogonal_orthogonal, e]; simp⟩) t other).1
  have cancel {U : Submodule ℂ V} {g} {x y : ℂ} (e : ∀ v ∈ U, τ (k * l) v = x • τ g v) (le : U ≤ space (τ (k * l)) y) : ∃ c, U ≤ space (τ g) c :=
    ⟨x⁻¹ * y, fun v m => by
      by_cases z : x = 0
      · simp [show v = 0 by simpa [z] using e v m]
      rw [mem_space, mul_smul, ← mem_space.1 (le m), e v m, inv_smul_smul₀ z]⟩
  obtain ⟨_, b⟩ := (f.split (k := k * l) h n (fun v m => by simpa using s _ (t' v m))
    fun ⟨_, b⟩ => two (cancel (x := c') (fun v m => by simp [mem_space.1 (le' m)]) b)).1
  exact other (cancel (x := c) (fun v m => by simp [mem_space.1 (le (t v m))]) b)

end Rep
end SteinbergRankThree.Analysis.Image
