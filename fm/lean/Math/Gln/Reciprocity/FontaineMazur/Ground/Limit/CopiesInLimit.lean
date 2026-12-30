import Gln.Reciprocity.FontaineMazur.Ground.Limit.Existence
import Gln.Reciprocity.FontaineMazur.Ground.Limit.ConstantFamilies
import Gln.Reciprocity.FontaineMazur.Ground.Copies
import Gln.Reciprocity.FontaineMazur.Ground.Limit.NullSetRestriction

noncomputable section

open Filter

namespace FontaineMazurTheory

namespace Scales.GroundLimit

variable {ι : Type} {c : Scales ι} {Λ₀ Λ' : DepthSpace} {G₀ : Ground Λ₀} {G' : Ground Λ'}
  {κ : Type*} [Countable κ] {s : Set κ}

section

variable {Λ : ι → DepthSpace} {D : c.DepthLimit Λ Λ'} {G : ∀ i, Ground (Λ i)} (L : c.GroundLimit D G G')

theorem copy (k : κ) :
    c.EmbeddingLimit L.toBundleLimit L.toBundleLimit (fun i => (G i).copy k) (G'.copy k) := L.rename _

theorem copy₂ {k l : κ} (h : k ≠ l) :
    c.EmbeddingLimit L.toBundleLimit L.toBundleLimit (fun i => (G i).copy₂ h) (G'.copy₂ h) := L.rename _

theorem tensorOn (f g h) : c.TensorLimit L.toBundleLimit L.toBundleLimit L.toBundleLimit
    (fun i => (G i).tensorOn f g h) (G'.tensorOn f g h) := L.tensor.map (L.rename _)

theorem split (s : Set κ) : c.TensorLimit L.toBundleLimit L.toBundleLimit L.toBundleLimit
    (fun i => (G i).split s) (G'.split s) := L.tensorOn _ _ _

theorem on {S S'} (l : L.SubLim S S') (h : ∀ᶠ i in c.filter, (G i).IsSupportedOnFactors s (S i)) : G'.IsSupportedOnFactors s S' :=
  fun f hf => ((L.rename f).sub l).eq l (h.mono fun _ h => h f hf)

theorem latOn {Y Y'} (l : L.LatLim Y Y') (h : ∀ᶠ i in c.filter, (G i).LatOn s (Y i)) : G'.LatOn s Y' :=
  fun f hf => ((L.rename f).lat l).eq l (h.mono fun _ h => h f hf)

include L in
theorem exists_isIteratedLimit_comp_eq {Λ₁ : DepthSpace} {G₁ : Ground Λ₁} (χ : DepthHom Λ₀ Λ₁) (φ : ∀ i, DepthHom Λ₀ (Λ i))
    (h : ∀ᶠ i in c.filter, 1 ≤ c.factor i ∧ ∃ ψ, G₁.IsIteratedLimit (G i) ψ ∧ ψ.comp χ = φ i) :
    ∃ ψ, G₁.IsIteratedLimit G' ψ ∧ ψ.comp χ = D.homOf φ := by
  obtain ⟨u, mem, h⟩ := h.exists_mem
  choose one ψ later eq using fun i : u => h i i.2
  refine ⟨_, .limit (later := later) (L.restrict mem) one ((D.restrict mem).lim_homOf ψ), ?_⟩
  exact DFunLike.ext _ _ fun δ => ((D.restrict mem).lim_homOf ψ (χ δ)).unique
    ⟨_, D.lim_homOf φ δ, funext fun i => by rw [← eq]; rfl⟩

include L in
theorem later_limit {φ : ∀ i, DepthHom Λ₀ (Λ i)} (one_le : ∀ᶠ i in c.filter, 1 ≤ c.factor i)
    (later : ∀ᶠ i in c.filter, G₀.IsIteratedLimit (G i) (φ i)) : G₀.IsIteratedLimit G' (D.homOf φ) := by
  obtain ⟨ψ, h, eq⟩ := L.exists_isIteratedLimit_comp_eq (.id _) φ (one_le.and (later.mono fun i h => ⟨_, h, rfl⟩))
  rw [← eq]; exact h

end

variable {D : c.DepthLimit (fun _ => Λ₀) Λ'} (L : c.GroundLimit D (fun _ => G₀) G')

include L in
theorem isIteratedLimit_of_one_le_factor (one_le : ∀ i, 1 ≤ c.factor i) : G₀.IsIteratedLimit G' D.hom :=
  .limit (later := fun _ => .refl) L one_le D.lim_hom

include L in
theorem backports_of_isFar [h : c.IsFar] : G₀.IsIteratedLimit G' D.hom :=
  L.later_limit (h.tendsto.eventually_ge_atTop 1) (.of_forall fun _ => .refl)

variable [c.IsBddBelow] (S : G₀.Sub)

@[simp] theorem constLimit_rename (f) : L.old ((G₀.rename f).sub S) = (G'.rename f).sub (L.old S) :=
  (L.rename f).constLimit_embedding_sub S

@[simp] theorem constLimit_copy (k : κ) : L.old ((G₀.copy k).sub S) = (G'.copy k).sub (L.old S) := L.constLimit_rename S _

@[simp] theorem constLimit_copy_pair {k l : κ} (h : k ≠ l) : L.old ((G₀.copy₂ h).sub S) = (G'.copy₂ h).sub (L.old S) :=
  L.constLimit_rename S _

@[simp] theorem constLimit_tensor_left : L.old (G₀.tensor.left S) = G'.tensor.left (L.old S) := L.tensor.constLimit_left_of_tensorLimit S

@[simp] theorem constLimit_tensor_right : L.old (G₀.tensor.right S) = G'.tensor.right (L.old S) := L.tensor.constLimit_right_of_tensorLimit S

theorem on_limit_image {S : G₀.Sub} (h : G₀.IsSupportedOnFactors s S) : G'.IsSupportedOnFactors s (L.old S) := L.on (L.subLim_constLimit S) (.of_forall fun _ => h)

end Scales.GroundLimit

theorem Scales.exists_limit {ι : Type} (c : Scales ι) {Λ : ι → DepthSpace} (G : ∀ i, Ground (Λ i)) :
    ∃ (Λ' : DepthSpace) (D : c.DepthLimit Λ Λ') (G' : Ground Λ'), Nonempty (c.GroundLimit D G G') :=
  ⟨_, c.depthLimit Λ, c.exists_groundLimit _ G⟩

theorem Ground.exists_common_ground_forall {Λ : DepthSpace} (G : Ground Λ) {κ : Type*} [Countable κ]
    (P : κ → ∀ Λ', Ground Λ' → DepthHom Λ Λ' → Prop)
    (reach : ∀ k Λ' (G' : Ground Λ') φ, G.IsIteratedLimit G' φ →
      ∃ (Λ'' : DepthSpace) (G'' : Ground Λ'') (ψ : DepthHom Λ' Λ''), G'.IsIteratedLimit G'' ψ ∧ P k Λ'' G'' (ψ.comp φ))
    (keep : ∀ k Λ' (G' : Ground Λ') φ Λ'' (G'' : Ground Λ'') ψ, G'.IsIteratedLimit G'' ψ → P k Λ' G' φ →
      P k Λ'' G'' (ψ.comp φ)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ ∀ k, P k Λ' G' φ := by
  obtain _ | _ := isEmpty_or_nonempty κ
  · exact ⟨_, G, _, .refl, isEmptyElim⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat κ
  let Stage := Σ' (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ
  let R (x y : Stage) : Prop := ∃ ψ, x.2.1.IsIteratedLimit y.2.1 ψ ∧ ψ.comp x.2.2.1 = y.2.2.1
  have step (n : ℕ) (x : Stage) : ∃ y : Stage, R x y ∧ P (e n) y.1 y.2.1 y.2.2.1 := by
    obtain ⟨_, G'', ψ, later, p⟩ := reach (e n) _ _ _ x.2.2.2
    exact ⟨⟨_, G'', _, x.2.2.2.trans later⟩, ⟨ψ, later, rfl⟩, p⟩
  choose next step using step
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Stage, ∀ n, x (n + 1) = next n (x n) :=
    ⟨fun n => Nat.rec ⟨_, G, _, .refl⟩ next n, fun _ => rfl⟩
  have succ (n) := hx n ▸ step n (x n)
  have chain (m n) (le : m ≤ n) : R (x m) (x n) := by
    induction n, le using Nat.le_induction with
    | base => exact ⟨_, .refl, rfl⟩
    | succ n _ ih =>
      obtain ⟨φ, h, eq⟩ := ih
      obtain ⟨ψ, k, eq'⟩ := (succ n).1
      exact ⟨_, h.trans k, by rw [← eq', ← eq]; rfl⟩
  obtain ⟨Λ', D, G', ⟨L⟩⟩ := Scales.ultrapower.exists_limit fun n => (x n).2.1
  refine ⟨Λ', G', _, L.later_limit (by simp) (.of_forall fun n => (x n).2.2.2), onto.forall.2 fun m => ?_⟩
  obtain ⟨ψ, later, eq⟩ := L.exists_isIteratedLimit_comp_eq (G₁ := (x (m + 1)).2.1) (x (m + 1)).2.2.1 (fun n => (x n).2.2.1) <|
    ((eventually_ge_atTop (m + 1)).filter_mono Scales.ultrapower_le).mono fun n le => ⟨le_rfl, chain _ _ le⟩
  exact eq ▸ keep _ _ _ _ _ _ _ later (succ m).2

end FontaineMazurTheory
