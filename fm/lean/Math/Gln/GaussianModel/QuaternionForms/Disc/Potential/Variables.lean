import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open scoped ENNReal NNReal

variable {F D B R R' A ι κ : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing R] [NRing R'] [NRing A]
  {c : Const F →ᵣ B} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {e : Const F →ᵣ A}

structure Vars (c : Const F →ᵣ B) (d : Const F →ᵣ R) (ι : Type) where
  alg : B →ᵣ R
  alg_const (a : Const F) : alg (c a) = d a
  var : ι → Point d
  generate : alg.range ⊔ ⨆ i, (var i).hom.range = ⊤
  exists_lift {A : Type} [NRing A] {e : Const F →ᵣ A} (β : B →ᵣ A) (x : ι → Point e) : (∀ a, β (c a) = e a) →
    ∃ φ : R →ᵣ A, (∀ b, φ (alg b) = β b) ∧ ∀ i a, φ (var i a) = x i a

namespace Vars

attribute [simp] alg_const
variable (V : Vars c d ι)

@[simps] def old (y : Point c) : Point d := ⟨V.alg.comp y.hom, by simp⟩

def lift (β : B →ᵣ A) (x : ι → Point e) (h : ∀ a, β (c a) = e a := by simp) : R →ᵣ A := (V.exists_lift β x h).choose

@[simp] theorem lift_alg (β : B →ᵣ A) (x : ι → Point e) (h b) : V.lift β x h (V.alg b) = β b := (V.exists_lift β x h).choose_spec.1 b
@[simp] theorem lift_var (β : B →ᵣ A) (x : ι → Point e) (h i a) : V.lift β x h (V.var i a) = x i a := (V.exists_lift β x h).choose_spec.2 i a
@[simp] theorem extendedPoint_move (S : Scaling F D) (σ) (y : Point c) : V.old (S.move σ y) = S.move σ (V.old y) := rfl

theorem mem {Q : Subring R} (h : ∀ b, V.alg b ∈ Q) (k : ∀ i a, V.var i a ∈ Q) (r : R) : r ∈ Q := by
  let s := range V.alg ∪ ⋃ i, range (V.var i).hom
  have l : ⊤ ≤ NSubring.closure s := V.generate.ge.trans <|
    sup_le (fun _ m => NSubring.subset_closure (.inl m)) (iSup_le fun i _ m => NSubring.subset_closure (.inr (mem_iUnion.2 ⟨i, m⟩)))
  have m : r ∈ (NSubring.closure s).toSubring := l trivial
  rw [NSubring.toSubring_closure] at m
  · exact Subring.closure_le.2 (union_subset (range_subset_iff.2 h) (iUnion_subset fun i => range_subset_iff.2 (k i))) m
  · rintro g _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
    exacts [.inl ⟨g • a, by simp⟩, .inr (mem_iUnion.2 ⟨i, g • a, by simp⟩)]

theorem hom_ext {φ ψ : R →ᵣ A} (h : ∀ b, φ (V.alg b) = ψ (V.alg b)) (k : ∀ i a, φ (V.var i a) = ψ (V.var i a)) : φ = ψ :=
  NHom.ext (V.mem (Q := φ.toRingHom.eqLocus ψ.toRingHom) h k)

private theorem eq_top {φ : B →ᵣ R} {x : ι → Point d} (h : ∀ Q : Subring R, (∀ b, φ b ∈ Q) → (∀ i a, x i a ∈ Q) → ∀ r, r ∈ Q) :
    φ.range ⊔ ⨆ i, (x i).hom.range = ⊤ :=
  top_unique fun r _ => h (φ.range ⊔ ⨆ i, (x i).hom.range).toSubring (fun b => le_sup_left (a := φ.range) ⟨b, rfl⟩)
    (fun i a => le_sup_right (a := φ.range) (le_iSup (fun i => (x i).hom.range) i ⟨a, rfl⟩)) r

abbrev move (S : Scaling F D) (σ : ι → D) : R →ᵣ R := V.lift V.alg fun i => S.move (σ i) (V.var i)

def spaces (K : Set (Pt B)) : Set (Pt R) := {p | p.comap V.alg ∈ K ∧ ∀ i, 0 < (V.var i).depthAt p}

def space (y : Pt B) : Set (Pt R) := V.spaces {y}

theorem mem_space {y p} : p ∈ V.space y ↔ p.comap V.alg = y ∧ ∀ i, 0 < (V.var i).depthAt p := .rfl

@[simps] def trans (W : Vars d d' κ) : Vars c d' (κ ⊕ ι) where
  alg := W.alg.comp V.alg
  alg_const := by simp
  var := Sum.elim W.var fun i => W.old (V.var i)
  generate := eq_top fun Q h k => W.mem (V.mem (Q := Q.comap W.alg.toRingHom) h fun i => k (.inr i)) fun i => k (.inl i)
  exists_lift β x h := ⟨W.lift (V.lift β (x ∘ .inr) h) (x ∘ .inl) fun a => by rw [← V.alg_const, lift_alg, h], by simp⟩

variable (c) in
abbrev Ext := RTensor₂ c (𝒪.ofConst F)

variable (c) in
@[simps] def tensor : Vars c ((RTensor₂.inl c (𝒪.ofConst F)).comp c) Unit where
  alg := RTensor₂.inl _ _
  alg_const _ := rfl
  var _ := ⟨RTensor₂.inr _ _, by simp⟩
  generate := eq_top fun _ h k => RTensor₂.mem h (k ())
  exists_lift β x h := ⟨RTensor₂.lift β (x ()).hom (by simpa using h), by simp⟩

variable (F) in
@[simps] def conf {μ : Type} (f : κ ⊕ ι ≃ μ) : Vars (ConfigurationRing.base F κ) (ConfigurationRing.base F μ) ι where
  alg := ConfigurationRing.lift fun k => ConfigurationRing.var F (f (.inl k))
  alg_const := by simp
  var i := ConfigurationRing.var F (f (.inr i))
  generate := eq_top fun Q h k => RTensor.mem (c := fun _ : μ => 𝒪.ofConst F) (fun a => show ConfigurationRing.base F μ a ∈ Q by simpa using h (ConfigurationRing.base F κ a)) <|
    f.surjective.forall.2 (Sum.rec (fun j a => show ConfigurationRing.var F _ a ∈ Q by simpa using h (ConfigurationRing.var F j a)) k)
  exists_lift β x h := ⟨ConfigurationRing.lift (Sum.elim (fun k => ⟨β.comp (ConfigurationRing.var F k).hom, by simpa using h⟩) x ∘ f.symm),
    fun b => by rw [← NHom.comp_apply]; congr 1; ext <;> simp [h], by simp⟩

variable (F κ) in
abbrev option : Vars (ConfigurationRing.base F κ) (ConfigurationRing.base F (Option κ)) Unit := conf F (Equiv.optionEquivSumPUnit κ).symm

variable (V : Vars c d Unit)

abbrev t : Pt R → ℝ≥0∞ := (V.var ()).depthAt

def point (y : Pt B) (z : Point c) : Pt R := y.comap (V.lift (.id B) fun _ => z)

structure HasMass (K : Set (Pt B)) (w : Pt R → ℝ≥0∞) (n : ℝ) : Prop where
  nonneg : 0 ≤ n
  isPot : IsPot (V.spaces K) w
  tendsto : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ V.spaces K, V.t p ≤ δ → w p ∈ Icc (.ofReal (n - ε) * V.t p) (.ofReal (n + ε) * V.t p)

end Vars
end QuaternionForms
