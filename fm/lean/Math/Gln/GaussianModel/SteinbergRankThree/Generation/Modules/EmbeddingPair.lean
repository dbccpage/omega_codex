import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.MatrixTypes
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Subquotients
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass

variable {Ω N : Lin} [Tensor Ω] [Sited N] {𝔽 F : SubField Ω}

variable (𝔽 F N) in
structure Twin where
  a : SitedFieldEmbedding Ω N
  b : PartialFieldEmb F N
  (𝒜 ℬ : Class N)
  free_a : IsFree 𝒜
  free_b : IsFree ℬ
  mem_a {ι : Type} [Finite ι] (X : Ω.Sub ι) : 𝒜 (a X)
  mem_b {ι : Type} [Finite ι] {X : Ω.Sub ι} : F X → ℬ (b X)
  agree {ι : Type} [Finite ι] {X : Ω.Sub ι} : 𝔽 X → b X = a X

theorem exists_tight {L : Lin} [Tensor L] (α : SitedFieldEmbedding Ω N) (β : SitedFieldEmbedding L N) (h : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), Free (α X)) :
    ∃ (M : Lin) (_ : Sited M) (a : SitedFieldEmbedding Ω M) (b : SitedFieldEmbedding L M), ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι) (Y : L.Sub ι),
      Free (a X) ∧ Free (b Y) ∧ (b Y = a X ↔ β Y = α X) := by
  have sp {A : Lin} [Tensor A] (α : SitedFieldEmbedding A N) {ι : Type} [Finite ι] (X : A.Sub ι) : Sparse ∅ (α X) :=
    .of_field (by simp) (α.toPartialRankEmbedding _) (A := X) (by simp) (by simp)
  have k : IsCommutative ∅ fun {ι} _ (C : N.Sub ι) => (∃ X, α X = C) ∨ ∃ Y, β Y = C := by
    refine ⟨?_, by rintro ι _ _ (⟨X, rfl⟩ | ⟨X, rfl⟩) <;> apply sp, ?_⟩
    · rintro ι _ _ g (⟨X, rfl⟩ | ⟨X, rfl⟩) -; exacts [.inl ⟨_, α.map_perm ..⟩, .inr ⟨_, β.map_perm ..⟩]
    rintro ι κ _ _ _ _ S (⟨X, rfl⟩ | ⟨X, rfl⟩) m x y <;> rw [Set.empty_union] at x y
    · exact h X ⟨S, x, y⟩
    obtain ⟨Y, rfl⟩ | ⟨Y, rfl⟩ := m
    · rw [← tens_comm, rk_reindex, h Y (.symm ⟨S, x, y⟩), mul_comm]
    · rw [β.rk_eq, β.rk_eq, ← Tensor.rk_tens (β.on_iff.1 x) (β.on_iff.1 y), ← β.rk_eq]; simp [tens]
  let T : Class N := k.tight
  have st {ι : Type} [Finite ι] (g) {X : N.Sub ι} (x : T X) : T (perm g X) := fun _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (k.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  let _ := T.stableClassSited st
  let j : SitedFieldEmbedding T.lin N := ⟨T.emb, T.incl_perm st⟩
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : (∃ X, α X = A) ∨ ∃ Y, β Y = A) : T A := fun _ _ _ b ⟨_, x, y⟩ =>
    k.rk_tens b a (On.inr x) (On.inr y)
  have free {ι : Type} [Finite ι] {A : T.lin.Sub ι} (a : (∃ X, α X = j A) ∨ ∃ Y, β Y = j A) : Free A := fun _ _ X ⟨S, x, y⟩ => by
    rw [← j.rk_eq]; simpa [tens] using (show T (j X) from T.incl_mem X) a ⟨S, j.on x, j.on y⟩
  obtain ⟨a, e⟩ := exists_fEmb_lift j α fun _ _ X => ⟨T.toLin (α X) (m (by simp)), rfl⟩
  obtain ⟨b, e'⟩ := exists_fEmb_lift j β fun _ _ X => ⟨T.toLin (β X) (m (by simp)), rfl⟩
  refine ⟨_, _, a, b, fun X Y => ⟨free (.inl ⟨X, (fEmb_congr e X).symm⟩), free (.inr ⟨Y, (fEmb_congr e' Y).symm⟩), ?_⟩⟩
  rw [← fEmb_congr e, ← fEmb_congr e']; exact j.eq_iff.symm

theorem exists_twin [Complete Ω] (l : 𝔽 ≤ F) (h : FlatExt (SubField.inclusion l)) :
    ∃ (N : Lin) (_ : Sited N) (t : Twin N 𝔽 F), ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → t.b X = t.a X → 𝔽 X := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨_, 𝒰, _, K, _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
  obtain ⟨τ, q, -⟩ := e.exists_fEmb
  obtain ⟨Ω', _, _, Λ', _⟩ := exists_fUltra 𝒰 fun _ => Ω
  obtain ⟨N, _, a, b, k⟩ := exists_tight ((MatrixExtension.scalar Ω').comp Λ'.diagonal) ((MatrixExtension.map (Λ.fEmb Λ' fun _ => 𝔽.incl)).comp τ) fun _ => MatrixExtension.free_scalar _
  refine ⟨N, ‹_›, ⟨a, .ofLin b, (a.toPHom ⊤).range, (b.toPHom ⊤).range, by rintro _ _ _ ⟨X, -, rfl⟩; exact (k X ⊥).1,
    by rintro _ _ _ ⟨X, -, rfl⟩; exact (k ⊥ X).2.1, fun _ => ⟨_, trivial, rfl⟩, fun _ => ⟨_, trivial, rfl⟩, fun x => ?_⟩, fun {ι _ X} x e => ?_⟩
  · obtain ⟨X, rfl⟩ := 𝔽.exists_incl x
    refine (k _ (SubField.inclusion l X)).2.2.2 ((congrArg (MatrixExtension.map _ ·) (fEmb_congr q X)).trans ?_)
    simp [SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim _ _ _ (Families.supported_const X)]
  · obtain ⟨-, -, g, -, -, s⟩ := MatrixExtension.shift_eq MatrixExtension.vis (on_univ X)
    rw [← SubField.perm_iff g, ← s, ← 𝔽.range_incl]
    refine Λ.range_of_diagonal Λ' 𝔽.incl (X := MatrixExtension.down (τ (F.toLin X))) ?_
    simpa only [SitedFieldEmbedding.comp_apply, MatrixExtension.map_apply, MatrixExtension.scalar_apply, Emb.eq_iff, MatrixExtension.map_shift] using (k X (F.toLin X)).2.2.1 e

end SteinbergRankThree.CoordinateGeneration.Modules
