import Gln.GaussianModel.RationalPoints.Elliptic.Defs

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Filter
variable {k : Type} [Field k] {ι κ I : Type} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {l : Filter I}

variable (k V l) in
def negligible : Submodule k (∀ i, V i) :=
  ⟨⟨⟨{x | ∀ᶠ i in l, x i = 0}, fun a b => (Eventually.and a b).mono (by simp +contextual)⟩, by simp⟩, fun _ _ a => Eventually.mono a (by simp +contextual)⟩

variable (k l) in
def column : (∀ i, ι → V i) →ₗ[k] ι → _ ⧸ negligible k V l :=
  .pi fun a => Submodule.mkQ _ ∘ₗ .pi fun i => .proj a ∘ₗ LinearMap.proj (φ := fun i => ι → V i) i

theorem column_surjective : Function.Surjective (column k (ι := ι) (V := V) l) := fun x => ⟨fun i a => (x a).out i, funext fun a => (x a).out_eq⟩

theorem column_eq {x y : ∀ i, ι → V i} [Finite ι] : column k l x = column k l y ↔ ∀ᶠ i in l, x i = y i := by
  simp [funext_iff, column, Submodule.Quotient.eq]; simp [negligible, sub_eq_zero]

theorem act_column [Finite ι] (f : Matrix κ ι k) (x : ∀ i, ι → V i) : act f (column k l x) = column k l fun i => act f (x i) := by
  have := Fintype.ofFinite ι
  ext a; exact (act_natural f (fun b i => x i b) (negligible k V l).mkQ a).trans (congrArg (negligible k V l).mkQ (by ext; simp [act_apply]))

variable (l) in
def germ (T : ∀ i, Submodule k (ι → V i)) : Submodule k (ι → _ ⧸ negligible k V l) := (Submodule.pi .univ T).map (column k l)

theorem mem_germ [Finite ι] {T : ∀ i, Submodule k (ι → V i)} {x} : column k l x ∈ germ l T ↔ ∀ᶠ i in l, x i ∈ T i := by
  classical
  exact ⟨fun ⟨y, m, e⟩ => (column_eq.1 e).mono fun i e => e ▸ m i trivial, fun h =>
    ⟨fun i => if x i ∈ T i then x i else 0, fun i _ => by dsimp; split <;> simp [*], column_eq.2 (h.mono (by simp +contextual))⟩⟩

theorem map_germ [Finite ι] (f : Matrix κ ι k) (T : ∀ i, Submodule k (ι → V i)) : (germ l T).map (actₗ _ f) = germ l fun i => (T i).map (actₗ _ f) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, fun i h => ⟨_, m i h, rfl⟩, (act_column ..).symm⟩
  · rintro _ ⟨y, m, rfl⟩
    choose x m e using fun i => m i trivial
    exact ⟨_, ⟨x, fun i _ => m i, rfl⟩, (act_column ..).trans (congrArg _ (funext e))⟩

theorem germ_le [Finite ι] {T T' : ∀ i, Submodule k (ι → V i)} : germ l T ≤ germ l T' ↔ ∀ᶠ i in l, T i ≤ T' i := by
  have c i : ∃ x ∈ T i, x ∈ T' i → T i ≤ T' i := by by_contra! n; exact (n 0 (zero_mem _)).2 fun x m => (n x m).1
  choose x m c using c
  exact ⟨fun h => (mem_germ.1 (h (mem_germ.2 (.of_forall m)))).mono c, fun h _ ⟨y, m, e⟩ => e ▸ mem_germ.2 (h.mono fun i h => h (m i trivial))⟩

end GaussianFoundations.Points.Pencils
