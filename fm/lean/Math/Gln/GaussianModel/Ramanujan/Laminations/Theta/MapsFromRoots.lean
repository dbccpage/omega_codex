import Gln.GaussianModel.Ramanujan.Laminations.Theta.Frames

noncomputable section

namespace RamanujanBound.Variety

variable {k : Type} [Field k] {X Y : Variety k} {ι κ : Type} [Fintype κ] {Q : ℕ} {g g' a l : X.G} {b b' : Y.G} {N N' : Y.Mod} {f : Map Y X}

structure Mod.Glues (N : Y.Mod) (s : ι → Y.A) : Prop where
  zero {m : N} : (∀ i, s i • m = 0) → m = 0
  glue (m : ι → N) : (∀ i j, s i • m j = s j • m i) → ∃ n, ∀ i, s i • n = m i

theorem Mod.Glues.ext {s : ι → Y.A} (h : N.Glues s) {m n : N} (e : ∀ i, s i • m = s i • n) : m = n :=
  sub_eq_zero.1 (h.zero fun i => by rw [smul_sub, e, sub_self])

theorem Mod.Glues.mem {s : ι → Y.A} (h : N.Glues s) {d : Y.G} (hs : ∀ i, s i ∈ Y.deg d) {m : N} (e : ∀ i, s i • m ∈ N.deg (d + b)) : m ∈ N.deg b :=
  N.mem_iff_proj.2 (h.ext fun i => by rw [← N.proj_add_smul (hs i), N.proj_of_mem (e i)])

variable (f Q N) in
structure Map.IsRoot (g : X.G) (b : Y.G) (φ : X.A →+ N) : Prop where
  mul (y x : X.A) : φ (y ^ Q * x) = f.ring y • φ x
  mem {l : X.G} {x : X.A} : x ∈ X.deg (Q • l - g) → φ x ∈ N.deg (b + f.deg l)
  zero {l : X.G} {x : X.A} : x ∈ X.deg l → (∀ e, Q • e - g ≠ l) → φ x = 0

namespace Map.IsRoot

variable {φ ψ : X.A →+ N} (h : f.IsRoot Q N g b φ)
include h

theorem ext (h' : f.IsRoot Q N g b' ψ) (e : ∀ l, ∀ x ∈ X.deg (Q • l - g), φ x = ψ x) : φ = ψ := by
  ext x
  induction x using X.O.induction with
  | add x y a b => rw [map_add, map_add, a, b]
  | mem l x m =>
    by_cases! c : ∃ e, Q • e - g = l
    · obtain ⟨l, rfl⟩ := c; exact e l x m
    · rw [h.zero m c, h'.zero m c]

theorem add (h' : f.IsRoot Q N g b ψ) : f.IsRoot Q N g b (φ + ψ) :=
  ⟨by simp [h.mul, h'.mul], fun m => add_mem (h.mem m) (h'.mem m), fun m e => by simp [h.zero m e, h'.zero m e]⟩

theorem root {y : X.A} (hy : y ∈ X.deg (Q • a + g' - g)) (e : f.deg a + b = b') : f.IsRoot Q N g' b' (φ.comp (.mulLeft y)) where
  mul z x := by simp [mul_left_comm y, h.mul]
  mem {l x} m := by
    rw [← e, add_comm _ b, add_assoc, ← map_add]
    exact h.mem (X.mul_mem hy m (by module))
  zero m n := h.zero (X.mul_mem hy m) fun l c => n (l - a) (by linear_combination (norm := module) c)

theorem comp (u : N →ₗ[Y.A] N') (hu : ∀ d, ∀ m ∈ N.deg (b + d), u m ∈ N'.deg (b' + d)) : f.IsRoot Q N' g b' (u.toAddMonoidHom.comp φ) :=
  ⟨by simp [h.mul], fun m => hu _ _ (h.mem m), fun m e => by simp [h.zero m e]⟩

theorem map (u : N ⟶ N') : f.IsRoot Q N' g b (u.hom.toAddMonoidHom.comp φ) := h.comp u.hom fun _ _ => u.map_mem

theorem expand {a' : X.G} {s x : X.A} (F : X.RootFrame κ Q g a a' s) : ∑ α, f.ring (F.θ α x) • φ (F.v α) = f.ring s • φ x := by
  induction x using X.O.induction with
  | add x y a b => simp only [map_add, add_smul, Finset.sum_add_distrib, a, b, smul_add]
  | mem l x m =>
    by_cases! c : ∃ e, Q • e - g = l
    · obtain ⟨l, rfl⟩ := c; simpa [h.mul] using congrArg φ (F.sum_θ m)
    · simp [h.zero m c, F.θ_zero _ m c]

end Map.IsRoot

namespace RootFrames

variable {I : Ideal X.A} (F : X.RootFrames κ ι I Q g) {φ ψ : X.A →+ N}

abbrev vec (v : ι × κ) : X.A := (F.frame v.1).v v.2

variable (f) in
def Solves (m : ι × κ → N) : Prop := ∀ i v, ∑ α, f.ring ((F.frame i).θ α (F.vec v)) • m (i, α) = f.ring (F.s i) • m v

theorem solves (h : f.IsRoot Q N g b φ) : F.Solves f fun v => φ (F.vec v) := fun i _ => h.expand (F.frame i)

variable (S : N.Glues fun i => f.ring (F.s i))
include S

theorem root_ext (h : f.IsRoot Q N g b φ) (h' : f.IsRoot Q N g b' ψ) (e : ∀ v, φ (F.vec v) = ψ (F.vec v)) : φ = ψ :=
  AddMonoidHom.ext fun x => S.ext fun i => by simp only [← h.expand (F.frame i), ← h'.expand (F.frame i), fun α => e (i, α)]

theorem exists_root {m : ι × κ → N} (h : F.Solves f m) (hm : ∀ v, m v ∈ N.deg (b + f.deg F.a)) :
    ∃ φ, f.IsRoot Q N g b φ ∧ ∀ v, φ (F.vec v) = m v := by
  let ψ (i) : X.A →+ N := .mk' (fun x => ∑ α, f.ring ((F.frame i).θ α x) • m (i, α)) (by simp [add_smul, Finset.sum_add_distrib])
  have r (i) : f.IsRoot Q N g (f.deg (F.a + F.a) + b) (ψ i) :=
    ⟨by simp [ψ, RootFrame.θ_mul, mul_smul, Finset.smul_sum],
      fun x => sum_mem fun α _ => N.smul_mem' (f.map_mem ((F.frame i).θ_mem α x)) (hm _) (by simp; abel),
      fun x e => by simp [ψ, (F.frame i).θ_zero _ x e]⟩
  have val (i j α) : ψ i ((F.frame j).v α) = f.ring (F.s i) • m (j, α) := h i (j, α)
  choose φ e using fun x => S.glue (ψ · x) fun i j => by
    simp only [← (r j).expand (F.frame i), val, smul_comm _ (f.ring (F.s j)), ← Finset.smul_sum]; rfl
  refine ⟨.mk' φ fun x y => S.ext (by simp [e]), ⟨fun y x => S.ext fun i => ?_, fun x => ?_, fun x n => S.zero fun i => ?_⟩,
    fun v => S.ext fun i => (e ..).trans (h i v)⟩
  · rw [smul_comm]; simp [e, (r i).mul]
  · exact S.mem (fun i => f.map_mem (F.frame i).s_mem) fun i => by simpa only [AddMonoidHom.mk'_apply, e, add_assoc] using (r i).mem x
  · simp [e, (r i).zero x n]

end RootFrames

end RamanujanBound.Variety
