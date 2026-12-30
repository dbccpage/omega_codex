import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Defs
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.ApproximateExactness

universe u v

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees ZeroObject

variable {ι ι' κ κ' : Type} [DecidableEq κ] [DecidableEq κ'] {n n' m : ℕ} {d : (κ' → ℕ) →+ κ → ℕ}

section
variable {A : Nets κ n} {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {S : ι → A.Parts} {M N P : A.Mod C} {c : ℝ}

theorem _root_.SteinbergForms.Lifting.Forms.Parts.pow_mem (S : A.Parts) (k : ℕ) : S.ϖ ^ k ∈ A.sec 0 := by
  induction k with
  | zero => simpa using A.one_mem
  | succ k h => simpa [pow_succ] using A.mul_mem h S.ϖ_mem

theorem _root_.SteinbergForms.Lifting.Forms.Parts.pow_hom (S : A.Parts) (k : ℕ) (a) : S.ϖ ^ k ∈ A.degrees.hom a a := Forms.mem_hom (S.pow_mem k)

theorem Tors.map {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] {N : A.Mod C} (h : Tors S N) (F : C ⥤ D) [F.Additive] :
    Tors S (N.map F) := fun i => (h i).imp fun _ z a => by simp [z a]

theorem Tors.sub (h : Tors S N) (u : M ⟶ N) [Mono u] : Tors S M := fun i => (h i).imp fun k z a => Mod.act_eq_zero_of_mono u ((S i).pow_hom k a) (z a)

theorem Tors.quot (h : Tors S M) (u : M ⟶ N) [Epi u] : Tors S N := fun i => (h i).imp fun k z a => Mod.act_eq_zero_of_epi u ((S i).pow_hom k a) (z a)

theorem Tors.ext (h : Tors S N) : M.Ext N P → Tors S M ∧ Tors S P := fun ⟨u, v, s⟩ => have := s.mono; have := s.epi; ⟨h.sub u, h.quot v⟩

instance : (Tors (C := C) S).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun _ => ⟨0, fun a => (Mod.isZero_iff.1 (isZero_zero _) a).eq_of_src ..⟩⟩
  prop_of_mono u _ h := h.sub u
  prop_of_epi u _ h := h.quot u
  prop_X₂_of_shortExact {T} s p q i := by
    obtain ⟨⟨k, p⟩, l, q⟩ := And.intro (p i) (q i)
    refine ⟨k + l, fun a => ?_⟩
    rw [pow_add, T.X₂.act_mul ((S i).pow_hom k a) ((S i).pow_hom l a)]
    exact (Mod.isShort_of s a).2.exact.comp_eq_zero (by simp [T.g.comm ((S i).pow_hom l a), q]) (by simp [← T.f.comm ((S i).pow_hom k a), p])

theorem kills_map {I} (h : N.Kills I) (F : C ⥤ D) [F.Additive] : (N.map F).Kills I := fun a d s m => by simp [h a d s m]

theorem kills_sub {S : A.Parts} {p} (h : N.Kills (S.ideal p)) (u : M ⟶ N) [Mono u] : M.Kills (S.ideal p) :=
  fun a d s m => Mod.act_eq_zero_of_mono u (Forms.mem_hom ((S.isIdeal p).le d m)) (h a d s m)

section
variable [SemiLength C] {M : A.Mod D}

theorem Tors.of_ranks [Length D] (h : Tors S N) (e : M.ranks = c • N.ranks) : Tors S M :=
  fun i => (h i).imp fun k z a => Mod.act_of_ranks e ((S i).pow_hom k a) (z a)

theorem kills_of_ranks [Length D] {S : A.Parts} {p} (h : N.Kills (S.ideal p)) (e : M.ranks = c • N.ranks) : M.Kills (S.ideal p) :=
  fun a d s m => Mod.act_of_ranks e (Forms.mem_hom ((S.isIdeal p).le d m)) (h a d s m)

variable [Fintype κ] [SemiLength D] (e : M.ranks = c • N.ranks) (W : ℕ)
include e

theorem size_of_ranks : A.size W M = c * A.size W N := by simp only [size, Mod.len_of_ranks e, mul_sum]

theorem defect_of_ranks : A.defect W M = c * A.defect W N := by simp only [defect, Mod.homology_of_ranks e (A.isChain _ _), mul_sum]

end

variable [Fintype κ] {A' : Nets κ' n'} {f : A'.Hom A d m}

theorem Hom.Keeps.depth {S' : A'.Parts} {S : A.Parts} (h : f.Keeps S' S) {C : Type*} [Category* C] [Preadditive C] {N : A.Mod C} (t : N.Torsion S.ϖ) :
    ∃ k : ℕ, ∀ a, N.act a a (f.φ (S'.ϖ ^ k)) = 0 := by
  obtain ⟨⟨k, r, m, e⟩, l, z⟩ := And.intro h.ϖ t
  have : r ^ l ∈ A.sec 0 := by clear z; induction l with | zero => simpa using A.one_mem | succ l h => simpa [pow_succ] using A.mul_mem h m
  refine ⟨k * l, fun a => ?_⟩
  simp only [map_pow, pow_mul, e, (S.ϖ_comm r).mul_pow]
  rw [N.act_mul (S.pow_hom l _) (Forms.mem_hom this), z, comp_zero]

theorem Hom.Keeps.torsion {S' : A'.Parts} {S : A.Parts} (h : f.Keeps S' S) {C : Type*} [Category* C] [Preadditive C] {N : A.Mod C} (t : N.Torsion S.ϖ) (c) :
    ((f.res c).obj N).Torsion S'.ϖ := (h.depth t).imp fun _ z _ => z _

theorem Hom.Keeps.kills {S' : A'.Parts} {S : A.Parts} (h : f.Keeps S' S) {p} (t : N.Kills (S.ideal p)) (c) : ((f.res c).obj N).Kills (S'.ideal p) :=
  fun a b s m => by have := t (c + d a) _ _ (h.ideal m); rwa [add_assoc, ← map_add] at this

theorem Hom.isShort (f : A'.Hom A d m) {u : M ⟶ N} {v : N ⟶ P} (h : Mod.IsShort u v) (c) : Mod.IsShort ((f.res c).map u) ((f.res c).map v) := fun _ => h _

variable [SemiLength C] {V W : ℕ}

theorem defect_le (l : V ≤ W) (N : A.Mod C) : V * A.defect V N ≤ W * A.defect W N :=
  mul_le_mul (Nat.cast_le.2 l) (A.defect_mono N l) (A.defect_nonneg ..) W.cast_nonneg

theorem size_le (l : V ≤ W) (N : A.Mod C) : V * A.size V N ≤ W * A.size W N :=
  mul_le_mul (Nat.cast_le.2 l) (A.size_mono N l) (A.size_nonneg ..) W.cast_nonneg

theorem mul_defect_le {k : ℕ} (l : k * V + V ≤ W) (N : A.Mod C) : k * (V * A.defect V N) ≤ W * A.defect W N :=
  mul_assoc (k : ℝ) .. ▸ mul_le_mul (mod_cast le_of_add_le_left l) (A.defect_mono N (le_of_add_le_right l)) (A.defect_nonneg ..) W.cast_nonneg

theorem mul_size_le {k : ℕ} (l : k * V + V ≤ W) (N : A.Mod C) : k * (V * A.size V N) ≤ W * A.size W N :=
  mul_assoc (k : ℝ) .. ▸ mul_le_mul (mod_cast le_of_add_le_left l) (A.size_mono N (le_of_add_le_right l)) (A.size_nonneg ..) W.cast_nonneg

theorem Adds.mono {F : A.Mod C → ℝ} (h : Adds S V F) (l : V ≤ W) : Adds S W F :=
  ⟨fun t => (h.abs_le t).trans (size_le l _), fun {M _ P} t e => (h.ext t e).trans (by linarith [defect_le l M, defect_le l P])⟩

theorem Valid.mono {F : A.Mod C → ℝ} {ν} (h : Valid S ν V F) (l : V ≤ W) : Valid S ν W F :=
  ⟨h.1.mono l, fun t k => (h.side t k).trans (defect_le l _)⟩

theorem Long.mono {F : A.Mod C → ℝ} (h : Long S V F) (l : V ≤ W) : Long S W F := fun k N P t e => (h k N P t e).trans <| by
  simp only [mul_add, mul_sum (range k)]; exact add_le_add (defect_le l _) (sum_le_sum fun _ _ => defect_le l _)

theorem defect_chain {k} {N P : ℕ → A.Mod C} (h : ∀ j < k, (P j).Ext (N j) (N (j + 1))) (W) :
    A.defect W (N 0) ≤ A.defect W (N k) + ∑ j ∈ range k, A.defect W (P j) := by
  induction k with
  | zero => simp
  | succ k ih => obtain ⟨_, _, s⟩ := h k k.lt_succ_self; rw [sum_range_succ]; linarith [ih fun j l => h j (by omega), A.defect_short W s]

omit [Fintype κ] [SemiLength C] in
theorem Tors.chain {k} {N P : ℕ → A.Mod C} (t : Tors S (N 0)) (h : ∀ j < k, (P j).Ext (N j) (N (j + 1))) : ∀ j ≤ k, Tors S (N j)
  | 0, _ => t
  | j + 1, l => ((t.chain h j (by omega)).ext (h j l)).2

end

variable {A : ℕ → Nets κ n} {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] {e : ℕ → ℝ}
  {M N P : ∀ i, (A i).Mod (C i)} {u : ∀ i, M i ⟶ N i} {v : ∀ i, N i ⟶ P i}

theorem Regular.grid [Fintype κ] (h : Regular e N) (W a) : Tiny e fun i => (A i).grid.defect W (N i) a :=
  .sum fun d _ => .sum fun k _ => by simpa only [add_assoc] using h (a + d) k

theorem Regular.net [Fintype κ] (h : Regular e N) {r a} {y : ∀ i, Fin r → (A i).B} (k : ∀ i, (A i).grid.IsNet m a (y i)) (c) :
    Tiny e fun i => (N i).homology (fun j => c + a j) (y i) := by
  obtain ⟨W, l⟩ := Grid.homology_le.{u, v} κ n r m
  have k (i) : (A i).grid.IsNet m (fun j => a j + c) (y i) := ⟨(A i).grid.isChain_add (k i).1 c, fun t => ((k i).generates t).imp fun _ p =>
    ⟨p.1, p.2.1, fun t j l => by simpa only [add_right_comm] using (A i).grid.hom_le c (p.2.2 t j l)⟩⟩
  simp only [add_comm c]
  exact .of_le (.mul (.sum fun _ _ => h.grid ..) _) (fun i => Mod.homology_nonneg _ (k i).1) fun i => l _ (N i) (k i)

theorem Regular.res [Fintype κ] (h : Regular e N) {A' : ℕ → Nets κ' n'} (f : ∀ i, (A' i).Hom (A i) d m) (c) : Regular e fun i => ((f i).res c).obj (N i) :=
  fun a k => (h.net (fun i => (f i).net k) (c + d a)).congr fun i =>
    congrArg ((N i).homology · fun t => (f i).φ ((A' i).x k t)) (funext fun j => by rw [map_add, add_assoc] : (fun j => c + d (a + Pi.single k j)) = _)

def NearIso (e : ℕ → ℝ) (u : ∀ i, M i ⟶ N i) : Prop := ∀ a, Tiny e fun i => isoError ((u i).app a)

theorem NearIso.regular (h : NearIso e u) : Regular e M ↔ Regular e N := forall₂_congr fun a k =>
  have := (Tiny.sum fun _ _ => h _).of_abs_le fun i => Mod.abs_homology_sub_le ((A i).isChain a k) (u i)
  ⟨fun p => (p.sub this).congr (by simp), fun p => (p.add this).congr (by simp)⟩

theorem nearIso_iff : NearIso e u ↔ (Null e fun i => kernel (u i)) ∧ Null e fun i => cokernel (u i) := by
  have z (i a) : isoError ((u i).app a) = len ((kernel (u i)).obj a) + len ((cokernel (u i)).obj a) := by
    rw [isoError_eq, Mod.len_kernel, Mod.len_cokernel]; ring
  simp only [NearIso, z]
  exact ⟨fun h => ⟨fun a => (h a).of_le (by simp) (by simp), fun a => (h a).of_le (by simp) (by simp)⟩, fun h a => (h.1 a).add (h.2 a)⟩

theorem NearShort.exists (h : NearShort e u v) : ∃ (M' P' : ∀ i, (A i).Mod (C i)) (f : ∀ i, M i ⟶ M' i) (u' : ∀ i, M' i ⟶ N i) (v' : ∀ i, N i ⟶ P' i)
    (g : ∀ i, P' i ⟶ P i), (∀ i, Mod.IsShort (u' i) (v' i)) ∧ NearIso e f ∧ NearIso e g ∧ (∀ i, f i ≫ u' i = u i) ∧ ∀ i, v' i ≫ g i = v i := by
  refine ⟨_, _, fun i => kernel.lift _ _ (h.zero i), _, _, fun i => Abelian.factorThruCoimage (v i), fun i => Mod.isShort_cokernel (kernel.ι (v i)),
    ?_, ?_, by simp, by simp⟩ <;> refine fun a => (h.small a).of_le (by simp) fun i => ?_ <;> have := shortError_spec congr(($(h.zero i)).app a)
  · rw [isoError_eq, ← rank_comp_mono _ ((kernel.ι (v i)).app a), ← Mod.comp_app, kernel.lift_ι, Mod.len_kernel]; linarith
  · rw [isoError_eq, rank_of_mono, Mod.len_cokernel, rank_of_mono, Mod.len_kernel]; linarith

theorem NearIso.exists (h : NearIso e u) : ∃ (K I Q : ∀ i, (A i).Mod (C i)) (k : ∀ i, K i ⟶ M i) (p : ∀ i, M i ⟶ I i) (m : ∀ i, I i ⟶ N i)
    (q : ∀ i, N i ⟶ Q i), (∀ i, Mod.IsShort (k i) (p i)) ∧ (∀ i, Mod.IsShort (m i) (q i)) ∧ Null e K ∧ Null e Q ∧ ∀ i, p i ≫ m i = u i :=
  ⟨_, _, _, _, _, _, _, fun i => Mod.isShort_cokernel (kernel.ι (u i)), fun i => Mod.isShort_cokernel (Abelian.factorThruCoimage (u i)), (nearIso_iff.1 h).1,
    fun a => ((nearIso_iff.1 h).2 a).congr fun i => by
      rw [Mod.len_cokernel, Mod.len_cokernel, ← rank_epi_comp ((Abelian.coimage.π (u i)).app a), ← Mod.comp_app, Abelian.coimage.fac], by simp⟩

theorem Regular.cokernels {P : ∀ i, ℕ → (A i).Mod (C i)} {d : ∀ i j, P i j ⟶ P i (j + 1)} (z : ∀ i j, d i j ≫ d i (j + 1) = 0) (h : ∀ j, Regular e (P · j))
    (g : ∀ j a, Tiny e fun i => gap (fun j => (d i j).app a) j) (j) : (Regular e fun i => cokernel (prev (d i) j)) ∧
      NearShort e (fun i => cokernel.desc _ _ (prev_comp (z i) j)) fun i => cokernel.π (prev (d i) (j + 1)) := by
  have s (j) : NearShort e (fun i => cokernel.desc _ _ (prev_comp (z i) j)) fun i => cokernel.π (d i j) :=
    ⟨fun i => desc_comp_π (prev_comp (z i) j), fun a => (g j a).congr fun i => (Mod.shortError_prev (z i) j a).1⟩
  refine ⟨?_, s j⟩
  induction j with
  | zero => exact (NearIso.regular (u := fun i => cokernel.π (0 : P i 0 ⟶ P i 0)) fun a => Tiny.zero.congr fun i => isoError_of_isIso _).1 (h 0)
  | succ j r => exact (s j).right r (h _)

end SteinbergForms.Lifting.Nets
