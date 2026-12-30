import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.OperatorRings

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {L L' : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {a : L.Map ι κ} {b : L.Map μ ν} {Z : L.Sub μ}

theorem app_comm (a : L.Map ι κ) (f : Mat μ ν) (x : ι → μ → L.M) (k : κ) : f.app (fun m => a (x · m) k) = fun n => a (fun i => f.app (x i) n) k := by
  ext n
  refine (f.app_natural (.mk' (fun z => a z k) (by simp)) (fun m i => x i m) n).trans (congrArg (a · k) (funext fun i => ?_))
  exact (f.app_natural (Pi.evalAddMonoidHom (fun _ => L.M) i) (fun m i => x i m) n).symm

def Preserves (a : L.Map ι κ) : Class L where
  Mem {μ} _ Z := ∀ x : ι → μ → L.M, (∀ i, x i ∈ Z) → ∀ k, (fun m => a (x · m) k) ∈ Z
  top _ _ _ := trivial
  inf h h' x m k := ⟨h x (fun i => (m i).1) k, h' x (fun i => (m i).2) k⟩
  map h x m k := by
    choose y n e using fun i => mem_map.1 (m i)
    exact mem_map.2 ⟨_, h y n k, by simp only [app_comm, e]⟩
  comap h x m k := by rw [mem_comap, app_comm]; exact h _ m k

theorem preserves_iff_le : Preserves a Z ↔ Z.right ι ≤ (a.left μ).preimage (Z.right κ) :=
  ⟨fun h x m => by simpa using h _ (mem_right.1 m), fun h x m => by simpa using h (x := fun p => x p.1 p.2) (mem_right.2 m)⟩

theorem pow_le_of_preserves {E : L.Sub Unit} (h : Preserves a E) : E.pow ι ≤ a.preimage (E.pow κ) := fun x m => by simpa using h _ (mem_pow.1 m)

theorem tens_inf_left_ker (a : L.Map ι κ) (X : L.Sub ι) (Z : L.Sub μ) : X.tens Z ⊓ (a.left μ).ker = (X ⊓ a.ker).tens Z := by
  ext; simp [funext_iff, forall_and, forall_comm (α := κ) (β := μ), and_right_comm]

def preserving (Z : L.Sub μ) : OpRing L where
  Mem a := Preserves a Z
  ofMat f := preserves_iff_le.2 fun x m => by simpa using right_le_comap Z f m
  comp h k x m := h _ (k x m)
  pair h k x m := by simpa using ⟨h x m, k x m⟩

theorem preserves_graph : Preserves a b.graph ↔ ∀ (x : ι → μ → L.M) k n, b (fun m => a (x · m) k) n = a (fun i => b (x i) n) k := by
  refine ⟨fun h x k => congrFun (Lin.Map.mem_graph.1 (h (fun i => Sum.elim (x i) (b (x i))) (fun _ => Lin.Map.mem_graph.2 rfl) k)), fun h x m k => ?_⟩
  simp only [Lin.Map.mem_graph] at m ⊢
  ext n; simp only [h fun i m => x i (.inl m), m]

theorem preserves_symm (h : Preserves a b.graph) : Preserves b a.graph := preserves_graph.2 fun x n k => (preserves_graph.1 h (fun i m => x m i) k n).symm

theorem preserves_iff_comp : Preserves a b.graph ↔ (b.right κ).comp (a.left μ) = (a.left ν).comp (b.right ι) :=
  preserves_graph.trans ⟨fun h => by ext x p; simpa using h (fun i m => x (i, m)) _ _, fun h x k n => by simpa using congr($h (fun p => x p.1 p.2) (k, n))⟩

theorem preserves_of_rel {φ : OpHom L L'} {a' b'} (r : φ.Rel a a') (s : φ.Rel b b') (h : Preserves a b.graph) : Preserves a' b'.graph :=
  preserves_iff_comp.2 (φ.unique (φ.comp s.right r.left) (preserves_iff_comp.1 h ▸ φ.comp r.left s.right))

section
variable [Ranked L]

theorem rk_graph_inf_prod (a : L.Map ι κ) (X : L.Sub ι) (Y : L.Sub κ) : rk (a.graph ⊓ X.prod Y) = rk (X ⊓ a.preimage Y) := by
  rw [← rk_map_eq (f := .fst) fun v m z => ?_]
  · congr 1; ext x; simp [mem_map_fst, Lin.Sub.Rel, Lin.Map.mem_graph, -mem_map]
  · have := Lin.Map.mem_graph.1 m.1
    rw [Mat.pull_app] at z; rw [z, map_zero] at this
    exact funext (Sum.rec (congrFun z) (congrFun this.symm))

theorem rk_graph_tens (a : L.Map ι κ) (Z : L.Sub μ) : rk (a.graph.tens Z) = rk (Z.right ι ⊓ (a.left μ).preimage (Z.right κ)) := by
  rw [← rk_graph_inf_prod, ← rk_reindex (.sumProdDistrib ι κ μ)]; congr 1
  ext x; simpa [Lin.Map.mem_graph, funext_iff] using fun _ _ => forall_comm

theorem rk_tens_comm (X : L.Sub ι) (Y : L.Sub κ) : rk (X.tens Y) = rk (Y.tens X) := by
  rw [← rk_reindex (.prodComm ι κ)]; congr 1; ext; simp [and_comm]

theorem preserves_iff_rk : Preserves a Z ↔ rk a.graph * rk Z ≤ rk (a.graph.tens Z) := by
  rw [preserves_iff_le, rk_graph_tens, Lin.Map.rk_graph, ← rk_right]
  exact ⟨fun h => by rw [inf_eq_left.2 h], fun h => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left h)⟩

end

variable [Sited L] {R : Set Site} {X : L.Sub ι} {Y : L.Sub κ} {g k : Perm Site}

theorem inv_fix (f : ∀ s ∈ R, g s = s) : ∀ s ∈ R, g⁻¹ s = s := fun s m => g.symm_apply_eq.2 (f s m).symm

theorem of_copy (c : R.Countable) (p : L.Sub ι → L.Sub κ → Prop) (inv : ∀ g X Y, p (perm g X) (perm g Y) → p X Y) (i : IndepOver R X Y)
    (f : ∀ s ∈ R, g s = s) (i' : IndepOver R (perm g X) Y) (h : p (perm g X) Y) : p X Y := by
  obtain ⟨k, -, e, e'⟩ := i.symm.exists_conj c f i'.symm
  exact inv k _ _ (by rwa [e, e'])

variable (R) in
def Commuting (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∀ ⦃g k : Perm Site⦄, (∀ s ∈ R, g s = s) → (∀ s ∈ R, k s = s) →
  IndepOver R (perm g X) (perm k Y) → rk X * rk Y ≤ rk ((perm g X).tens (perm k Y))

namespace Commuting

theorem le (h : Commuting R X Y) (i : IndepOver R X Y) : rk X * rk Y ≤ rk (X.tens Y) := by simpa [i] using @h 1 1

theorem symm (h : Commuting R X Y) : Commuting R Y X := fun _ _ f f' i => by rw [mul_comm, rk_tens_comm]; exact h f' f i.symm

protected theorem perm (h : Commuting R X Y) (f : ∀ s ∈ R, g s = s) : Commuting R (perm g X) Y := fun a b p q i => by
  rw [← perm_mul] at i ⊢; simpa using h (g := a * g) (by simp +contextual [f, p]) q i

theorem of_perm (h : Commuting R (perm g X) Y) (f : ∀ s ∈ R, g s = s) : Commuting R X Y := by simpa using h.perm (inv_fix f)

theorem of_le (c : R.Countable) (i : IndepOver R X Y) (h : rk X * rk Y ≤ rk (X.tens Y)) : Commuting R X Y := fun g k f f' j => by
  simpa using of_copy c (fun X Y => rk X * rk Y ≤ rk (X.tens Y)) (by simp [← perm_tens]) j (g := k * g⁻¹)
    (fun s m => by rw [Perm.mul_apply, inv_fix f s m, f' s m]) (by simpa [perm_mul] using i.perm f') (by simpa [perm_mul, ← perm_tens] using h)

theorem iff_eventually (c : R.Countable) : Commuting R X Y ↔ ∀ᶠ g in freshPerms R, rk X * rk (perm g Y) ≤ rk (X.tens (perm g Y)) := by
  have e := eventually_indepOver R X Y
  refine ⟨fun h => (e.and (eventually_fix R)).mono fun g k => (h.symm.perm k.2).symm.le k.1, fun h => ?_⟩
  obtain ⟨g, f, i, l⟩ := exists_freshPerm c (e.and h)
  exact ((of_le c i l).symm.of_perm f).symm

end Commuting

theorem Commuting.of_off {L : Lin} [Tensor L] {X : L.Sub ι} {Y : L.Sub κ} (o : On Rᶜ X) : Commuting R X Y := fun g k f _ ⟨T, x, y⟩ => by
  have : On Rᶜ (perm g X) := by simpa only [g.image_compl, Site.image_of_fix f] using On.image o g
  simp [rk_tens (On.indep (On.inter x this) y (by grind))]

def commutant (c : R.Countable) (𝒜 : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop) : OpRing L :=
  have e {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : L.Map ι κ} {Z : L.Sub μ} :
    Commuting R a.graph Z ↔ ∀ᶠ g in freshPerms R, (preserving (perm g Z)).Mem a := by simp only [Commuting.iff_eventually c, preserving, preserves_iff_rk]
  { Mem a := ∀ {μ : Type} [Finite μ] {Z : L.Sub μ}, 𝒜 Z → Commuting R a.graph Z
    ofMat f _ _ _ _ := e.2 (.of_forall fun _ => OpRing.ofMat _ f)
    comp h k _ _ _ z := e.2 (((e.1 (h z)).and (e.1 (k z))).mono fun _ m => OpRing.comp _ m.1 m.2)
    pair h k _ _ _ z := e.2 (((e.1 (h z)).and (e.1 (k z))).mono fun _ m => OpRing.pair _ m.1 m.2) }

variable (R) in
def _root_.RankTwoForms.OpRing.Commutes (P : OpRing L) : Prop :=
  ∀ {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {a : L.Map ι κ} {b : L.Map μ ν}, P.Mem a → P.Mem b → Commuting R a.graph b.graph

variable (R) in
def _root_.RankTwoForms.OpRing.HasCopies (P : OpRing L) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {g : Perm Site}, (∀ s ∈ R, g s = s) → P.Mem a → P.Mem ((perm g).onMap a)

theorem exists_ring (c : R.Countable) (𝒜 : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}, 𝒜 X → 𝒜 Y → Commuting R X Y) :
    ∃ P : OpRing L, P.Commutes R ∧ P.HasCopies R ∧ ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ}, 𝒜 a.graph → P.Mem a :=
  ⟨commutant c fun X => ∀ {μ : Type} [Finite μ] {Z : L.Sub μ}, 𝒜 Z → Commuting R X Z, fun a b => a fun z => b (h z),
    fun f a _ _ _ z => by simpa using (a z).perm f, fun a _ _ _ z => (z a).symm⟩

end RankTwoForms.Eigen
