import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.DualForms
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactComplexes

noncomputable section
namespace GaussianFoundations.Points.Pencils.Mod
open Matrix
variable {k : Type} [Field k] {X ι κ D V : Type} [Variety k X] [AddCommGroup V] [Module k V] [AddCommGroup D] [Module (X → k) D] {d m n : Idx X →₀ ℕ}

theorem Square.exists_shift {F : Mod X D} {s t} (x : F.Exact) (q : F.Square s t m m)
    (i : ∀ d u, u ∈ F.N (d + m) → s • u ∈ F.Z d → t • u ∈ F.Z d → u ∈ F.Z (d + m)) : ∃ (F' : Mod X (Fin 2 → D)) (π : _), F.Shift F' π m := by
  refine ⟨F.coker (F.pi _) (.pi ![s • .id, t • .id]) m, t • .proj 0 - s • .proj 1, fun j => (x j).coker ((x j).pi _) ⟨fun d v h => ?_, fun d v h => ?_⟩
    (by simpa using i), ⟨fun d v h => ?_, fun d v ⟨u, _, z⟩ => ?_⟩, fun d v h => ?_, fun d w h z => ?_⟩
  · simp [F.smulN q.hs h, F.smulN q.ht h]
  · simp [F.smulZ q.hs h, F.smulZ q.ht h]
  · exact sub_mem (F.smulN q.ht (F.mem_pi_N_iff.1 h 0)) (F.smulN q.hs (F.mem_pi_N_iff.1 h 1))
  · simp at z ⊢; exact as (sub_mem (F.smulZ q.ht z.1) (F.smulZ q.hs z.2))
  · obtain ⟨a, ha, b, hb, z⟩ := q.right d h
    exact ⟨![a, b], F.mem_pi_N_iff.2 (by simp [ha, hb]), z⟩
  · obtain ⟨u, hu, z⟩ := q.middle d (F.mem_pi_N_iff.1 h 0) (F.mem_pi_N_iff.1 h 1) z
    exact ⟨u, hu, by simpa using z⟩

def sub (F : Mod X (Dual X V)) (W : Submodule k (ι → V)) : Mod X (ι → Dual X V) where
  __ := F.pi ι
  N d := (F.pi ι).N d ⊓
    { carrier := {φ | ∀ f, IsForm d f → (φ · f) ∈ W}
      zero_mem' _ _ := W.zero_mem
      add_mem' h h' f m := W.add_mem (h f m) (h' f m)
      neg_mem' h f m := W.neg_mem (h f m) }
  smulN hg h := ⟨(F.pi ι).smulN hg h.1, fun _ hf => h.2 _ ((hg.mul hf).cast (add_comm ..))⟩

@[simp] theorem mem_sub_N_iff {F : Mod X (Dual X V)} {W : Submodule k (ι → V)} {φ} :
    φ ∈ (F.sub W).N d ↔ (∀ i, φ i ∈ F.N d) ∧ ∀ f, IsForm d f → (φ · f) ∈ W := F.mem_pi_N_iff.and .rfl
@[simp] theorem mem_sub_Z_iff {F : Mod X (Dual X V)} {W : Submodule k (ι → V)} {φ} : φ ∈ (F.sub W).Z d ↔ ∀ i, φ i ∈ F.Z d := F.mem_pi_Z_iff

variable [Fintype ι] [Fintype κ]

structure IsKernel (F : Mod X (Dual X V)) (c : ι → X → k) (m : Idx X →₀ ℕ) (W : Submodule k (ι → V)) : Prop where
  form (i) : IsForm m (c i)
  ne (p) : ∃ i, c i p ≠ 0
  iff (e) {φ : ι → Dual X V} : (∀ i, φ i ∈ F.N (e + m)) → (∑ i, c i • φ i ∈ F.Z e ↔ ∀ f, IsForm (e + m) f → (φ · f) ∈ W)

variable [Ground k]

theorem Exact.onto {F : Mod X D} (x : F.Exact) {c : ι → X → k} (h : ∀ i, IsForm m (c i)) (ne : ∀ p, ∃ i, c i p ≠ 0) {v} (hv : v ∈ F.N d) :
    ∃ u : ι → D, (∀ i, u i ∈ F.N (d + m)) ∧ v - ∑ i, c i • u i ∈ F.Z d := by
  classical
  have e p : (of fun (_ : Unit) i => c i p).mulVecLin.range = ⊤ := let ⟨i, n⟩ := ne p
    top_unique fun v _ => ⟨Pi.single i (v () / c i p), by ext; simp; field_simp⟩
  obtain ⟨u, hu, z⟩ := x.lift (A := fun p => of fun (_ : Unit) i => c i p) ⟨fun _ => h, fun p q => by unfold Matrix.rank; rw [e, e]⟩
    (Deg.scalar (g := 1) (.const 1)) (by simp [e]) (d := d) (v := fun _ => v) (by simpa)
  rw [matrixAction_scalar] at z
  exact ⟨u, F.mem_pi_N_iff.1 hu, by simpa [matrixAction_apply] using z⟩

theorem IsKernel.shift {F : Mod X (Dual X V)} {c : ι → X → k} {W} (h : F.IsKernel c m W) (x : F.Exact) (x' : (F.sub W).Exact) :
    F.Shift ((F.sub W).coker (F.pi ι) .id 0) (∑ i, c i • .proj i) m where
  exact j := .coker (x' j) ((x j).pi _) ⟨by simp +contextual, by simp⟩ (by simp)
  maps.N d w hw := by simpa using sum_mem fun i _ => F.smulN (h.form i) (F.mem_pi_N_iff.1 hw i)
  maps.Z d w := fun ⟨u, hu, e⟩ => by
    simp at hu e
    simpa [smul_sub] using add_mem ((h.iff d hu.1).2 hu.2) (sum_mem (t := .univ) fun i _ => F.smulZ (h.form i) (e i))
  onto d v hv := by simpa [coker] using x.onto h.form h.ne hv
  inj d w hw e := have hw := F.mem_pi_N_iff.1 hw; ⟨w, as (mem_sub_N_iff.2 ⟨hw, (h.iff d hw).1 (by simpa using e)⟩), by simp⟩

theorem IsKernel.exists_shift {F : Mod X (Dual X V)} {c : ι → X → k} {c' : κ → X → k} {W W'} (h : F.IsKernel c m W) (h' : F.IsKernel c' n W')
    (z : F.Z = null V) (x : F.Exact) (x₁ : (F.sub W).Exact) (x₂ : (F.sub W').Exact) (x₃ : (F.sub (tensor W W')).Exact) :
    ∃ (F' : Mod X (κ → ι → Dual X V)) (π : _), F.Shift F' π (m + n) := by
  let G := (F.sub W).coker (F.pi ι) .id 0
  let G' := (F.sub (tensor W W')).coker ((F.sub W').pi ι) (.pi fun i => .pi fun l => .proj (i, l)) 0
  obtain ⟨π, hπ⟩ : ∃ π : (κ → ι → Dual X V) →ₗ[X → k] Dual X V, ∀ w, π w = ∑ i, c i • ∑ l, c' l • w l i :=
    ⟨∑ i, c i • ∑ l, c' l • LinearMap.proj i ∘ₗ LinearMap.proj (φ := fun _ => ι → Dual X V) l, by simp⟩
  have comm (w : κ → ι → Dual X V) : π w = ∑ l, c' l • ∑ i, c i • w l i := by simp only [hπ, Finset.smul_sum, smul_comm (c _)]; exact Finset.sum_comm
  have πZ d {w} (h₀ : ∀ l i, w l i ∈ F.Z (d + (m + n))) : π w ∈ F.Z d :=
    hπ w ▸ sum_mem fun i _ => F.smulZ (h.form i) (sum_mem fun l _ => F.mulZ (h'.form l) (h₀ l i) _)
  refine ⟨G'.coker (G.pi κ) (.pi fun l => .pi fun i => LinearMap.proj l ∘ₗ LinearMap.proj (φ := fun _ => κ → Dual X V) i) 0, π, fun j => ?_,
    ⟨fun d w hw => ?_, fun d w ⟨u, hu, e⟩ => ?_⟩, fun d v hv => ?_, fun d w hw e => ?_⟩
  · refine .coker (.coker (x₃ j) ((x₂ j).pi _) ⟨by simp +contextual, by simp⟩ (by simp))
      (.pi (.coker (x₁ j) ((x j).pi _) ⟨by simp +contextual, by simp⟩ (by simp)) _) ⟨by simp +contextual [G, G', coker], fun d v ⟨u, hu, e⟩ => ?_⟩
      fun d u hu e => ?_
    · exact G.mem_pi_Z_iff.2 fun l => ⟨fun i => u (i, l), by simp at hu; simp +contextual [hu], by simp at e; simp [e]⟩
    · choose v hv e using G.mem_pi_Z_iff.1 e
      simp [G', coker, z, mem_null, sub_eq_zero] at hu hv e
      exact ⟨fun i => u i.1 i.2, mem_sub_N_iff.2 ⟨by simp [hu], fun f hf => mem_tensor.2 ⟨fun l => by simp_all, fun i => (hu i).2 f (by simpa using hf)⟩⟩, by simp⟩
  · exact hπ w ▸ sum_mem fun i _ => F.smulN (h.form i) (sum_mem fun l _ => F.mulN (h'.form l) (F.mem_pi_N_iff.1 (G.mem_pi_N_iff.1 hw l) i) _)
  · choose v hv e using G.mem_pi_Z_iff.1 e
    simp [G', coker] at hu hv e
    have a : π (fun l i => u i l) ∈ F.Z d := by
      rw [hπ]; rw [← add_assoc] at hu
      exact sum_mem fun i _ => F.smulZ (h.form i) ((h'.iff _ (hu i).1).2 (hu i).2)
    have b : π v ∈ F.Z d := by
      rw [comm]; rw [add_comm m, ← add_assoc] at hv
      exact sum_mem fun i _ => F.smulZ (h'.form i) ((h.iff _ (hv i).1).2 (hv i).2)
    have := πZ d (w := w - (fun l i => u i l) - v) e
    simp only [map_sub] at this; exact as (add_mem (add_mem a b) this)
  · obtain ⟨u, hu, e⟩ := x.onto h.form h.ne hv
    choose w hw e' using fun i => x.onto h'.form h'.ne (hu i)
    exact ⟨fun l i => w i l, G.mem_pi_N_iff.2 fun l => F.mem_pi_N_iff.2 fun i => as (hw i l),
      by simpa [hπ, smul_sub] using add_mem e (sum_mem (t := .univ) fun i _ => F.smulZ (h.form i) (e' i))⟩
  · rw [← add_assoc] at hw ⊢; rw [hπ] at e
    have hw l i : w l i ∈ F.N _ := F.mem_pi_N_iff.1 (G.mem_pi_N_iff.1 hw l) i
    have a i : ∑ l, c' l • w l i ∈ F.N (d + m) := sum_mem fun l _ => F.smulN (h'.form l) (hw l i)
    obtain ⟨v, hv, e⟩ := x₁.onto h'.form h'.ne (mem_sub_N_iff.2 ⟨a, (h.iff d a).1 e⟩)
    have b i l : w l i - v l i ∈ F.N _ := sub_mem (hw l i) ((mem_sub_N_iff.1 (hv l)).1 i)
    exact ⟨fun i l => w l i - v l i, (F.sub W').mem_pi_N_iff.2 fun i => as (mem_sub_N_iff.2 ⟨b i, (h'.iff _ (b i)).1 (by simpa [smul_sub] using mem_sub_Z_iff.1 e i)⟩) (e' := rfl),
      G.mem_pi_Z_iff.2 fun l => ⟨v l, as (hv l), by simp⟩⟩

end GaussianFoundations.Points.Pencils.Mod
