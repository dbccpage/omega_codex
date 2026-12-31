import Gln.GaussianModel.MaassForms.AdicConstants.Chart

noncomputable section
namespace Maass.First
open GaussianFoundations Function Equiv

abbrev Ker (β A : Type) := (Site → β) → (Site → β) → A

namespace Ker
variable {β A : Type} [CommRing A] {I J : Finset Site} {k l : Ker β A} {x y : Site → β}

structure Local (I : Finset Site) (k : Ker β A) : Prop where
  off {x y : Site → β} (s) : s ∉ I → x s ≠ y s → k x y = 0
  same {x y x' y' : Site → β} : (∀ s ∈ I, x s = x' s ∧ y s = y' s) → (∀ s ∉ I, x s = y s ↔ x' s = y' s) → k x y = k x' y'

def comp (k l : Ker β A) : Ker β A := fun x y => ∑ᶠ z, k x z * l z y

open Classical in
def index (g : Perm Site) : Ker β A := fun x y => if x ∘ g = y then 1 else 0

def move (g : Perm Site) (k : Ker β A) : Ker β A := fun x y => k (x ∘ g) (y ∘ g)

def res (o : Site → β) (I : Finset Site) (k : Ker β A) : Matrix (I → β) (I → β) A := .of fun u v => k (updateFinset o I u) (updateFinset o I v)

theorem index_comp (g) : comp (index g) k x y = k (x ∘ g) y := by
  rw [comp, finsum_eq_single _ (x ∘ g) fun z h => by simp [index, h.symm]]; simp [index]

theorem comp_index (g) : comp k (index g) x y = k x (y ∘ g.symm) := by
  rw [comp, finsum_eq_single _ (y ∘ g.symm) fun z h => by simp [index, ← g.eq_comp_symm, h]]; simp [index, comp_assoc]

theorem index_mul (g h) : (index (g * h) : Ker β A) = comp (index g) (index h) := by ext; rw [index_comp]; rfl

theorem index_move (g) : comp (index g) k = comp (move g k) (index g) := by ext; simp [index_comp, comp_index, move, comp_assoc]

theorem local_index {g : Perm Site} (h : ∀ s ∉ I, g s = s) : Local I (index g : Ker β A) where
  off s m n := ite_eq_right fun e => n (by simpa [h s m] using congrFun e s)
  same a b := by
    have (s) (m : s ∈ I) : g s ∈ I := by_contra fun n => n (by rwa [g.injective (h _ n)])
    unfold index; congr 1; simp only [funext_iff, comp_apply]; exact propext (forall_congr' fun s => by
      by_cases m : s ∈ I; exacts [by rw [(a _ (this s m)).1, (a s m).2], by rw [h s m, b s m]])

namespace Local

theorem mono (h : Local I k) (le : I ⊆ J) : Local J k := ⟨fun s m => h.off s (mt (@le s) m), fun a b => h.same (by grind) (by grind)⟩

theorem add (h : Local I k) (h' : Local I l) : Local I (k + l) :=
  ⟨fun s m n => by simp [h.off s m n, h'.off s m n], fun a b => by simp [h.same a b, h'.same a b]⟩

theorem move (h : Local I k) (g : Perm Site) : Local (I.image g) (move g k) :=
  ⟨fun s m n => h.off (g.symm s) (fun i => m (Finset.mem_image.2 ⟨_, i, by simp⟩)) (by simpa),
    fun a b => h.same (fun s m => a _ (Finset.mem_image_of_mem _ m)) fun s m => b _ (by simpa)⟩

theorem move_congr (h : Local I k) {g g' : Perm Site} (e : ∀ s ∈ I, g s = g' s) : Ker.move g k = Ker.move g' k := by
  ext x y
  by_cases! a : ∃ s ∉ I.image g, x s ≠ y s
  · obtain ⟨s, m, n⟩ := a; rw [(h.move g).off s m n, (h.move g').off s (by rwa [← Finset.image_congr e]) n]
  exact h.same (by simp +contextual [e]) fun s m => iff_of_true (a _ (by simpa)) (a _ (by rw [Finset.image_congr e]; simpa))

theorem comp_disjoint (h : Local I k) (h' : Local J l) (d : Disjoint I J) : comp k l x y = k x (I.piecewise y x) * l (I.piecewise y x) y :=
  finsum_eq_single _ _ fun z n => by
    obtain ⟨s, n⟩ := ne_iff.1 n
    by_cases m : s ∈ I
    · rw [h'.off s (Finset.disjoint_left.1 d m) (by simpa [m] using n), mul_zero]
    · rw [h.off s m (by simpa [m] using n.symm), zero_mul]

theorem comm (h : Local I k) (h' : Local J l) (d : Disjoint I J) : comp k l = comp l k := by
  ext x y; rw [h.comp_disjoint h' d, h'.comp_disjoint h d.symm]
  rw [Finset.disjoint_left] at d
  by_cases! a : ∃ s ∉ I, s ∉ J ∧ x s ≠ y s
  · obtain ⟨s, i, j, n⟩ := a; rw [h'.off (y := y) s j (by simpa [i]), h.off (y := y) s i (by simpa [j])]; simp
  rw [mul_comm]; congr 1
  · apply h'.same <;> simp only [Finset.piecewise] <;> grind
  · apply h.same <;> simp only [Finset.piecewise] <;> grind

variable [Fintype β]

theorem comp_eq (h : Local I k) : comp k l x y = ∑ u : I → β, k x (updateFinset x I u) * l (updateFinset x I u) y := by
  classical
  rw [comp, finsum_eq_sum_of_support_subset (s := Finset.univ.image (updateFinset x I)),
    Finset.sum_image fun u _ v _ e => funext fun s => by simpa [updateFinset] using congrFun e s]
  refine fun z n => Finset.mem_image.2 ⟨(z ·), by simp, funext fun s => ?_⟩
  unfold updateFinset; split_ifs with m; exacts [rfl, by_contra fun e => n (by simp [h.off s m e])]

theorem comp (h : Local I k) (h' : Local I l) : Local I (comp k l) where
  off s m n := h.comp_eq.trans (Finset.sum_eq_zero fun u _ => by rw [h'.off s m (by simpa [updateFinset, m]), mul_zero])
  same a b := by
    rw [h.comp_eq, h.comp_eq]; refine Finset.sum_congr rfl fun u _ => congrArg₂ _ (h.same ?_ ?_) (h'.same ?_ ?_) <;> simp +contextual [updateFinset, a, b]

theorem res_comp (h : Local I k) (o) : res o I (Ker.comp k l) = res o I k * res o I l := by
  ext; simp [res, h.comp_eq, Matrix.mul_apply, updateFinset_updateFinset_of_subset le_rfl]

end Local
end Ker

open Chart Set
open scoped Kronecker
variable {σ : Scale} {ι κ : σ → Type} (R : Chart ι) (R' : Chart κ) {A : Type} [CommRing A] (a b : ∀ i, Matrix (ι i) (ι i) A) (i : σ)

theorem kernel_congr {R R' : Chart ι} {x y x' y' : σ.BasisConfiguration i} (e : ∀ u v, R.Links u v x y ↔ R'.Links u v x' y') : R.kernel a i x y = R'.kernel a i x' y' := by
  by_cases! h : ∃ u v, R.Links u v x y
  · obtain ⟨u, v, h⟩ := h; rw [h.kernel, ((e ..).1 h).kernel]
  · rw [kernel_eq_zero fun u v l => (h u v l).elim, kernel_eq_zero fun u v l => (h u v ((e ..).2 l)).elim]

theorem local_kernel : Ker.Local R.sites (R.kernel a i) where
  off s m n := kernel_eq_zero fun _ _ l => (n (l.1 m)).elim
  same e f := kernel_congr a i (by simp +contextual [Links, EqOn, e, f])

theorem kernel_unit : (unit σ).kernel (A := A) (fun _ => 1) = fun _ => Ker.index 1 := by
  ext i x y; rw [kernel_one, Ker.index]; congr 1; exact propext (and_iff_left ⟨(), (), by simp⟩)

theorem kernel_add : (R.kernel fun i => a i + b i) = fun i => R.kernel a i + R.kernel b i := by
  ext; simp only [Pi.add_apply, Chart.kernel]; split <;> simp

theorem kernel_move (g) : (R.move g).kernel a = fun i => Ker.move g (R.kernel a i) := by
  ext i x y
  exact kernel_congr a i fun u v => and_congr (g.surjective.forall.trans (by simp [EqOn])) (exists_congr fun c => by
      apply and_congr <;> exact g.surjective.forall.trans (by simp [EqOn, Chart.move]))

theorem kernel_mul [∀ i, Fintype (ι i)] : (R.kernel fun i => a i * b i) = fun i => Ker.comp (R.kernel a i) (R.kernel b i) := by
  classical
  ext i x y
  by_cases! h : ∃ u v, R.Links u v x y; swap
  · rw [kernel_eq_zero fun u v l => (h u v l).elim, Ker.comp, finsum_eq_zero_of_forall_eq_zero fun z => ?_]
    by_cases! k : ∃ u v, R.Links u v x z; swap; rw [kernel_eq_zero fun u v l => (k u v l).elim, zero_mul]
    obtain ⟨u, w, o, c, e, f⟩ := k
    rw [kernel_eq_zero (a := b) fun _ v ⟨o', c', e', f'⟩ => (h u v ⟨o.trans o', c, e, (R.inj (f.symm.trans e')).2 ▸ f'⟩).elim, mul_zero]
  obtain ⟨u, v, h⟩ := h
  have ⟨o, c, e, f⟩ := h
  let z w := R.sites.piecewise (R.emb i w c) x
  have p w : EqOn (z w) (R.emb i w c) R.sites := fun s m => Finset.piecewise_eq_of_mem _ _ _ m
  have q w : EqOn (z w) x (↑R.sites)ᶜ := fun s m => Finset.piecewise_eq_of_notMem _ _ _ m
  rw [h.kernel, Ker.comp, finsum_eq_sum_of_support_subset (s := Finset.univ.image z),
    Finset.sum_image fun w _ w' _ k => (R.inj ((p w).symm.trans (k ▸ p w'))).1]
  · exact Finset.sum_congr rfl fun w _ => by rw [Links.kernel ⟨(q w).symm, c, e, p w⟩, Links.kernel ⟨(q w).trans o, c, p w, f⟩]
  refine fun t n => by_contra fun m => n (mul_eq_zero_of_left (kernel_eq_zero fun _ w ⟨o', c', e', f'⟩ => (m ?_).elim) _)
  obtain rfl := (R.inj (e.symm.trans e')).2
  refine Finset.mem_image.2 ⟨w, by simp, funext fun s => ?_⟩
  by_cases m : s ∈ R.sites; exacts [(p w m).trans (f' m).symm, (q w m).trans (o' m)]

theorem kernel_tens (d) (b : ∀ i, Matrix (κ i) (κ i) A) :
    ((R.tens R' d).kernel fun i => a i ⊗ₖ b i) = fun i => Ker.comp (R.kernel a i) (R'.kernel b i) := by
  ext i x y; rw [(local_kernel ..).comp_disjoint (local_kernel ..) d]
  have n := Finset.disjoint_right.1 d
  have k u v : (R.tens R' d).Links u v x y ↔ R.Links u.1 v.1 x (R.sites.piecewise y x) ∧ R'.Links u.2 v.2 (R.sites.piecewise y x) y := by
    rw [links_tens, Links, Links, and_and_and_comm]
    exact and_congr (by simp [EqOn, Finset.piecewise]; grind) (by simp +contextual [EqOn, n])
  by_cases! h : ∃ u v, (R.tens R' d).Links u v x y
  · obtain ⟨u, v, h⟩ := h; rw [h.kernel, ((k ..).1 h).1.kernel, ((k ..).1 h).2.kernel]; rfl
  rw [kernel_eq_zero fun u v l => (h u v l).elim]
  by_cases! e : ∃ u v, R.Links u v x (R.sites.piecewise y x); swap; rw [kernel_eq_zero fun u v l => (e u v l).elim, zero_mul]
  obtain ⟨u, v, e⟩ := e
  rw [kernel_eq_zero (a := b) fun u' v' l => (h (u, u') (v, v') ((k ..).2 ⟨e, l⟩)).elim, mul_zero]

end Maass.First
