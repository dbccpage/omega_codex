import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

namespace Steps
open Finset

theorem exists_both {α β : Type*} [MulAction Laurent.Sym α] [MulAction Laurent.Sym β] {x : α} {z : β} {g h : Laurent.Sym} (a : x ⫫ z)
    (b : g • x ⫫ h • z) : ∃ u : Laurent.Sym, u • x = g • x ∧ u • z = h • z := by
  obtain ⟨S, s, s'⟩ := a
  obtain ⟨T, t, t'⟩ := b
  obtain ⟨A, la, ca, oa⟩ := (s.inter (inv_smul_smul g x ▸ t.image g⁻¹)).exists_countable
  obtain ⟨B, lb, cb, ob⟩ := (s'.inter (inv_smul_smul h z ▸ t'.image h⁻¹)).exists_countable
  have back {g : Laurent.Sym} {A S T : Set Site} (l : A ⊆ S ∩ ⇑g⁻¹ '' T) : g '' A ⊆ T := by
    rintro _ ⟨s, m, rfl⟩; obtain ⟨t, n, rfl⟩ := (l m).2; simpa
  obtain ⟨u, e, f⟩ := Site.exists_glue₂ ca cb g h (disjoint_compl_right.mono (la.trans Set.inter_subset_left) (lb.trans Set.inter_subset_left))
    (disjoint_compl_right.mono (back la) (back lb))
  exact ⟨u, oa.congr e, ob.congr f⟩

variable {X : Type} [Fintype X]

theorem mean_mul {R : Type} [Ring R] {c x y : X → R} (o : OrthogonalIdempotents c) (h : ∀ s t, Commute (x s) (c t)) :
    (∑ s, c s * x s) * ∑ s, c s * y s = ∑ s, c s * (x s * y s) := by
  classical simp [sum_mul_sum, (h _ _).mul_mul_mul_comm, o.mul_eq]

section
variable {L : Lin} {c x : X → Op L} {Y Y' : X → L.Sub Unit} {P : L.Sub Unit} {a : Op L}

def mix (c : X → Op L) (Y : X → L.Sub Unit) : L.Sub Unit := univ.inf fun s => pre (c s) (Y s)

theorem mem_mix {v} : v ∈ mix c Y ↔ ∀ s, (fun _ => c s (v ())) ∈ Y s := by simp [mix]

theorem mix_mono (h : Y ≤ Y') : mix c Y ≤ mix c Y' := inf_mono_fun fun s _ => pre_mono (h s)

theorem mix_inf : mix c (fun s => Y s ⊓ Y' s) = mix c Y ⊓ mix c Y' := by ext; simp [mem_mix, forall_and]

theorem mix_congr (h : ∀ s, Y s ≠ Y' s → c s = 0) : mix c Y = mix c Y' :=
  inf_congr rfl fun s _ => (eq_or_ne (Y s) (Y' s)).elim (congrArg _) fun n => by ext; simp [h s n]

theorem mix_const (one : ∑ s, c s = 1) (h : ∀ s, Keeps (c s) P) : mix c (fun _ => P) = P := by
  refine le_antisymm (fun v m => ?_) (Finset.le_inf fun s _ => img_le_iff.1 (h s))
  convert sum_mem (t := univ) fun s _ => mem_mix.1 m s
  ext; simpa using congrArg (· (v ())) one.symm

theorem keeps_mix (k : ∀ s, Commute a (c s)) (h : ∀ s, Keeps a (Y s)) : Keeps a (mix c Y) :=
  keeps_iff.2 fun v m => mem_mix.2 fun s => by simpa only [← Op.mul_apply, (k s).eq] using keeps_iff.1 (h s) _ (mem_mix.1 m s)

theorem range_mean (o : CompleteOrthogonalIdempotents c) (h : ∀ s t, Commute (x s) (c t)) (i : ∀ s, x s * x s = x s) :
    (∑ s, c s * x s).range = mix c fun s => (x s).range := by
  classical
  ext v
  rw [Op.mem_range_idem (by simp only [mean_mul o.1 h, i])]
  simp only [mem_mix, Op.mem_range_idem (i _)]
  refine ⟨fun e s => ?_, fun e => by simpa [← (h _ _).eq, e] using congrArg (· (v ())) o.complete⟩
  conv_rhs => rw [← e]
  simp only [← Op.mul_apply]; congr 1; simp [mul_sum, ← mul_assoc, o.mul_eq, (h s s).eq]

end

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L]

theorem map_mix (j : SitedFieldEmbedding k L) (c : X → Op k) (Y : X → k.Sub Unit) : j (mix c Y) = mix (fun s => up j (c s)) fun s => j (Y s) := by
  simp only [mix, Hom.map_finsetInf]; exact inf_congr rfl fun _ _ => (pre_map j.toHom).symm

theorem on_mix {S} {c : X → Op L} {Y : X → L.Sub Unit} (l : ∀ s, Lies S (c s)) (o : ∀ s, On S (Y s)) : On S (mix c Y) :=
  Class.finsetInf _ fun s _ => Class.map _ (Class.inf _ (Op.lies_iff.1 (l s)) (Class.comap _ (o s)))

theorem exists_conj {κ : Type} [Countable κ] {c : X → Op L} {y : X → κ → Op L} {g : X → Laurent.Sym} {h : Laurent.Sym}
    (o : CompleteOrthogonalIdempotents c) (a : ∀ s, y s ⫫ c s) (b : ∀ s, g s • y s ⫫ h • c s) :
    ∃ α β : Op L, β * α = 1 ∧ ∀ i, ∑ s, h • c s * g s • y s i = α * (∑ s, c s * y s i) * β := by
  classical
  choose u e f using fun s => exists_both (a s) (b s)
  choose τ t using fun s => exists_inner (u s) fun i : Option κ => i.elim (c s) (y s)
  simp only [Option.forall, Option.elim_none, Option.elim_some, forall_and, f] at t
  have left s : τ s * c s = h • c s * τ s := by simp [t.1]
  have right s : c s * (τ s)⁻¹ = (τ s)⁻¹ * h • c s := by simp [t.1, mul_assoc]
  refine ⟨∑ s, τ s * c s, ∑ s, c s * (τ s)⁻¹, ?_, fun i => ?_⟩
  · rw [sum_mul_sum_diag fun s r n => by
      dsimp only; rw [left, right, mul_assoc, ← mul_assoc (h • _), ← smul_mul', o.ortho n]; simp]
    simpa [mul_assoc, (o.idem _).eq] using o.complete
  have step (p q : X → Op L) : (∑ s, p s * c s) * ∑ s, c s * q s = ∑ s, p s * c s * q s := by
    simp [sum_mul_sum, mul_assoc, ← mul_assoc (c _) (c _), o.mul_eq]
  have comm s : τ s * c s * y s i = τ s * y s i * c s := (((a s).apply i).commute.right_comm _).symm
  rw [step]; simp only [comm]; rw [step]
  refine sum_congr rfl fun s _ => ?_
  rw [← show u s • y s i = g s • y s i from congrFun (e s) i, t.1, t.2, ← comm]; simp [mul_assoc]

end Steps
end FormsAsCovers.Labels
