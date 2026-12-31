import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.GradingCancellation
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.Main
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.Main

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {A B : Set (Op k)} {g : ℕ → Laurent.Sym} {π π' : ℕ → L.Sub Unit} {n : ℕ} {f : Op k}

namespace Alike

theorem refl : Alike j A P P := fun _ p => ⟨1, one_pos, by simp [p.le]⟩
theorem mono (h : Alike j A P P') (l : B ⊆ A) : Alike j B P P' := fun ε p => (h ε p).imp fun _ h => ⟨h.1, fun u m => h.2 u (l m)⟩

theorem rk_eq (h : Alike j M.ring P P') : rk P = rk P' := eq_of_forall_dist_le fun ε p => by
  obtain ⟨δ, p, h⟩ := h ε p
  simpa [Real.dist_eq] using h 1 (one_mem _) (by simp [defect, p.le])

theorem copy (h : Alike j M.ring P P') (g) : Alike j (M.copy g).ring (perm g P) (perm g P') := fun ε p => (h ε p).imp fun _ h => ⟨h.1, fun u m d => by
  rw [← smul_inv_smul g u, map_smul, img_smul, img_smul, Emb.rk_eq, Emb.rk_eq]
  exact h.2 _ (Mod.mem_copy.1 m) (by simpa only [defect, ← smul_mul', rank_smul] using d)⟩

theorem rank_eq (a : Alike j M.ring P P') (h : M.IsSub j P) (h' : M.IsSub j P') (m : f ∈ M.ring) : M.rank j P f = M.rank j P' f :=
  eq_of_forall_dist_le fun ε p => by
    obtain ⟨δ, q, a⟩ := a (ε / 3) (by positivity)
    obtain ⟨γ, n, d, e⟩ := M.exists_regular (ε := min δ (ε / 3)) m (by positivity)
    have := a _ (mul_mem n m) (d.trans inf_le_left); have := e h; have := e h'
    rw [Real.dist_eq]; grind

end Alike

theorem Mod.rank_product_eq (closed : SeparablyClosed k) (d : Pairwise (Disjoint on fun s => g s '' M.sites)) (h : ∀ s, M.IsSub j (π s))
    (h' : ∀ s, M.IsSub j (π' s)) (a : ∀ s, Alike j M.ring (π s) (π' s)) (m : f ∈ (M.pow g n).ring) :
    (M.pow g n).rank j (product g π n) f = (M.pow g n).rank j (product g π' n) f := by
  let σ (l s : ℕ) := if s < l then π' s else π s
  have sub l s : M.IsSub j (σ l s) := by simp only [σ]; split; exacts [h' s, h s]
  suffices ∀ l ≤ n, (M.pow g n).rank j (product g π n) f = (M.pow g n).rank j (product g (σ l) n) f by
    rw [this n le_rfl]; congr 1; exact inf_congr rfl (by simp +contextual [σ])
  intro l b
  induction l with
  | zero => simp [σ]
  | succ l k =>
    refine (k (by omega)).trans (Alike.rank_eq ?_ (M.isSub_product (sub _) ..) (M.isSub_product (sub _) ..) m)
    have e τ : product g τ n = perm (g l) (τ l) ⊓ ((range n).erase l).inf fun s => perm (L := L) (g s) (τ s) := by
      conv_lhs => rw [product, ← insert_erase (mem_range.2 b), inf_insert]
    rw [e, e, ← inf_congr (f := fun s => perm (g s) (σ l s)) (g := fun s => perm (g s) (σ (l + 1) s)) rfl (by grind),
      show σ l l = π l by simp [σ], show σ (l + 1) l = π' l by simp [σ]]
    refine (((a l).copy (g l)).inf closed ((h l).copy _) ((h' l).copy _) (on_others d (fun s => (sub l s).lies) (notMem_erase l (range n)))).mono fun u m => ?_
    exact ⟨Subring.mem_iInf.1 m ⟨l, b⟩, .finsetInf fun s i => ((sub l s).copy _).keeps (Subring.mem_iInf.1 m ⟨s, by grind⟩)⟩

structure Mod.DominatesIntersectionRanks (M : Mod k) (j : SitedFieldEmbedding k L) (P P' : L.Sub Unit) : Prop where
  rk_eq : rk P' = rk P
  ker {u} : u ∈ M.ring → rk (P ⊓ (up j u).ker) ≤ rk (P' ⊓ (up j u).ker)
  range {u} : u ∈ M.ring → rk (P ⊓ (up j u).range) ≤ rk (P' ⊓ (up j u).range)

theorem Mod.DominatesIntersectionRanks.rk_le (s : M.DominatesIntersectionRanks j P P') (h : M.IsSub j P) (m : f ∈ M.ring) :
    rk (img (up j f) P') ≤ rk (img (up j f) P) ∧ rk (img (up j f) P) ≤ rk (img (up j f) (P' ⊓ (up j f).range)) + defect f := by
  have a := rk_mono (le_inf (h.keeps m) img_le_range)
  have b := rk_mono (inf_le_inf_right (up j f).ker (inf_le_right (a := P') (b := (up j f).range)))
  have c := rk_img (a := up j f) (X := (up j f).range)
  rw [img_range, excess_eq_rank_sub_rank_inf₂, Op.rk_range, Op.rk_range, ← map_mul, OpHom.rank_map, OpHom.rank_map] at c
  simp only [rk_img, excess_eq_rank_sub_rank_inf₂, defect] at a ⊢
  constructor <;> linarith [s.rk_eq, s.ker m, s.range m]

theorem Mod.DominatesIntersectionRanks.alike (s : M.DominatesIntersectionRanks j P P') (h : M.IsSub j P) : Alike j M.ring P P' := fun ε p => ⟨ε, p, fun u m d => by
  have := s.rk_le h m; have := rk_mono (img_mono (a := up j u) (inf_le_left (a := P') (b := (up j u).range))); grind⟩

theorem Mod.DominatesIntersectionRanks.isSub (s : M.DominatesIntersectionRanks j P P') (h : M.IsSub j P) (o : On M.sites P') : M.IsSub j P' := by
  let R := (stabiliser P').comap (up j).toRingHom
  have idem {e} (m : e ∈ M.ring) (i : e * e = e) : e ∈ R := by
    have r := s.rk_le h m
    change img (up j e) P' ≤ P'
    refine (eq_of_le_of_rk_le (img_mono inf_le_left) (by simpa only [defect, i, sub_self, add_zero] using r.1.trans r.2)).ge.trans ?_
    exact img_le_iff.2 fun v m => by rw [mem_pre, (Op.mem_range_idem (e := up j e) (by rw [← map_mul, i])).1 m.2]; exact m.1
  refine ⟨o, fun {a} m => ?_⟩
  obtain ⟨T, c, l⟩ := exists_lies a
  obtain ⟨E, mul, one, off⟩ : ∃ E : Bool → Bool → Op k, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 ∧
      Lies (T ∪ M.sites)ᶜ E := by
    obtain ⟨E, mul, one, -⟩ := exists_matrix_units (Op k) Bool
    obtain ⟨γ, -, l⟩ := (Lies.of_fixed (x := (1 : Op k)) smul_one).exists_copy (c.union M.countable) (Nominal.lies E)
    exact ⟨γ • E, fun _ _ _ _ => by simp [← smul_mul', mul], by simp only [Pi.smul_apply, ← smul_sum, one, smul_one], l⟩
  have comm i j : a * E i j = E i j * a := (l.apart ((off.apply i).apply j) (by grind)).commute
  have off i j : Lies M.sitesᶜ (E i j) := ((off.apply i).apply j).mono (by grind)
  have mem i i' : E i i' ∈ R := keeps_of_lies o ((up j).lies_iff.2 (off i i'))
  have := sub_mem (idem (add_mem (mul_mem m (M.mem_of_lies (off true false))) (M.mem_of_lies (off true true))) <| by
    simp only [mul_add, add_mul, ← mul_assoc (E _ _), ← comm, mul_assoc a, mul]; simp) (mem true true)
  have := R.sum_mem (t := univ) fun i _ => mul_mem (mul_mem (mem i true) this) (mem false i)
  simp only [add_sub_cancel_right, ← mul_assoc (E _ _), ← comm, mul_assoc a, mul, ite_true, ← mul_sum, one, mul_one] at this
  exact this

end FormsAsCovers.Tuples
