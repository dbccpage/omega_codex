import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Operators

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)

local notation "𝒰" => hyperfilter ℕ

theorem copy_mem_ring {k : Lin} [Tensor k] [Complete k] [Products k] {M : Mod k} {a} (m : a ∈ M.ring) {g : Laurent.Sym}
    (f : ∀ s ∈ M.sites, g s = s) : g • a ∈ M.ring := by
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := OpField.swaps g _ (fun _ => a) M.countable f
  rw [← (Units.mul_inv_eq_iff_eq_mul θ).2 (e 0)]
  refine mul_mem (mul_mem (M.mem_of_lies l) m) (M.mem_of_lies (l.of fun h q => Units.eq_inv_of_mul_eq_one_left ?_))
  nth_rw 1 [← q]; rw [← smul_mul', θ.mul_inv, smul_one]

variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)]
  [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)] {ι : Type} {T : Set Site}

variable (k ι) in
structure KroneckerSequence where
  term (n) : Kron (k n) ι
  sites : Set Site
  spare : Set Site
  countable : sites.Countable
  spare_countable : spare.Countable
  disjoint : Disjoint sites spare
  sites_le (n) : (term n).sites ⊆ sites
  spare_le (n) : (term n).spare ⊆ spare
  l : ℝ
  tendsto : Tendsto (fun n => (term n).l) 𝒰 (𝓝 l)

namespace KroneckerSequence
variable (M : KroneckerSequence k ι) (j : ∀ n, SitedFieldEmbedding (k n) (L n))

def lim : Kron (FieldUltraproduct 𝒰 k) ι where
  sites := M.sites
  countable := M.countable
  ring := (⨅ n, (M.term n).ring.comap (Pi.evalRingHom _ n)).map ultralimitOperator
  mem_of_lies l :=
    let ⟨x, o, e⟩ := exists_ultralimitOperator_off l M.countable
    ⟨x, Subring.mem_iInf.2 fun n => (M.term n).mem_of_lies ((o n).mono (Set.compl_subset_compl.2 (M.sites_le n))), e⟩
  spare := M.spare
  spare_countable := M.spare_countable
  disjoint := M.disjoint
  letter i := ultralimitOperator fun n => (M.term n).letter i
  letter_mem i := ⟨_, Subring.mem_iInf.2 fun n => (M.term n).letter_mem i, rfl⟩
  letter_lies i := lies_ultralimitOperator fun n => ((M.term n).letter_lies i).mono (Set.union_subset_union (M.sites_le n) (M.spare_le n))
  p := ultralimitOperator fun n => (M.term n).p
  q := ultralimitOperator fun n => (M.term n).q
  p_mem := ⟨⟨_, Subring.mem_iInf.2 fun n => (M.term n).p_mem.1, rfl⟩, lies_ultralimitOperator fun n => Lies.mono (M.term n).p_mem.2 (M.sites_le n)⟩
  q_mem := ⟨⟨_, Subring.mem_iInf.2 fun n => (M.term n).q_mem.1, rfl⟩, lies_ultralimitOperator fun n => Lies.mono (M.term n).q_mem.2 (M.sites_le n)⟩
  p_idem := (map_mul ..).symm.trans (congrArg _ (funext fun n => (M.term n).p_idem))
  q_idem := (map_mul ..).symm.trans (congrArg _ (funext fun n => (M.term n).q_idem))
  l := M.l
  l_mem := isClosed_Icc.mem_of_tendsto M.tendsto (.of_forall fun n => (M.term n).l_mem)

@[simp] theorem lim_sites : M.lim.sites = M.sites := rfl
@[simp] theorem lim_spare : M.lim.spare = M.spare := rfl
@[simp] theorem lim_l : M.lim.l = M.l := rfl
theorem lim_p : M.lim.p = ultralimitOperator fun n => (M.term n).p := rfl
theorem lim_q : M.lim.q = ultralimitOperator fun n => (M.term n).q := rfl
theorem lim_letter (i) : M.lim.letter i = ultralimitOperator fun n => (M.term n).letter i := rfl

variable {M}

theorem mem_ring {a} : a ∈ M.lim.ring ↔ ∃ x : ∀ n, Op (k n), (∀ n, x n ∈ (M.term n).ring) ∧ ultralimitOperator x = a :=
  exists_congr fun _ => and_congr_left' Subring.mem_iInf

theorem ultralimitOperator_mem_own {x : ∀ n, Op (k n)} (m : ∀ n, x n ∈ own (M.term n).toMod) : ultralimitOperator x ∈ own M.lim.toMod :=
  ⟨mem_ring.2 ⟨x, fun n => (m n).1, rfl⟩, lies_ultralimitOperator fun n => Lies.mono (m n).2 (M.sites_le n)⟩

theorem exists_ring_off {a} (m : a ∈ off M.lim.ring T) (c : T.Countable) (d : Disjoint M.sites T) :
    ∃ x : ∀ n, Op (k n), (∀ n, x n ∈ off (M.term n).ring T) ∧ ultralimitOperator x = a := by
  obtain ⟨x, h, rfl⟩ := mem_ring.1 m.1
  obtain ⟨g, f, o, e⟩ := exists_terms_off m.2 M.countable c d
  exact ⟨_, fun n => ⟨copy_mem_ring (h n) fun s m => f s (M.sites_le n m), o n⟩, e⟩

theorem exists_off_ultralimitOperator_eq {a} (m : a ∈ off (M.lim.naturalOrOffSiteOperators (.uprod 𝒰 j)) M.spare) :
    ∃ x : ∀ n, Op (L n), (∀ n, x n ∈ off ((M.term n).naturalOrOffSiteOperators (j n)) (M.term n).spare) ∧ ultralimitOperator x = a := by
  obtain ⟨⟨a, m, rfl⟩ | m, l⟩ := m
  · obtain ⟨x, h, rfl⟩ := exists_ring_off ⟨m, (OpHom.lies_iff _).1 l⟩ M.spare_countable M.disjoint
    exact ⟨_, fun n => ⟨.inl ⟨_, (h n).1, rfl⟩, (OpHom.lies_iff _).2 ((h n).2.mono (Set.compl_subset_compl.2 (M.spare_le n)))⟩, (up_ultralimitOperator x j).symm⟩
  · obtain ⟨x, h, e⟩ := exists_ultralimitOperator_off (Set.compl_union _ _ ▸ Lies.inter m l) (M.countable.union M.spare_countable)
    exact ⟨x, fun n => ⟨.inr ((h n).mono fun _ u v => u (.inl (M.sites_le n v))), (h n).mono fun _ u v => u (.inr (M.spare_le n v))⟩, e⟩

theorem isSub {P : ∀ n, (L n).Sub Unit} (h : ∀ n, (M.term n).IsSub (j n) (P n)) : M.lim.IsSub (.uprod 𝒰 j) (ulim 𝒰 P) :=
  ⟨Maass.on_ultralimit (.of_forall fun n => On.mono (h n).lies (M.sites_le n)), fun m => by
    obtain ⟨x, r, rfl⟩ := mem_ring.1 m
    exact up_ultralimitOperator x j ▸ keeps_ultralimitOperator fun n => (h n).keeps (r n)⟩

variable (M)

theorem tendsto_tilt (X : ∀ n, (L n).Sub Unit) :
    Tendsto (fun n => (M.term n).tilt (j n) (X n)) 𝒰 (𝓝 (M.lim.tilt (.uprod 𝒰 j) (ulim 𝒰 X))) := by
  simp only [Kron.tilt, lim_p, lim_q, up_ultralimitOperator, img_ultralimitOperator]
  exact (tendsto_rk_ultralimit ..).sub (M.tendsto.mul (tendsto_rk_ultralimit ..))

end KroneckerSequence
end FormsAsCovers.Labels
