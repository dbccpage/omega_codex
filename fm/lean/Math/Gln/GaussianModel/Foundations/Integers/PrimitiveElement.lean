import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Set
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z : Flow} {F : SubField L}

namespace Acts
variable (ρ : Acts Z F)

theorem exists_unit {X : L.Sub ι} (m : F X) : ∃ Y : L.Sub Unit, F Y ∧ ∀ u, ρ u Y = Y ↔ ρ u X = X := by
  cases isEmpty_or_nonempty ι
  · exact ⟨⊥, by simp, fun u => iff_of_true (by simp) (Lin.Sub.ext fun x => by simp [Subsingleton.elim x 0])⟩
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨Φ, p, n, k⟩ := (ample (le_refl (constants L))).exists_packing ι c
  have f := ρ.constants_le n
  refine ⟨pack Φ X, F.pack f m, fun u => ?_⟩
  have := p.nonempty
  rw [show ρ u (pack Φ X) = pack Φ (ρ u X) by simp (disch := in_class) [pack, ρ.const u n], ← dist_eq_zero,
    p.dist_pack (On.indep_compl (ρ.on u m o) k) (On.indep_compl o k)]
  simp [Nat.card_pos.ne']

private theorem exists_small_rank_height_le {X : L.Sub Unit} (m : F X) (h : FiniteHeight (ρ · X)) {η : ℝ} (p : 0 < η) :
    ∃ Y : L.Sub Unit, F Y ∧ rk Y ≤ η ∧ ∀ u, Bdl (ρ u Y) ∧ ht (ρ u Y) ≤ η * Z.exp u ∧ (ρ u Y = Y → ρ u X = X) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨t, ⟨t1, tη, tC⟩, t0⟩ := ((((eventually_le_nhds one_pos).and ((eventually_le_nhds p).and
    (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const p))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨Q, n, k, rfl⟩ := (ample (le_refl (constants L))).exists_rk c (le_of_lt t0) t1
  have f := ρ.constants_le n
  refine ⟨X ⊓ Q.pow _, by in_class, (rk_mono inf_le_right).trans (by simpa), fun u => ?_⟩
  have i := On.indep_compl (ρ.on u m o) k
  rw [PHom.map_inf _ m (F.pow f), ρ.const u (Neutral.pow n), ht_inf_pow (h u).1 n.1 i, n.2]
  exact ⟨Bdl.inf (h u).1 (Bdl.pow n.1), by nlinarith [(h u).2, Z.exp_pos u, rk_nonneg Q],
    (inf_pow_inj i (On.indep_compl o k) (rk_eq_zero.not.1 (ne_of_gt t0))).1⟩

theorem exists_sum {X : ℕ → L.Sub Unit} (m : ∀ n, F (X n)) (h : ∀ n, FiniteHeight (ρ · (X n))) :
    ∃ A : L.Sub Unit, F A ∧ FiniteHeight (ρ · A) ∧ ∀ u, ρ u A = A → ∀ n, ρ u (X n) = X n := by
  choose Y y r b t e using fun n => ρ.exists_small_rank_height_le (m n) (h n) (η := 1 / 2 / 2 / 2 ^ n) (by positivity)
  obtain ⟨S, c, o⟩ := exists_on_family Y
  obtain ⟨g, copies, -⟩ := exists_copies ℕ countable_empty c countable_empty (by simp)
  have sum (s : Finset ℕ) := sum_le_hasSum s (fun _ _ => by positivity) (hasSum_geometric_two' (1 / 2))
  let B (s : Finset ℕ) := s.sup fun n => perm (g n) (Y n)
  have f s : F (B s) := F.finsetSup (by simp [y])
  have mono : Monotone B := fun _ _ => Finset.sup_mono
  obtain ⟨A, lim⟩ : ∃ A, Tendsto (fun n => B (.range n)) atTop (𝓝 A) := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric_two fun n => le_trans (by
      rw [dist_of_le (mono (by simp)), sub_le_iff_le_add]; simpa [B, Finset.range_add_one] using rk_sup_le (perm (g n) (Y n)) _) (r n)
  have a := F.closed.of_tendsto lim (.of_forall fun _ => f _)
  refine ⟨A, a, ⟨1 / 2, fun u => (Degrees.closed _).mem_of_tendsto (((ρ u).tendsto_iff (.of_forall fun _ => f _) a).2 lim) (.of_forall fun n => ?_)⟩,
    fun u fix n => e n u ?_⟩
  · rw [mem_ofPred_eq, PHom.map_finsetSup _ (by simp [y])]
    simp only [PartialFieldEmb.map_perm _ _ (y _)]
    have b' n := Invariant.bdl_perm (g n) (b n u)
    refine ⟨Bdl.finsetSup fun n _ => b' n, (ht_finsetSup_le fun n _ => b' n).trans ?_⟩
    have := Z.exp_pos u
    grw [← sum (.range n), Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => (Invariant.ht_perm _ (b n u)).trans_le (t n u)
  have le : perm (g n) (ρ u (Y n)) ≤ A := by
    rw [← PartialFieldEmb.map_perm _ _ (y n), ← fix]
    exact (ρ u).mono (by simp [y]) a (ge_of_tendsto lim ((eventually_gt_atTop n).mono fun k l => by simpa [B] using mono (a := {n}) (b := .range k) (by simpa)))
  have : exc (ρ u (Y n)) (Y n) / 2 ≤ exc (perm (g n) (ρ u (Y n))) A := by
    refine ge_of_tendsto' (((continuous_excess₃ continuous_const continuous_id).tendsto _).comp lim) fun k => ?_
    set R := B ((Finset.range k).erase n)
    have i {X : L.Sub Unit} (x : On S X) : Indep (perm (g n) X) R := On.indep_compl (On.image x _)
      ((On _).finsetSup fun j m => On.compl (On.image (o j) _) (copies.pairwise (Finset.ne_of_mem_erase m).symm))
    have small : rk R ≤ 1 / 2 := (Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le _ _) _).trans ((Finset.sum_le_sum fun n _ => by simpa using r n).trans (sum _))
    have := excess_sup_pow₂ (i (ρ.on u (y n) (o n))) (i (o n))
    rw [Emb.excess_hom_eq, pow_unit] at this
    have l := excess_mono₃ (le_refl (perm (g n) (ρ u (Y n)))) ((mono (Finset.insert_erase_subset n (.range k))).trans_eq Finset.sup_insert)
    have s := excess_sup_le₂ (perm (g n) (ρ u (Y n))) R (perm (g n) (Y n) ⊔ R)
    rw [excess_eq_zero₂.2 (le_sup_right (b := R))] at s
    exact le_trans (by nlinarith [exc_nonneg (ρ u (Y n)) (Y n)]) l
  exact eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (by linarith [excess_eq_zero₂.2 le]) (exc_nonneg ..))) (by simp [y])

end Acts

theorem Cover.exists_primitive [LowTwists] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z) :
    ∃ A : L.Sub Unit, N.field A ∧ FiniteHeight (N.act · A) ∧ Function.Injective (N.act · A) := by
  have h (u : Z) (ne : u ≠ 1) : ∃ A : L.Sub Unit, (N.field A ∧ FiniteHeight (N.act · A)) ∧ N.act u A ≠ A := by
    by_contra! h
    have all (ι : Type) [Finite ι] (X : L.Sub ι) (m : N.field X) : N.act u X = X := by
      obtain ⟨Y, y, e⟩ := N.act.exists_unit m
      refine (e u).1 ((agree (N.act u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)).closed.of_dist fun ε p => ?_).2
      obtain ⟨A, a, l, f⟩ := LowTwists.heights N y p
      exact ⟨A, ⟨⟨a, trivial⟩, h A ⟨a, f⟩⟩, l⟩
    exact ne (N.faithful u (N.injective_theta (by simpa [N.act_theta] using all _ _ (N.le (Θ.mem 0)))) all)
  let I := {A : L.Sub Unit // N.field A ∧ FiniteHeight (N.act · A)}
  have : Nonempty I := ⟨⊤, by simp, 0, by simp [Degrees.ht_top]⟩
  obtain ⟨X, cover⟩ := (HereditarilyLindelofSpace.isLindelof {u : Z | u ≠ 1}).indexed_countable_subcover (fun A : I => {u | N.act u A.1 ≠ A.1})
    (fun A => isOpen_ne_fun (N.act.continuous A.2.1) continuous_const) fun u ne => by simpa [I] using h u ne
  obtain ⟨A, a, f, k⟩ := N.act.exists_sum (fun n => (X n).2.1) fun n => (X n).2.2
  refine ⟨A, a, f, fun u u' e => mul_inv_eq_one.1 (by_contra fun ne => ?_)⟩
  obtain ⟨n, m⟩ := mem_iUnion.1 (cover ne)
  exact m (k _ (by simpa [a] using congrArg (N.act u'⁻¹ ·) e) n)

end GaussianFoundations.Integers
