import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.ClosedField
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.ShadowSubmodule
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Pairs
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Maass (ulim udiag FieldUltrapower tendsto_rk_ultralimit)

theorem Pairs.limit_split {L : Lin} [Tensor L] {𝒰 : Ultrafilter ℕ} {u : ℕ → Op L} (t : Tendsto (fun n => defect (u n)) 𝒰 (𝓝 0)) {X}
    (x : ∀ n, Keeps (u n) X) : Split (ulim 𝒰 fun n => (u n).range) (ulim 𝒰 fun n => (u n).ker) (udiag 𝒰 L X) ∧
      Tendsto (fun n => rk (img (u n) X)) 𝒰 (𝓝 (rk (udiag 𝒰 L X ⊓ ulim 𝒰 fun n => (u n).range))) := by
  have a := tendsto_rk_ultralimit 𝒰 fun n => X ⊓ (u n).range
  have b := tendsto_rk_ultralimit 𝒰 fun n => X ⊓ (u n).ker
  rw [Maass.ultralimit_inf, Maass.ulim_const_eq_ultrapowerDiagonal] at a b
  exact ⟨ge_of_tendsto' (a.add b) fun n => (Emb.rk_eq _ X).trans_le (split_of_keeps (x n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using a.sub t) a
    (fun n => by linarith [rank_nullity (u n) X, defect_eq_rk (u n), rk_parts_le X (u n).range (u n).ker]) fun n => rk_mono (le_inf (x n) img_le_range)⟩

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L}
  {P P' Q : L.Sub Unit} {Z : k.Sub Unit} {S S' V : Set Site}

theorem Pairs.tendsto_shadow (closed : SeparablyClosed k) (c : S.Countable) (c' : S'.Countable) (apart : Disjoint S S') (oP : On S P) (oQ : On S' Q)
    (oZ : On S' Z) (dom : Dominates j V Q Z) (v : V ⊆ S') {u : ℕ → Op k} (l : ∀ n, Lies Vᶜ (u n)) (t : Tendsto (fun n => defect (u n)) (hyperfilter ℕ) (𝓝 0))
    (p : ∀ n, Keeps (up j (u n)) P) (q : ∀ n, Keeps (up j (u n)) Q) :
    Tendsto (fun n => rk (img (up j (u n)) (P ⊓ Q)) - rk (img (up j (u n)) (P ⊓ j Z))) (hyperfilter ℕ) (𝓝 0) := by
  let 𝒰 := hyperfilter ℕ
  have rich : Maass.IsRich k := ⟨Products.out.rich⟩
  have t' : Tendsto (fun n => defect (up j (u n))) (hyperfilter ℕ) (𝓝 0) := by simpa only [defect, ← map_mul, OpHom.rank_map] using t
  obtain ⟨J, e⟩ : ∃ J : SitedFieldEmbedding (FieldUltrapower 𝒰 k) (FieldUltrapower 𝒰 L), ∀ X : ℕ → k.Sub Unit, J (ulim 𝒰 X) = ulim 𝒰 fun n => j (X n) := ⟨.uprod 𝒰 fun _ => j, by simp⟩
  have eI : J (ulim 𝒰 fun n => (u n).range) = ulim 𝒰 fun n => (up j (u n)).range := by simp [e]
  have eK : J (ulim 𝒰 fun n => (u n).ker) = ulim 𝒰 fun n => (up j (u n)).ker := by simp only [e, ← Op.ker_map]; rfl
  have dom' : Dominates J V (udiag 𝒰 L Q) (udiag 𝒰 k Z) := ⟨by simpa using dom.rk_eq, fun o => by
    obtain ⟨C, -, oC, rfl⟩ := Maass.exists_ultralimit_on o
    simpa only [e, Maass.ultralimit_inf, Maass.ulim_const_eq_ultrapowerDiagonal] using
      le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit 𝒰 fun n => Q ⊓ j (C n)) (tendsto_rk_ultralimit 𝒰 fun n => Z ⊓ C n) fun n => dom.le (oC n)⟩
  have main := eq_of_closed (I := ulim 𝒰 fun n => (u n).range) (K := ulim 𝒰 fun n => (u n).ker) Maass.IsRich.out
    (Nullstellensatz.theorem89Closed (hyperfilter ℕ) _ (fun _ => rich.out) _ (Maass.FieldUltraproduct.ultra 𝒰 fun _ => k) fun _ => closed) c c' apart
    (by simpa only [← Maass.ultralimit_inf, Maass.ultralimit_eq_bot_iff, defect_eq_rk] using t) (by simpa using (limit_split t fun _ => .top).1)
    ((udiag 𝒰 L).on oP) ((udiag 𝒰 L).on oQ) (by rw [eI, eK]; exact (limit_split t' p).1) (by rw [eI, eK]; exact (limit_split t' q).1)
    ((udiag 𝒰 k).on oZ) dom' v (Maass.on_ultralimit (.of_forall fun n => Class.map _ (Op.lies_iff.1 (l n))))
    (Maass.on_ultralimit (.of_forall fun n => Class.comap _ (Op.lies_iff.1 (l n))))
  rw [eI, ← Maass.ulim_const_eq_ultrapowerDiagonal Z, e, Maass.ulim_const_eq_ultrapowerDiagonal, ← Hom.map_inf, ← Hom.map_inf] at main
  exact sub_eq_zero.2 main ▸ (limit_split t' fun n => (p n).inf (q n)).2.sub (limit_split t' fun n => (p n).inf ((dom.keeps (c'.mono v) (l n) (q n)).up j)).2

theorem Alike.inf (closed : SeparablyClosed k) (a : Alike j M.ring P P') (h : M.IsSub j P) (h' : M.IsSub j P') (o : On M.sitesᶜ Q) :
    Alike j {u | u ∈ M.ring ∧ Keeps (up j u) Q} (P ⊓ Q) (P' ⊓ Q) := fun ε pos => by
  by_contra! bad
  choose u m small far using fun n : ℕ => bad (1 / (n + 1)) (by positivity)
  have t := (squeeze_zero (fun n => (rk_nonneg _).trans (defect_eq_rk _).ge) small tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨T, d, cT, oQ⟩ := On.exists_countable o
  rw [Set.subset_compl_iff_disjoint_left] at d
  obtain ⟨U, cU, oU⟩ := exists_lies u
  obtain ⟨V, cV, iV, v⟩ := exists_fresh ((M.countable.union cT).union cU)
  obtain ⟨Z, oZ, dom⟩ := exists_dominates Products.out.packings j oQ cT iV (by sites)
  have l (n) : Lies Vᶜ (u n) := (oU.apply n).mono (by sites)
  obtain ⟨q, i, rfl, lq⟩ : ∃ q : Op k, q * q = q ∧ q.range = Z ∧ Lies M.sitesᶜ q := by
    obtain ⟨q, i, r, -⟩ := Op.exists_proj (exists_isCompl Z).choose_spec
    obtain ⟨g, e, o⟩ := Maass.exists_perm_off M.countable (X := Z) (by sites) q.graph
    exact ⟨g • q, by rw [← smul_mul', i], by simp [r, e], Op.lies_iff.2 (by simpa using o)⟩
  have mq := M.mem_of_lies lq
  have lim {P} (h : M.IsSub j P) : ∀ᶠ n in hyperfilter ℕ, |rk (img (up j (u n)) (P ⊓ Q)) - rk (img (up j (u n * q)) P)| < ε / 3 := by
    have : img (up j q) P = P ⊓ j q.range := by
      rw [← range_ofFEmb]; exact (le_inf (h.keeps mq) img_le_range).antisymm (inf_le_img (by rw [← map_mul, i]))
    simp only [map_mul, img_mul, this]
    exact (tendsto_shadow closed M.countable (cT.union cV) (by sites) h.lies (On.inl oQ) oZ dom Set.subset_union_right l t (fun n => h.keeps (m n).1)
      fun n => (m n).2).abs.eventually_lt_const (by simpa using pos)
  obtain ⟨δ, δ0, near⟩ := a (ε / 3) (by positivity)
  obtain ⟨n, x, y, z⟩ := ((lim h).and ((lim h').and (t.eventually_le_const δ0))).exists
  have : defect (u n * q) ≤ defect (u n) := by
    have := rank_nullity (u n) (u n * q).range
    rw [defect, mul_assoc, (keeps_range i).1 (dom.keeps cV (l n) (m n).2), defect_eq_rk]
    simp only [img_range, Op.rk_range] at this
    linarith [rk_mono (inf_le_inf_right (u n).ker (Op.range_mul_le (x := u n) (y := q)))]
  have w := near _ (mul_mem (m n).1 mq) (this.trans z)
  rw [abs_lt] at x y; rw [abs_le] at w
  exact (far n).not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

end FormsAsCovers.Tuples
