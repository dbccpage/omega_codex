import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle.Basic
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle.StackInclusions

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α β ψ : Cell G} {N A B C M Q : Ω.Sub Unit} {X Y Z Y' Z' : Sys Ω} {R : Set Site} {ε : ℝ}

omit [Complete Ω] [IsRich Ω] in
private theorem kernel_le (n : On R N) (a : On R A) (m : On Rᶜ M) (b : On Rᶜ B) : N ⊓ M ⊓ (A ⊔ B) ≤ N ⊓ A ⊓ M ⊔ B := by
  have h := inf_sup_pow (X := N) (X' := A) (Q := B) (by sites) (by sites)
  have k := inf_sup_pow (X := M) (X' := B) (Q := N ⊓ A) (by sites) (by sites)
  have l := sup_inf_assoc_of_le (N ⊓ A) (inf_le_left : M ⊓ B ≤ M)
  simp only [Lin.Sub.pow_unit] at h k
  order

variable {v} in
theorem IsJetSys.exists_isJets (h : v.IsJetSys E (sys N A) Y) (e : S.IsCell E) (n : v.const N) (a : v.field A) :
    ∃ B, v.IsJets E (N ⊓ A) B ∧ sys N B = Y := by
  obtain ⟨M, C, B, s, j, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s.symm
  rw [← Hom.map_inf] at j
  refine ⟨perm g⁻¹ B, ?_, by rw [← sys_perm g N]; simp⟩
  simpa only [← perm_mul, inv_mul_cancel, perm_one] using j.perm e (v.field.perm_mem g (Class.inf _ (v.const_le n) a)) g⁻¹

theorem into_mul_quotient (q : v.const Q) (z : Q ≠ ⊤) (X : Sys Ω) : Into v.const 0 (X * sys ⊤ Q) X := by
  obtain ⟨C, c, i⟩ := v.rich.exists_isCompl (v.field_le_overfield_const (v.const_le q))
  refine (into_mul_const_right c fun h => z (by simpa [h] using i.sup_eq_top)).1 (SteinbergRankThree.Into.mul_left ?_ X)
  exact into_sys (hasMap_projAlong i.symm c q) (by simp [image_projAlong]) (by rw [← i.sup_eq_top, sup_comm, excess_sup_self₈, excess_eq_rank_sub_rank_inf₂, i.symm.inf_eq_bot]; simp)
    (by simp)

theorem into_jets_mul_pad (m : T ∈ v.frames) (f' : S.Fits T E') (g : S.Fits T α) (c : S.IsCell α.star) (e : S.IsCell E) (i : Margin α E E')
    (l : E ≤ E') (small : α.area ≤ E.area) (lt : 2 * (E'.area / E.area - 1) < ε) (z : Z.Over v.const v.field) (hZ : v.IsJetSys α.star Z Z')
    (hY : v.IsJetSys E (Z * v.pad T α) Y) : Into v.const ε (v.bundle T E Z') Y := by
  have f := f'.mono l
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  obtain ⟨N, A₀, U, cU, d, oN, o₀, n, a₀, pos, rfl⟩ := z.exists_copy_off T.countable
  obtain ⟨u, R, w, k, r, d', oU⟩ := SteinbergRankThree.IsEnergyMinimisingPair.exists_label v.rich (T.countable.union cU)
  have oT : On Uᶜ T.space := by sites [T.on_space]
  have oK : On Uᶜ (T.K v.pt α) := by sites [T.on_K v.pt α]
  have nT : v.const (N ⊓ T.space) := Class.inf _ n (v.const_space m)
  have fK : v.field (A₀ ⊔ T.K v.pt α) := Class.sup _ a₀ (v.field_K m α)
  have fM : v.field (N ⊓ T.space ⊓ (A₀ ⊔ T.K v.pt α)) := Class.inf _ (v.const_le nT) fK
  have a : v.field (N ⊓ A₀) := Class.inf _ (v.const_le n) a₀
  have off : u.Off (N ⊓ A₀) := oU.off (by sites)
  rw [pad, sys_mul oN o₀ oT oK] at hY
  obtain ⟨C', jC', rfl⟩ := hY.exists_isJets e nT fK
  obtain ⟨B', jB', rfl⟩ := hZ.exists_isJets c n a₀
  obtain ⟨C, Q, jC, q, oQ, rQ, le⟩ := v.exists_isJets_pad w k (r.union cU) oU d d' m f' g c e i small a n inf_le_left (by sites) oN
  have jB := v.isJets_stack c a w k off
  have oB : On (R ∪ U) _ := v.on_stack c a off (fun V => On.inl (oU V)) (by sites)
  generalize v.stack α.star u (N ⊓ A₀) = B at *
  simp only [Lin.Sub.pow_unit] at jC le
  rw [show N ⊓ T.space ⊓ (N ⊓ A₀ ⊔ T.K v.pt α) = N ⊓ T.space ⊓ (A₀ ⊔ T.K v.pt α) by have := kernel_le oN o₀ oT oK; order] at jC
  have rank {B} (j : v.IsJets α.star (N ⊓ A₀) B) : exc N B = exc N A₀ := by rw [j.excess_eq_excess_of_const c a n inf_le_left, inf_comm, excess_inf_of_le₅ le_rfl]
  have ov {B} (j : v.IsJets α.star (N ⊓ A₀) B) : (sys N B).Over v.const v.field := Sys.over_sys.2 ⟨n, j.field c a, rank j ▸ pos⟩
  have eQ : exc ⊤ Q = α.area / E.area := by simp [excess_of_ge₂, rQ]
  have pQ : 0 < exc ⊤ Q := eQ ▸ div_pos (α.area_star ▸ c.pos) e.pos
  have ovQ : (sys ⊤ Q).Over v.const v.field := Sys.over_sys.2 ⟨Class.top _, v.const_le q, pQ⟩
  have b : v.dom T (B ⊔ Q) := ⟨Class.sup _ (jB.field c a) (v.const_le q), by sites⟩
  have mul : sys N B * sys ⊤ Q = sys N (B ⊔ Q) := by rw [sys_mul (On.inr oN) oB (Class.top _) (by sites), inf_top_eq]
  have rB {E₁} (f : S.Fits T E₁) : exc (N ⊓ T.space) (v.jets T E₁ (B ⊔ Q)) = E₁.area / E.area * exc (N ⊓ T.space) C := by
    rw [v.excess_inf_space_jets m f b n (by sites), ← Sys.rank_sys N, ← mul, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, eQ, rank jB,
      jC.excess_eq_excess_of_const e fM nT inf_le_left, inf_comm _ (_ ⊔ _), excess_inf_of_le₅ le_rfl, excess_inf_sup_of_on_compl₂ oN o₀ oT oK, S.exc_K g]
    ring
  have h := SteinbergRankThree.into_and_into_of_excess (k := v.const) (N := N ⊓ T.space) (A := C) (B := v.jets T E (B ⊔ Q)) (ε := E'.area / E.area - 1)
    (by rw [rB f, div_self e.pos.ne', one_mul]) <| by
      have := le_sup_left.trans (v.jets_of_le m f' b l).ge
      have : rk (N ⊓ T.space ⊓ v.jets T E' (B ⊔ Q)) ≤ rk (N ⊓ T.space ⊓ C ⊓ v.jets T E (B ⊔ Q)) := rk_mono (by order)
      rw [sub_mul, ← rB f', excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
      linarith
  rw [← v.bundle_sys m f (by sites) b, ← mul] at h
  exact ((((into_bundle_bundle (jB'.into c a jB n inf_le_left p) m f (ov jB') (ov jB)).trans (v.into_bundle_mul m f (ov jB) ovQ)).trans h.2).trans
      (jC.into e fM jC' nT inf_le_left p)).mono (by linarith)

variable {v} in
theorem IsJetSys.over (h : v.IsJetSys E X Y) (e : S.IsCell E) (x : X.Over v.const v.field) : Y.Over v.const v.field := by
  obtain ⟨N, A, B, rfl, h, rfl⟩ := h
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  have a := v.field.inf (v.const_le n) a
  exact Sys.over_sys.2 ⟨n, h.field e a, by simpa [h.excess_eq_excess_of_const e a n inf_le_left]⟩

theorem exists_isJetSys (e : S.IsCell E) (x : X.Over v.const v.field) : ∃ Y, v.IsJetSys E X Y :=
  let ⟨B, h⟩ := v.exists_isJets e (v.field.inf (v.const_le x.source) x.kernel)
  ⟨_, _, _, B, X.sys_source, h, rfl⟩

end SteinbergForms.Variety.Var
