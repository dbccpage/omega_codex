import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.GraphPairing
import Gln.Reciprocity.FontaineMazur.Traces.Subgroups

noncomputable section

open Function Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Integral

variable {B Ω R Q Q' α α' : Type} [Finite B] [Nonempty B] [AddCommGroup Ω] [Finite Ω] [AddCommGroup R]
  [Finite R] [AddCommGroup Q] [Finite Q] [AddCommGroup Q'] [Finite Q'] {P : Points} (M : Model) {p : ℕ}

def poles (β : P.Pairing) (Z : Ω → R) (C : AddSubgroup R) (H : P.Point Ω) : ℝ :=
  β.pair (P.sum H 0) (P.info fun x : Ω × R => ((x.2 + Z x.1 : R) : R ⧸ C)) -
    β.pair (P.sum H 0) (P.info fun x : Ω × R => x.2 + Z x.1)

theorem exchange (v : M.Place p) (δ : ℝ) (T : B → Ω × R) (H : M.Point Ω) (y : M.Point B) (Z : Ω → R)
    (C : AddSubgroup R) {W : B → α} {W' : B → α'} (hW : IsUniform W) (hW' : IsUniform W') (ϱ : B → R)
    {K : Set R} (carry : ∀ ω b, (T b).2 + Z (ω + (T b).1) - Z ω - ϱ b ∈ K)
    (same : ∀ b b', ϱ b = ϱ b' ∧ W b = W b' ↔ W' b = W' b') (mem : ∀ b b', W b = W b' → ϱ b - ϱ b' ∈ C)
    (full : ∀ b, ∀ c ∈ C, ∃ b', W b' = W b ∧ ϱ b' = ϱ b + c) :
    (M.atDepth v δ).pair y (M.noise W) - (M.atDepth v δ).pair y (M.noise W') ≤ poles (M.atDepth v δ) Z C H +
      M.move (shearBy T) (M.sum (M.sum H 0) y) * ‖M.noise W‖ + 4 * (‖H‖ + ‖y‖) * √(log K.ncard) := by
  set Y := M.sum (M.sum H (0 : M.Point R)) y with hY
  have norm : ‖Y‖ ≤ ‖H‖ + ‖y‖ := by simpa using M.norm_sum_le (M.sum H (0 : M.Point R)) y
  let e : Ω × R ≃ R × Ω := (Equiv.prodComm _ _).trans (shearBy Z)
  have hZ : IsUniform fun x : Ω × R => x.2 + Z x.1 := isUniform_fst.comp_equiv e
  have hC : IsUniform fun x : Ω × R => ((x.2 + Z x.1 : R) : R ⧸ C) := (isUniform_mk C).comp_fst.comp_equiv e
  have key {κ : Type} {V : B → κ} (hV : IsUniform V) :
      |(M.atDepth v δ).pair (M.relabel (shearBy T) Y) (M.sum (M.info fun x : Ω × R => x.2 + Z x.1) (M.info V)) -
        (M.atDepth v δ).pair Y (M.info fun x : (Ω × R) × B => (x.1.2 + Z x.1.1 + ϱ x.2, V x.2))| ≤
        (‖H‖ + ‖y‖) * (2 * √(log K.ncard)) := by
    rw [← Points.Pairing.pair_relabel _ (shearBy T).symm, M.relabel_symm_relabel, ← M.info_prodMap hZ hV,
      M.relabel_info]
    refine (Points.Pairing.abs_pair_sub_le_right ..).trans (mul_le_mul norm ?_ dist_nonneg
      ((EuclideanCone.norm_nonneg _).trans norm))
    refine dist_info_le _ ((hZ.prodMap hV).comp_equiv (shearBy T))
      (((hZ.prodMap hV).comp_equiv (shearBy fun b => (0, ϱ b))).congr (by simp [add_right_comm])) _
      (sqrt_logRange_le fun x : (Ω × R) × B => carry x.1.1 x.2) fun x x' h => ?_
    simp only [Equiv.symm_symm, shearBy_apply, Prod.mk.injEq, Prod.fst_add, Prod.snd_add]
    exact and_congr_left' (Points.eq_iff_eq_of_sub_eq (by convert h using 1 <;> abel))
  have first := (abs_le.1 (key hW)).2
  have second := (abs_le.1 (key isUniform_id)).1
  rw [M.info_congr (Z := fun x : (Ω × R) × B => (x.1.2 + Z x.1.1 + ϱ x.2, x.2))
    (W := fun x => (x.1.2 + Z x.1.1, x.2)) (by simp +contextual), M.info_prodMap hZ isUniform_id] at second
  have four := (M.atDepth v δ).four_points_dist Y (M.relabel (shearBy T) Y)
    (M.sum (M.info fun x : Ω × R => x.2 + Z x.1) (M.info W))
    (M.sum (M.info fun x : Ω × R => x.2 + Z x.1) (M.info fun x => x))
  rw [M.dist_sum_right, ← M.noise_dist_infoSubWhole, M.noise_infoSubWhole_of_injective (Z := fun x : B => x) injective_id,
    show dist (M.noise W) 0 = ‖M.noise W‖ from
      (sq_eq_sq₀ dist_nonneg (EuclideanCone.norm_nonneg _)).1 (by simp [EuclideanCone.dist_sq_eq]), dist_comm Y, ← Points.move] at four
  have last := pair_info_le M v δ (X := fun x : (Ω × R) × B => (x.1.2 + Z x.1.1 + ϱ x.2, W x.2)) hC hW'
    (by simp [same]) (fun x x' h => by
      obtain ⟨h, h'⟩ := Prod.mk.inj h
      rw [QuotientAddGroup.eq_iff_sub_mem, sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm ..))]
      exact mem _ _ h'.symm)
    (fun x a h => by
      obtain ⟨b, hb, hb'⟩ := full x.2 _ (QuotientAddGroup.eq_iff_sub_mem.1 h)
      exact ⟨b, Prod.ext (by simp only [hb']; abel) hb⟩) (M.sum H 0) y
  simp only [hY, Points.Pairing.pair_sum, Points.Pairing.pair_noise, poles] at first second four ⊢
  linarith

theorem noise_pair_fibrePoint_quotient (β : P.Pairing) (q : Q →+ Q') (onto : Surjective q) (H : P.Point Ω)
    (y : P.Point B) (f : B → Ω) (g : B → Q) :
    β.pair (P.sum (P.sum H 0) y) (P.noise fun x : (Ω × Q) × B => (x.1.1 - f x.2, q (x.1.2 - g x.2))) =
      β.pair (P.sum (P.sum H 0) y) (graph P fun e => (f e, q (g e))) := by
  obtain ⟨n, e, he⟩ : ∃ (n : ℕ) (e : Q' × Fin (n + 1) ≃ Q), ∀ x, q (e x) = x.1 := by
    obtain ⟨n, e, he⟩ := (isUniform_addMonoidHom q).exists_equiv
    exact ⟨n, ((Equiv.subtypeUnivEquiv onto).symm.prodCongr (.refl _)).trans e, fun _ => he _⟩
  have := β.pair_relabel ((Boxes.rightComm _ B _).trans
    (((Equiv.prodAssoc Ω _ _).trans ((Equiv.refl _).prodCongr e)).prodCongr (.refl _)))
    (P.sum (P.sum (P.sum H 0) y) 0) (P.sum (graph P fun e => (f e, q (g e))) (P.noise fun _ => ()))
  rw [β.pair_sum, β.zero_pair, add_zero] at this
  rw [← this]
  congr 1
  · simp [← P.relabel_relabel, Boxes.relabel_rightComm, P.relabel_prodCongr, P.relabel_prodAssoc]
  · rw [graph, ← P.noise_infoSubWhole_prodMap (isFrame_graph fun e => (f e, q (g e))).left (isUniform_const ())]
    exact (P.noise_relabel_infoSubWhole_eq _ fun x x' => by simp [Boxes.rightComm, he, Prod.ext_iff]).symm

theorem exchange_graph (v : M.Place p) (δ : ℝ) (F : Equiv.Perm Ω) (H : M.Point Ω) (y : M.Point B) (Z : Ω → R)
    (q : Q →+ Q') (onto : Surjective q) (χ : Q →+ R) (inj : ∀ z, q z = 0 → χ z = 0 → z = 0) (f : B → Ω)
    (g : B → Q) {K : Set R} (carry : ∀ ω ω' e, Z (ω + F (ω' + f e)) - Z ω - Z (F ω') - χ (g e) ∈ K) :
    (M.atDepth v δ).pair (M.sum (M.sum (M.relabel F.symm H) 0) y) (graph M.toPoints fun e => (f e, q (g e))) -
      (M.atDepth v δ).pair (M.sum (M.sum (M.relabel F.symm H) 0) y) (graph M.toPoints fun e => (f e, g e)) ≤
      poles (M.atDepth v δ) Z (q.ker.map χ) H +
        M.move (shear id) (M.sum H H) * √(log (Nat.card Q) + log (Nat.card B)) +
        4 * (‖H‖ + (‖H‖ + ‖y‖)) * √(log K.ncard) := by
  have hW : IsUniform fun x : (Ω × Q) × B => (x.1.1 - f x.2, q (x.1.2 - g x.2)) :=
    (isUniform_id.prodMap (isUniform_addMonoidHom q)).comp_fst.comp_equiv (shearBy fun e => (f e, g e)).symm
  rw [← noise_pair_fibrePoint_quotient _ q onto]
  refine (exchange M v δ (fun x => Prod.map F (-χ ·) x.1) H _ Z (q.ker.map χ) hW
    (isFrame_graph fun e => (f e, g e)).left
    (fun x => Z (F (x.1.1 - f x.2)) - χ (x.1.2 - g x.2)) (K := K) (fun ω x => ?_) (fun x x' => ?_)
    (fun x x' h => ?_) ?_).trans ?_
  · convert carry ω (x.1.1 - f x.2) x.2 using 1
    simp; abel
  · simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    refine ⟨fun ⟨h, h₁, h₂⟩ => ⟨h₁, sub_eq_zero.1 (inj _ (by rw [map_sub, h₂, sub_self]) ?_)⟩,
      fun h => by simp only [h, and_self]⟩
    rw [h₁, sub_right_inj] at h
    rw [map_sub, h, sub_self]
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [h₁, sub_sub_sub_cancel_left, ← map_sub]
    exact AddSubgroup.mem_map_of_mem _ (by rw [AddMonoidHom.mem_ker, map_sub, h₂, sub_self])
  · rintro x _ ⟨z, hz : q z = 0, rfl⟩
    exact ⟨((x.1.1, x.1.2 - z), x.2), by simp [hz], by simp; abel⟩
  rw [move_comp_fst, move_prodMap, move_relabel_symm]
  gcongr
  · exact Boxes.move_nonneg ..
  · refine le_sqrt_of_sq_le ?_
    rw [M.norm_noise_sq hW, logRange_of_surjective fun x => ?_]
    · simp only [log_card_prod]
      linarith [log_natCast_nonneg (Nat.card Q')]
    obtain ⟨z, hz⟩ := onto x.2
    obtain ⟨e⟩ := ‹Nonempty B›
    exact ⟨((x.1 + f e, z + g e), e), by simp [hz]⟩
  · simpa using M.norm_sum_le (M.sum (M.relabel F.symm H) (0 : M.Point Q)) y

def share {T : ℕ} [NeZero T] (β : P.Pairing) (y : P.Point (ZMod T)) (f : ZMod T → Ω) (m : ℕ+)
    (H : P.Point Ω) : ℝ :=
  β.pair (P.sum (P.sum H 0) y) (graph P fun e => (f e, (e.val : ZMod m)))

def order (z : R) : ℕ+ := ⟨addOrderOf z, addOrderOf_pos z⟩

@[simp] theorem coe_order (z : R) : (order z : ℕ) = addOrderOf z := rfl

theorem share_sub_share_le {T : ℕ} [NeZero T] (v : M.Place p) (δ : ℝ) (F : Equiv.Perm Ω) (H : M.Point Ω)
    (y : M.Point (ZMod T)) (Z : Ω → R) (z : R) (m : ℕ+) (f : ZMod T → Ω) {K : Set R}
    (carry : ∀ ω ω' e, Z (ω + F (ω' + f e)) - Z ω - Z (F ω') - e.val • z ∈ K) :
    share (M.atDepth v δ) y f m (M.relabel F.symm H) -
      share (M.atDepth v δ) y f (order ((m : ℕ) • z) * m) (M.relabel F.symm H) ≤
      poles (M.atDepth v δ) Z (.zmultiples ((m : ℕ) • z)) H +
        M.move (shear id) (M.sum H H) * √(log (order ((m : ℕ) • z) * m : ℕ+) + log T) +
        4 * (‖H‖ + (‖H‖ + ‖y‖)) * √(log K.ncard) := by
  set N := order ((m : ℕ) • z) * m
  obtain ⟨χ, hχ⟩ : ∃ χ : ZMod N →+ R, ∀ k : ℕ, χ k = k • z :=
    ⟨ZMod.lift N ⟨zmultiplesHom R z, by simp [N, mul_smul]⟩, fun k => by
      rw [← Int.cast_natCast (R := ZMod N) k, ZMod.lift_coe]; simp⟩
  obtain ⟨q, hq⟩ : ∃ q : ZMod N →+ ZMod m, ∀ k : ℕ, q k = k :=
    ⟨(ZMod.castHom (dvd_mul_left (m : ℕ) _) (ZMod m)).toAddMonoidHom, 
      map_natCast (ZMod.castHom (dvd_mul_left (m : ℕ) _) _)⟩
  have ker (u) (h : q u = 0) : ∃ k : ℕ, u = (k * m : ℕ) := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective u
    obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff ..).1 (hq k ▸ h)
    exact ⟨k, by rw [mul_comm]⟩
  have image : q.ker.map χ = .zmultiples ((m : ℕ) • z) := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le.2 ⟨(m : ℕ), by simp [hq], hχ _⟩)
    rintro _ ⟨u, h, rfl⟩
    obtain ⟨k, rfl⟩ := ker u h
    rw [hχ, mul_smul]
    exact AddSubgroup.nsmul_mem_zmultiples ..
  have := exchange_graph M v δ F H y Z q (fun u => ⟨u.val, by rw [hq, ZMod.natCast_zmod_val]⟩) χ
    (fun u h h' => by
      obtain ⟨k, rfl⟩ := ker u h
      rw [hχ, mul_smul] at h'
      exact (ZMod.natCast_eq_zero_iff ..).2 (mul_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero h') _))
    f (fun e => e.val) (K := K) (by simpa only [hχ] using carry)
  simpa only [hq, image, Nat.card_zmod, share] using this

end FontaineMazurTheory.DeRham.Integral
