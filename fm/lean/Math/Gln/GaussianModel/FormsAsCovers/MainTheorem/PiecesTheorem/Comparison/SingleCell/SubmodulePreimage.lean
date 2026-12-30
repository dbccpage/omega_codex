import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.SumOfTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.PreimageInSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SolvedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SubmodulePreimage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}

theorem widen_eq {α β : Type} [Fintype α] [Fintype β] {V : Submodule C₀ᵐᵒᵖ (α → C₀)} {j : C₀ →+* Ω'} {m : Matrix β α Ω'} (mem : ∀ r c, m r c ∈ j.range)
    (h : ∀ v, v ∈ V ↔ m *ᵥ (j ∘ v) = 0) : widen j V = (Mx.lin m).ker := by
  classical
  choose x e using mem
  obtain rfl : (Matrix.of x).map j = m := Matrix.ext e
  generalize Matrix.of x = m at h ⊢; clear e
  obtain rfl : V = (Mx.lin m).ker := Submodule.ext fun v => (h v).trans (by
    rw [← show j ∘ (m *ᵥ v) = _ from funext (j.map_mulVec m v)]
    exact funext_iff.trans ((forall_congr' fun _ => map_eq_zero_iff j (AddMonoidHomClass.isometry_of_norm j (norm_hom j)).injective).trans funext_iff.symm))
  obtain ⟨y, reg⟩ : ∃ y : Matrix α β C₀, m * y * m = m := Prime.Inner.exists_inverse m
  refine le_antisymm (LinearMap.le_ker_iff_map.2 (le_bot_iff.1 ((widen_le j (N' := ⊥) (m := m) (LinearMap.le_ker_iff_map.1 le_rfl).le).trans_eq (widen_bot j)))) fun v (k : _ *ᵥ v = 0) => ?_
  refine img_map_le j (a := 1 - y * m) (le_trans ?_ ((Rk.le_closure _).trans (exists_gen _).choose_spec.ge)) ⟨v, show (j.mapMatrix (1 - y * m)) *ᵥ v = v by
    rw [map_sub, map_one, Matrix.sub_mulVec, RingHom.mapMatrix_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec, k]; simp⟩
  rintro _ ⟨w, rfl⟩
  exact (Matrix.mulVec_mulVec w m _).trans (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, reg]; simp)

variable {M M' : Y.Mod H} {L' : Flat fun _ => M} {l : ℕ} {c : Deg H} {ε : ℝ} {σ : Type} [Fintype σ]

variable (Γ) in
def cutRows (Q : N.Row L' c l) (m : Matrix σ (Fin l) (Up Γ.E)) : Matrix (σ ⊕ Fin l) (Σ _ : Unit, Fin l) (Up Γ.E) := (m.fromRows (Γ.lift Q.one - 1)).submatrix id (·.2)

variable (Γ) in
abbrev cutRow (Q : N.Row L' c l) (m : Matrix σ _ _) := (Mx.lin (cutRows Γ Q m)).ker

theorem mulVec_unit {α : Type} (m : Matrix α (Fin l) C₀) (v : (Σ _ : Unit, Fin l) → C₀) : m.submatrix id (fun r : Σ _ : Unit, Fin l => r.2) *ᵥ v = m *ᵥ (v ⟨(), ·⟩) :=
  funext fun _ => by simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma]

theorem one_idem (Q : N.Row L' c l) : Q.one * Q.one = Q.one := Q.toBasis.one_one

theorem mem_cutRow {Q : N.Row L' c l} {m : Matrix σ _ _} {v} : v ∈ cutRow Γ Q m ↔ m *ᵥ (v ⟨(), ·⟩) = 0 ∧ Γ.lift Q.one *ᵥ (v ⟨(), ·⟩) = (v ⟨(), ·⟩) := by
  have e : cutRows Γ Q m *ᵥ v = m.fromRows (Γ.lift Q.one - 1) *ᵥ (v ⟨(), ·⟩) := mulVec_unit ..
  change _ *ᵥ v = 0 ↔ _
  rw [e, Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, Matrix.sub_mulVec, sub_eq_zero, Matrix.one_mulVec]

theorem cutRows_mem (bounds : Γ.Bounds j) {Q : N.Row L' c l} {m : Matrix σ (Fin l) (Up Γ.E)} (mem : ∀ r c, m r c ∈ j.range) : ∀ r c, cutRows Γ Q m r c ∈ j.range
  | .inl _, _ => mem ..
  | .inr r, c => sub_mem (bounds.const _) (show (1 : Matrix (Fin l) (Fin l) (Up Γ.E)) r c.2 ∈ _ by rw [Matrix.one_apply]; split <;> simp only [one_mem, zero_mem])

theorem mass_cutRow {Q : N.Row L' c l} {m : Matrix σ (Fin l) (Up Γ.E)} : mass (cutRow Γ Q m) = Mx.rk Q.P - Mx.rk (m * Γ.lift Q.one) := by
  have idem : Γ.lift Q.one * Γ.lift Q.one = Γ.lift Q.one := (Matrix.map_mul ..).symm.trans (congrArg Γ.lift (one_idem Q))
  have rank : Mx.rk (Γ.lift Q.one) = Mx.rk Q.P := (FormsAsCovers.Summit.Prime.Yoneda.rk_hom ..).trans (FormsAsCovers.Summit.Prime.Yoneda.rk_hom ..)
  have image : cutRow Γ Q m = ((Mx.lin m).ker ⊓ Mx.img (Γ.lift Q.one)).map (.funLeft _ _ fun r : Σ _ : Unit, Fin l => r.2) := Submodule.ext fun v => mem_cutRow.trans
    ⟨fun k => ⟨(v ⟨(), ·⟩), ⟨k.1, _, k.2⟩, rfl⟩, by rintro ⟨_, ⟨k, w, rfl⟩, rfl⟩; exact ⟨k, (Matrix.mulVec_mulVec w _ _).trans (congrArg (· *ᵥ w) idem)⟩⟩
  rw [image, ← rank, ← Prime.Yoneda.mass_img, ← Prime.Yoneda.mass_img, Mx.img_mul]
  generalize Mx.img (Γ.lift Q.one) = V
  refine (length_map_of_injective (LinearMap.funLeft_injective_of_surjective _ _ _ fun r => ⟨⟨(), r⟩, rfl⟩) _).trans (eq_sub_of_add_eq' (dim_map_add_dim_ker_inf _ V))

theorem isBounded_cutRow (bounds : Γ.Bounds j) (p : IsConvex a.1) {m : Matrix σ (Fin (k a)) (Up Γ.E)}
    (mem : ∀ r c, m r c ∈ j.range) : Sites.IsBounded Γ R j p (cutRow Γ (R a p) m) := by
  choose x e using cutRows_mem (Q := R a p) bounds mem
  refine ⟨fun _ k => (mem_cutRow.1 k).2, _, inferInstance, _, widen_eq (cutRows_mem bounds mem) (V := (Mx.lin (.of x)).ker) fun v => ?_⟩
  refine funext_iff.trans (.trans (forall_congr' fun r => (map_eq_zero_iff j (AddMonoidHomClass.isometry_of_norm j (norm_hom j)).injective).symm.trans (Eq.congr_left ?_)) funext_iff.symm)
  exact (j.map_mulVec ..).trans (congrArg (Matrix.mulVec · _ r) (Matrix.ext e))

theorem tendsto_row (Q : N.Row L' c l) : Tendsto (fun n : ℕ => Model.dim M (c + T.deg (((n : ℝ), (n : ℝ)) + 1)) / n ^ 2) atTop (nhds (Mx.rk Q.P)) := by
  have one : Tendsto (fun n : ℕ => (n + 1 : ℝ) / n) atTop (nhds 1) := by simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  refine ((((Q.generates.tendsto_dim Q.1.1).comp (tendsto_add_atTop_nat 1)).mul (one.pow 2)).congr fun n => ?_).trans_eq (by simp)
  rw [Function.comp, Nat.cast_succ, div_pow, div_mul_div_cancel₀ (by positivity)]; rfl

theorem nears_top (t : Model.Over.IsTaut E.M) (holds : Sites.Holds Γ R j) (p : IsConvex a.1) (pos : 0 < ε) :
    Γ.Nears (fun _ => (R a p).1.1) (Sites.family T L a o ⊤) (cutRow (σ := Unit) Γ (R a p) 0) ε := by
  obtain ⟨Z, mat⟩ := NearSectionPair.exists_isMatrix (CategoryTheory.CategoryStruct.id E.M) (R a p).1.1 (R a p).1.1
  obtain ⟨V, ⟨𝒵, x, -⟩, close⟩ := exists_isCarried t t mat holds (isBounded_cutRow (σ := Unit) (m := 0) holds.bounds p fun _ _ => zero_mem _) (div_pos pos three_pos)
  have lim : Tendsto (fun n : ℕ => mass (𝒵 (n, n)) / n ^ 2) atTop (nhds (mass V)) :=
    ((x.tendsto holds.clears).comp (tendsto_atTop_diagonal.comp tendsto_natCast_atTop_atTop)).congr (by simp [Prime.Yoneda.area, _root_.sq])
  have size := le_of_abs_le close.abs_le
  rw [mass_cutRow, Matrix.zero_mul, Mx.rk_zero] at size
  refine ⟨𝒵, V, x, close.mono (by linarith only [pos]), ?_⟩
  filter_upwards [((tendsto_row (R a p)).sub lim).eventually_le_const (u := ε) (by linarith only [size, pos]), eventually_gt_atTop 0] with n l n0
  rw [← sub_div, div_le_iff₀ (by positivity), ← (mass_family (L := L) ⊤).trans (dm_top_moved_eq_dim (.refl _) L _)] at l
  exact ⟨(relLength_eq_mass_sup_sub ..).trans_le (le_of_eq_of_le (congrArg (mass · - _) (top_sup_eq _)) l), (congrArg ENNReal.toReal (Rk.eq_zero le_top)).trans_le (by simp; positivity)⟩

set_option maxHeartbeats 800000 in
theorem nears_cut {f : E.M ⟶ M} (t : Model.Over.IsTaut E.M) (t' : Model.Over.IsTaut M) (onto : ∀ b, Function.Surjective (f.app b)) (p : IsConvex a.1) {Q : N.Row L' (a + o) l} {Z}
    (mat : NearSectionPair.IsMatrix f (R a p).1.1 Q.1.1 Z) (holds : Sites.Holds Γ R j) (pos : 0 < ε) {U} {m : Matrix σ (Fin l) (Up Γ.E)}
    (mem : ∀ r c, (m * Γ.lift Z : Matrix σ (Fin (k a)) _) r c ∈ j.range)
    (near : Γ.Nears (fun _ : Unit => Q.1.1) (Sites.family T L' a o U) (cutRow Γ Q m) ε) :
    Γ.Nears (fun _ => (R a p).1.1) (Sites.family T L a o fun b => (U b).comap (Prime.Yoneda.across L L' f b)) (cutRow Γ (R a p) (m * Γ.lift Z)) (12 * ε) := by
  have fix : Γ.lift Q.one * Γ.lift Z = Γ.lift Z := by
    have e : Q.one * Z = Z := NearSectionPair.IsMatrix.one_mul (N := N) (U := (R a p).1) (V := Q.1) mat t t'
    exact (Matrix.map_mul (L := Q.one) (M := Z) (f := Prime.Yoneda.up Γ.j)).symm.trans (congrArg (Matrix.map · (Prime.Yoneda.up Γ.j)) e)
  refine nears_comap t t' mat holds pos near (r := Mx.rk (R a p).P - Mx.rk Q.P) (isBounded_cutRow holds.bounds p mem) (le_trans (le_of_eq ?_) pos.le) ?_ ?_
  · suffices le : (cutRow Γ (R a p) (m * Γ.lift Z)).map (Mx.lin (onFrames Γ Z)) ≤ cutRow Γ Q m from congrArg ENNReal.toReal (Rk.eq_zero le)
    rintro _ ⟨v, k, rfl⟩
    refine (mem_cutRow (Γ := Γ) (Q := Q) (m := m)).2 ?_
    rw [show (fun r => Mx.lin (onFrames Γ Z) v ⟨(), r⟩) = Γ.lift Z *ᵥ (v ⟨(), ·⟩) from funext fun r => congrFun (mulVec_unit (Γ.lift Z) v) r, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, fix]
    exact ⟨(mem_cutRow.1 k).1, rfl⟩
  · simpa only [(mass_across (L := L) (L' := L') t t' (onto _)).2, sub_div] using (tendsto_row (R a p)).sub (tendsto_row Q)
  have : Mx.rk (m * Γ.lift Z * Γ.lift (R a p).one) ≤ Mx.rk (m * Γ.lift Q.one) := by rw [← fix, ← Matrix.mul_assoc, Matrix.mul_assoc]; exact Mx.rk_mul_le_left ..
  rw [mass_cutRow, mass_cutRow]; linarith only [this, pos]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
