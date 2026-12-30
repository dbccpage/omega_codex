import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.ScalarRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Ground
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd spare)
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {B : Ground} {I ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {α β : ι → Type} [∀ l, Fintype (α l)] [∀ l, Fintype (β l)] {𝒰 : Ultrafilter I} {U : Set Site}

variable (I) in
def ofFixed : B.ring →+* B.seqs I := ((Pi.constRingHom I _).comp B.ring.subtype).codRestrict _ fun x => B.mem_seqs.2 fun _ => x.2

structure Cell.HasSpan (c : B.Cell 𝒰) (m : ℕ) (U : Set Site) {α : Type} (W : Matrix α κ (Op (c.Λ m).L)) : Prop where
  count : U.Countable
  on : Lies (.range odd ∪ even '' U) W
  keeps (a : B.ring) : Lies Uᶜ a.1 → ∃ C : Matrix κ κ (Op (c.Λ m).L), c.ρ m (ofFixed I a) • W = W * C

namespace Cell.HasSpan
variable {c : B.Cell 𝒰} {m : ℕ}

theorem copy {α : Type} {W : Matrix α κ _} (h : c.HasSpan m U W) (γ : 𝔖) : c.HasSpan m (γ '' U) (spare γ • W) := by
  refine ⟨h.count.image _, (h.on.image (spare γ)).mono ?_, fun a l => ?_⟩
  · rintro _ ⟨_, ⟨t, rfl⟩ | ⟨t, n, rfl⟩, rfl⟩ <;> simp [*]
  obtain ⟨C, e⟩ := h.keeps ⟨_, B.smul_mem γ⁻¹ a.2⟩ ((l.image γ⁻¹).mono (by rintro _ ⟨t, n, rfl⟩ k; exact n ⟨_, k, by simp⟩))
  refine ⟨spare γ • C, Matrix.ext fun i k => ?_⟩
  rw [c.smul m γ (a := ofFixed I ⟨_, B.smul_mem γ⁻¹ a.2⟩) (b := ofFixed I a) (funext fun _ => (smul_inv_smul γ a.1).symm)]
  simpa [mul_apply, Finset.smul_sum] using congrArg (spare γ • ·) (congrFun₂ e i k)

end Cell.HasSpan

variable {L : Type} [OpField L] {S₀ : Set Site}

structure Cell.Reads (c : B.Cell 𝒰) (m : ℕ) (χ : Op (c.Λ m).L →+* L) (U S₀ : Set Site) : Prop where
  count : U.Countable
  smul (g : 𝔖) : (∀ t ∈ U, g t = t) → ∃ γ : 𝔖, (∀ t ∈ S₀, γ t = t) ∧ ∀ x, χ (spare g • x) = spare γ • χ x
  consts : ∃ (C : Type) (_ : OpField C) (f : C →ₒ B.E) (mem : ∀ x, f x ∈ B.ring), ∀ x, Lies Uᶜ x → Lies (even '' S₀ᶜ) (χ (c.ρ m (ofFixed I ⟨f x, mem x⟩)))

structure Cell.Sees (c : B.Cell 𝒰) (m : ℕ) (χ : Op (c.Λ m).L →+* L) (U S₀ : Set Site) {α : Type} (W : Matrix α κ L) : Prop extends c.Reads m χ U S₀ where
  on : Lies (.range odd ∪ even '' S₀) W
  keeps (a : B.ring) : Lies Uᶜ a.1 → ∃ C : Matrix κ κ L, χ (c.ρ m (ofFixed I a)) • W = W * C

namespace Cell.Sees
variable {c : B.Cell 𝒰} {m : ℕ} {χ : Op (c.Λ m).L →+* L}
variable [Countable I] (s : B.SplitsAt tripleUltrafilter) (h : B.SplitsAt 𝒰)
include s h

theorem exists_share {α : Type} [Fintype α] {W : Matrix α κ _} (k : c.Sees m χ U S₀ W) {z : B.E} (off : Lies Uᶜ z) {ε : ℝ} (pos : 0 < ε) :
    ∃ e : B.ring, ‖z * e‖ ≤ ε ∧ Mx.rk ((χ.comp (c.ρ m)) (1 - ofFixed I e) • W) ≤ ‖z‖ * Mx.rk W + ε := by
  classical
  obtain ⟨ρ, eq⟩ : ∃ ρ : B.seqs (ℕ × ℕ × ℕ) →+* _, ∀ a, ρ a = mk₃ fun i => (χ.comp (c.ρ m)) (ofFixed I (B.term i a)) :=
    ⟨mk₃.comp (RingHom.pi fun i => ((χ.comp (c.ρ m)).comp (ofFixed I)).comp (B.term i)), fun _ => rfl⟩
  have less (a) : ‖ρ a‖ ≤ ‖B.generic tripleUltrafilter a‖ := eq a ▸ le_of_tendsto_of_tendsto' (tendsto_mk₃ _) (UltraPower.tendsto_rank tripleUltrafilter a.1) fun i =>
    ((norm_hom χ _).trans_le ((h.specialises c m).le _)).trans_eq ((UltraPower.diag 𝒰).rank_map (a.1 i))
  have lim (a) : ρ a • limitMatrix (fun _ => W) = limitMatrix fun i => (χ.comp (c.ρ m)) (ofFixed I (B.term i a)) • W := eq a ▸ Matrix.ext fun _ _ => (_root_.map_mul mk₃ ..).symm
  obtain ⟨e, lies, idem, ⟨zero, small⟩, -⟩ := s.exists_space ((UltraPower.diag tripleUltrafilter).lies_iff.2 off) k.count
  have := SplitsAt.le_of_split (μ := fun q => Mx.rk (ρ q • limitMatrix fun _ => W) / (Fintype.card α + 1)) (𝒰 := tripleUltrafilter) k.count
    (fun q => ⟨div_nonneg (Mx.rk_nonneg _) (by positivity), (div_le_iff₀' (by positivity)).2 ?_⟩) (fun {q b} i o comm => ?_) (fun {g} q f => ?_) (b := 1 - e)
    (by rw [_root_.map_mul] at idem; simp only [_root_.map_mul, _root_.map_sub, RingHom.map_one]; exact IsIdempotentElem.one_sub idem)
    (lies_pi.2 fun i => (lying B.E _).sub_mem (x := 1) (y := e.1 i) (one_mem _) (lies.apply i))
  · rw [RingHom.map_one, one_smul, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity), lim, tendsto_nhds_unique (tendsto_limitMatrix fun _ => W) tendsto_const_nhds,
      _root_.map_sub, RingHom.map_one] at this
    rw [OpHom.rank_map] at small
    obtain ⟨i, x, y⟩ := (((UltraPower.tendsto_rank tripleUltrafilter ((fun _ => z) * e.1)).eventually_le_const ((norm_eq_zero.2 ((_root_.map_mul ..).trans zero)).trans_lt pos)).and
      ((tendsto_limitMatrix _).eventually_le_const ((this.trans (mul_le_mul_of_nonneg_right small (Mx.rk_nonneg W))).trans_lt (lt_add_of_pos_right _ pos)))).exists
    exact ⟨B.term i e, x, y⟩
  · rw [smul_eq_diagonal_mul]
    exact (Mx.rk_mul_le_left ..).trans (le_trans (by simp) (mul_le_mul (le_add_of_nonneg_right zero_le_one) (less q) (norm_nonneg _) (by positivity)))
  · choose C e using fun i => k.keeps (B.term i b) (o.apply i)
    replace e := ((lim b).trans (congrArg limitMatrix (funext e))).trans (limitMatrix_mul₂ _ C)
    replace i : ρ b * ρ b = ρ b := sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa only [_root_.map_sub, i, sub_self, norm_zero, ρ.map_mul] using less (b * b - b)))
    generalize limitMatrix (fun _ => W) = V, limitMatrix C = C at e ⊢
    replace e : ρ b • ρ q • V = (ρ q • V) * C := by rw [smul_smul, ← (comm.map ρ).eq, mul_smul, e, Matrix.smul_mul]
    rw [← add_div, comm.eq, ((Commute.one_right q).sub_right comm).eq, _root_.map_mul, _root_.map_mul, _root_.map_sub, RingHom.map_one, mul_smul, mul_smul]; congr 1
    generalize ρ q • V = V, ρ b = p at e i
    have := rk_frobenius (Matrix.diagonal fun _ : α => 1 - p) V C
    rw [Matrix.mul_assoc, ← e, ← smul_eq_diagonal_mul, ← smul_eq_diagonal_mul, smul_smul, one_sub_mul, i, sub_self, zero_smul, Mx.rk_zero] at this
    exact le_antisymm (le_trans (by simp [← add_smul]) (Mx.rk_add_le ..)) (by linarith)
  rw [lim, lim]
  obtain ⟨γ, fix, smul⟩ := k.smul g f
  refine congrArg (· / _) (tendsto_nhds_unique (tendsto_limitMatrix _) ((tendsto_limitMatrix _).congr fun t => ((congrArg Mx.rk (Matrix.ext fun i j => ?_)).trans (Mx.rk_copy (spare γ))).symm))
  exact (congrArg₂ (· * ·) ((congrArg χ (c.smul m g (a := ofFixed I (B.term t q)) (b := ofFixed I (B.term t (Ground.copy g q))) rfl)).trans (smul _)) (congrFun₂ (k.on.fixed (g := spare γ) (by
    rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩); exacts [by simp, by simp [fix t n]])) i j).symm).trans (smul_mul' ..).symm

set_option maxHeartbeats 1000000 in
theorem rk_pair_le {W : ∀ l, Matrix (α l) κ L} (span : c.Sees m χ U S₀ (stack W)) {x y : B.E} (ox : Lies Uᶜ x) (oy : Lies Uᶜ y)
    (T : ∀ l, Matrix (β l) (α l) (UltraPower B.E 𝒰)) (M N : ∀ l, Matrix (β l) (α l) h.ring) : pair (M · |>.map (χ.comp (h.loc c m))) (N · |>.map (χ.comp (h.loc c m))) W ≤ Mx.rk (stack W) +
      2 * ∑ l, (Mx.rk ((M l).map h.ring.subtype - MulOpposite.op (UltraPower.diag 𝒰 x) • T l) + Mx.rk ((N l).map h.ring.subtype - MulOpposite.op (UltraPower.diag 𝒰 y) • T l)) := by
  classical
  have on := span.on
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt (half_pos pos) (1 + ∑ l, (Fintype.card (α l) : ℝ))
  obtain ⟨K, _, j, mem, even⟩ := span.consts
  obtain ⟨V, v, near⟩ := exists_lies ((x, y), fun p : Σ l, β l × α l => ((M p.1 p.2.1 p.2.2).1, (N p.1 p.2.1 p.2.2).1))
  obtain ⟨near, entries⟩ := lies_prod.1 near
  obtain ⟨E, S, units, few, d, o⟩ := FormsAsCovers.Hall.exists_units Bool K (span.count.union v)
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨φ, val, lies, same⟩ : ∃ φ : K →+* B.seqs I, (∀ x, ofFixed I ⟨j x, mem x⟩ = φ x) ∧ (∀ a b, Lies S (φ (E a b)).1) ∧ ∀ x, B.generic 𝒰 (φ x) = UltraPower.diag 𝒰 (j x) :=
    ⟨(ofFixed I).comp (j.toRingHom.codRestrict _ mem), fun _ => rfl, fun a b => lies_pi.2 fun _ => j.lies_iff.2 (o a b), fun _ => rfl⟩
  have far a b : j (E a b) ∈ lying _ Uᶜ := (j.lies_iff.2 (o a b)).mono d.subset_compl_left
  obtain ⟨e, zero, half⟩ := span.exists_share s h ((lying _ Uᶜ).add_mem (mul_mem (show x ∈ lying _ Uᶜ from ox) (far true true)) (mul_mem (show y ∈ lying _ Uᶜ from oy) (far true false))) ε0
  have small : ‖x * j (E true true) + y * j (E true false)‖ ≤ 2⁻¹ := by
    have comm {z} (l : Lies V z) b : z * j (E true b) = j (E true true) * (j (E true b) * z) := by
      rw [← mul_assoc, ← _root_.map_mul, units.mul]; exact (l.apart (j.lies_iff.2 (o true b)) d').commute
    rw [comm (lies_prod.1 near).1, comm (lies_prod.1 near).2, ← mul_add]
    have := rk_fold units (Matrix.diagonal fun b => cond b 1 0) fun _ _ i j => by cases i <;> cases j <;> simp
    refine (Laurent.rank_mul_le_left ..).trans ((j.rank_map _).trans_le ?_)
    simp at this; linarith
  rw [← (UltraPower.diag 𝒰).rank_map, _root_.map_mul, map_add, _root_.map_mul, _root_.map_mul, ← same, ← same, show UltraPower.diag 𝒰 e.1 = B.generic 𝒰 (ofFixed I e) from rfl] at zero
  generalize ofFixed I e = e at zero half
  obtain ⟨up, gen, loc⟩ : ∃ up : B.seqs I → h.ring, (∀ a, h.ring.subtype (up a) = B.generic 𝒰 a) ∧ ∀ a, (χ.comp (h.loc c m)) (up a) = (χ.comp (c.ρ m)) a := ⟨(⟨_, h.isLocal ·⟩), fun _ => rfl,
    (congrArg χ <| h.loc_mk ·)⟩
  let Z l := MulOpposite.op (up (φ (E true true))) • M l + MulOpposite.op (up (φ (E true false))) • N l
  have comm a b l i k : Commute ((χ.comp (c.ρ m)) (φ (E a b))) (W l i k) := val _ ▸ ((even _ ((o a b).mono d.subset_compl_left)).apart (on.of fun _ e => congrFun₂ e ⟨l, i⟩ k)
    (Set.disjoint_left.2 (by rintro _ ⟨t, n, rfl⟩; simpa using n))).commute
  have two : pair (M · |>.map (χ.comp (h.loc c m))) (N · |>.map (χ.comp (h.loc c m))) W ≤ 2 * Mx.rk (stack fun l => (Z l).map (χ.comp (h.loc c m)) ⬝ W l) := by
    have free {z : h.ring} (l : Lies V z.1) a b : Commute ((χ.comp (c.ρ m)) (φ (E a b))) ((χ.comp (h.loc c m)) z) := loc _ ▸ Commute.map (x := up _) (y := z) (h.ring.subtype_injective (by
      simp only [_root_.map_mul, gen]; exact (l.apart (UltraPower.lies_mk 𝒰 (lies a b).apply) d').commute.symm)) (χ.comp (h.loc c m))
    have le b := (rk_smul_le ((χ.comp (c.ρ m)) (φ (E b true))) _).trans (Mx.rk_mul_le_left (stack fun l => (Z l).map (χ.comp (h.loc c m)) ⬝ W l)
      (fromCols (Matrix.diagonal fun _ : κ => (χ.comp (c.ρ m)) (φ (E true b))) (Matrix.diagonal fun _ : κ => (χ.comp (c.ρ m)) (φ (E false b)))))
    rw [two_mul]
    refine le_trans (le_of_eq (congrArg Mx.rk (Matrix.ext fun ⟨l, i⟩ k => ?_))) ((Mx.rk_add_le ..).trans (add_le_add (le true) (le false)))
    have key a k : FormsAsCovers.Hall.entry (fun a b => (χ.comp (c.ρ m)) (φ (E a b))) true a (((Z l).map (χ.comp (h.loc c m)) ⬝ W l) i k) = ((cond a (M l) (N l)).map (χ.comp (h.loc c m)) ⬝ W l) i k := by
      rw [mul_apply, mul_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have one {z : h.ring} (o : Lies V z.1) b := ((units.map φ).map (χ.comp (c.ρ m))).entry_mul' (fun a b => (free o a b).mul_right (comm a b l t k)) 1 true b true a
      obtain ⟨p, q⟩ := lies_prod.1 (entries.apply ⟨l, i, t⟩)
      simp only [mul_one, ((units.map φ).map (χ.comp (c.ρ m))).entry_one] at one
      simp only [Z, map_apply, Matrix.smul_apply, Matrix.add_apply, op_smul_eq_mul, _root_.map_mul, map_add, loc, ← (free p _ _).eq, ← (free q _ _).eq, add_mul, mul_assoc, one p, one q]
      cases a <;> simp
    simp only [FormsAsCovers.Hall.entry_apply, Fintype.sum_bool, mul_assoc] at key
    obtain k | k := k <;> simp only [mul_fromCols, Matrix.add_apply, Matrix.smul_apply, fromCols_apply_inl, fromCols_apply_inr, mul_diagonal]
    exacts [(key true k).symm, (key false k).symm]
  have rest := rk_stack_near (fun l => (Z l).map (χ.comp (h.loc c m)) ⬝ W l) (Z · |>.map (χ.comp (h.loc c m))) fun l => (χ.comp (c.ρ m)) (1 - e) • W l
  suffices each : ∀ l, Mx.rk ((Z l).map (χ.comp (h.loc c m)) ⬝ W l - (Z l).map (χ.comp (h.loc c m)) ⬝ ((χ.comp (c.ρ m)) (1 - e) • W l)) ≤
      Mx.rk ((M l).map h.ring.subtype - MulOpposite.op (UltraPower.diag 𝒰 x) • T l) + Mx.rk ((N l).map h.ring.subtype - MulOpposite.op (UltraPower.diag 𝒰 y) • T l) + Fintype.card (α l) * ε by
    replace rest := rest.trans (add_le_add half (Finset.sum_le_sum fun l _ => each l))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at rest
    linarith only [two, rest, tiny, mul_le_mul_of_nonneg_right small (Mx.rk_nonneg (stack W))]
  intro l
  have last {z : UltraPower B.E 𝒰} (k : ‖z‖ ≤ ε) : Mx.rk (MulOpposite.op z • T l) ≤ Fintype.card (α l) * ε :=
    (congrArg Mx.rk (op_smul_eq_mul_diagonal _ z)).trans_le ((Mx.rk_mul_le_right ..).trans (le_trans (by simp) (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _))))
  refine le_trans (le_of_eq (congrArg Mx.rk ?_)) ((Mx.rk_mul_le_left ((MulOpposite.op (up e) • Z l).map (χ.comp (h.loc c m))) (W l)).trans 
    (((Weak.Action.rk_map χ ((MulOpposite.op (up e) • Z l).map (h.loc c m))).trans_le (h.rk_loc_le c m _)).trans (le_trans (le_of_eq (congrArg Mx.rk ?_))
    ((Mx.rk_add_le ..).trans (add_le_add ((Mx.rk_add_le ..).trans
      (add_le_add (rk_op_le (B.generic 𝒰 (φ (E true true) * e)) _) (rk_op_le (B.generic 𝒰 (φ (E true false) * e)) _))) (last zero))))))
  · ext : 1; simp [mul_apply, loc, mul_sub, sub_mul, mul_assoc, -RingHom.coe_comp]
  refine Matrix.ext fun i k => ?_
  simp only [Z, map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, op_smul_eq_mul, _root_.map_mul, map_add, gen]
  noncomm_ring

end Cell.Sees
end FormsAsCovers.Summit.Prime.Ground
