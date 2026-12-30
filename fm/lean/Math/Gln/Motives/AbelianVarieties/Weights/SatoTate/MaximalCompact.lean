import Mathlib
import Gln.Motives.AbelianVarieties.PolarDecomposition

noncomputable section
namespace Weights.SatoTate
open AbelianMotives.Polar Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {G H S : Subgroup (GL n ℂ)}

abbrev Reg := AbelianMotives.Polar.Poly

theorem ev_swap (g : GL n ℂ) (p : Reg n) : ev g (MvPolynomial.rename Sum.swap p) = ev g⁻¹ p := by
  rw [ev, MvPolynomial.eval_rename, ev]
  congr 2
  ext (e | e) <;> simp only [point, Function.comp, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, inv_inv]

def zariskiClosureSubgroup (S : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) where
  carrier := {g | ∀ p : Reg n, (∀ s ∈ S, ev s p = 0) → ev g p = 0}
  one_mem' _ h := h 1 S.one_mem
  mul_mem' {a b} ha hb p hp := by
    have := hb (substitute a 1 p) fun s hs => by
      simpa [ev_substitute] using ha (substitute 1 s p) fun t ht => by
        simpa [ev_substitute] using hp _ (S.mul_mem ht hs)
    simpa [ev_substitute] using this
  inv_mem' {a} ha p hp := by
    rw [← ev_swap]
    exact ha _ fun s hs => by rw [ev_swap]; exact hp _ (S.inv_mem hs)

theorem le_zariskiClosure : S ≤ zariskiClosureSubgroup S := fun g hg _ h => h g hg

theorem isAlgebraic_zariskiClosure : AbelianMotives.Polar.IsAlgebraic (zariskiClosureSubgroup S) :=
  ⟨{p | ∀ s ∈ S, ev s p = 0}, fun _ => Iff.rfl⟩

theorem eval_eq_of_mem_zariskiClosure {g} (hg : g ∈ zariskiClosureSubgroup S) {p : Reg n} {c : ℂ} (h : ∀ s ∈ S, ev s p = c) : ev g p = c := by
  have := hg (p - MvPolynomial.C c) fun s hs => by rw [map_sub, ev_C, h s hs, sub_self]
  rwa [map_sub, ev_C, sub_eq_zero] at this

theorem mulVec_mem_of_mem_zariskiClosure {W : Submodule ℂ (n → ℂ)} (h : ∀ s ∈ S, ∀ w ∈ W, s.val *ᵥ w ∈ W) :
    ∀ g ∈ zariskiClosureSubgroup S, ∀ w ∈ W, g.val *ᵥ w ∈ W := by
  intro g hg w hw
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have e (x : GL n ℂ) : l (x.val *ᵥ w) = ev x (∑ i, (∑ j, MvPolynomial.X (.inl (i, j)) * MvPolynomial.C (w j)) *
      MvPolynomial.C (l fun j => if i = j then 1 else 0)) := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [map_sum, map_mul, ev_X, ev_C]
    rfl
  rw [e]
  exact hg _ fun s hs => by rw [← e]; exact (Submodule.mem_dualAnnihilator l).1 hl _ (h s hs w hw)

theorem isCompletelyReducible_zariskiClosure (h : ∀ W : Submodule ℂ (n → ℂ), (∀ s ∈ S, ∀ w ∈ W, s.val *ᵥ w ∈ W) →
    ∃ W' : Submodule ℂ (n → ℂ), (∀ s ∈ S, ∀ w ∈ W', s.val *ᵥ w ∈ W') ∧ IsCompl W W') :
    IsCompletelyReducible (zariskiClosureSubgroup S) := fun W hW => by
  obtain ⟨W', h1, h2⟩ := h W fun s hs => hW ⟨s, le_zariskiClosure hs⟩
  exact ⟨W', fun g => mulVec_mem_of_mem_zariskiClosure h1 g g.2, h2⟩

def nsq (A : Matrix n n ℂ) : ℝ := ∑ j, ∑ i, ‖A i j‖ ^ 2

omit [DecidableEq n] in
theorem frobeniusNormSq_eq_trace₂ (A : Matrix n n ℂ) : (nsq A : ℂ) = (Aᴴ * A).trace := by
  simp [nsq, Matrix.trace, Matrix.mul_apply, Complex.conj_mul']

omit [DecidableEq n] in
theorem norm_entry_sq_le_frobeniusNormSq (A : Matrix n n ℂ) (i j) : ‖A i j‖ ^ 2 ≤ nsq A :=
  (Finset.single_le_sum (f := fun i => ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j => ∑ i, ‖A i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j))

omit [DecidableEq n] in
theorem frobeniusNormSq_nonneg (A : Matrix n n ℂ) : 0 ≤ nsq A := by unfold nsq; positivity

omit [DecidableEq n] in
theorem frobeniusNormSq_sub_mul_mul {r : Matrix n n ℂ} (hr : r.IsHermitian) (y : Matrix n n ℂ) :
    nsq (y - r * (r * y)) = nsq y + nsq (r * (r * y)) - 2 * nsq (r * y) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [frobeniusNormSq_eq_trace₂, conjTranspose_sub, conjTranspose_mul, hr.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    trace_sub]
  ring

def gauge (g : GL n ℂ) : ℝ := nsq g.val + nsq (g⁻¹).valᴴ

theorem gauge_convex {r : GL n ℂ} (hr : r.val.IsHermitian) (y : GL n ℂ)
    (h : gauge y + gauge (r * (r * y)) ≤ 2 * gauge (r * y)) : r * r = 1 := by
  have hr' : (r⁻¹).val.IsHermitian := by rw [coe_units_inv]; exact hr.inv
  have a := frobeniusNormSq_sub_mul_mul hr y.val
  have b := frobeniusNormSq_sub_mul_mul hr' (y⁻¹).valᴴ
  have b0 := frobeniusNormSq_nonneg ((y⁻¹).valᴴ - (r⁻¹).val * ((r⁻¹).val * (y⁻¹).valᴴ))
  simp only [gauge, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, hr'.eq] at h
  have : y.val - r.val * (r.val * y.val) = 0 := by
    ext i j
    have := norm_entry_sq_le_frobeniusNormSq (y.val - r.val * (r.val * y.val)) i j
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (by positivity)))
  exact mul_eq_right.1 (Units.ext (by rw [mul_assoc]; exact (sub_eq_zero.1 this).symm) : r * r * y = y)

def unitaries (n : Type) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | g.val ∈ unitaryGroup n ℂ}
  one_mem' := (unitaryGroup n ℂ).one_mem
  mul_mem' := mul_mem (S := Submonoid _) (s := unitaryGroup n ℂ)
  inv_mem' {g} h := by
    change (g⁻¹).val ∈ unitaryGroup n ℂ
    rw [Units.inv_eq_of_mul_eq_one_left h.1]
    exact Unitary.star_mem h

theorem gauge_unitary {k : GL n ℂ} (hk : k ∈ unitaries n) (g) : gauge (k * g) = gauge g := by
  have e (A : Matrix n n ℂ) : nsq (k.val * A) = nsq A := Complex.ofReal_injective <| by
    rw [frobeniusNormSq_eq_trace₂, frobeniusNormSq_eq_trace₂, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ k.val,
      show k.valᴴ * k.val = 1 from hk.1, Matrix.one_mul]
  have : (k⁻¹).valᴴ = k.val := by rw [Units.inv_eq_of_mul_eq_one_left hk.1]; exact star_star _
  simp only [gauge, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, this, e]

omit [DecidableEq n] in
theorem continuous_frobeniusNormSq : Continuous (nsq (n := n)) := by unfold nsq; fun_prop

theorem continuous_gauge : Continuous (gauge (n := n)) :=
  (continuous_frobeniusNormSq.comp Units.continuous_val).add (continuous_frobeniusNormSq.comp Units.continuous_coe_inv.matrix_conjTranspose)

theorem isCompact_gauge (c : ℝ) : IsCompact {g : GL n ℂ | gauge g ≤ c} := by
  have b : IsCompact (X := Matrix n n ℂ) {A | ∀ i j, A i j ∈ Metric.closedBall 0 (c + 1)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (b.prod (b.image MulOpposite.continuous_op))).of_isClosed_subset
    (isClosed_le continuous_gauge continuous_const) fun g (hg : _ + _ ≤ c) => ?_
  have a1 := frobeniusNormSq_nonneg g.val
  have a2 := frobeniusNormSq_nonneg (g⁻¹).valᴴ
  refine ⟨fun i j => ?_, (g⁻¹).val, fun i j => ?_, rfl⟩ <;> rw [mem_closedBall_zero_iff]
  · change ‖g.val i j‖ ≤ _
    nlinarith [norm_entry_sq_le_frobeniusNormSq g.val i j, sq_nonneg (‖g.val i j‖ - 1), norm_nonneg (g.val i j)]
  · have := norm_entry_sq_le_frobeniusNormSq (g⁻¹).valᴴ j i
    rw [conjTranspose_apply, norm_star] at this
    nlinarith [sq_nonneg (‖(g⁻¹).val i j‖ - 1), norm_nonneg ((g⁻¹).val i j)]

theorem polar (hp : HasPolarForm G) {g} (hg : g ∈ G) :
    ∃ r ∈ G, r.val.IsHermitian ∧ ∃ k ∈ G ⊓ unitaries n, g = k * (r * r) := by
  obtain ⟨P, hP, hG, hk⟩ := hp g hg
  have e : expGL (((1 / 2 : ℝ) : ℂ) • P) * expGL (((1 / 2 : ℝ) : ℂ) • P) = expGL P := by
    rw [← expGL_smul_add]; norm_num
  refine ⟨_, hG (1 / 2), IsHermitian.exp ?_, g * expGL (-P), ⟨G.mul_mem hg (by simpa using hG (-1)), hk⟩, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, hP.eq]; simp
  · rw [e, expGL_neg]; group

theorem dense_polar (hp : HasPolarForm G) (ha : AbelianMotives.Polar.IsAlgebraic G) :
    G ≤ zariskiClosureSubgroup (G ⊓ unitaries n) := fun g hg => by
  obtain ⟨P, hP, hG, hk⟩ := hp g hg
  have h1 : g * expGL (-P) ∈ zariskiClosureSubgroup (G ⊓ unitaries n) := le_zariskiClosure ⟨G.mul_mem hg (by simpa using hG (-1)), hk⟩
  have h2 := (isAlgebraic_zariskiClosure (S := G ⊓ unitaries n)).expGL_mem (A := Complex.I • P) (fun t => le_zariskiClosure
    ⟨by rw [smul_smul]; exact ha.expGL_mem hG _, (mem_unitaryGroup_iff' (A := (expGL ((t : ℂ) • Complex.I • P)).val)).2 (by
      have : ((t : ℂ) • Complex.I • P)ᴴ = -((t : ℂ) • Complex.I • P) := by
        rw [conjTranspose_smul, conjTranspose_smul, hP.eq]; simp
      rw [coe_expGL, star_eq_conjTranspose, ← exp_conjTranspose, this,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl ((t : ℂ) • Complex.I • P)).neg_left, neg_add_cancel, NormedSpace.exp_zero])⟩)
    (-Complex.I)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
  simpa only [expGL_neg, inv_mul_cancel_right] using mul_mem h1 h2

theorem conj_polar (hp : HasPolarForm G) (hG : IsClosed (G : Set (GL n ℂ))) (hH : IsCompact (H : Set (GL n ℂ)))
    (le : H ≤ G) : ∃ x ∈ G, ∀ h ∈ H, x * h * x⁻¹ ∈ unitaries n := by
  let F (x : GL n ℂ) : ℝ := sSup ((fun h => gauge (x * h)) '' H)
  have cF : Continuous F := hH.continuous_sSup (f := fun x h => gauge (x * h)) (continuous_gauge.comp continuous_mul)
  have gr (x) : IsGreatest ((fun h => gauge (x * h)) '' H) (F x) :=
    (hH.image (continuous_gauge.comp (continuous_const_mul x))).isGreatest_sSup ⟨_, 1, H.one_mem, rfl⟩
  have leF (x) {h} (hh : h ∈ H) : gauge (x * h) ≤ F x := (gr x).2 ⟨h, hh, rfl⟩
  have le1 (x) : gauge x ≤ F x := by simpa only [mul_one] using leF x H.one_mem
  obtain ⟨x, ⟨-, hx⟩, hm⟩ := ((isCompact_gauge (F 1)).inter_right hG).exists_isMinOn ⟨1, le1 1, G.one_mem⟩
    cF.continuousOn
  have min {y} (hy : y ∈ G) : F x ≤ F y := by
    rcases le_total (F y) (F 1) with h | h
    · exact hm ⟨(le1 y).trans h, hy⟩
    · exact le_trans (hm ⟨le1 1, G.one_mem⟩) h
  refine ⟨x, hx, fun h hh => ?_⟩
  obtain ⟨r, hr, herm, k, hk, e⟩ := polar hp (G.mul_mem (G.mul_mem hx (le hh)) (G.inv_mem hx))
  obtain ⟨h', hh', e'⟩ := (gr (r * x)).1
  have a : gauge (r * (r * (x * h'))) = gauge (x * (h * h')) := by
    rw [← gauge_unitary hk.2, ← mul_assoc r, ← mul_assoc k, ← e]; congr 1; group
  have := gauge_convex herm (x * h') (by
    rw [a, ← mul_assoc r]
    linarith [leF x hh', leF x (H.mul_mem hh hh'), min (G.mul_mem hr hx), show gauge (r * x * h') = _ from e'])
  rw [e, this, mul_one]
  exact hk.2

theorem maximal_polar (hp : HasPolarForm G) (hH : IsCompact (H : Set (GL n ℂ))) (le : H ≤ G)
    (ge : G ⊓ unitaries n ≤ H) : H ≤ unitaries n := by
  have dec {h} (hh : h ∈ H) : ∃ s ∈ H, s.val.IsHermitian ∧ ∃ k ∈ unitaries n, h = k * s := by
    obtain ⟨r, -, herm, k, hk, rfl⟩ := polar hp (le hh)
    exact ⟨r * r, (H.mul_mem_cancel_left (ge hk)).1 hh, by rw [Units.val_mul, ← sq]; exact herm.pow 2, k, hk.2, rfl⟩
  have low {s : GL n ℂ} (hs : s.val.IsHermitian) (h : gauge s ≤ gauge (1 : GL n ℂ)) : s * s = 1 := by
    have hs' : (s⁻¹).val.IsHermitian := by rw [coe_units_inv]; exact hs.inv
    have : gauge s⁻¹ = gauge s := by simp only [gauge, inv_inv, hs.eq, hs'.eq, add_comm]
    exact gauge_convex hs s⁻¹ (by rw [mul_inv_cancel, mul_one]; linarith)
  have uni {s : GL n ℂ} (hs : s.val.IsHermitian) (h : s * s = 1) : s ∈ unitaries n :=
    (mem_unitaryGroup_iff' (A := s.val)).2 (by rw [star_eq_conjTranspose, hs.eq]; exact congrArg Units.val h)
  obtain ⟨m, hm, max⟩ := hH.exists_isMaxOn ⟨1, H.one_mem⟩ continuous_gauge.continuousOn
  have top : gauge m ≤ gauge (1 : GL n ℂ) := by
    obtain ⟨s, hs, herm, k, hk, rfl⟩ := dec hm
    have h2 : gauge (s * s) ≤ gauge (k * s) := max (H.mul_mem hs hs)
    have h1 : gauge (1 : GL n ℂ) ≤ gauge (k * s) := max H.one_mem
    rw [gauge_unitary hk] at h1 h2 ⊢
    have := gauge_unitary (uni herm (gauge_convex herm 1 (by rw [mul_one]; linarith))) 1
    rw [mul_one] at this
    exact this.le
  intro h hh
  have := le_trans (max hh) top
  obtain ⟨s, -, herm, k, hk, rfl⟩ := dec hh
  exact mul_mem hk (uni herm (low herm (by rwa [gauge_unitary hk] at this)))

def cj (u : GL n ℂ) (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) := H.comap (MulAut.conj u).toMonoidHom

theorem mem_conjSubgroup₃ {u g : GL n ℂ} : g ∈ cj u H ↔ u * g * u⁻¹ ∈ H := Iff.rfl

theorem conjSubgroup_conjSubgroup_inv₂ (u : GL n ℂ) : cj u (cj u⁻¹ H) = H := by ext; simp [mem_conjSubgroup₃, mul_assoc]

theorem conjSubgroup_inv_conjSubgroup₂ (u : GL n ℂ) : cj u⁻¹ (cj u H) = H := by ext; simp [mem_conjSubgroup₃, mul_assoc]

theorem conjSubgroup_mono (u : GL n ℂ) (h : H ≤ G) : cj u H ≤ cj u G := Subgroup.comap_mono h

theorem isCompact_conjSubgroup (u : GL n ℂ) (h : IsCompact (H : Set (GL n ℂ))) : IsCompact (cj u H : Set (GL n ℂ)) :=
  ((Homeomorph.mulLeft u).trans (Homeomorph.mulRight u⁻¹)).isCompact_preimage.2 h

theorem conj_zariskiClosure_le (u : GL n ℂ) : cj u (zariskiClosureSubgroup H) ≤ zariskiClosureSubgroup (cj u H) := fun g hg p hp => by
  have := mem_conjSubgroup₃.1 hg (substitute u⁻¹ u p) fun s hs => by
    rw [ev_substitute]; exact hp _ (by simpa [mem_conjSubgroup₃, mul_assoc] using hs)
  simpa [ev_substitute, mul_assoc] using this

theorem maximal_compact (hr : IsCompletelyReducible G) (ha : AbelianMotives.Polar.IsAlgebraic G) :
    (∃ H, Maximal (fun H : Subgroup (GL n ℂ) => IsCompact (H : Set (GL n ℂ)) ∧ H ≤ G) H) ∧
    ∀ H, Maximal (fun H : Subgroup (GL n ℂ) => IsCompact (H : Set (GL n ℂ)) ∧ H ≤ G) H → G ≤ zariskiClosureSubgroup H := by
  obtain ⟨u, G', hp, ha', rfl⟩ : ∃ u G', HasPolarForm G' ∧ AbelianMotives.Polar.IsAlgebraic G' ∧ G = cj u G' := by
    obtain ⟨u, hp⟩ := exists_hasPolarForm hr ha
    exact ⟨u, _, hp, ha.conj u, (Subgroup.comap_map_eq_self_of_injective (MulAut.conj u).injective G).symm⟩
  have cK : IsCompact ((G' ⊓ unitaries n : Subgroup _) : Set (GL n ℂ)) := isCompact_unitary.inter_left ha'.isClosed
  constructor
  · refine ⟨cj u (G' ⊓ unitaries n), ⟨isCompact_conjSubgroup u cK, conjSubgroup_mono u inf_le_left⟩, fun H hH ge => ?_⟩
    have le := conjSubgroup_mono u⁻¹ hH.2
    have ge := conjSubgroup_mono u⁻¹ ge
    rw [conjSubgroup_inv_conjSubgroup₂] at le ge
    simpa only [conjSubgroup_conjSubgroup_inv₂] using conjSubgroup_mono u (le_inf le (maximal_polar hp (isCompact_conjSubgroup _ hH.1) le ge))
  · intro H hH
    have le := conjSubgroup_mono u⁻¹ hH.1.2
    rw [conjSubgroup_inv_conjSubgroup₂] at le
    obtain ⟨x, hx, c⟩ := conj_polar hp ha'.isClosed (isCompact_conjSubgroup _ hH.1.1) le
    have e : cj x G' = G' := by
      ext g; rw [mem_conjSubgroup₃, G'.mul_mem_cancel_right (G'.inv_mem hx), G'.mul_mem_cancel_left hx]
    have h1 : cj u⁻¹ H ≤ cj x (G' ⊓ unitaries n) := fun h hh => ⟨e.ge (le hh), c h hh⟩
    have h2 := conjSubgroup_mono u h1
    rw [conjSubgroup_conjSubgroup_inv₂] at h2
    rw [hH.eq_of_le ⟨isCompact_conjSubgroup u (isCompact_conjSubgroup x cK), conjSubgroup_mono u ((conjSubgroup_mono x inf_le_left).trans e.le)⟩ h2]
    exact (conjSubgroup_mono u (e.ge.trans ((conjSubgroup_mono x (dense_polar hp ha')).trans (conj_zariskiClosure_le x)))).trans (conj_zariskiClosure_le u)

open MeasureTheory in
theorem integral_mul_eq_of_mem_zariskiClosure [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (p : Reg n) {x} (hx : x ∈ zariskiClosureSubgroup H) : ∫ h, ev (x * h.val) p ∂μ = ∫ h, ev h.val p ∂μ := by
  obtain ⟨q, hq⟩ := exists_average μ Subtype.val continuous_subtype_val p 1 continuous_const
  simp only [Pi.one_apply, one_mul] at hq
  rw [← hq]
  exact eval_eq_of_mem_zariskiClosure hx fun s hs => (hq s).trans (integral_mul_left_eq_self (fun h : H => ev h.val p) ⟨s, hs⟩)

end Weights.SatoTate
