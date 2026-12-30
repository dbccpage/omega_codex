import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorBoundsSample
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c v U : Bop K} {θ ε δ η μ r : ℝ} {R S T Z : Set Site} {X : Type} {J t : X → Bop K}

structure Swap (S Z : Set Site) (g : Equiv.Perm Site) : Prop where
  left : S.Countable
  right : Z.Countable
  disjoint : Disjoint S Z
  invol (s) : g (g s) = s
  maps : ∀ s ∈ S, g s ∈ Z
  fix : ∀ s ∉ S, g s ∉ S → g s = s
  spare : {s ∈ Z | g s = s}.Infinite

omit [SteinbergRankThree.Datum] in
theorem exists_swap (s : S.Countable) (z : Z.Countable) (i : Z.Infinite) (d : Disjoint S Z) : ∃ g, Swap S Z g := by
  classical
  obtain ⟨A, B, rfl, e, q⟩ := i.exists_union_disjoint_cardinal_eq_of_infinite
  have : A.Infinite ↔ B.Infinite := by simp only [← infinite_coe_iff, Cardinal.infinite_iff, q]
  obtain ⟨a, b⟩ : A.Infinite ∧ B.Infinite := by simpa [this] using i
  obtain ⟨h, -, m⟩ := Limit.exists_perm_into countable_empty s (T := A) (by simpa)
  replace m : ∀ x ∈ S, h x ∈ A := fun x k => by simpa using m (mem_image_of_mem h k)
  have d' := disjoint_left.1 d; replace e := disjoint_left.1 e
  let f (x) := if x ∈ S then h x else if h.symm x ∈ S then h.symm x else x
  have v : Function.Involutive f := fun x => by grind
  exact ⟨v.toPerm, s, z, d, v, by simp; grind, by simp; grind, b.mono fun x _ => by simp; grind⟩

variable {g : Equiv.Perm Site}

namespace Swap
variable (h : Swap S Z g)
omit [SteinbergRankThree.Datum]
include h

theorem on_copy (o : a.On S) : (g • a).On Z := (o.perm g).mono (forall_mem_image.2 h.maps)
theorem off_copy (o : a.On Zᶜ) : (g • a).On Sᶜ := (o.perm g).mono (forall_mem_image.2 fun s n m => n (h.invol s ▸ h.maps _ m))
theorem fixed (o : a.On (S ∪ Z)ᶜ) : g • a = a := o.fixed fun s n => h.fix s (n <| .inl ·) fun m => n (.inr (h.invol s ▸ h.maps _ m))
theorem copy_copy (a : Bop K) : g • g • a = a := by rw [smul_smul, show g * g = 1 from Equiv.ext h.invol, one_smul]

end Swap

namespace Trivial
variable (τ : Trivial Z J t U δ η)

protected def perm (g : Equiv.Perm Site) (l : g '' Z ⊆ T) : Trivial T (g • J ·) (g • t ·) (g • U) δ η :=
  ⟨g • τ.gen, (g • τ.inv ·), fun x => ((τ.on_jets x).perm g).mono l, fun x => ((τ.on_frame x).perm g).mono l, (τ.on_unit.perm g).mono l,
    (τ.on_gen.perm g).mono l, fun x => ((τ.on_inv x).perm g).mono l, τ.proj.perm g, τ.nonneg, fun x => (τ.deep_frame x).perm g, τ.deep_gen.perm g,
    fun x => (τ.deep_inv x).perm g, by simp [← smul_mul', τ.mul_frame], by simp [← smul_mul', τ.gen_mul], by simp [← smul_mul', τ.mul_inv],
    by simpa only [← smul_mul', ← smul_sub, rank_perm] using τ.left, by simpa only [← smul_mul', ← smul_sub, rank_perm] using τ.right⟩

def cut (p : IsProj c) (l : Z ⊆ T) (o : c.On (T \ Z)) (e : c.rank * η ≤ r) : Trivial T (c * J ·) (c * t ·) (c * U) δ r :=
  have m {a : Bop K} (h : a.On Z) (b) : c * a * (c * b) = c * (a * b) := by rw [(h.commute o disjoint_sdiff_right).mul_mul_mul_comm, p.idem]
  have n {a : Bop K} (h : a.On Z) := (o.mono sdiff_subset).mul (h.mono l)
  have k {a : Bop K} (h : a.On Z) (l : a.rank ≤ η) : (c * a).rank ≤ r := by have := c.rank_nonneg; grw [o.rank_mul h disjoint_sdiff_left, l, e]
  have s (x) := (τ.on_frame x).mul τ.on_gen
  ⟨c * τ.gen, (c * τ.inv ·), fun x => n (τ.on_jets x), fun x => n (τ.on_frame x), n τ.on_unit, n τ.on_gen, fun x => n (τ.on_inv x),
    p.mul τ.proj (o.commute τ.on_unit disjoint_sdiff_left), τ.nonneg, fun x => p.deep.mul (τ.deep_frame x), p.deep.mul τ.deep_gen,
    fun x => p.deep.mul (τ.deep_inv x), fun x => by rw [m (τ.on_jets x), τ.mul_frame], by rw [m τ.on_gen, τ.gen_mul], fun x => by rw [m τ.on_unit, τ.mul_inv],
    fun x => by rw [m (τ.on_frame x), m (τ.on_inv x), ← mul_sub]; exact k (τ.on_unit.sub ((τ.on_inv x).mul (s x))) (τ.left x),
    fun x => by rw [m (τ.on_frame x), m (s x), ← mul_sub]; exact k ((τ.on_jets x).sub ((s x).mul (τ.on_inv x))) (τ.right x)⟩

end Trivial

structure FractionConstructionData (S Z : Set Site) (g : Equiv.Perm Site) (J t : X → Bop K) (μ δ ε : ℝ) extends Swap S Z g where
  sites : Set Site
  subset : sites ⊆ Z
  mem : ∀ s ∈ S, g s ∈ sites
  (unit cut : Bop K)
  on_jets : ∀ x, (J x).On S
  on_frame : ∀ x, (t x).On S
  rank_jets : ∀ x, (J x).rank ≤ μ
  rank_unit : unit.rank = μ
  plain : Trivial sites (g • J ·) (g • t ·) unit δ (ε * unit.rank)
  proj_cut : IsProj cut
  on_cut : cut.On (Z \ sites)
  size : ℕ
  size_mul : size * (cut.rank * μ) = 1
  copies : Bop.Copies size (cut * unit) 1
  on_copies : copies.On Z

theorem exists_fractionConstructionData (h : Swap S Z g) (oJ : ∀ x, (J x).On S) (ot : ∀ x, (t x).On S) (p : ∀ x, IsProj (J x)) (m : μ ∈ Ioc 0 1) (r : ∀ x, (J x).rank ≤ μ)
    (j : ∀ x, J x * t x = t x) (d : ∀ x, Deep 0 (t x)) (pos : 0 < δ) (e : 0 < ε) (l : ∀ x, δ * (μ - ε * μ) ≤ (t x).len δ)
    (k : ∀ R : Set Site, R.Infinite → Disjoint S R → Presented R δ (ε * μ) t) (N : ℕ) : ∃ κ : FractionConstructionData S Z g J t μ δ (8 * ε), N ≤ κ.size := by
  obtain ⟨U, -, u, rfl⟩ := exists_proj_rank (K := K) countable_empty m.1.le m.2
  obtain ⟨A, cA, oU⟩ := U.exists_on
  obtain ⟨R, cR, iR, dR⟩ := exists_room (h.left.union cA)
  obtain ⟨Q, cQ, -, ⟨τ⟩⟩ := exists_trivial (h.left.union cA) cR (fun x => (oJ x).mono (by simp)) (fun x => (ot x).mono (by simp)) (oU.mono (by simp)) u p r j d
    pos (mul_pos e m.1) l (dR.symm.sdiff_eq_left.symm ▸ k R iR (dR.mono_left (by simp)))
  obtain ⟨n, ln, big⟩ := ((eventually_ge_atTop N).and ((tendsto_natCast_atTop_atTop.atTop_mul_const m.1).eventually_ge_atTop 1)).exists
  obtain ⟨c, oc, pc, rc⟩ := exists_proj_rank (K := K) ((h.left.union cA).union cQ) (inv_nonneg.2 (zero_le_one.trans big)) (inv_le_one_of_one_le₀ big)
  have one : n * (c.rank * U.rank) = 1 := by rw [rc, mul_left_comm, inv_mul_cancel₀ (by positivity)]
  obtain ⟨C⟩ := Bop.Copies.nonempty (k := n) (pc.mul u (oc.commute τ.on_unit disjoint_compl_left)) .one (by simp [oc.rank_mul τ.on_unit disjoint_compl_left, one])
  obtain ⟨B, sB, cB, oc⟩ := oc.exists_countable
  choose W cW oW using fun j => (Sum.elim C.v C.w j).exists_on
  have dj := disjoint_left.1 h.disjoint
  obtain ⟨f, fix, into⟩ := Limit.exists_perm_into (T := {s ∈ Z | g s = s}) h.left (((cA.union cQ).union cB).union (countable_iUnion cW))
    (h.spare.mono fun s m => ⟨m, (dj · m.1)⟩)
  have all : ∀ s ∈ S ∪ (A ∪ Q ∪ B ∪ ⋃ j, W j), (g * f) s ∈ Z := fun s m => by
    by_cases k : s ∈ S; · exact congrArg g (fix s k) ▸ h.maps s k
    obtain i | i := into (mem_image_of_mem f (m.resolve_left k))
    exacts [h.maps _ i.2, show g (f s) ∈ Z from i.2.symm ▸ i.1]
  have eq {a : Bop K} (o : a.On S) : (g * f) • a = g • a := by rw [mul_smul, o.fixed fix]
  have τ' := τ.perm (g * f) subset_rfl
  simp only [fun x => eq (oJ x), fun x => eq (ot x), ← mul_assoc, ← rank_perm (g * f) U] at τ'
  have oC (j) := ((oW j).perm (g * f)).mono (forall_mem_image.2 fun s m => all s (.inr (.inr (mem_iUnion_of_mem j m))))
  refine ⟨⟨h, _, forall_mem_image.2 fun s m => all s (by clear * - m; grind), fun s m => ⟨s, .inl (.inl m), congrArg g (fix s m)⟩, _, _, oJ, ot, r, rank_perm .., τ',
    pc.perm (g * f), (oc.perm _).mono (forall_mem_image.2 fun s m => ⟨all s (.inr (.inl (.inr m))), (g * f).injective.mem_set_image.not.2 (sB m)⟩), n, by simpa,
    ⟨((g * f) • C.v ·), ((g * f) • C.w ·), fun j => (C.deep_v j).perm _, fun j => (C.deep_w j).perm _, by simp [← smul_mul', C.v_mul],
      by simp [← smul_mul', C.mul_w], by simp [← smul_mul', C.w_mul_v], by simp [← smul_mul', ← Finset.smul_sum, C.sum]⟩, fun j => ⟨oC (.inl j), oC (.inr j)⟩⟩, ln⟩

namespace FractionConstructionData
variable (κ : FractionConstructionData S Z g J t μ δ ε)

theorem rank_cut : (κ.cut * κ.unit).rank = κ.cut.rank * μ := by rw [κ.on_cut.rank_mul κ.plain.on_unit disjoint_sdiff_left, κ.rank_unit]

def small : Trivial Z (κ.cut * g • J ·) (κ.cut * g • t ·) (κ.cut * κ.unit) δ (ε * (κ.cut * κ.unit).rank) :=
  κ.plain.cut κ.proj_cut κ.subset κ.on_cut (by rw [rank_cut, κ.rank_unit, mul_left_comm])

abbrev Free (a : Bop K) : Prop := a.On (Z \ κ.sites)ᶜ

theorem free (o : a.On Zᶜ) : κ.Free a := o.mono (compl_subset_compl.2 sdiff_subset)

theorem free_copy (o : a.On Zᶜ) : κ.Free (g • a) := (o.perm g).mono <| forall_mem_image.2 fun s n m => by
  have := κ.fix s (m.2 <| κ.mem s ·) fun k => n (κ.invol s ▸ κ.maps _ k)
  exact n (this ▸ m.1)

theorem commute (o : κ.Free a) : Commute κ.cut a := κ.on_cut.commute o disjoint_compl_right
theorem len_cut (o : κ.Free a) (θ) : (κ.cut * a).len θ = κ.cut.rank * a.len θ := κ.proj_cut.len_mul κ.on_cut o disjoint_compl_right θ
include κ in theorem off (o : a.On S) : a.On Zᶜ := o.mono κ.disjoint.subset_compl_right
theorem off_cut : κ.cut.On Sᶜ := κ.on_cut.mono (sdiff_subset.trans κ.disjoint.subset_compl_left)

theorem cut_mul (o : a.On Zᶜ) (b) : κ.cut * g • a * (κ.cut * g • b) = κ.cut * g • (a * b) := by
  rw [(κ.commute (κ.free_copy o)).symm.mul_mul_mul_comm, κ.proj_cut.idem, smul_mul']

theorem small_cut (o : a.On Zᶜ) (h : Small θ (η * μ) a) : Small θ (η * (κ.cut.rank * μ)) (κ.cut * g • a) :=
  ((h.perm g).tensor (θ := θ) κ.proj_cut.deep (κ.right.mono sdiff_subset) (κ.free_copy o) κ.on_cut).mono.of_eq (κ.commute (κ.free_copy o)).eq.symm

def frac (v : Bop K) (x : X) : Bop K →+ Bop K := .mk' (fun a => κ.small.form κ.copies x (κ.cut * g • a * v)) (by simp [mul_add, add_mul])

theorem frac_apply (v x a) : κ.frac v x a = κ.small.form κ.copies x (κ.cut * g • a * v) := rfl
theorem frac_mul (v x a b) : κ.frac v x (a * b) = κ.frac (g • b * v) x a := by simp [frac_apply, mul_assoc]

theorem deep_frac (x) (i : Deep 0 v) (h : Deep r a) (l : θ ≤ r - δ := by linarith) : Deep θ (κ.frac v x a) :=
  κ.small.deep_form _ x ((κ.proj_cut.deep.mul (h.perm g) le_rfl).mul i le_rfl)

theorem small_frac (x) (i : Deep 0 v) (o : a.On Zᶜ) (h : Small r (η * μ) a) (l : θ ≤ r - δ := by linarith) : Small θ η (κ.frac v x a) :=
  (κ.small.small_form _ x ((κ.small_cut o h).mul_right i le_rfl)).mono le_rfl (by rw [mul_left_comm, κ.size_mul, mul_one])

theorem on_frac (x) (o : (g • a).On T) (p : v.On T) (l : Z ⊆ T) : (κ.frac v x a).On T :=
  κ.small.on_form κ.on_copies x (((κ.on_cut.mono (sdiff_subset.trans l)).mul o).mul p) l

theorem off_frac (x) (o : a.On Zᶜ) (p : v.On Sᶜ) : (κ.frac v x a).On Sᶜ := κ.on_frac x (κ.off_copy o) p κ.disjoint.subset_compl_left

theorem mul_frac (v x a) (o : c.On (S ∪ Z)ᶜ) : c * κ.frac v x a = κ.frac v x (c * a) := by
  have p : c.On Zᶜ := o.mono (by simp)
  simp only [frac_apply, κ.small.mul_form κ.on_copies x p, smul_mul', κ.fixed o, ← mul_assoc, (κ.commute (κ.free p)).eq]

theorem perm_frac {f : Equiv.Perm Site} (h : ∀ s ∈ Z, f s = s) (k : f • g • a = g • a) (v x) : f • κ.frac v x a = κ.frac (f • v) x a := by
  simp [frac_apply, Trivial.form_apply, Bop.Copies.blow_apply, Finset.smul_sum, k, (κ.small.on_inv x).fixed h, (κ.on_cut.mono sdiff_subset).fixed h,
    fun j => (κ.on_copies j).1.fixed h, fun j => (κ.on_copies j).2.fixed h]

theorem near {x y} {m : Bop K} {B : ℝ} (i : Deep 0 v) (oa : a.On Zᶜ) (ob : b.On Zᶜ) (om : m.On Zᶜ) (h : Small θ (η * μ) (t y - m * t x))
    (k : Small θ (η * μ) (b - m * a)) (j : J x * a = a) (d : Deep (-B) a) (l : 0 ≤ B) :
    Small (θ - 2 * δ - B) (2 * (η + ε)) (κ.frac v y b - κ.frac v x a) := by
  replace h := κ.small_cut ((κ.off (κ.on_frame y)).sub (om.mul (κ.off (κ.on_frame x)))) h
  replace k := (κ.small_cut (ob.sub (om.mul oa)) k).mul_right (θ := θ) i
  rw [smul_sub, mul_sub, ← κ.cut_mul om] at h k; rw [sub_mul, mul_assoc (κ.cut * g • m)] at k
  refine .of_eq ?_ (κ.copies.blow.map_sub ..)
  exact (κ.copies.small_blow (κ.small.near h k (by rw [← mul_assoc, κ.cut_mul (κ.off (κ.on_jets x)), j])
    ((κ.proj_cut.deep.mul (d.perm g) le_rfl).mul i) l)).mono le_rfl (by rw [rank_cut]; linear_combination (2 * (η + ε)) * κ.size_mul)

theorem exists_action {l : BlockJetReading K X} {ρ : ℝ} {s m : X → Bop K} {p : Bop K} {R : X → ℝ → Bop K → Bop K → Prop} (rel : ∀ x, IsRel S (R x))
    (o : l.Valid S Z ρ) (pure : l.jets.On S) (f : Fills Z l.block δ (ε * ρ) p) (pe : 0 ≤ ε) (ov : v.On Sᶜ) (dv : Deep 0 v) (os : ∀ x, (s x).On Zᶜ)
    (js : ∀ x, J x * s x = s x) (ds : ∀ j, Deep 0 (s (l.pt j))) (om : ∀ x, (m x).On Zᶜ) (r : ∀ x, (J x - m x * J x).rank ≤ ε * μ)
    (h : ∀ u w, Deep 0 u → Deep 0 w → l.times (g • s ·) * u = (mix l.block fun j => g • t (l.pt j)) * p * w →
      ∀ x, R x (θ + 3 * δ) (g • (m x * s x) * u) (g • (m x * t x) * w)) :
    ∃ A u : Bop K, Deep (-(2 * δ)) A ∧ Deep 0 u ∧ (1 - u).rank ≤ 2 * ε * ρ ∧
      ∀ x, ∃ e : Bop K, e.On Sᶜ ∧ Deep 0 e ∧ (1 - e).rank ≤ 3 * ε ∧ R x θ (e * (κ.frac v x (s x) * u)) (e * A) := by
  have sub := κ.disjoint.subset_compl_left; have ot (x) := κ.off (κ.on_frame x); have oJ (x) := κ.off (κ.on_jets x)
  have ow := ov.mul (κ.small.on_unit.mono sub); have dw := dv.mul (θ := 0) κ.small.proj.deep
  have fr (x) : κ.frac v x (s x) = κ.frac (v * (κ.cut * κ.unit)) x (s x) := by
    simp only [frac_apply, Trivial.form_apply, ← mul_assoc _ _ (κ.cut * κ.unit), Bop.Copies.blow_right]
  have wu : v * (κ.cut * κ.unit) * (κ.cut * κ.unit) = v * (κ.cut * κ.unit) := by rw [mul_assoc, κ.small.proj.idem]
  simp only [fr]; generalize v * (κ.cut * κ.unit) = w at *
  have cm {z : X → Bop K} {q : Bop K} (oz : ∀ x, (z x).On Zᶜ) (oq : q.On Zᶜ) (u) : (mix l.block fun j => κ.cut * g • z (l.pt j)) * q * u =
      (mix l.block fun j => g • z (l.pt j)) * q * (κ.cut * u) := by
    simp only [fun x => (κ.commute (κ.free_copy (oz x))).eq, ← mix_mul, mul_assoc, (κ.commute (κ.free oq)).left_comm]
  obtain ⟨A, u, dA, du, ru, k⟩ := κ.small.exists_action (θ := θ) (pt := l.pt) (s := (κ.cut * g • s · * w)) (m := (κ.cut * g • m ·)) (q := l.jets) rel o.toBlocks
    κ.disjoint κ.right f κ.on_copies (fun x => (κ.off_cut.mul (κ.off_copy (os x))).mul ow) (fun x => by rw [← mul_assoc, κ.cut_mul (oJ x), js])
    (fun x => by rw [mul_assoc, wu]) ((o.deep fun j => (κ.proj_cut.deep.mul ((ds j).perm g) le_rfl).mul dw le_rfl).mul o.int)
    (fun x => by
      have := κ.cut.rank_nonneg
      grw [κ.cut_mul (om x), ← mul_sub, ← smul_sub, κ.on_cut.rank_mul (κ.free_copy ((oJ x).sub ((om x).mul (oJ x)))) disjoint_compl_right, rank_perm, r, rank_cut,
        mul_left_comm]) fun u y du dy e x => by
      rw [← mix_mul, (pure.commute ow disjoint_compl_right).symm.right_comm, mul_assoc _ w, cm os o.off, cm ot f.off] at e
      rw [← mul_assoc _ _ w, κ.cut_mul (om x), κ.cut_mul (om x), (κ.commute (κ.free_copy ((om x).mul (os x)))).eq,
        (κ.commute (κ.free_copy ((om x).mul (ot x)))).eq, mul_assoc, mul_assoc, mul_assoc]
      exact h _ _ (κ.proj_cut.deep.mul (dw.mul du le_rfl)) (κ.proj_cut.deep.mul dy) e x
  refine ⟨A, u, dA, du, ?_, fun x => ?_⟩
  · have := (κ.cut * κ.unit).rank_nonneg
    grw [ru, o.rank, rank_cut]; linear_combination (2 * ε * ρ) * κ.size_mul
  obtain ⟨a, b, k⟩ := k x
  have oc {a : Bop K} (o : a.On Zᶜ) := κ.off_cut.mul (κ.off_copy o)
  obtain ⟨e, oe, de, re, z⟩ := Limit.exists_absorb (c := 1) κ.left .one (κ.small.on_form κ.on_copies x (((oc (om x)).mul (oc (ot x))).mul (κ.small.on_gen.mono sub)) sub)
  obtain ⟨f, of, df, rf, y⟩ := Limit.exists_absorb κ.left oe (On.one.sub ((κ.off_frac x (os x) ow).sub
    (κ.small.on_form κ.on_copies x ((oc (om x)).mul ((oc (os x)).mul ow)) sub)))
  rw [mul_one] at z; rw [mul_one_sub, sub_eq_self, mul_sub, sub_eq_zero] at y; rw [sub_sub_cancel] at rf
  refine ⟨f * e, of.mul oe, df.mul de, ?_, ?_⟩
  · grw [show 1 - f * e = 1 - f + f * (1 - e) by noncomm_ring, rank_add_le, rank_mul_le_right, rf.trans a, re.trans b, rank_cut]
    linear_combination (3 * ε) * κ.size_mul
  · have := (rel x).left k (df.mul (θ := 0) de) (of.mul oe) (add_zero θ).ge
    rwa [← mul_assoc, ← y, mul_assoc (f * e), ← mul_assoc _ _ A, mul_assoc f e (κ.small.form _ _ _), z] at this

end FractionConstructionData
end SteinbergForms.Filling.Stage
