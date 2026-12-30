import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.CellUltrapower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.ExtensionToFunctions

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)

section
variable {R : Type} [OpField R]

theorem square_nonneg {e : ℕ → R} (i : ∀ n, e n * e n = e n) (n : ℕ) (c : ∀ j < n, ∀ i < j, Commute (e j) (e i)) (f : R) (k : ∀ j < n, Commute (e j) f) (t : ℝ) :
    0 ≤ t ^ 2 * ‖f‖ + (2 * t + 1) * ∑ j ∈ range n, ‖f * e j‖ + 2 * ∑ j ∈ range n, ∑ i ∈ range j, ‖f * (e j * e i)‖ := by
  induction n generalizing f t with
  | zero => simp; positivity
  | succ n ih =>
    have cn := c n n.lt_succ_self; have kn := k n n.lt_succ_self
    replace ih := ih fun j l => c j (by omega)
    have a := ih (e n * f) (fun j l => (cn j l).symm.mul_right (k j (by omega))) (t + 1)
    have b := ih ((1 - e n) * f) (fun j l => ((Commute.one_right _).sub_right (cn j l).symm).mul_right (k j (by omega))) t
    have sp {x} (h : Commute (e n) x) : ‖(1 - e n) * x‖ = ‖x‖ - ‖e n * x‖ := by
      have := FormsAsCovers.Hall.IsRank.split (e := e n) (x := e n * x) (y := (1 - e n) * x) (by rw [← mul_assoc, i]) (by rw [h.symm.right_comm, i])
        (by simp [← mul_assoc, mul_sub, i]) (by rw [h.symm.right_comm]; simp [sub_mul, i])
      rw [← add_mul, add_sub_cancel, one_mul] at this; linarith
    simp only [mul_assoc (e n), mul_assoc (1 - e n)] at a b
    rw [sp kn, sum_congr rfl fun j m => sp (kn.mul_right (cn j (mem_range.1 m))), sum_congr rfl fun j m => sum_congr rfl fun i l =>
      sp (kn.mul_right ((cn j (mem_range.1 m)).mul_right (cn i ((mem_range.1 l).trans (mem_range.1 m)))))] at b
    simp only [sum_sub_distrib] at b
    simp only [sum_range_succ, ← kn.eq, ← kn.left_comm]; linarith

theorem keeps_range {L : Lin} [Tensor L] [Complete L] [Products L] {a e : Op L} : Keeps a e.range ↔ e ∣ a * e := by
  rw [Keeps, ← img_top, ← img_mul, img_top, img_top]
  refine ⟨fun h => ?_, fun ⟨z, k⟩ => k ▸ Op.range_mul_le⟩
  obtain ⟨y, r⟩ := OpField.regular e
  refine ⟨y * a * e, Op.ext fun v => ?_⟩
  obtain ⟨u, k⟩ := Op.mem_range.1 (@h (fun _ => (a * e) v) (Op.mem_range.2 ⟨v, rfl⟩))
  simpa [k] using congr($r u).symm

end

namespace Ground
variable {B : Ground} {I J : Type} [Countable I] [Countable J] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {x y : UltraPower B.E 𝒮} {c : B.Cell 𝒮} {m : ℕ}

theorem Cell.norm_idem (c : B.Cell 𝒮) (m) {a} (h : IsIdempotentElem (B.generic 𝒮 a)) : ‖c.ρ m a‖ ≤ ‖B.generic 𝒮 a‖ := by
  obtain ⟨r, pos, k⟩ := c.exists_below
  suffices ∀ n, ‖c.ρ m a‖ ^ 2 ^ n ≤ r * ‖B.generic 𝒮 a‖ ^ 2 ^ n by
    by_contra! l
    have p := (norm_nonneg _).trans_lt l
    obtain ⟨n, s⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one p).2 l)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_lt_const (one_div_pos.2 pos)).exists
    rw [Function.comp, div_pow, div_lt_div_iff₀ (by positivity) pos] at s; linarith [this n]
  intro n
  induction n generalizing a with
  | zero => simpa using (k m a).1
  | succ n ih =>
    obtain ⟨b, z, e⟩ : ∃ b ≥ (0 : ℝ), b ^ 2 ^ n = r * ‖B.generic 𝒮 a‖ ^ 2 ^ (n + 1) := ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by simp)⟩
    rw [← e]
    suffices ∀ N : ℕ, N * N * (‖c.ρ m a‖ ^ 2 - b) ≤ N * ‖c.ρ m a‖ by
      rw [pow_succ', pow_mul]; gcongr
      by_contra! l
      obtain ⟨N, s⟩ := exists_lt_nsmul (sub_pos.2 l) ‖c.ρ m a‖
      have := this (N + 1); push_cast [nsmul_eq_mul] at this s; nlinarith [N.cast_nonneg (α := ℝ)]
    intro N
    obtain ⟨g, ap⟩ : ∃ g : ℕ → Laurent.Sym, ∀ j < N, ∀ i < j, g j • B.generic 𝒮 a ⫫ g i • B.generic 𝒮 a := by
      induction N with
      | zero => simp
      | succ N ih =>
        obtain ⟨g, ap⟩ := ih
        obtain ⟨f, new⟩ := exists_apart_copy (B.generic 𝒮 a) (g · • B.generic 𝒮 a)
        refine ⟨fun i => if i < N then g i else f, fun j l i o => ?_⟩
        simp only [show i < N by omega, ite_true]; split
        exacts [ap j ‹_› i o, (new.symm.apply i).symm]
    have v i : B.generic 𝒮 (copy (g i) a) = g i • B.generic 𝒮 a := (UltraPower.smul_mk ..).symm
    have idem i : IsIdempotentElem (g i • B.generic 𝒮 a) := h.map (MulSemiringAction.toRingHom _ _ (g i))
    have same {p q} (e : B.generic 𝒮 p = B.generic 𝒮 q) := c.ρ_congr e m
    have := square_nonneg (e := fun i => c.ρ m (copy (g i) a)) (fun i => by rw [← map_mul]; exact same (by rw [map_mul, v, idem])) N
      (fun j l i o => by rw [commute_iff_eq, ← map_mul, ← map_mul]; exact same (by simp only [map_mul, v, (ap j l i o).commute.eq])) 1 (by simp) (-N * ‖c.ρ m a‖)
    have one i : ‖c.ρ m (copy (g i) a)‖ = ‖c.ρ m a‖ := by rw [c.smul m (g i) (a := a) rfl, rank_smul]
    have two : ∑ j ∈ range N, ∑ i ∈ range j, ‖c.ρ m (copy (g j) a) * c.ρ m (copy (g i) a)‖ ≤ ∑ j ∈ range N, ∑ i ∈ range j, b := by
      gcongr with j l i o
      replace ap := ap j (mem_range.1 l) i (mem_range.1 o)
      refine le_of_pow_le_pow_left₀ (n := 2 ^ n) (by simp) z ?_
      grw [← map_mul, ih (by rw [map_mul, v, v]; exact (idem j).mul_of_commute ap.commute (idem i)), map_mul, v, v, ap.rank_mul, e, pow_succ', pow_mul, sq, rank_smul, rank_smul]
    have count (N : ℕ) : 2 * ∑ j ∈ range N, ∑ i ∈ range j, b ≤ N * N * b := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, sum_const, card_range, nsmul_eq_mul]; push_cast; linarith
    simp only [one_mul, one, norm_one, sum_const, card_range, nsmul_eq_mul] at this
    linarith [count N]

theorem SplitsAt.specialises (s : B.SplitsAt 𝒮) (c : B.Cell 𝒮) (m) : Specialises (B.generic 𝒮) (c.ρ m) where
  le a := by
    obtain ⟨e, (z : _ * B.generic 𝒮 e = 0), (l : ‖1 - B.generic 𝒮 e‖ ≤ _)⟩ := (s (B.generic 𝒮 a)).1
    have f := norm_frobenius (B.generic 𝒮 a) (1 - B.generic 𝒮 e) (B.generic 𝒮 e)
    rw [mul_one_sub, z, sub_zero, z, norm_zero] at f
    have := c.norm_idem m (a := 1 - e) (by
      rw [map_sub, RingHom.map_one, IsIdempotentElem, mul_one_sub, sub_eq_self]; exact norm_le_zero_iff.1 (by linarith))
    grw [c.ρ_congr (a := a) (b := a * (1 - e)) (show B.generic 𝒮 a = B.generic 𝒮 (a * (1 - e)) by rw [mul_one_sub, map_sub, map_mul, z, sub_zero]), map_mul, rank_mul_le_right, this, map_sub, RingHom.map_one, l]
  units {ι} _ _ _ M := by
    obtain ⟨K, _, j, mem⟩ := B.matrix
    obtain ⟨S, -, k, l⟩ := (Nominal.lies M).exists_countable
    obtain ⟨E, T, u, -, d, o⟩ := FormsAsCovers.Hall.exists_units ι K k
    exact ⟨_, u.map (((Pi.constRingHom J _).comp j.toRingHom).codRestrict (B.seqs J) fun x => B.mem_seqs.2 fun _ => B.le (mem x)), fun a b i k =>
      (((l.apply i).apply k).apart (UltraPower.lies_mk 𝒮 fun _ => j.lies_iff.2 (o a b)) d).commute.symm⟩
  split x := (s x).1

theorem Cell.loc_eq {z} (h : Takes (B.generic 𝒮) (c.ρ m) x z) : c.loc m x = z := h.unique (Classical.epsilon_spec ⟨z, h⟩).eq

namespace IsLocal
variable (h : B.IsLocal x)
include h

theorem takes (c : B.Cell 𝒮) (m) : Takes (B.generic 𝒮) (c.ρ m) x (c.loc m x) := let ⟨_, a, _⟩ := h c m; c.loc_eq a ▸ a

theorem follows (c : B.Cell 𝒮) (m) : Follows (c.ρ m) (c.loc m x) := let ⟨_, a, b⟩ := h c m; c.loc_eq a ▸ b

theorem takes_smul (g : Laurent.Sym) : Takes (B.generic 𝒮) (c.ρ m) (g • x) (spare g • c.loc m x) ∧ Follows (c.ρ m) (spare g • c.loc m x) := by
  have v a : B.generic 𝒮 (copy g a) = g • B.generic 𝒮 a := (UltraPower.smul_mk ..).symm
  have r a : c.ρ m (copy g a) = spare g • c.ρ m a := c.smul m g rfl
  obtain ⟨⟨near, n, p, q, t, e, s⟩, S, k, H⟩ := And.intro (h.takes c m) (h.follows c m)
  refine ⟨⟨fun p q => ?_, n, (copy g <| p ·), (copy g <| q ·), (spare g • t ·), fun _ => by simp only [v, ← smul_mul', e], by
    simp only [r, ← smul_mul', ← smul_sum, s, smul_one]⟩, _, k.image (copy g), fun e l => ?_⟩
  · rw [← copy_inv g p, ← copy_inv g q]; simpa only [v, r, ← smul_mul', ← smul_sub, rank_smul] using near _ _
  simpa using map_dvd (MulSemiringAction.toRingHom _ _ (spare g)) (H ((spare g)⁻¹ • e) fun a m => by
    simpa [r] using map_dvd (MulSemiringAction.toRingHom _ _ (spare g)⁻¹) (l _ ⟨a, m, rfl⟩))

theorem smul (g : Laurent.Sym) : B.IsLocal (g • x) := fun _ _ => ⟨_, h.takes_smul g⟩

theorem loc_smul (g : Laurent.Sym) : c.loc m (g • x) = spare g • c.loc m x := c.loc_eq (h.takes_smul g).1

variable (s : B.SplitsAt 𝒰) {π : I → J} (k : 𝒰.map π = 𝒮) (γ : I → B.G)
include s

theorem takes_move (c : B.Cell 𝒰) (m) : letI z : Op (c.Λ m).L := ((c.twist γ).along π k).loc m x; Takes (B.generic 𝒰) (c.ρ m) (B.move k γ x) z ∧ Follows (c.ρ m) z := by
  have T := h.takes ((c.twist γ).along π k) m
  obtain ⟨⟨n, p, q, t, e, u⟩, S, few, H⟩ := And.intro T.full (h.follows ((c.twist γ).along π k) m)
  exact ⟨(s.specialises c m).of_full (p := fun j => B.conj γ (B.pull π (p j))) (q := fun j => B.conj γ (B.pull π (q j)))
    (fun j => by simpa using congrArg (B.move k γ) (e j)) (T.eq <| e ·) u, _, few.image fun a => B.conj γ (B.pull π a), fun e l => H e fun a m => l _ ⟨a, m, rfl⟩⟩

theorem move : B.IsLocal (B.move k γ x) := fun c m => ⟨_, h.takes_move s k γ c m⟩

theorem loc_twist (c : B.Cell 𝒰) (m) : c.loc m (B.move k γ x) = ((c.twist γ).along π k).loc m x := c.loc_eq (h.takes_move s k γ c m).1

theorem loc_along (c : B.Cell 𝒰) (m) : c.loc m (B.move k 1 x) = (c.along π k).loc m x :=
  (h.takes (c.along π k) m).unique fun {p q} e => ((h.move s k 1).takes c m).eq (p := B.pull π p) (q := B.pull π q) (by simpa [B.act_one] using congrArg (B.move k 1) e)

end IsLocal

variable {A : B.Tame 𝒮} {a : Op A.L}

theorem IsLocal.keeps_copy (h : B.IsLocal (A.ι a)) (g : Laurent.Sym) {X} (k : Keeps (c.loc m (A.ι (g⁻¹ • a))) X) : Keeps (c.loc m (A.ι a)) (perm (spare g) X) := by
  rw [← smul_inv_smul g (A.ι a), (h.smul _).loc_smul, Keeps, img_smul, ← map_smul]; exact (perm _).mono k

theorem IsLocal.act_eq (h : B.IsLocal (A.ι a)) (c : B.Cell 𝒮) : c.act A a = c.lim A a :=
  eq_of_norm_sub_le_zero <| A.hasRatios.norm_le (r := (c.act A).comp ((RingHom.fst ..).comp A.pairs.subtype)) one_pos (by simp) a
    fun ⟨(p, p'), (e : A.ι p = B.generic 𝒮 p')⟩ ⟨(q, q'), (f : A.ι q = B.generic 𝒮 q')⟩ => by
    have l : ‖c.lim A a * c.act A q - c.act A p‖ ≤ ‖a * q - p‖ := by
      rw [c.act_eq e, c.act_eq f, Cell.lim, Cell.op_apply, Cell.op_apply, ← map_mul, ← map_sub, ← A.ι.rank_map (a * q - p), map_sub A.ι, map_mul A.ι, e, f]
      exact le_of_tendsto' (tendsto_norm_ultralimitOperator _) fun m => (h.takes c m).near p' q'
    have := norm_sub_le (c.act A (a * q - p)) (c.lim A a * c.act A q - c.act A p)
    rw [rank_hom, map_sub, map_mul, sub_sub_sub_cancel_right, ← sub_mul] at this
    exact this.trans (show _ ≤ 2 * 1 * ‖a * q - p‖ + 0 by linarith)

variable (s : B.SplitsAt 𝒮)
include s

theorem SplitsAt.isLocal (a : B.seqs J) : B.IsLocal (UltraPower.mk 𝒮 a.1) := fun c m => ⟨_, (s.specialises c m).base a, .base a⟩

theorem SplitsAt.loc_mk (a : B.seqs J) : c.loc m (UltraPower.mk 𝒮 a.1) = c.ρ m a := c.loc_eq ((s.specialises c m).base a)

def SplitsAt.ring : Subring (UltraPower B.E 𝒮) :=
  { AddSubgroup.ofSub {x | B.IsLocal x} ⟨_, s.isLocal 0⟩ fun x a y b c m => sub_eq_add_neg x y ▸
      ⟨_, (s.specialises c m).sub (a.takes c m) (b.takes c m), (a.follows c m).sub (b.follows c m)⟩ with
    one_mem' := show B.IsLocal 1 by simpa using s.isLocal 1
    mul_mem' := fun (a : B.IsLocal _) (b : B.IsLocal _) c m => ⟨_, (s.specialises c m).mul (a.takes c m) (b.takes c m), (a.follows c m).mul (b.follows c m)⟩ }

theorem SplitsAt.mem_ring : x ∈ s.ring ↔ B.IsLocal x := .rfl

def SplitsAt.loc (c : B.Cell 𝒮) (m : ℕ) : s.ring →+* Op (c.Λ m).L :=
  { AddMonoidHom.ofMapSub (fun x : s.ring => c.loc m x) fun a b => c.loc_eq ((s.specialises c m).sub (IsLocal.takes a.2 c m) (IsLocal.takes b.2 c m)) with
    map_one' := by simpa using s.loc_mk (c := c) (m := m) 1
    map_mul' := fun a b => c.loc_eq ((s.specialises c m).mul (IsLocal.takes a.2 c m) (IsLocal.takes b.2 c m)) }

theorem SplitsAt.isClosed : IsClosed {x : UltraPower B.E 𝒮 | B.IsLocal x} := IsSeqClosed.isClosed fun _ _ h t c m =>
  ((s.specialises c m).limit (fun n => IsLocal.takes (h n) c m) t).imp fun _ => .imp_right (.limit fun n => IsLocal.follows (h n) c m)

theorem IsLocal.of_mul (h : B.IsLocal (x * y)) (k : B.IsLocal y) (u : ∀ (c : B.Cell 𝒮) m, IsUnit (c.loc m y)) : B.IsLocal x := fun c m =>
  ⟨_, (s.specialises c m).div (u := (u c m).unit) (k.takes c m) (h.takes c m), (h.follows c m).mul (.inv (k.follows c m))⟩

theorem SplitsAt.fraction {p q : B.seqs J} (e : x * UltraPower.mk 𝒮 q.1 = UltraPower.mk 𝒮 p.1) (h : ∀ m, B.rank 𝒮 m q = 1) : B.IsLocal x :=
  .of_mul s (e ▸ s.isLocal p) (s.isLocal q) fun c m => let ⟨_, k⟩ := c.below
    isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa [h, s.loc_mk] using (k m q).2))

theorem IsLocal.keeps_space {a} (h : B.IsLocal a) (e : x * a = y * x) (m) : Keeps (c.loc m a) (c.space x m) := img_le_iff.2 <| Cell.space_le.2 fun b z => by
  have T := (s.specialises c m).mul (h.takes c m) ((s.specialises c m).base b)
  obtain ⟨n, p, q, t, f, u⟩ := T.full
  rw [← img_le_iff, ← img_top, ← img_mul, img_top, ← mul_one (_ * _), ← u, Finset.mul_sum]
  refine sum_induction _ (fun w : Op _ => w.range ≤ c.space x m) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp) fun j _ => ?_
  rw [← mul_assoc, T.eq (f j)]
  exact Op.range_mul_le.trans (Cell.space_le.1 le_rfl _ (by rw [← generic_apply, ← f, ← mul_assoc, ← mul_assoc, e, mul_assoc y, generic_apply, z]; simp))

end Ground

end FormsAsCovers.Summit.Prime
