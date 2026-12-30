import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingPoles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Weak (ample isConvex_of_ample)
open Products.Lat (Divides)
open Diagonal.PartialClassEmbedding (ground_mem)

local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a g o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}

local notation "𝐡" => Tests.Space.polar H

structure IsInert (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (Z : Deg H) : Prop where
  dim_eq (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → (R.bare h c m).dim (a + Z) = (R.bare h c m).dim a
  separates (c : B.Cell tripleUltrafilter) (m : ℕ) {z : Fin (d + 1) → Subring.center Y.Ring} {a : Deg H} : Divides Y z Z (d • Z.1) → Cvx a.1 → (R.bare h c m).Separates (z · |>.1) Z a

namespace IsInert
variable {R : Inner Y H A} {h : B.SplitsAt tripleUltrafilter} (on : IsInert R h Z) (cZ : Cvx Z.1) (c : B.Cell tripleUltrafilter) (m : ℕ)
include on cZ

theorem exists_inverse {y : Subring.center Y.Ring} (mem : y.1 ∈ Y.all.sec Z)
    (p : Cvx a.1) (l : (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y)) : ∃ w : Matrix (Fin (R.n a)) (Fin (R.n (a + Z))) (Op (c.Λ m).L),
    w ⬝ (R.bare h c m).act a (a + Z) y = (R.bare h c m).act a a 1 ∧ (R.bare h c m).act a (a + Z) y ⬝ w = (R.bare h c m).act (a + Z) (a + Z) 1 :=
  Yoneda.exists_inverse_of_rk ((R.bare h c m).act_one (b := a + Z) p (p.add cZ) (mem_step mem a)) ((R.bare h c m).one_act (b := a + Z) p (p.add cZ) (mem_step mem a)) l
    ((on.dim_eq c m p).trans_le l)

theorem dim_le_rank_act_add (k : R.IsLean 𝓑) {y : Subring.center Y.Ring} (mem : y.1 ∈ Y.all.sec Z)
    (am : ample H a) (cg : Cvx g.1) (l : (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) y)) :
    (R.bare h c m).dim (a + g) ≤ Mx.rk ((R.bare h c m).act (a + g) (a + g + Z) y) := by
  obtain ⟨n, f, cf, rfl, small⟩ : ∃ (n : ℕ) (f : Deg H), Cvx f.1 ∧ n • f = g ∧ Cvx (a - d • f).1 := let ⟨n, small⟩ := Robustness.Link.Wide.Cone.exists_root am (d • g)
    ⟨n + 1, (n + 1 : ℝ)⁻¹ • g, Limit.Divisors.smul_mem (by positivity) cg, by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by rwa [smul_comm]⟩
  obtain ⟨z, div⟩ := Products.Lat.exists_divides Y cf
  clear cg
  induction n generalizing a with
  | zero => rwa [zero_smul, add_zero]
  | succ n ih =>
  rw [succ_nsmul', ← add_assoc]
  refine ih ((ample H).add am cf) ?_ (by rw [add_sub_right_comm]; exact small.add cf)
  have p := isConvex_of_ample am
  have q : Cvx (a + f).1 := p.add cf; have o : Cvx (a + Z).1 := p.add cZ; have top : Cvx (a + f + Z).1 := q.add cZ
  obtain ⟨w, -, inv⟩ := on.exists_inverse cZ c m mem p l
  obtain ⟨t, l⟩ := k.onto c m (a := a + Z) (δ := d • f) div (by rw [add_sub_right_comm]; exact small.add cZ) cf (add_right_comm ..) o
  refine (on.dim_eq c m q).ge.trans (l.trans (le_trans (le_of_eq (congrArg Mx.rk ?_)) (Mx.rk_mul_le_left _ (∑ j, (R.bare h c m).act a (a + f) (z j) ⬝ w ⬝ t j))))
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (Matrix.mul_sum ..).symm
  have high : (z j).1 ∈ Y.all.sec ↑(a + f + Z - (a + Z)) := mem_shift (mem_step (div.mem j) a) Z
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (R.bare h c m).mul p q top (mem_step (div.mem j) a) (mem_step mem _), Subring.mem_center_iff.1 (z j).2,
    ← (R.bare h c m).mul p o top (mem_step mem a) high, Matrix.mul_assoc _ _ w, inv, (R.bare h c m).act_one o top high]

set_option maxHeartbeats 800000 in
theorem exists_rooted (k : R.IsLean 𝓑) :
    ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec Z ∧ ∀ m {a : Deg H}, Cvx a.1 → (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) (rooted Y w)) := by
  obtain ⟨⟨z, div, low⟩, Λ, _, χ₀, t, const₀, many⟩ := And.intro (Prime.exists_rooted Y cZ) (exists_many X.self)
  choose z₀ sec₀ eq₀ using low
  let χ := (Diagonal.PartialClassEmbedding.ground Y).comp χ₀
  have const (x) : χ x ∈ Y.all.sec 0 ∧ ∀ s, Commute (χ x) s :=
    ⟨ground_mem Y (const₀ x).1, fun s => (Subring.mem_center_iff.1 (rooted Y ⟨χ₀ x, Subring.mem_center_iff.2 fun s => ((const₀ x).2 s).symm⟩).2 s).symm⟩
  have am (n : ℕ) : ample H ((1 / (n + 1) : ℝ) • 𝐡) := ⟨1 / (n + 1), by positivity, by rw [Over.lower, sub_self]; exact .zero⟩
  have all (i : I) := (Robustness.Link.Wide.Cone.eventually_injective (C := R.bare h c i.1) (isConvex_of_ample (am i.2.1)) cZ (ε := 1 / (i.2.2 + 1)) (by positivity) χ const many div.mem
    (fun _ j => Subring.mem_center_iff.1 (z j).2 _) fun b late => on.separates c _ div (Robustness.Link.Wide.Cone.isConvex_of_isConvex_sub (isConvex_of_ample (am _)) late))
  obtain ⟨x, good⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun e => Cardinal.not_countable_real (e ▸ Set.countable_iUnion fun i => (mem_cofinite.1 (all i)).countable)
  simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at good
  obtain ⟨w, sec, e⟩ : ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec Z ∧ (rooted Y w).1 = ∑ j, χ (t x ^ j.1) * z j :=
    ⟨⟨∑ j, χ₀ (t x ^ j.1) * z₀ j, sum_mem fun j _ => Subring.mul_mem _ (Subring.mem_center_iff.2 fun s => ((const₀ _).2 s).symm) (z₀ j).2⟩,
      show ∑ j, χ₀ (t x ^ j.1) * (z₀ j).1 ∈ _ from sum_mem fun j _ => by simpa only [zero_add] using X.self.all.mul (const₀ _).1 (sec₀ j),
      by change Diagonal.PartialClassEmbedding.ground Y (∑ j, χ₀ (t x ^ j.1) * z₀ j) = _; simp only [map_sum, RingHom.map_mul, ← eq₀]; rfl⟩
  have mem : (rooted Y w).1 ∈ Y.all.sec Z := ground_mem Y sec
  replace good (m) (n : ℕ) : letI a := (1 / (n + 1) : ℝ) • 𝐡; (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) (rooted Y w)) := by
    rw [e]; exact le_of_forall_pos_le_add fun ε p => (exists_nat_one_div_lt p).elim fun j l => le_trans (good (m, n, j)) (add_le_add le_rfl l.le)
  refine ⟨w, sec, fun m a p => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨n, -, near⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Nat.one_div_pos_of_nat⟩).eventually ((k.isFlat h c m).thick p pos)).exists
  have l := on.dim_le_rank_act_add cZ c m k mem (am n) p (good m n)
  have big := k.big.smul (Nat.one_div_pos_of_nat (n := n))
  rw [add_comm _ a] at l
  generalize (1 / (n + 1) : ℝ) = θ at l near big
  have q : Cvx (a + θ • 𝐡).1 := p.add big.convex
  have one := mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a
  have u := ((R.bare h c m).rk_mul (c := a + θ • 𝐡 + Z) p q one (q.add cZ) (mem_step mem _)).2.2
  have v := ((R.bare h c m).rk_mul (b := a + Z) (c := a + θ • 𝐡 + Z) p (p.add cZ) (mem_step mem a) (q.add cZ) (mem_shift one Z)).1
  rw [mul_one] at u; rw [one_mul] at v
  linarith only [u, v, l, near]

end IsInert

open Yoneda Yoneda.Sites
variable {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} {n : Deg H → ℕ}
  {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)}

theorem IsInert.exists_root (on : IsInert (Sites.inner R) N.splits Z) (c : B.Cell tripleUltrafilter) (k : (Sites.inner R).IsLean 𝓑) (cZ : Cvx Z.1) {Φ} (first : IsOpen Φ R) :
    ∃ y : Subring.center X.self.Ring, (IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(Φ + Z)) ∧ ((Sites.inner R).allPoles N.splits).Mem (Φ + Z) (rooted Y y) := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  obtain ⟨y, sec, l⟩ := on.exists_rooted cZ V.cell k
  obtain ⟨w, more, zero, unit⟩ := exists_fill cZ y
  have mem : (rooted Y y).1 ∈ Y.all.sec Z := ground_mem Y sec
  have pole : ((Sites.inner R).allPoles N.splits).Mem Z (rooted Y y) := ⟨cZ, mem, fun {a} p => exists_local_of_box (b := a + Z) c R V ⟨p, p.add cZ, fun _ => mem_step mem a⟩
    ((k.size c 0 p).symm.trans ((on.dim_eq c 0 p).symm.trans (k.size c 0 (a := a + Z) (p.add cZ))))
    fun m => (on.exists_inverse cZ V.cell m mem p (l m p)).imp fun _ => And.left⟩
  refine ⟨y + w, ⟨unit, X.self.sec_le (le_add_of_nonneg_left first.2) (add_mem sec more)⟩, ?_⟩
  simpa using ((Sites.inner R).allPoles N.splits).mul (first.mem c) ((Sites.inner R).pole_add (w := rooted Y w) pole (by rw [← RingHom.map_mul, zero, RingHom.map_zero]) (ground_mem Y more))

end FormsAsCovers.Summit.Prime.Strong.Cancel
