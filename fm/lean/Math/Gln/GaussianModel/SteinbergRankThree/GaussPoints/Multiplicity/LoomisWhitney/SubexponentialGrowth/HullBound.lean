import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.FiniteDegree

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y Z W : Sys Ω} {N A C M B : Ω.Sub Unit} {Λ q : ℝ} {ι : Type} [Fintype ι]

def HasSubexponentialMultiplicity (k : SubField Ω) (X : Sys Ω) : Prop := ∀ q > (1 : ℝ), ∃ C, ∀ (m : ℕ), ∀ Λ ≥ 0, (X ^ m).hull k Λ ≤ C * q ^ m

structure DominatesHullIncrease (k : SubField Ω) (Z X : Sys Ω) : Prop where
  good : X.Over k ⊤
  le : ∃ c, ∀ W : Sys Ω, W.Over k ⊤ → ∀ Λ ≥ 0, (X * W).hull k Λ - W.hull k Λ ≤ c * ((Z * W).hull k Λ - W.hull k Λ)

namespace DominatesHullIncrease

theorem one : DominatesHullIncrease k Z 1 := ⟨.one, 0, by simp⟩

variable [Complete Ω] (r : k.Rich)
include r

theorem factor (x : X.Over k ⊤) (y : Y.Over k ⊤) : DominatesHullIncrease k (X * Y) X :=
  ⟨x, 1, fun W w Λ l => by rw [mul_right_comm X]; linarith [Sys.hull_le_mul r (x.mul w).1 y l]⟩

theorem mix {p : ι → ℝ} {Y : ι → Sys Ω} (h : X.IsMix k p Y) (y : ∀ i, DominatesHullIncrease k Z (Y i)) : DominatesHullIncrease k Z X := by
  have x := h.over le_top (y · |>.good)
  choose c le using fun i => (y i).le
  refine ⟨x, ∑ i, p i * c i, fun W w Λ l => ?_⟩
  simpa only [h.hull_mul r (y · |>.good) w l, mul_sub (p _), ← mul_assoc, sum_sub_distrib, ← sum_mul, h.sum_eq x.pos, one_mul] using
    sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (le i W w Λ l) (h.nonneg x.pos i)

theorem sub_quot (x : DominatesHullIncrease k Z (sys N A)) (c : k C) (l : C ≤ N) :
    (0 < exc C A → DominatesHullIncrease k Z (sys C A)) ∧ (0 < exc N (A ⊔ C) → DominatesHullIncrease k Z (sys N (A ⊔ C))) := by
  obtain ⟨o, t, h⟩ := x
  have n := (Sys.over_sys.1 o).1
  have key {X Y : Sys Ω} (x : k X.source) (y : k Y.source) (e : exc N A = X.rank + Y.rank) (le : ∀ W : Sys Ω, W.Over k ⊤ → ∀ Λ ≥ 0,
      X.rank * (X * W).hull k Λ + Y.rank * (Y * W).hull k Λ ≤ exc N A * (sys N A * W).hull k Λ) (p : 0 < X.rank) : DominatesHullIncrease k Z X := by
    refine ⟨⟨x, trivial, p⟩, exc N A * t / X.rank, fun W w Λ l => ?_⟩
    have a : Y.rank * W.hull k Λ ≤ Y.rank * (Y * W).hull k Λ := by
      grw [Sys.rank_mul_hull_mul y w l, mul_comm Y, ← Sys.unnormalizedHull_le_mul r w.1 y l, Sys.hull_eq_div]
      exacts [le_of_eq (by ring), w.pos.le]
    have b := mul_le_mul_of_nonneg_left (h W w Λ l) (exc_nonneg N A)
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    linarith [le W w Λ l, congr($e * W.hull k Λ)]
  have e := Hulls.exc_sup_eq_sub_of_le l A
  constructor <;> intro p
  · exact key (Y := sys N (A ⊔ C)) (by simpa) (by simpa) (by simp [e]) (fun W w Λ t => by simpa using Sys.hull_mul_add_quot c n w t l A) (by simpa)
  · exact key (Y := sys C A) (by simpa) (by simpa) (by simp [e]) (fun W w Λ t => by simpa [add_comm] using Sys.hull_mul_add_quot c n w t l A) (by simpa)

theorem piece (x : DominatesHullIncrease k Z (sys N A)) (m : k M) (c : k C) (l : M ≤ N) (l' : C ≤ N) (p : 0 < exc M (A ⊔ C)) : DominatesHullIncrease k Z (sys M (A ⊔ C)) :=
  (((x.sub_quot r c l').2 (p.trans_le (excess_mono₃ l le_rfl))).sub_quot r m l).1 p

theorem of_relImage {N K : ι → Ω.Sub Unit} (x : ∀ i, DominatesHullIncrease k Z (sys (N i) (K i))) (l : ∀ i, K i ≤ N i) {R : Ω.Sub (ι × Unit ⊕ Unit)} (kr : k R)
    (e : R.relImage (.pi K) = B) (m : k M) (p : 0 < exc M B) : DominatesHullIncrease k Z (sys M B) := by
  have ov i := Sys.over_sys.1 (x i).good
  obtain ⟨S, cs, om, or, o⟩ := Site.exists_large ((eventually_on M).and ((eventually_on R).and
    (eventually_all.2 fun i => (eventually_on (N i)).and (eventually_on (K i)))))
  obtain ⟨Φ, h, c, f⟩ : ∃ Φ : Ω.Sub (Option ι × Unit ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, h, c⟩ := r.packings (Option ι × Unit); let ⟨g, f⟩ := exists_on_compl cs Φ; ⟨_, h.perm g, k.perm_mem g c, f⟩
  obtain ⟨Q, i, pos, mx⟩ := Stars.exists_partition_pack h
  let N' (j : Option ι) := j.elim ⊤ N
  let K' (j : Option ι) := j.elim ⊥ K
  let R' := R.comap (.pull (Sum.elim (fun a => (some a.1, ())) fun _ => (none, ()))) ⊓ .pi N'
  have on j : On S (N' j) := Option.rec (Class.top _) (o · |>.1) j
  have ok j : On S (K' j) := Option.rec (Class.bot _) (o · |>.2) j
  have ob : On S B := e ▸ Class.relImage _ or (Class.pi _ (o · |>.2))
  have y : ∀ j, DominatesHullIncrease k Z (sys (N' j) (K' j)) := Option.rec one x
  have off {X : Ω.Sub Unit} (o : On S X) : Q.Off X := (i _ f).off_compl o
  have z : 0 < (sys (Q.mix N') (Q.mix K')).rank := by
    rw [Sys.rank_sys, Q.excess_mix₂ (off <| on ·) (off <| ok ·)]
    exact sum_pos (fun j _ => mul_pos (pos j) (Sys.over_sys.1 (y j).good).2.2) univ_nonempty
  replace y := mix r (p := fun j => rk (Q j) * (sys (N' j) (K' j)).rank / _)
    ⟨Q, N', K', i _ c, rfl, fun j => ⟨off (on j), off (ok j), rfl, (div_mul_cancel₀ _ z.ne').symm⟩⟩ y
  have key : Q none ⊓ (Q.mix K' ⊔ pack Φ R') = Q none ⊓ B := by
    have a {X} (o : On S X) : pack Φ (.pi fun j : Option ι => j.elim X fun _ => ⊥) = Q none ⊓ X := by
      rw [mx _ (Option.rec (On.indep_compl o f) (fun _ => .bot_left) ·)]; simp [Partition.mix, Finset.sup_univ_eq_iSup, iSup_option, inf_comm]
    rw [← a ob, ← inf_top_eq (Q none), ← a (Class.top _), ← mx _ fun j => On.indep_compl (ok j) f, ← h.packs.pack_sup
      (On.indep_compl (Class.pi _ ok) (Class.packBase _ f)) (On.indep_compl (Class.inf _ (Class.comap _ or) (Class.pi _ on)) (Class.packBase _ f)),
      ← h.packs.pack_inf, ← e]
    congr 1; ext w
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_sup, Lin.Sub.mem_comap, Option.forall, Option.elim, K', N', Lin.Sub.mem_top,
      Lin.Sub.mem_bot, true_and, mem_relImage, Lin.Sub.Rel, funext_iff, Pi.zero_apply]
    constructor
    · rintro ⟨u, a, ⟨a0, ak⟩, b, ⟨br, -⟩, s⟩
      obtain rfl := funext s
      refine ⟨⟨fun j => -a (some j.1, j.2), fun j => neg_mem (ak j), ?_⟩, u⟩
      convert br; ext (j | j) <;> simp [a0, neg_eq_of_add_eq_zero_right (u _ _)]
    · rintro ⟨⟨a, ak, ar⟩, u⟩
      refine ⟨u, fun j => j.1.elim 0 (-a ⟨·, j.2⟩), ⟨fun _ => rfl, fun j => neg_mem (ak j)⟩, fun j => j.1.elim (w j) (a ⟨·, j.2⟩),
        ⟨?_, fun j => l j (ak j)⟩, ?_⟩
      · convert ar; ext (j | j) <;> simp
      · rintro ⟨_ | j, _⟩ <;> simp [u]
  replace key : M ⊓ Q none ⊓ (Q.mix K' ⊔ pack Φ R') = M ⊓ Q none ⊓ B := by rw [inf_assoc, key, inf_assoc]
  have n := k.inf m (i _ c none)
  have b : (sys M B).Over k ⊤ := Sys.over_sys.2 ⟨m, trivial, p⟩
  refine ⟨b, (y.piece r n (C := pack Φ R') (k.pack c (k.inf (k.comap kr) (Class.pi _ (Option.rec (Class.top _) (ov · |>.1) ·))))
    (inf_le_of_right_le (inf_eq_right.1 ((Q.mix_inf_event_unit N' none).trans (top_inf_eq _))))
      (mx _ (fun j => On.indep_compl (on j) f) ▸ pack_mono inf_le_right) ?_).le.imp fun _ h W w Λ t => le_of_eq_of_le ?_ (h W w Λ t)⟩
  · rw [excess_eq_rank_sub_rank_inf₂, key, ← excess_eq_rank_sub_rank_inf₂, excess_inf_eq_mul_rk₂ om ob (i _ f none)]; exact mul_pos p (pos _)
  rw [Sys.hull_mul_congr n w.1 t key, ← sup_bot_eq B, ← sys_mul om ob (i _ f none) (Class.bot _), sup_bot_eq, mul_right_comm,
    Sys.hull_mul_const r (b.mul w).1 (Sys.over_const (i _ c none) fun h => by simpa [h] using pos none) t]

theorem exists_pow (x : DominatesHullIncrease k Z X) (z : Z.Over k ⊤) (p : 1 < q) :
    ∃ m > 0, ∀ W : Sys Ω, W.Over k ⊤ → ∀ Λ ≥ 0, (X * W).hull k Λ ≤ q * (Z ^ m * W).hull k Λ := by
  obtain ⟨x, c, h⟩ := x
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 p)).eventually_ge_atTop |c|)).exists
  refine ⟨m, m0, fun W w Λ l => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 m0)⟩
  have (j : ℕ) : j * (X * W).hull k Λ ≤ (j + |c|) * (Z ^ j * W).hull k Λ := by
    induction j with
    | zero => simpa using mul_nonneg (abs_nonneg c) (Sys.hull_nonneg l)
    | succ j i =>
      have o := (z.pow j).mul w
      have a := Sys.hull_le_mul r o.1 z l
      have b := Sys.hull_le_mul r (x.mul w).1 (z.pow j) l
      rw [mul_comm _ Z, ← sub_nonneg] at a
      rw [mul_assoc, mul_comm W] at b
      rw [pow_succ', mul_assoc, Nat.cast_succ]
      linarith [h _ o Λ l, mul_le_mul_of_nonneg_right (le_abs_self c) a, mul_nonneg j.cast_nonneg a]
  linarith [this m, mul_le_mul_of_nonneg_right big (Sys.hull_nonneg (X := Z ^ m * W) (k := k) l)]

theorem scant (x : DominatesHullIncrease k Z X) (z : Z.Over k ⊤) (s : HasSubexponentialMultiplicity k Z) : HasSubexponentialMultiplicity k X := by
  intro q q1
  have root {q : ℝ} (p : 1 < q) {m : ℕ} (z : 0 < m) : ∃ t > 1, t ^ m = q :=
    ⟨_, Real.one_lt_rpow p (by positivity), Real.rpow_inv_natCast_pow (by linarith) z.ne'⟩
  obtain ⟨q, p, rfl⟩ := root q1 two_pos
  obtain ⟨m, m0, h⟩ := x.exists_pow r z p
  obtain ⟨t, t1, e⟩ := root p m0
  refine (s t t1).imp fun C s n Λ l => ?_
  have : ∀ W : Sys Ω, W.Over k ⊤ → (X ^ n * W).hull k Λ ≤ q ^ n * ((Z ^ m) ^ n * W).hull k Λ := by
    induction n with
    | zero => simp
    | succ n i =>
      intro W w
      grw [pow_succ' X, mul_assoc, h _ ((x.good.pow n).mul w) Λ l, mul_left_comm, i _ ((z.pow m).mul w), pow_succ' q, pow_succ, mul_assoc, mul_assoc]
  grw [← mul_one (X ^ n), this 1 .one, mul_one, ← pow_mul, s _ Λ l, pow_mul, e]
  exact le_of_eq (by ring)

end DominatesHullIncrease
end SteinbergRankThree.Gauss
