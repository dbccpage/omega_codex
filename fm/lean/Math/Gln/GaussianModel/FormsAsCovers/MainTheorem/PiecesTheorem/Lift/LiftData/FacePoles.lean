import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.QuotientPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.WeakModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Yoneda

open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F Ω : Type} [Divisors P] [OpField F] [OpField Ω] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M M₀ : Y.Mod H} {a o u : Deg H} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A}
variable {φ : F →ₒ Ω} {Z : Products.GradedSubmodules M} {M' : Y.Mod H} {L' : Flat fun _ => M'} {n' : Deg H → ℕ} (Q : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L' (a + o) (n' a))
  {w : ℝ} (pos : 0 < w) (multiple : IsMultiple (Y := Y) w (Products.GradedSubmodules.quot Z) M')
  (Γ : Standard S φ T.reserved) (clears : T.Clears) (big : X.IsBig H) (taut : IsTaut M) (reg : IsRegular M) {k E} (tied : Ends.IsTied Z k E)
  (zero : 0 ∈ E) (fin : E.Finite) (cv : Grand.Limit.IsConvex o.1 ∧ ∃ j : ℕ, ∀ e ∈ E, Grand.Limit.IsConvex (j • T.deg 1 + (o + e)).1) {L : Flat fun _ => M₀} {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))
  (bed : IsMultiple w M M₀ ∧ IsTaut M₀) {y : Subring.center Y.Ring} (pole : ((Sites.inner R).allPoles N.splits).Mem u y)
section

include pos multiple Γ clears big taut reg tied zero fin cv bed pole

set_option maxHeartbeats 800000 in
theorem length_multiple (c : Cv a.1) (room : ∀ e ∈ E, Cv (a + (o + e)).1) : Mx.rk (Q a c).P = Mx.rk (Q (a + u) (c.add pole.1)).P := by
  have := taut.space
  have null {a : Deg H} (c : Cv a.1) : Tendsto (fun n : ℕ => w * loss M (a + o + T.deg (n, n)) (a + u + o + T.deg (n, n)) y / n ^ 2) atTop (𝓝 0) := by
    have j := Inner.Poles.joins pole c
    obtain ⟨W, -, e, f⟩ := Inner.Poles.inv _ pole c
    have x : Mx.rk (R a c).P = Mx.rk ((Sites.inner R).act a (a + u) fun _ => y) := by
      rw [← Sites.rk_one R]; exact (e ▸ Mx.rk_mul_le_right ..).antisymm (by rw [← mul_one fun _ : ℕ × ℕ × ℕ => y.1, ← (Sites.inner R).mul (.one c) j]; exact Mx.rk_mul_le_right ..)
    have z : Mx.rk (R _ j.2).P = Mx.rk ((Sites.inner R).act a (a + u) fun _ => y) := by
      rw [← Sites.rk_one R]; exact (f ▸ Mx.rk_mul_le_left ..).antisymm (by rw [← one_mul fun _ : ℕ × ℕ × ℕ => y.1, ← (Sites.inner R).mul j (.one j.2)]; exact Mx.rk_mul_le_left ..)
    have t := Sites.tendsto_blockRank (α := Unit) (β := Unit) Γ clears big bed.2 R (fun _ => c) (fun _ => j.2) fun _ _ => j
    replace t := t.mono_right <| le_of_eq <| congrArg 𝓝 <| Mx.rk_submatrix ((Sites.inner R).act a (a + u) fun _ => y) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)
    replace t := (((R a c).generates.tendsto_dim (R a c).1.1).sub t).add (((R _ j.2).generates.tendsto_dim (R _ j.2).1.1).sub t)
    rw [x, z, sub_self, add_zero] at t
    refine t.congr fun n => ?_
    have r : reach M₀ (a + o + T.deg (n, n)) (a + u + o + T.deg (n, n)) y = blockRank M₀ (fun _ : Unit => a + o + T.deg (n, n)) (fun _ : Unit => a + u + o + T.deg (n, n))
        fun _ _ => Y.all.of (a + u - a) y := (len_congr (.funUnique ..) (.funUnique ..) fun v => by simp [Model.block, Over.mul]).symm
    rw [← r, bed.1.dim, bed.1.dim, bed.1.reach, taut.loss_eq]; ring
  have co : Cv o.1 := cv.1
  have t := (tendsto_finsetSum fin.toFinset fun e m => (tendsto_finsetSum ({∅}ᶜ : Finset (Finset (Fin (d + 1)))) fun U _ =>
    null (a := a + (o + e) + (U.card - 1) • o) ((room e (fin.mem_toFinset.1 m)).add ((convex P).Convex.nsmul_mem co _))).const_mul 2).const_mul (k + 1 : ℝ)
  simp only [Finset.sum_const_zero, mul_zero] at t
  refine eq_of_abs_sub_nonpos (le_of_tendsto_of_tendsto' (((Q a c).generates.tendsto_dim (Q a c).1.1).sub
    ((Q (a + u) (c.add pole.1)).generates.tendsto_dim (Q (a + u) (c.add pole.1)).1.1)).abs t fun n => ?_)
  simp only [multiple.dim, ← sub_div, ← Finset.sum_div, ← mul_div_assoc, ← mul_sub, ← Finset.mul_sum _ _ w, mul_left_comm _ w, abs_div, abs_mul, abs_sq, abs_of_pos pos]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((Ends.abs_dim_le (s := y) (length_quot_ne_top Z)).trans (tied.loss_le taut zero fun e m => ?_)) pos.le) (sq_nonneg _)
  rw [show a + u + o + T.deg (n, n) + e = a + (o + e) + T.deg (n, n) + u by abel, show a + o + T.deg (n, n) + e = a + (o + e) + T.deg (n, n) by abel]
  refine (loss_first (a := a + (o + e) + T.deg (n, n)) taut.1 reg ((room e m).add (T.isConvex (and_self_iff.2 n.cast_nonneg))) pole.1 co y).trans
    ?_
  rw [← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 m)]
  refine le_add_of_le_of_nonneg (le_of_eq (congrArg _ (Finset.sum_congr rfl fun U k => ?_))) (by unfold loss; positivity)
  obtain ⟨j, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (n := U.card) (by simpa using k)
  rw [eq, Nat.add_sub_cancel]; exact congrArg₂ (loss M · · y) (by module) (by module)

theorem rank_multiple (c : B.Cell tripleUltrafilter) (a : Deg H) (p : Cv a.1) : Interior.rank (Sites.inner Q) a a = Interior.rank (Sites.inner Q) (a + u) (a + u) := by
  obtain ⟨i, room⟩ := cv.2
  have q : Cv (a + i • T.deg 1).1 := p.add ((convex P).Convex.nsmul_mem (T.isConvex zero_le_one) i)
  rw [Interior.rank, Interior.rank, Sites.rk_one Q p, Sites.rk_one (a := a + u) Q (p.add pole.1), Sites.rk_base Q c p q i rfl,
    Sites.rk_base (a := a + u) (b := a + i • T.deg 1 + u) Q c (p.add pole.1) (q.add pole.1) i (add_right_comm ..)]
  exact length_multiple Q pos multiple Γ clears big taut reg tied zero fin cv R bed pole q fun e m => by rw [add_assoc]; exact p.add (room e m)

end

theorem isPole_of {R : Inner Y H A} {t : Deg H} (ct : Cv t.1) {P : R.Poles N.splits} (pole : P.Mem u y) (c : B.Cell tripleUltrafilter) (π : R.Map ((Sites.inner Q).twist ct)) (full : Lift.IsFull π)
    (same : ∀ a : Deg H, Cv a.1 → Interior.rank (Sites.inner Q) (a + t) (a + t) = Interior.rank (Sites.inner Q) (a + u + t) (a + u + t)) : (((Sites.inner Q).twist ct).allPoles N.splits).Mem u y := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  refine ⟨P.isConvex pole, P.sec pole, fun {a} p => ?_⟩
  have j := Inner.Poles.joins pole p; have k := j.twist ct
  replace same := (Sites.rk_one Q k.1).symm.trans ((same a p).trans (Sites.rk_one Q k.2))
  suffices ∃ W : Matrix _ _ _, (∀ i j, W i j ∈ (Sites.inner Q).ring N.splits) ∧ W * (Sites.inner Q).act (a + t) (a + u + t) (fun _ => y) = (Sites.inner Q).act (a + t) (a + t) 1 ∧
    (Sites.inner Q).act (a + t) (a + u + t) (fun _ => y) * W = (Sites.inner Q).act (a + u + t) (a + u + t) 1 from this
  refine Sites.exists_local_of_box c Q V k (by rw [Sites.rk_one Q k.1, Sites.rk_one Q k.2, same]) fun m => ?_
  obtain ⟨W, mem, -, e⟩ := P.inv pole p
  have mul {k l n : ℕ} {x : Matrix (Fin k) (Fin l) (Op A.L)} {y : Matrix (Fin l) (Fin n) (Op A.L)} (p : ∀ i j, B.IsLocal (A.ι (x i j))) (q : ∀ i j, B.IsLocal (A.ι (y i j))) :=
    Ground.SplitsAt.mat_mul (h := N.splits) (c := V.cell) (m := m) p q
  have loc (i k) := (π.isLocal i k j.2).1
  replace mem (i j) := (R.mem_ring.1 (mem i j)).1
  refine exists_retraction ((mul ((Sites.inner Q).isLocal k) ((Sites.inner Q).isLocal (.one k.1))).symm.trans (by rw [(Sites.inner Q).mul (.one k.1) k, mul_one])) ?_
  rw [Sites.on_one Q _ m k.1, same, ← Sites.on_one Q V.cell m k.2]
  refine (full _ m j.2).trans ?_
  rw [← π.one j.2, mul loc (R.isLocal (.one j.2)), ← e, mul (R.isLocal j) mem, ← Matrix.mul_assoc, ← mul loc (R.isLocal j), π.comm j,
    mul (((Sites.inner Q).twist ct).isLocal j) fun i k => (π.isLocal i k p).1]
  exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_left ..)

theorem _root_.FormsAsCovers.Summit.Prime.Inner.Poles.rank_eq {R : Inner Y H A} {h} {p : R.Poles h} {y b s} (k : p.Mem u y) (j : Joins a b s) : Mx.rk (R.act a b s) = Mx.rk (R.act (a + u) (b + u) s) := by
  have x := Inner.Poles.joins k j.1; have z := Inner.Poles.joins k j.2; have i := j.twist (p.isConvex k)
  obtain ⟨⟨V, -, -, e⟩, W, -, f, -⟩ := And.intro (p.inv k j.1) (p.inv k j.2)
  have comm : R.act (a + u) (b + u) s * R.act a (a + u) (fun _ => y) = R.act b (b + u) (fun _ => y) * R.act a b s := by
    rw [R.mul x i, R.mul j z]; exact congrArg _ (funext fun _ => Subring.mem_center_iff.1 y.2 _)
  refine le_antisymm ?_ ?_
  · have := (Mx.rk_mul_le_right W _).trans (Mx.rk_mul_le_left (R.act (a + u) (b + u) s) (R.act a (a + u) fun _ => y))
    rwa [comm, ← Matrix.mul_assoc, f, R.mul j (.one j.2), one_mul] at this
  have := (Mx.rk_mul_le_left _ V).trans (Mx.rk_mul_le_right (R.act b (b + u) fun _ => y) (R.act a b s))
  rwa [← comm, Matrix.mul_assoc, e, R.mul (.one i.1) i, mul_one] at this

open Interior in
theorem _root_.FormsAsCovers.Summit.Prime.Interior.Face.rank_ker [Products.Rough.HasLengths M] {O : Odd M} {σ : Sect Y H} {L : Flat fun _ => M}
    (V : ∀ a : Deg H, Cv a.1 → N.Row L (a + o) (n a)) (taut : IsTaut M) {b t} (j : Face t (O.ker σ) N) (cv : Cv σ.e.1) (p : Cv a.1) (q : Cv (b : Deg H).1) (same : b + t = a + o) :
    Interior.rank j.inner b b = Mx.rk ((Sites.inner V).act a (a + σ.e) fun _ => σ.s) := by
  obtain ⟨_, _, _, ⟨Γ⟩⟩ := j.standard
  have k : Joins a (a + σ.e) fun _ => σ.s := ⟨p, p.add cv, fun _ => mem_step σ.mem a⟩
  refine (tendsto_nhds_unique (j.tendsto_row q) ((Sites.tendsto_blockRank (α := Unit) (β := Unit) Γ j.clears j.big taut V (fun _ => p) (fun _ => k.2) fun _ _ => k).congr fun n => ?_)).trans
    (Mx.rk_submatrix ((Sites.inner V).act a (a + σ.e) fun _ => σ.s) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _))
  have eq : reach M (a + o + T.deg (n, n)) (a + σ.e + o + T.deg (n, n)) σ.s = blockRank M (fun _ : Unit => a + o + T.deg (n, n)) (fun _ : Unit => a + σ.e + o + T.deg (n, n))
      fun _ _ => Y.all.of (a + σ.e - a) σ.s := (len_congr (.funUnique ..) (.funUnique ..) fun v => by simp [Model.block, Over.mul]).symm
  rw [← eq, same, O.row_ker (b := a + σ.e + o + T.deg (n, n)) (by abel)]

theorem isRoomy_of {C : Type} [OpField C] (j : C →ₒ B.E) (mem : ∀ x, j x ∈ B.consts) (serves : j.toNHom.Serves) : Lift.IsRoomy .aleph0 B :=
  ⟨le_rfl, C, inferInstance, j, mem, fun g R _ N x card few _ _ fix => by
    have := Cardinal.mk_le_aleph0_iff.1 card
    obtain ⟨y, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range x)
    exact (serves g R y few fix).imp fun _ k => ⟨k.1, k.2.1, fun n => let ⟨i, e⟩ := all ⟨n, rfl⟩; e ▸ k.2.2 i⟩⟩

theorem ClosureSquareData.isRoomy {L : Lin} [World L] [Arith L] {K G : Type} [OpField K] {i : Op (Far.Const L) →ₒ K} (M : ClosureSquareData i) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (z) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart) : Lift.IsRoomy .aleph0 (M.ground (G := G) z count apart) :=
  isRoomy_of (B := M.ground z count apart) (emb (Bunch K) (Op M.Ω)) (⟨·, rfl⟩) (Serves.out (K := Bunch K) (F := Op M.Ω))

theorem pole_of_zero {R : Inner Y H A} {h y} {cv : Cv (0 : Deg H).1} (k : ((R.twist cv).allPoles h).Mem u y) : (R.allPoles h).Mem u y :=
  let inv (a b) := ∃ W : Matrix (Fin (R.n a)) (Fin (R.n b)) (Op A.L), (∀ i j, W i j ∈ R.ring h) ∧ W * R.act a b (fun _ => y) = R.act a a 1 ∧ R.act a b (fun _ => y) * W = R.act b b 1
  ⟨k.1, k.2.1, fun {a} p => (congrArg₂ inv (add_zero a) (add_zero (a + u))).mp (k.2.2 p)⟩

theorem _root_.FormsAsCovers.Summit.Prime.Inner.Poles.exists_twist {R : Inner Y H A} {h} (p : R.Poles h) (cv : Cv o.1) : ∃ q : (R.twist cv).Poles h, q.Mem = p.Mem :=
  ⟨⟨p.Mem, p.one, p.mul, p.isConvex, p.sec, fun {a u _} k l => by have := p.inv (a := a + o) k (l.add cv); rw [add_right_comm] at this; exact this⟩, rfl⟩

set_option maxHeartbeats 800000 in
theorem isWeak_withExtraUnit [Algebra ℚ (Op A.L)] {R Q : Inner Y H A} {h z z₀ W Φ y β} {p : R.Poles h} (suit : Sites.Suits z₀ W Φ y p β) {π : R.Map Q} (full : Lift.IsFull π) (thick : Q.IsThick) {q : Q.Poles h}
    (pos : 0 ≤ z.1) (one : q.Mem z 1) (pole : q.Mem Φ y) (c : B.Cell tripleUltrafilter) (m) [Algebra ℚ (Op (c.Λ m).L)] (a : Deg H) (cv : Cv a.1) :
    Generic.IsWeak (Y.all.rich H) (Lift.withExtraUnit Y z ((β * (m + 1)) • W) Φ y) a (Q.module h c m) := by
  refine Inner.isWeak_of h c m thick q cv (Inner.eventually_rank_act_sub_le_of_isWeak h c (Inner.isWeak (κ := ⟨(Generic.kind Y z W).U, ∅, ∅⟩) h suit.regular c m suit.thick p cv rfl nofun fun _ => nofun) full cv) rfl ?_ ?_
  · rintro _ (rfl | rfl)
    exacts [⟨y, pole, Tests.Filtration.value_of (q.sec pole)⟩, ⟨1, one, (congrArg _ (ite_eq_left pos)).trans (Tests.Filtration.value_of (Y.all.one pos))⟩]
  rintro a l _ rfl (u : Cv (a + (β * (m + 1)) • W).1)
  have zero := suit.kills c m l u
  have eff : 0 ≤ ((β * (m + 1)) • W).1 := nsmul_nonneg suit.nonneg _
  generalize (β * (m + 1)) • W = V at *
  have j : Joins (Y := Y) a (a + V) 1 := ⟨l, u, fun _ => mem_step (Y.all.one eff) a⟩
  obtain ⟨C, e⟩ := Mx.img_le_img.1 (full.img (c := c) (m := m) h l).ge
  have null : Q.on c m a (a + V) 1 = 0 := by
    rw [← mul_one (1 : ℕ × ℕ × ℕ → Y.Ring), ← Q.on_mul h c m (.one l) j]
    erw [e, ← Matrix.mul_assoc, ← Lift.map_on h π j, zero]; simp
  rw [show ((Y.all.cox H).form V).x = Y.all.of (a + V - a) 1 from (ite_eq_left eff).trans (by rw [add_sub_cancel_left]; rfl)]
  refine ((Q.cone h c m).mul_eq (j.3 0)).trans (ModuleCat.hom_ext (LinearMap.ext fun v => (Q.cone h c m).val_injective u (((Q.cone h c m).val_step l u (j.3 0) v).trans ?_)))
  exact (congrArg (fun x => (Matrix.map x Q.hide).mulVec _) null).trans (by simp)

end FormsAsCovers.Summit.Prime.Yoneda
