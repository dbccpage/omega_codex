import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TowerOfCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.PolynomialLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.ConeTwist

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Finset
open QuaternionForms (Rk Mx.rk)
open Grand.Limit (Divisors)
open Grand.Variety (od)
open FormsAsCovers.Summit.Generic (kind)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open Ground.Cell (limit)

local notation "Cvx" => Grand.Limit.IsConvex
local notation "late" => hyperfilter ℕ

variable {B : Ground} {P ρ I : Type} [Divisors P] {d K N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} {R' : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {F : R'.Folding deg} {p : R'.Poles split} {z W Φ g : Deg H}

def IsCut (F : R'.Folding deg) (s : Finset ρ) (x : Op A.L) : Prop := ∃ D : blocks Y deg, F.fold D = x ∧ D.1 = .diagonal fun i => if i ∈ s then 1 else 0

set_option maxHeartbeats 800000 in
theorem Extends.rk_cut {c m Z U s x} (k : Extends (c := c) (m := m) F p Z U) (cut : IsCut F s x) :
    GaussianFoundations.rk (FormsAsCovers.Tuples.img (c.loc m (A.ι x)) Z) = ∑ i ∈ s, (Interior.rank R' (deg i) (deg i) - (RamanujanBound.elen (U.quot.obj (deg i))).toReal) := by
  obtain ⟨D, rfl, eq⟩ := cut
  obtain ⟨e, rfl⟩ := k.range
  let Γ := R'.cone split c m
  have mem (i j) : (Matrix.diagonal fun i => if i ∈ s then 1 else 0) i j ∈ Y.all.sec ↑(deg i - deg j) := by
    rw [Matrix.diagonal_apply]; split_ifs with e; exacts [e ▸ Y.all.one_mem_sub _, zero_mem _, zero_mem _]
  have fixed : Lies ∅ D.1 := .of_fixed fun γ => Matrix.ext fun i j => by rw [eq, Matrix.smul_apply, Matrix.diagonal_apply]; split_ifs; exacts [smul_one γ, smul_zero γ, smul_zero γ]
  have step (v) : od (c.loc m (A.ι (F.fold D))) * F.equiv split c m v = F.equiv split c m fun i => if i ∈ s then v i else 0 := by
    rw [← R'.hide_eq (lies_loc (F.fold_mem split D).1 ((F.lies_fold fixed).mono (by simp)) m), show D = Inner.Folding.steady mem from
      Subtype.ext (eq.trans (Matrix.ext fun i j => show _ = fun _ : ℕ × ℕ × ℕ => Matrix.diagonal (fun i => if i ∈ s then (1 : Y.Ring) else 0) i j by
        simp only [Matrix.diagonal_apply]; split_ifs <;> rfl))]
    refine (F.equiv_step split c m mem v).symm.trans (congrArg _ (funext fun i => Γ.val_injective (F.isConvex i) ?_))
    rw [map_sum, Fintype.sum_eq_single i fun j n => by rw [Γ.val_step (F.isConvex j), Matrix.diagonal_apply_ne' _ n, Γ.act_zero (F.isConvex j) (F.isConvex i), Matrix.zero_mulVec],
      Γ.val_step (F.isConvex i), Matrix.diagonal_apply_eq]
    split; exacts [(Γ.val_step (F.isConvex i) (F.isConvex i) (Y.all.one_mem_sub _) _).symm.trans (Weak.Cone.val_eq ..), by rw [Γ.act_zero (F.isConvex i) (F.isConvex i)]; simp]
  have img : QuaternionForms.img (od (c.loc m (A.ι (F.fold D)) * e)) = (Submodule.pi .univ fun i => if i ∈ s then U.row (deg i) else ⊥).map (F.equiv split c m).toLinearMap := by
    refine le_antisymm (fun _ n => ?_) ?_
    · obtain ⟨w, rfl⟩ := QuaternionForms.mem_img.1 n
      obtain ⟨v, q⟩ := (F.equiv split c m).surjective (od e * w)
      rw [map_mul, mul_assoc, ← q, step]
      exact ⟨_, fun i _ => by beta_reduce; split; exacts [(k.rows v rfl).1 ⟨w, q⟩ i, rfl], rfl⟩
    rintro _ ⟨v, n, rfl⟩
    have each (i) : v i ∈ U.row (deg i) ∧ (if i ∈ s then v i else 0) = v i := by have := n i trivial; by_cases l : i ∈ s <;> simp_all
    obtain ⟨w, q⟩ := (k.rows v rfl).2 (each · |>.1)
    exact QuaternionForms.mem_img.2 ⟨w, by rw [map_mul, mul_assoc, ← q, step, funext (each · |>.2)]; rfl⟩
  have size := congrArg (Rk · ⊥ |>.toReal) img
  beta_reduce at size
  rw [← Rk_map _ (F.equiv split c m).injective, ← Submodule.pi_univ_bot, QuaternionForms.Rk.pi, ENNReal.toReal_sum fun i _ => Γ.ne_top (F.isConvex i) _ _] at size
  refine .trans (by rw [FormsAsCovers.Tuples.img_range, Op.rk_range]; simp [-map_mul]) (size.trans (.trans (sum_congr rfl fun i _ => ?_) (Fintype.sum_ite_mem ..)))
  split; swap; simp
  have sum : RamanujanBound.elen (U.quot.obj (deg i)) + Rk (U.row (deg i)) ⊥ = RamanujanBound.elen (Γ.module.obj (deg i)) := by
    have := rank_add_ker (U.row (deg i)).mkQ
    rw [Submodule.range_mkQ, Submodule.ker_mkQ] at this
    rw [Generic.elen_eq_top_bot, Generic.elen_eq_top_bot, ← gauge_eq]; exact this
  obtain ⟨x, y⟩ := ENNReal.add_ne_top.1 ((sum.trans ((Generic.elen_eq_top_bot _).trans (gauge_eq ..))).trans_ne (Γ.ne_top (F.isConvex i) ⊤ ⊥))
  exact eq_sub_of_add_eq' ((ENNReal.toReal_add x y).symm.trans ((congrArg _ sum).trans (R'.dim_module split c m (F.isConvex i))))

structure Setting (p : R'.Poles split) (z W Φ g : Deg H) (N : ℕ) where
  D : Depths X z W Φ g N
  R : Bool → Inner Y H A
  corner : Deg H
  cv : Cvx corner.1
  site : (R true).site = (R false).site
  q (i : Bool) : R'.Map ((R i).twist cv)
  π : ((R false).twist cv).Map ((R true).twist cv)
  eq : q true = after split (q false) π
  full : IsFull π ∧ ∀ i, IsFull (q i)
  y : Subring.center Y.Ring
  pole (i : Bool) : ∃ q : ((R i).twist cv).Poles split, q.Mem z 1 ∧ q.Mem Φ y
  poles (i : Bool) : ∃ q : ((R i).twist cv).Poles split, ∀ {u y}, p.Mem u y → q.Mem u y
  weak (i : Bool) (c : B.Cell tripleUltrafilter) (m : ℕ) (a : Deg H) : Cvx a.1 → Generic.IsWeak (Y.all.rich H) (withExtraUnit Y z (D.n m • W) Φ y) a ((R i).module split c m)
  x : Bool → Fin (d + 1) → Subring.center Y.Ring
  sec (s l) : (x s l).1 ∈ Y.all.sec ↑(steps d s • g)
  roomy : IsRoomy .aleph0 B
  moves : Rate.Moves (X.self.all.deg H) .univ × Rate.Moves (Y.all.deg H) .univ
  T : Halves (X.self.all.deg H)
  halves : T.IsTrue

def Setting.volume {p : R'.Poles split} {N} (S : Setting p z W Φ g N) (i : Bool) (a : Deg H) : ℝ := ∑ s, letI b := steps d s • g + a + S.corner; Interior.rank (S.R i) b b

variable [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

structure Setting.Lifted (S : Setting p z W Φ g N) (F : R'.Folding deg) (t : Generic.Test (X.self.all.axes H)) (ε : ℝ) (o T q K : ℕ) (C : ℝ) (c c' : B.Cell tripleUltrafilter)
    (Z : CountableRowsSections (Deg H) (X.self.all.Alg H) → Bool → c'.Sub) where
  U (n : CountableRowsSections (Deg H) (X.self.all.Alg H)) (m : ℕ) : Bool → Generic.Part (R'.module split c' m)
  ext (n m i) : Extends F p (Z n i m) (U n m i)
  le (n) : Z n false ≤ Z n true ∧ ∀ m (a : Deg H), Cvx a.1 → (U n m false).row a ≤ (U n m true).row a
  dies (n i) {b σ δ} (j : Joins (Y := Y) (deg i) b fun _ => σ) : 0 < δ → (∀ s, NearlyAnnihilatesKer (steps d s • g + deg i) (steps d s • g + b) σ S.π δ) →
    ∀ᶠ m : ℕ in late, Rk (((U n m true).row _).map ((R'.cone split c' m).step (j.3 0))) ((U n m false).row b) ≤ .ofReal (4 * δ)
  reads (i) {h a Ξ δ v} : 0 < δ → IsCentre (S.R i) S.corner v o T q K S.x g h a Ξ δ → ∀ᶠ m : ℕ in late,
    Reads (S.D.stage S.moves.1 (Op (c.Λ m).L)ᵐᵒᵖ m) S.T (kind X.self z (S.D.n m • W)) (lengthOf (g + (S.D.w m + 1) • Φ) t ε ·) (fun n => (groundMap Y H).res (U n m i).quot)
      ((groundMap Y H).res (((S.R i).twist S.cv).module split c m)) (h + (S.D.w m + 1) • Φ) ((S.D.w m + 1) • Φ) a Ξ K (2 * (d + 1)) (C * δ)
  size (n m i) (a : Deg H) : Cvx a.1 → RamanujanBound.elen ((U n m i).quot.obj a) ≤ .ofReal (S.volume i a)

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_lifted : ∀ᶠ K : ℕ in atTop, ∃ (o T q N : ℕ) (C : ℝ), (AreSizes d K o T q N ∧ K ≤ N) ∧
    ∀ {B : Ground} {P ρ I : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Countable I] {X : Summit.Model P d} {Y : X.Over}
    {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {z W Φ g : Deg H} {R' : Inner Y H A} {split} {deg : ρ → Deg H}
    {F : R'.Folding deg} {p : R'.Poles split} (S : Setting p z W Φ g N) {t ε} (_ : CanLift S.D.fits t ε) {𝒰 : Ultrafilter I} {π}
    (e : 𝒰.map π = tripleUltrafilter) (_ : B.SplitsAt 𝒰) {V : Tuple A} (_ : V.ops = F.ops p) (c : B.Cell 𝒰),
    ∃ (c' : B.Cell 𝒰) (Z : CountableRowsSections _ _ → Bool → _), c.Embeds c' ∧ (∀ n i, V.IsLift c' e (Z n i)) ∧ Nonempty (S.Lifted F t ε o T q K C (c.along π e) (c'.along π e) Z) := by
  refine (eventually_reads d).mono fun K ⟨o, T, q, N, C, sizes, reads⟩ => ⟨o, T, q, N, C, sizes, ?_⟩
  intro B P ρ I _ _ _ _ X Y H A _ _ z W Φ g R' split deg F p S t ε can 𝒰 π e big V ops c
  choose poles same using S.poles
  have row (m s) : (S.D.fits m).row s = steps d s • g + (steps d s * (S.D.w m + 1)) • Φ := .trans (by cases s <;> rfl) (show steps d s • (g + (S.D.w m + 1) • Φ) = _ by module)
  obtain ⟨c', embeds, each⟩ := exists_pair F p (fun m => scaled S.x S.y (S.D.w m + 1)) can e big S.roomy S.halves (fun m => scaled_mem (S.pole true).choose_spec.2 S.sec (S.D.fits m))
    (R := fun i => (S.R i).twist S.cv) S.site S.q S.eq S.full.1 (S.pole · |>.imp fun _ => And.left) poles same (Set.countable_range deg) (Set.forall_mem_range.2 F.isConvex) 0 (mul_zero _) (.of_fixed fun _ => smul_zero _) c S.D.n'
  choose Z lift le U _ _ _ _ _ image less dies using fun n : CountableRowsSections (Deg H) (X.self.all.Alg H) => each n.2.1 n.2.2
  refine ⟨c', Z, embeds, fun n i => by rw [Tuple.IsLift, ops]; exact lift n i, U, fun n m i => (image n m i).some.ext, fun n => ⟨le n, less n⟩,
    fun n i b σ δ j pos k => ?_, fun i _ _ _ _ _ pos k =>
    (reads S.D S.moves.1 S.moves.2 can S.cv (F := F) (p' := p) (c.along π e) (c'.along π e) (S.pole i).choose_spec.2 (S.full.2 i) S.sec (S.weak i _) pos k).mono fun m k => k (image · m i |>.some), fun n m i a cv => ?_⟩; swap
  · refine ((image n m i).some.size a cv).trans_eq (congrArg _ (sum_congr rfl fun s _ => ?_))
    have lo : Cvx (steps d s • g + a).1 := (Products.Rough.convex_nsmul S.D.nef _).add cv
    have pole := pole_nsmul (S.pole i).choose_spec.2 (steps d s * (S.D.w m + 1))
    rw [Fits.row_eq, smul_add, smul_smul, add_right_comm]
    refine (Weak.Action.rk_map ((S.R i).twist S.cv).hide _).symm.trans ?_
    exact (ENNReal.toReal_ofReal (QuaternionForms.Mx.rk_nonneg _)).symm.trans ((congrArg ENNReal.toReal ((length_cone_module (((S.R i).twist S.cv).cone split (c.along π e) m) (Inner.Poles.joins pole lo).2).symm.trans
      (RamanujanBound.objectLength_congr (LinearEquiv.ofBijective _ (Inner.Poles.bijective (c.along π e) m pole _)).toModuleIso).symm)).trans (((S.R i).twist S.cv).dim_module split _ m lo))
  have cv (s) : Cvx (steps d s • g).1 := nsmul_mem (S := (convex P).Convex) S.D.nef _
  filter_upwards [eventually_all.2 fun s => (k s).eventually split ⟨(cv s).add j.1, (cv s).add j.2, by rw [add_sub_add_left_eq_sub]; exact j.3⟩ (lt_two_mul_self pos) (S.pole false).choose (S.pole true).choose
    (c.along π e)] with m k
  have key (a : Deg H) : (∃ s, (S.D.fits m).row s = a) → ∃ C : Matrix (Fin (((S.R false).twist S.cv).n (a + b))) (Fin (((S.R true).twist S.cv).n (a + deg i))) (Op ((c.along π e).Λ m).L),
      Mx.rk (((S.R false).twist S.cv).on (c.along π e) m (a + deg i) (a + b) (fun _ => σ) - C * (c.along π e).mat m (S.π.app (a + deg i))) ≤ 2 * δ := by
    rintro ⟨s, rfl⟩
    have pole (i) := pole_nsmul (S.pole i).choose_spec.2 (steps d s * (S.D.w m + 1))
    exact k s (pole false) (pole true) (by rw [row, add_right_comm]) (by rw [row, add_right_comm])
  choose! M small using key
  exact (dies n m _ ⟨i, rfl⟩ j M).trans (ENNReal.ofReal_le_ofReal ((rk_blocks ..).trans ((add_le_add (small _ ⟨false, rfl⟩) (small _ ⟨true, rfl⟩)).trans_eq (by ring))))

variable (d) in
def liftLengthError (ε η e : ℝ) : ℝ := η + (∑ n, |((Far.Lift.numbers d).z n).re| * η + |ε| * e) / Far.Lift.huge d

namespace Setting.Lifted

variable {S : Setting p z W Φ g N} {t : Generic.Test (X.self.all.axes H)} {ε C δ e : ℝ} {o T q : ℕ} {c c' : B.Cell tripleUltrafilter}
  {Z : CountableRowsSections (Deg H) (X.self.all.Alg H) → Bool → c'.Sub} {j : CountableRowsSections (Deg H) (X.self.all.Alg H)}
  (L : S.Lifted F t ε o T q K C c c' Z) {V : Tuple A}

include L

omit L in
variable (S ε) in
def _root_.FormsAsCovers.Summit.Prime.Lift.Setting.length (a : Deg H) (v : ℝ) : ℝ := letI b (n : Fin (d + 1)) := (n + (Far.Lift.numbers d).o) • g + a + S.corner
  (∑ n, ((Far.Lift.numbers d).z n).re * Interior.rank (S.R false) (b n) (b n) + ε * v) / Far.Lift.huge d

set_option maxHeartbeats 800000 in
theorem eventually_len {a Ξ v u} (pos : 0 < δ) (centre : IsCentre (S.R false) S.corner u o T q K S.x g g a Ξ δ) (rows : ∀ n ≤ d + (Far.Lift.numbers d).o, n ≤ K ∧ n • g ∈ Ξ)
    (worth : ∀ᶠ m : ℕ in late, RoundingTestNear (kind X.self z (S.D.n' m • W)) (g + (S.D.w m + 1) • Φ) (((groundMap Y H).res (((S.R false).twist S.cv).module split c m)).twist a) (t ·) (C * δ) v e) :
    ∀ᶠ j in atTop, ∀ᶠ m : ℕ in late, |2 * (d + 1) * (RamanujanBound.elen ((L.U j m false).quot.obj a)).toReal - S.length ε a v| ≤ liftLengthError d ε (C * δ) e := by
  apply CountableRowsSections.swap
  filter_upwards [L.reads false pos centre, worth] with m reads worth
  obtain ⟨E, x, y, chi⟩ := reads.len worth
  obtain ⟨_, poles⟩ := S.poles false
  refine x.mono fun _ x => (abs_sub_le _ _ _).trans (add_le_add x ?_)
  rw [lengthOf, length, ← sub_div, abs_div, abs_of_pos Far.Lift.huge_pos, add_sub_add_comm, ← mul_sub, Far.Lift.charge, Complex.re_sum, ← sum_sub_distrib]
  have := Far.Lift.huge_pos (r := d)
  grw [abs_add_le, abs_mul, y, abs_sum_le_sum_abs]
  gcongr with n
  obtain ⟨u, v⟩ := rows (n + (Far.Lift.numbers d).o) (by omega)
  replace chi := chi _ u (by simpa using v)
  simp only [← add_smul, Complex.re_mul_ofReal, ← mul_sub, abs_mul]
  generalize n + (Far.Lift.numbers d).o = k at chi v ⊢
  gcongr
  refine .trans (le_of_eq (congrArg (|_ - ·|) ((((S.R false).twist S.cv).dim_module split c m ?_).symm.trans (congrArg ENNReal.toReal ?_)))) chi
  · exact centre.rows _ v
  exact (RamanujanBound.objectLength_congr (LinearEquiv.ofBijective _ (Inner.Poles.bijective c m (pole_nsmul (S.pole false).choose_spec.2 (k * (S.D.w m + 1))) (k • g + a))).toModuleIso).trans
    (congrArg (fun a => RamanujanBound.elen ((((S.R false).twist S.cv).module split c m).obj a)) (show _ = k • (g + (S.D.w m + 1) • Φ) + a by module))

set_option maxHeartbeats 800000 in
theorem abs_tilt (O : Frame V) {s : Bool → Finset ρ} {a : Bool → Deg H} {v : Bool → ℝ} (cut : ∀ b, IsCut F (s b) (O.row b) ∧ ∀ i ∈ s b, deg i = a b)
    (len : ∀ b, ∀ᶠ m : ℕ in late, |2 * (d + 1) * (RamanujanBound.elen ((L.U j m false).quot.obj (a b))).toReal - v b| ≤ e) :
    letI r (b) := #(s b) * (Interior.rank R' (a b) (a b) - v b / (2 * (d + 1)))
    |O.tilt c' (limit (Z j false)) - (r true - O.l * r false)| ≤ (#(s true) + 4 * #(s false)) * (e / (2 * (d + 1))) := by
  have key (b) : |GaussianFoundations.rk (FormsAsCovers.Tuples.img (c'.lim A (O.row b)) (limit (Z j false))) - #(s b) * (Interior.rank R' (a b) (a b) - v b / (2 * (d + 1)))| ≤ #(s b) * (e / (2 * (d + 1))) := by
    have lim := Maass.tendsto_rk_ultralimit late fun m => FormsAsCovers.Tuples.img (c'.loc m (A.ι (O.row b))) (Z j false m)
    rw [← FormsAsCovers.Labels.img_ultralimitOperator] at lim
    refine le_of_tendsto (lim.sub_const _).abs ?_
    filter_upwards [len b] with m len
    rw [(L.ext j m false).rk_cut (cut b).1, sum_congr rfl fun i n => congrArg (fun a => Interior.rank R' a a - (RamanujanBound.elen ((L.U j m false).quot.obj a)).toReal) ((cut b).2 i n), sum_const,
      nsmul_eq_mul, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_left, abs_sub_comm, sub_div' (by positivity), abs_div, abs_of_pos (a := 2 * (d + 1 : ℝ)) (by positivity), mul_comm _ (2 * (d + 1 : ℝ))]
    gcongr
  have second := (abs_mul O.l _).trans_le (mul_le_mul ((abs_of_nonneg O.l_mem.1).trans_le O.l_mem.2) (key false) (abs_nonneg _) zero_le_four)
  rw [Frame.tilt, abs_le]
  exact ⟨by linarith only [(abs_le.1 (key true)).1, (abs_le.1 second).2], by linarith only [(abs_le.1 (key true)).2, (abs_le.1 second).1]⟩

theorem test_le {C} (τ : V.Test C) (k : ∀ i, V.IsTrue c' (Z j i)) (top : V.IsTrue c' ⊤) : τ.t c' ⊥ (Z j false) ≤ τ.t c' ⊥ ⊤ - τ.t c' (Z j false) (Z j true) - τ.t c' (Z j true) ⊤ := by
  linarith only [τ.add .bot (k false) (k true) bot_le (L.le j).1, τ.add .bot (k true) top bot_le le_top]

end Setting.Lifted

theorem lift_of_signs {V : Tuple A} {C} (O : Frame V) (τ : V.Test C) {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = tripleUltrafilter) (c : B.Cell 𝒰) {ε φ a b β : ℝ} (le : b + ε * β ≤ a)
    (k : ∀ s ∈ [1, (-1 : ℝ)], ∃ (c' : B.Cell 𝒰) (P : _), c.Embeds c' ∧ V.IsLift c' h P ∧ O.tilt (c'.along π h) (limit P) + ε * τ.t (c'.along π h) ⊥ P ≤ b - (a + s * ε * φ)) :
    ∃ (c' : B.Cell 𝒰) (P : _), c.Embeds c' ∧ V.IsLift c' h P ∧ O.tilt (c'.along π h) (limit P) + ε * (τ.t (c'.along π h) ⊥ P + β + |φ|) ≤ 0 := by
  obtain ⟨s, m, e⟩ : ∃ s ∈ [1, (-1 : ℝ)], |φ| = s * φ := by simpa using abs_choice φ
  obtain ⟨c', P, x, y, l⟩ := k s m
  exact ⟨c', P, x, y, by rw [e]; linarith only [l, le]⟩

end FormsAsCovers.Summit.Prime.Lift
