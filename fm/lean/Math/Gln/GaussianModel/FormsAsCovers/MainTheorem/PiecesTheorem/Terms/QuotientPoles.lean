import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.PoleSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LocalMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DeepBoxModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

theorem first_losses {K ι : Type} [OpField K] [Fintype ι] [DecidableEq ι] {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Kᵐᵒᵖ (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module Kᵐᵒᵖ (B i)]
    (f : ∀ i, A i →ₗ[Kᵐᵒᵖ] B i) {D : Module.End Kᵐᵒᵖ (∀ i, A i)} {E : Module.End Kᵐᵒᵖ (∀ i, B i)} (x : D.ker = D.range) (y : E.ker = E.range)
    (comm : ∀ v, E (LinearMap.piMap f v) = LinearMap.piMap f (D v)) {o} (p : ∀ v, D v o = 0) (q : ∀ v, E v o = 0) : letI k := ∑ i ∈ {o}ᶜ, Rk (f i).ker ⊥
    Rk (f o).ker ⊥ ≤ k ∧ Rk ⊤ (f o).range ≤ ∑ i ∈ {o}ᶜ, Rk ⊤ (f i).range + k := by
  have sum {A : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Kᵐᵒᵖ (A i)] (U V : ∀ i, Submodule Kᵐᵒᵖ (A i)) {Z : Submodule Kᵐᵒᵖ (∀ i, A i)} (h : ∀ v ∈ Z, v o = 0 ∧ ∀ i, v i ∈ U i) :
      Rk Z (.pi .univ V) ≤ ∑ i ∈ {o}ᶜ, Rk (U i) (V i) := by
    refine (Rk.mono_left (show Z ≤ .pi .univ fun i => if i = o then ⊥ else U i from fun v m i _ => ?_)).trans ?_
    · beta_reduce; split; exacts [by subst i; exact (h v m).1, (h v m).2 i]
    rw [Rk.pi, Fintype.sum_eq_add_sum_compl o, Rk.eq_zero (by simp), zero_add]
    exact Finset.sum_le_sum fun i m => by simp only [show i ≠ o by simpa using m, ite_false, le_rfl]
  have ker := sum (f · |>.ker) (fun _ => ⊥) (Z := ((LinearMap.piMap f).ker.comap D).map D) (by rintro _ ⟨v, m, rfl⟩; exact ⟨p v, congrFun m⟩)
  rw [Submodule.pi_univ_bot, Rk.map_left] at ker
  constructor
  · refine ((Rk.map_le (.proj (φ := A) o) ..).trans ker).trans' (Rk.mono (fun v m => ⟨Pi.single o v, ?_, Pi.single_eq_same ..⟩) ?_)
    · exact (comm _).symm.trans ((congrArg E (funext fun i => by obtain rfl | n := eq_or_ne i o; exacts [by simpa using m, by simp [n]])).trans (map_zero E))
    rintro _ ⟨_, m, rfl⟩; obtain ⟨v, rfl⟩ := x.le m; exact p v
  have coker := sum (fun _ => ⊤) (f · |>.range) (Z := .map E ⊤) (by rintro _ ⟨v, -, rfl⟩; exact ⟨q v, fun _ => trivial⟩)
  rw [Rk.map_left] at coker
  have next : Rk ((Submodule.pi .univ (f · |>.range)).comap E) (((Submodule.comap D ⊥).map (LinearMap.piMap f)).comap E) ≤ ∑ i ∈ {o}ᶜ, Rk (f i).ker ⊥ := by
    rw [← Rk.map_left]
    refine (Rk.mono_left ?_).trans ((Rk.map_le ..).trans ker)
    rintro _ ⟨v, m, rfl⟩
    choose w e using (m · trivial)
    exact ⟨w, (comm w).symm.trans ((congrArg E (funext e)).trans (y.ge ⟨v, rfl⟩)), funext e⟩
  refine ((Rk.map_le (.proj (φ := B) o) ..).trans ((Rk.triangle ..).trans (add_le_add coker next))).trans' (Rk.mono (fun v _ => ⟨Pi.single o v, trivial, Pi.single_eq_same ..⟩) ?_)
  rintro _ ⟨v, ⟨_, m, e⟩, rfl⟩
  obtain ⟨z, rfl⟩ := x.le m
  obtain ⟨w, k⟩ := y.le (LinearMap.sub_mem_ker_iff.2 ((comm z).trans e))
  exact ⟨z o, sub_eq_zero.1 ((congrFun k o).symm.trans (q w))⟩

variable {P F Ω ρ : Type} [Divisors P] [OpField F] [OpField Ω] [Fintype ρ] [DecidableEq ρ] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M M₀ : Y.Mod H} {a o u : Deg H}

theorem loss_first (h : IsPlain M) (reg : IsRegular M) (p : Cv a.1) (q : Cv u.1) (c : Cv o.1) (s) :
    loss M a (a + u) s ≤ 2 * ∑ U ∈ ({∅}ᶜ : Finset (Finset (Fin (d + 1)))), loss M (a + U.card • o) (a + u + U.card • o) s := by
  have := h.space
  obtain ⟨z, div⟩ := Products.Lat.exists_divides (Y := Y) c
  have zero (a : Finset (Fin (d + 1)) → Deg H) (b) (v : ∀ U, M.obj (a U)) : ∑ U, (M.act (a U) b (RamanujanBound.Koszul.coef (Y.all.cen o <| z ·) ∅ U).1).hom (v U) = 0 := by simp [RamanujanBound.Koszul.coef]
  obtain ⟨x, y⟩ := first_losses (o := ∅) (fun U : Finset (Fin (d + 1)) => (Over.mul M (a + U.card • o) (a + u + U.card • o) s).hom) (div.exact (δ := d • o) reg p c).linearMap_ker_eq
    (div.exact (δ := d • o) (a := a + u) reg (p.add q) c).linearMap_ker_eq (fun v => funext fun U => by
      refine (LinearMap.sum_apply ..).trans (.trans (Finset.sum_congr rfl fun V _ => ?_) ((congrArg (Over.mul M (a + U.card • o) (a + u + U.card • o) s).hom (LinearMap.sum_apply ..)).trans (map_sum ..)).symm)
      by_cases e : U.card = V.card + 1
      · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_piMap, Pi.map_apply, Over.mul, add_sub_add_right_eq_sub]
        exact (Products.Shifted.central M o (RamanujanBound.Koszul.coef (Y.all.cen o <| z ·) U V)).comm (by rw [e]; module) (by rw [e]; module) _ _
      simp [RamanujanBound.Koszul.coef_eq_zero _ e]) (fun v => (LinearMap.sum_apply ..).trans (zero ..)) fun v => (LinearMap.sum_apply ..).trans (zero ..)
  have k := ENNReal.toReal_mono (by simp [Rk_finite]) (add_le_add x y)
  simp (disch := simp [Rk_finite]) only [ENNReal.toReal_add, ENNReal.toReal_sum] at k
  refine le_trans (b := loss M (a + 0 • o) (a + u + 0 • o) s) (by rw [zero_nsmul, add_zero, add_zero]) (k.trans ?_)
  simp only [loss, Finset.sum_add_distrib, two_mul, ← add_assoc]; exact le_add_of_nonneg_right (by positivity)

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A}

open CategoryTheory Link in
theorem _root_.FormsAsCovers.Summit.Prime.Term.Piece.exists_module_rk_inner_le {Z : Products.GradedSubmodules M} {ω h n} (V : Term.Piece N Z ω o h n) (big : X.IsBig H) (pencils : T.HasPencils)
    (high : Cv (o - T.deg 1).1) (deep : IsDeep S.toTwin N.Φ) (flat : Generic.IsPencil Y.flat (T.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat (T.deg (0, (1 : ℚ)))) :
    ∃ (E : Y.Sheaf H) (L : Flat fun _ => E.M) (ν : Deg H → ℕ) (R : ∀ a : Deg H, Cv a.1 → N.Row L (a + o) (ν a)) (π : (Sites.inner R).Map V.inner), E.M = V.bed ∧ Sites.IsBaseLattice R ∧
      (∃ f : E.M ⟶ V.Q, (∀ a, Function.Surjective (f.app a)) ∧ ∀ (a : Deg H) (k : Cv a.1), ∃ Z, NearSectionPair.IsMatrix f (R a k).1.1 (V.R a k).1.1 Z ∧
        (π.app a).map A.ι = ((V.R a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))).map N.Φ) ∧
      ∀ (c : B.Cell tripleUltrafilter) m {a : Deg H}, Cv a.1 → Mx.rk (V.inner.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·)) := by
  obtain ⟨-, taut, reg, onto⟩ := V.isBed
  have gen {a : Deg H} (k : Cv a.1) : T.Generates (taut.flat big) (a + o) :=
    pencils.of_taut (v := 1) big taut (isFed reg) _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add high)
  have R (a : Deg H) (k : Cv a.1) := (N.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some
  have : Products.Rough.HasLengths V.bed := (⟨taut.isOver · |>.finite⟩)
  obtain ⟨π, spec⟩ := Sites.exists_matrices big taut V.taut V.onto R V.R
  refine ⟨⟨V.bed, taut.1, reg, reg.thick (taut.isOver · |>.finite) fun _ p =>
    (eventually_mem_nhdsWithin.and ((taut.eventually _ (v := Tests.Space.polar H) H.2 p).mono fun _ => And.left)).exists⟩, _, _, R, π, rfl,
    ⟨⟨fun _ _ => IsIso.id _, fun _ => taut.steady _, taut.thick, id⟩, big, pencils,
      Ends.IsTied.isThick (N := ⊥) (k := 1) (E := {0}) taut reg (fun a b _ _ l => by specialize l 0 rfl; rw [add_zero, add_zero] at l; simpa using le_self_add.trans l) rfl (by simp)
        pencils big high (by simpa using high.add (T.isConvex (v := 1) zero_le_one)) one_pos taut (fun a => (Split.dim_top_quot_eq_row (⊥ : Products.GradedSubmodules V.bed) a).symm.trans (one_mul _).symm) R,
      high, fun k => Nat.ceil_mono ((gen k).limit_eq (R _ k).1.1).le, deep, flat⟩, ⟨V.onto, onto, fun a k => (spec a k).2 k⟩, fun c m a k => ?_⟩
  obtain ⟨Z, mat, e⟩ := (spec a k).2 k
  have const {i j : ℕ} (x : Matrix (Fin i) (Fin j) (Up Y.C)) : N.Local (x.map (emb _ (Up F))) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc := ((const (V.R a k).U).mul (mat.isLocal taut V.taut)).mul (const (R a k).V)
  have back : (V.R a k).V.map (emb _ (Up F)) * ((V.R a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))) * (R a k).U.map (emb _ (Up F)) = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, (V.R a k).inv, Matrix.mul_assoc, ← Matrix.map_mul, (R a k).inv]; erw [mat.one_mul taut V.taut, mat.one]
  refine (Sites.size_eq c m V.R k).trans_le ((deep.onto mat taut V.taut onto c m).trans ?_)
  rw [← back, on_mul c m ((const _).mul loc) (const _), on_mul c m (const _) loc]
  exact (Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) e).ge)

variable {φ : F →ₒ Ω} {Z : Products.GradedSubmodules M} {deg : ρ → Deg H}
  (σ : Scaled (Y := Y) (Products.GradedSubmodules.quot Z) N o deg) (Γ : Standard S φ T.reserved) (clears : T.Clears) (big : X.IsBig H) (taut : IsTaut M) (reg : IsRegular M) {k E} (tied : Ends.IsTied Z k E)
  (zero : 0 ∈ E) (fin : E.Finite) (cv : Grand.Limit.IsConvex o.1 ∧ ∃ j : ℕ, ∀ e ∈ E, Grand.Limit.IsConvex (j • T.deg 1 + (o + e)).1) {L : Flat fun _ => M₀} {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))
  (bed : IsMultiple σ.w M M₀ ∧ IsTaut M₀) {y : Subring.center Y.Ring} (pole : ((Sites.inner R).allPoles N.splits).Mem u y)
include Γ clears big taut reg tied zero fin cv bed pole

set_option maxHeartbeats 800000 in
theorem Scaled.length_pole (c : Cv a.1) (room : ∀ e ∈ E, Cv (a + (o + e)).1) : Mx.rk (σ.R a c).P = Mx.rk (σ.R (a + u) (c.add pole.1)).P := by
  have := taut.space
  have null {a : Deg H} (c : Cv a.1) : Tendsto (fun n : ℕ => σ.w * loss M (a + o + T.deg (n, n)) (a + u + o + T.deg (n, n)) y / n ^ 2) atTop (𝓝 0) := by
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
  refine eq_of_abs_sub_nonpos (le_of_tendsto_of_tendsto' (((σ.R a c).generates.tendsto_dim (σ.R a c).1.1).sub
    ((σ.R (a + u) (c.add pole.1)).generates.tendsto_dim (σ.R (a + u) (c.add pole.1)).1.1)).abs t fun n => ?_)
  simp only [σ.multiple.dim, ← sub_div, ← Finset.sum_div, ← mul_div_assoc, ← mul_sub, ← Finset.mul_sum _ _ σ.w, mul_left_comm _ σ.w, abs_div, abs_mul, abs_sq, abs_of_pos σ.pos]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((Ends.abs_dim_le (s := y) (length_quot_ne_top Z)).trans (tied.loss_le taut zero fun e m => ?_)) σ.pos.le) (sq_nonneg _)
  rw [show a + u + o + T.deg (n, n) + e = a + (o + e) + T.deg (n, n) + u by abel, show a + o + T.deg (n, n) + e = a + (o + e) + T.deg (n, n) by abel]
  refine (loss_first (a := a + (o + e) + T.deg (n, n)) taut.1 reg ((room e m).add (T.isConvex (and_self_iff.2 n.cast_nonneg))) pole.1 co y).trans
    ?_
  rw [← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 m)]
  refine le_add_of_le_of_nonneg (le_of_eq (congrArg _ (Finset.sum_congr rfl fun U k => ?_))) (by unfold loss; positivity)
  obtain ⟨j, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (n := U.card) (by simpa using k)
  rw [eq, Nat.add_sub_cancel]; exact congrArg₂ (loss M · · y) (by module) (by module)

theorem Scaled.isPole (c : B.Cell tripleUltrafilter) (π : (Sites.inner R).Map (Sites.inner σ.R))
    (full : ∀ (c : B.Cell tripleUltrafilter) m {a : Deg H}, Cv a.1 → Mx.rk ((Sites.inner σ.R).on c m a a 1) ≤ Mx.rk (c.mat m (π.app a))) : ((Sites.inner σ.R).allPoles N.splits).Mem u y := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  refine ⟨pole.1, pole.2.1, fun {a} p => ?_⟩
  have j := Inner.Poles.joins pole p
  have same : Mx.rk (σ.R a p).P = Mx.rk (σ.R (a + u) j.2).P := cv.2.elim fun i room => by
    have q : Cv (a + i • T.deg 1).1 := p.add ((convex P).Convex.nsmul_mem (T.isConvex zero_le_one) i)
    rw [Sites.rk_base σ.R c p q i rfl, Sites.rk_base (b := a + i • T.deg 1 + u) σ.R c j.2 (q.add pole.1) i (add_right_comm ..)]
    exact σ.length_pole Γ clears big taut reg tied zero fin cv R bed pole q fun e m => by rw [add_assoc]; exact p.add (room e m)
  refine Sites.exists_local_of_box c σ.R V j (by rw [Sites.rk_one σ.R p, Sites.rk_one σ.R j.2, same]) fun m => ?_
  obtain ⟨W, mem, -, e⟩ := Inner.Poles.inv _ pole p
  have mul {k l n : ℕ} {x : Matrix (Fin k) (Fin l) (Op A.L)} {y : Matrix (Fin l) (Fin n) (Op A.L)} (p : ∀ i j, B.IsLocal (A.ι (x i j))) (q : ∀ i j, B.IsLocal (A.ι (y i j))) :=
    Ground.SplitsAt.mat_mul (h := N.splits) (c := V.cell) (m := m) p q
  have loc (i k) := (π.isLocal i k j.2).1
  replace mem (i j) := ((Sites.inner R).mem_ring.1 (mem i j)).1
  refine exists_retraction ((mul ((Sites.inner σ.R).isLocal j) ((Sites.inner σ.R).isLocal (.one p))).symm.trans (by rw [(Sites.inner σ.R).mul (.one p) j, mul_one])) ?_
  rw [Sites.on_one σ.R _ m p, same, ← Sites.on_one σ.R V.cell m j.2]
  refine (full _ m j.2).trans ?_
  rw [← π.one j.2, mul loc ((Sites.inner R).isLocal (.one j.2)), ← e, mul ((Sites.inner R).isLocal j) mem, ← Matrix.mul_assoc, ← mul loc ((Sites.inner R).isLocal j), π.comm j,
    mul ((Sites.inner σ.R).isLocal j) fun i k => (π.isLocal i k p).1]
  exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_left ..)

omit Γ clears big taut reg tied zero fin cv bed pole in
theorem Scaled.isOpen (k : ((Sites.inner σ.R).allPoles N.splits).Mem u 1) (pos : 0 ≤ u.1) : Sites.IsOpen u σ.R := ⟨k.1, pos, fun c m a p => by
  obtain ⟨W, mem, x, y⟩ := Inner.Poles.inv _ k p
  replace mem (i j) := ((Sites.inner σ.R).mem_ring.1 (mem i j)).1
  have loc := (Sites.inner σ.R).isLocal (Inner.Poles.joins k p)
  replace x := (Ground.SplitsAt.mat_mul (h := N.splits) (c := c) (m := m) mem loc).symm.trans (congrArg _ x)
  replace y := (Ground.SplitsAt.mat_mul (h := N.splits) (c := c) (m := m) loc mem).symm.trans (congrArg _ y)
  exact ⟨(congrArg Mx.rk x).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk y).ge.trans (Mx.rk_mul_le_left ..)⟩⟩

omit Γ clears big taut reg tied zero fin cv bed pole in
def Scaled.poles : (Sites.inner σ.R).Poles N.splits where
  Mem u y := ((Sites.inner σ.R).allPoles N.splits).Mem u y ∧ IsUnit y.1 ∧ ∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)
  one := ⟨Inner.Poles.one _, isUnit_one, 0, .of_nonneg (by simp [Prod.mk_zero_zero])⟩
  mul {u v _ _} := fun ⟨a, b, m, c⟩ ⟨x, y, n, z⟩ => ⟨Inner.Poles.mul _ a x, y.mul b, m + n, by
    rw [Nat.cast_add, ← Prod.mk_add_mk, map_add, add_sub_add_comm]; exact c.add z⟩
  isConvex x := x.1.1
  sec x := x.1.2.1
  inv x := Inner.Poles.inv _ x.1

omit Γ clears big taut reg tied zero fin cv bed pole in
theorem Scaled.base_le (c) (k : (Sites.basePoles (R := σ.R) c).Mem u y) : σ.poles.Mem u y := by
  obtain ⟨W, v, cv, le⟩ := k.2
  obtain ⟨m, l⟩ := (tendsto_square.eventually_ge_atTop v).exists
  exact ⟨⟨Inner.Poles.isConvex _ k, Inner.Poles.sec _ k, Inner.Poles.inv _ k⟩, by rw [k.1.2]; exact isUnit_one, m,
    (Effective.of_convex cv).mono (le_sub_iff_add_le.2 (le.trans (T.mono l)))⟩

end FormsAsCovers.Summit.Prime.Yoneda
