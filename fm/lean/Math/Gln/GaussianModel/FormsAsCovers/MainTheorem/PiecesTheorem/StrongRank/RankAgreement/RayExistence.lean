import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.EventualPolarisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.GenericRegularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair Link
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {M M' : Y.Mod H} {L : Flat fun _ => M} {L' : Flat fun _ => M'} {a o : Deg H} {f : M ⟶ M'}

theorem IsDeep.onto (h : IsDeep S.toTwin N.Φ) {k l} {U : T.Sited L N.order a k} {V : T.Sited L' N.order a l} {Z} (mat : IsMatrix f U.1 V.1 Z) (t₁ : IsTaut M) (t₂ : IsTaut M')
    (onto : ∀ a, Function.Surjective (f.app a)) (c : B.Cell tripleUltrafilter) (m : ℕ) : Mx.rk V.P ≤ Mx.rk (N.on c m Z) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨t, (z : 0 < t), narrow⟩ := (eventually_mem_nhdsWithin.and (h.matrix c l (half_pos p))).exists
  obtain ⟨n, pos, low⟩ := exists_rat_btwn (mul_pos z m.cast_add_one_pos)
  rw [Rat.cast_pos] at pos
  have local' := mat.isLocal t₁ t₂
  have ar : 0 < area (n, n) := by rw [area_diag (mod_cast pos.le)]; positivity
  have step {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {z : Matrix (Fin l) α (Up F)} (a : N.Local y) (b : N.Local z) (f : S.Frac (n, n) t y z) :
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m z) + ε / 2 := by
    obtain ⟨q, p, i, j, e, large⟩ := f
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a fun _ _ => N.mem_ring.2 (N.sample (i ..)).1, e, on_mul c m b fun _ _ => N.mem_ring.2 (N.sample (j ..)).1, Fintype.card_fin] at this
    linarith [Mx.rk_mul_le_left (N.on c m z) (N.on c m p), narrow m n pos (by linarith) q i (by simpa using large)]
  have const (c) : emb (Up Y.C) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  obtain ⟨⟨_, e, base, small, -⟩, _, e', -, -, first⟩ := And.intro (U.narrow pos z) (V.narrow pos z)
  obtain ⟨w, -, u, C, int, -, -, eq⟩ := V.coords.exists_frame (k := l) (T.isRow L' a) N.order e' (by simpa using Mx.rk_le_rows (mx V.G e'))
  have loc := (local_G V.1 e').mul (y := w) fun i j => let ⟨_, _, e⟩ := C i j; e ▸ const _
  replace first := step (y := V.one) (fun _ _ => const _) (local_G V.1 _) first
  obtain ⟨e₂, carry, image⟩ := mat.exists_matrix_map_image_eq t₁ t₂ fun i => (U.mem (base i)).1
  have second := step loc (local_G V.1 e₂) <| V.coords.obeys.frac (T.isRow L' a) (C · · |>.poly) e' <| by
    refine small.trans_le' (le_trans (le_of_eq ?_) (Rk.map_le (PermutationTwist.map S.γ (across L L' f _)) ..))
    rw [image, Submodule.map_top, (LinearMap.range_eq_top (f := PermutationTwist.map S.γ (across L L' f _))).2 ?_]
    refine L'.lim_surjective.forall.2 fun y => ?_
    choose x e using fun q => onto _ (y q)
    exact ⟨L.lim _ x, show across L L' f _ (L.lim _ x) = _ by rw [across_lim]; exact congrArg _ (funext e)⟩
  rw [← carry, on_mul c m local' (local_G U.1 e)] at second
  rw [← eq, on_mul c m loc fun _ _ => N.mem_ring.2 (N.isLocal (int ..)), rk_const] at first
  linarith [Mx.rk_mul_le_left (N.on c m (mx V.G e' * w)) (N.on c m u), Mx.rk_mul_le_left (N.on c m Z) (N.on c m (mx U.G e))]

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Prime.Term.Piece.exists_isBaseLattice_rk_inner_le [NeZero d] {Z : Products.GradedSubmodules M} {ω h n} (V : Term.Piece N Z ω o h n) (big : X.IsBig H) (pencils : T.HasPencils)
    (high : Cvx (o - T.deg 1).1) (deep : IsDeep S.toTwin N.Φ) (flat : Generic.IsPencil Y.flat (T.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat (T.deg (0, (1 : ℚ)))) :
    ∃ (E : Y.Sheaf H) (L : Flat fun _ => E.M) (ν : Deg H → ℕ) (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)) (π : (Sites.inner R).Map V.inner), Sites.IsBaseLattice R ∧
      ∀ (c : B.Cell tripleUltrafilter) m {a : Deg H}, Cvx a.1 → Mx.rk (V.inner.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·)) := by
  obtain ⟨-, taut, reg, onto⟩ := V.isBed
  have gen {a : Deg H} (k : Cvx a.1) : T.Generates (taut.flat big) (a + o) :=
    pencils.of_taut (v := 1) big taut (isFed reg) _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add high)
  have R (a : Deg H) (k : Cvx a.1) := (N.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some
  have : Products.Rough.HasLengths V.bed := (⟨taut.isOver · |>.finite⟩)
  obtain ⟨π, spec⟩ := Sites.exists_matrices big taut V.taut V.onto R V.R
  refine ⟨⟨V.bed, taut.1, reg, reg.thick (taut.isOver · |>.finite) fun _ p =>
    (eventually_mem_nhdsWithin.and ((taut.eventually _ (v := Tests.Space.polar H) H.2 p).mono fun _ => And.left)).exists⟩, _, _, R, π,
    ⟨⟨fun _ _ => IsIso.id _, fun _ => taut.steady _, taut.thick, id⟩, big, pencils,
      Ends.IsTied.isThick (N := ⊥) (k := 1) (E := {0}) taut reg (fun a b _ _ l => by specialize l 0 rfl; rw [add_zero, add_zero] at l; simpa using le_self_add.trans l) rfl (by simp)
        pencils big high (by simpa using high.add (T.isConvex (v := 1) zero_le_one)) one_pos taut (fun a => (Split.dim_top_quot_eq_row (⊥ : Products.GradedSubmodules V.bed) a).symm.trans (one_mul _).symm) R,
      high, fun k => Nat.ceil_mono ((gen k).limit_eq (R _ k).1.1).le, deep, flat⟩, fun c m a k => ?_⟩
  obtain ⟨Z, mat, e⟩ := (spec a k).2 k
  have const {i j : ℕ} (x : Matrix (Fin i) (Fin j) (Up Y.C)) : N.Local (x.map (emb _ (Up F))) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc := ((const (V.R a k).U).mul (mat.isLocal taut V.taut)).mul (const (R a k).V)
  have back : (V.R a k).V.map (emb _ (Up F)) * ((V.R a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))) * (R a k).U.map (emb _ (Up F)) = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, (V.R a k).inv, Matrix.mul_assoc, ← Matrix.map_mul, (R a k).inv]; erw [mat.one_mul taut V.taut, mat.one]
  refine (Sites.size_eq c m V.R k).trans_le ((deep.onto mat taut V.taut onto c m).trans ?_)
  rw [← back, on_mul c m ((const _).mul loc) (const _), on_mul c m (const _) loc]
  exact (Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) e).ge)

theorem Sites.IsSuited.isReady [NeZero d] {n} {Θ : Strong.Ray Y H n} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)} {j}
    (suit : Sites.IsSuited Θ.z Θ.W Θ.Φ R Θ.β) (c : B.Cell tripleUltrafilter) (reg : (Sites.inner R).genericCone.IsRegular) (based : (Sites.inner R).IsBased j)
    (pole : ((Sites.inner R).allPoles N.splits).Mem (Θ.Φ - Θ.z) Θ.y) :
    (Sites.inner R).IsReady N.splits j Θ := ⟨.inl ⟨suit.bed.big, suit.bed.thick, based, 1, zero_le_one, fun a k => by
  rw [one_mul, show (Sites.inner R).length a = _ from (Sites.rk_one R k).trans ((Sites.on_one R c 0 k).symm.trans (Sites.size_eq c 0 R k))]
  exact (Nat.cast_le.2 (suit.bed.few k)).trans (Nat.ceil_lt_add_one (Mx.rk_nonneg _)).le⟩, _, suit.suits reg c pole⟩

theorem exists_fill {g : Deg H} (cv : Cvx g.1) (y : Subring.center Y.Ring) : ∃ w : Subring.center Y.Ring, w.1 ∈ Y.all.sec g ∧ y * w = 0 ∧ IsUnit (y + w) := by
  classical
  obtain ⟨z, mz, uz, cz⟩ := Free.exists_scalar Y cv
  have unit (n) (ne : y.1 n ≠ 0) : IsUnit (y.1 n) := isUnit_iff_rank.2 <| by
    have l {S} : Lies S (y.1 n) := .of_fixed fun g => congrFun (Inner.central_fixed g y) n
    obtain ⟨r, e⟩ : ∃ r, y.1 n * r * y.1 n = y.1 n := let ⟨r, k, _⟩ := Mx.regular (Matrix.scalar Unit (y.1 n)); ⟨r () (), by simpa using congrFun₂ k () ()⟩
    rw [mul_assoc, show r * y.1 n = y.1 n * r from congrFun (Subring.mem_center_iff.1 y.2 fun _ => r) n, ← mul_assoc] at e
    exact (Laurent.rank_le_one _).antisymm (one_le_of_le_mul_left₀ (norm_pos_iff.2 ne) ((congrArg norm e).ge.trans ((rank_mul_le_left ..).trans (Apart.rank_mul ⟨∅, l, l⟩).le)))
  let w : Y.Ring := fun n => if y.1 n = 0 then z n else 0
  have mw : w ∈ Y.all.sec g := by
    have := Y.all.mul (Y.const_mem_sec fun n => if y.1 n = 0 then 1 else 0) mz
    rw [zero_add] at this
    refine (congrArg (· ∈ Y.all.sec g.1) (?_ : w = _)).mpr this
    funext n
    change _ = emb (UltraPower Y.K late) (UltraPower Y.F late) (if y.1 n = 0 then 1 else 0) * z n
    by_cases e : y.1 n = 0 <;> simp [w, e]
  have cw : w ∈ Subring.center _ := Subring.mem_center_iff.2 fun s => funext fun n => by by_cases e : y.1 n = 0 <;> simp [w, e]; exact (congrFun (cz s) n).symm
  obtain ⟨u, e⟩ : IsUnit (y.1 + w) := Pi.isUnit_iff.2 fun n => by by_cases e : y.1 n = 0 <;> simp [w, e, unit, uz.apply]
  refine ⟨⟨w, cw⟩, mw, Subtype.ext (funext fun n => show y.1 n * w n = 0 by by_cases e : y.1 n = 0 <;> simp [w, e]), ?_⟩
  exact .of_mul_eq_one ⟨_, Set.units_inv_mem_center (a := u) (e ▸ (Subring.center _).add_mem y.2 cw)⟩ (Subtype.ext (u.mul_inv_of_eq e))

theorem _root_.FormsAsCovers.Summit.Prime.Inner.pole_add (R : Inner Y H A) {h} {g : Deg H} {y w} (m : (R.allPoles h).Mem g y) (zero : y * w = 0) (mw : w.1 ∈ Y.all.sec g) :
    (R.allPoles h).Mem g (y + w) := ⟨m.1, add_mem m.2.1 mw, fun {a} p => by
  have j {s} (k : s ∈ Y.all.sec g) : Joins a (a + g) fun _ : ℕ × ℕ × ℕ => s := ⟨p, p.add m.1, fun _ => mem_step k _⟩
  suffices R.act a (a + g) (fun _ => w) = 0 by erw [R.add (j m.2.1) (j mw), this, add_zero]; exact m.2.2 p
  obtain ⟨W, -, e, -⟩ := m.2.2 (j mw).2
  have k : Joins (a + g) (a + g + g) fun _ : ℕ × ℕ × ℕ => y.1 := (j m.2.1).twist m.1
  rw [← one_mul fun _ : ℕ × ℕ × ℕ => w.1, ← R.mul (j mw) (.one (j mw).2), ← e, Matrix.mul_assoc, R.mul (j mw) k,
    R.null (k.mul (j mw)) ((congrArg (fun x : Subring.center Y.Ring => Y.seq fun _ => x.1) zero).trans Y.seq.map_zero), Matrix.mul_zero]⟩

theorem _root_.FormsAsCovers.Summit.Prime.Inner.exists_unit (R : Inner Y H A) {h} {g : Deg H} {y} (m : (R.allPoles h).Mem g y) : ∃ y, IsUnit y ∧ (R.allPoles h).Mem g y :=
  let ⟨_, mem, zero, unit⟩ := exists_fill m.1 y; ⟨_, unit, R.pole_add m zero mem⟩

theorem Sites.IsSuited.add [NeZero d] {z W Φ Ψ : Deg H} {β} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)}
    (s : Sites.IsSuited z W Φ R β) (k : Cvx Ψ.1 ∧ 0 ≤ Ψ.1) (poles : ∀ x ≥ (0 : ℝ), Sites.HasPole (x • Ψ) R)
    (base : ∃ r : ℕ, X.Effective ↑(r • T.deg 1 - (Φ + Ψ))) : Sites.IsSuited z W (Φ + Ψ) R β :=
  ⟨s.pos, s.bed, ⟨s.unit.1, le_add_of_le_of_nonneg s.unit.2 k.2⟩, fun c x p => by convert (s.rest c x p).add (poles x p) using 1; module,
    ⟨add_right_comm Φ W Ψ ▸ add_mem s.dom.1 k.1, add_sub_right_comm Φ Ψ W ▸ add_mem s.dom.2 k.1⟩, base, s.kills, s.nonneg⟩

theorem _root_.FormsAsCovers.Summit.Generic.IsBounded.exists_ray [NeZero d] {z W e : Deg H} {t L₀} (le : Generic.IsBounded Y z W t L₀)
    (natural : ∀ (b : ℕ) ⦃h⦄, Transport.IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (Generic.kind Y z (b • W)) h t) (𝔹 : Ends.Scalars Y e)
    (am : Transport.IsAmple (Y.all.rich H) e) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ e.1) (cz : Cvx z.1) (z0 : 0 ≤ z.1) : ∃ l > (0 : ℝ), ∀ {n Φ} {y : Subring.center Y.Ring} β, Generic.reach d ≤ n → Transport.Dom (Y.all.rich H) Φ W →
      z.1 ≤ Φ.1 → Cvx Φ.1 → IsUnit y ∧ y.1 ∈ Y.all.sec ↑(Φ - z) → ∃ Θ : Strong.Ray Y H n, (Θ.𝔹 = 𝔹.𝔸 ∧ Θ.z = z ∧ Θ.W = W ∧ Θ.Φ = Φ ∧ Θ.β = β ∧ Θ.y = y) ∧
        ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (E : (Y.all.axes H).Mod R), Θ.D.t E = l⁻¹ * t E := by
  obtain ⟨𝔸, x, rfl, mem, cen⟩ := 𝔹
  obtain ⟨K, K0, top⟩ := ((eventually_ge_atTop 0).and (am.eventually (Y.all.axes H).h)).exists
  obtain ⟨l, pos, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (|L₀| * Transport.cost d K))).exists
  refine ⟨l, pos, fun {n Φ y} β wide dom low cvx unit => ?_⟩
  obtain ⟨D, on, eq⟩ := le.exists_scale natural am dom cz top K0 pos big β wide
  exact ⟨⟨D, 𝔸, z, W, Φ, β, on, ⟨z0, low⟩, cvx, y, unit, ⟨am, eff⟩, fun k i => (‹Transport.Same (Y.all.axes H) 𝔸›.1 i).elim fun _ m =>
    Strong.pow_mem_of (𝔹 := 𝔸) ((Y.all.axes H).central i) m fun j => ⟨k, Ideal.subset_span ⟨j, rfl⟩⟩,
      fun i => ⟨x i, congr(Y.all.value ($cen i).1).trans (Tests.Filtration.value_of (mem i))⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, eq⟩

end FormsAsCovers.Summit.Prime.Yoneda
