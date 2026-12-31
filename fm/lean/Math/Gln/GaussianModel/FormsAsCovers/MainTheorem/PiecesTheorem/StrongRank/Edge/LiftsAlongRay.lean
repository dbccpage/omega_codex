import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.FirmCellProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.BoundaryMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.StrongBrackets

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations.Laurent QuaternionForms Filter Topology Finset Summit.Prime.Strong
open Generic (koszul)
open Transport.Frame (gauge_eq)
open Tests.Filtration (of_mem of_mul)
open scoped ENNReal

variable {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {first : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => first l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} (S : F.Term p R f Θ W) (O : CellChoice f c)
  {U U' : ∀ m, Generic.Part (Q.module h c m)} {a g : Deg H} {s : 𝕐.Ring}

variable (𝕏) in
structure HasTinyBoundary (h Φ : Deg H) (T : ℕ) (x : Deg H) : Prop where
  nef : Nef x ∧ 0 ≤ x.1
  poles : ∃ w, IsTiny h T w ∧ w.1 ≤ x.1 ∧ 𝕏.Negligible Φ (x - w).1

variable (Θ) in
def HasBlindSmallBoundaryRank (k n : ℕ) (x e : Deg H) (V : ℕ → Deg H) (ε : ℝ) (τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) : Prop :=
  ∃ τ', Agrees (𝕋 := O.𝕋) Θ.D.𝒰 n k Θ.D.h (fun _ => e) V 1 ε τ τ' ∧ IsSmall (𝕋 := O.𝕋) Θ.D.𝒰 n (Θ.D.h + fun _ => e) (fun m => {(V m).1, x.1}) ε τ'

structure Sees (k j rim : ℕ) (Z : Bool → c.Sub) (U : ∀ m, Bool → Generic.Part (Q.module h c m)) (v x : Deg H) (ℓ η : ℝ) : Prop where
  isTrue (i : Bool) : S.tuple.IsTrue c (Z i)
  ext (m : ℕ) (i : Bool) : Lift.Extends F p (Z i m) (U m i)
  le (m : ℕ) (a : Deg H) : Nef a → (U m false).row a ≤ (U m true).row a
  short : ∀ᶠ m in Θ.D.𝒰, ∀ i, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (j • Θ.𝔹.h + S.o) ≤ .ofReal η
  fine : ∀ᶠ m in Θ.D.𝒰, ∀ y ∈ Icc (k + (d + 2)) rim, (∀ i, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (y • v + S.o) ≤ .ofReal η) ∧
    ∀ X Y : Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((Q.module h c m).obj (y • v + S.o)), Rk X Y ≤ .ofReal ℓ
  dies : ∀ᶠ m in Θ.D.𝒰, Vanishes (U m false) (U m true) (j • Θ.𝔹.h + S.o) ((d + 1) • (j + 1) • Θ.𝔹.h + S.o) x (.ofReal η)

theorem part_top (q : Nef a) : (part S O ⊤ m).row a = ⊤ := by
  rw [row_part S O q]
  refine eq_top_iff.2 fun v _ => (Robustness.Values.gc_grow _).monotone_l (Rk.le_closure _) ?_
  erw [Weak.Cone.rowOf, Submodule.map_top, (Q.cone h c m).range_val, Robustness.Values.grow_img]
  obtain ⟨x, e⟩ := ((((R.twist S.cv).cone h c m).map (O.φ m)).range_val q).le ⟨v, rfl⟩
  exact ⟨_, (Matrix.mulVec_mulVec x ..).trans ((congrArg (Matrix.mulVec · x) ((S.onto O m).comm q q (𝕐.all.one_mem_sub a)).symm).trans ((Matrix.mulVec_mulVec ..).symm.trans (congrArg _ e)))⟩

theorem step_mem (a g : Deg H) (s : 𝕐.Ring) : 𝕐.all.of g s ∈ 𝕐.all.deg H (a + g - a) := by rw [add_sub_cancel_left]; exact of_mem ..

theorem koszul_parts (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d) (nef : Nef 𝔹.h) (cv : Nef (a - 𝔹.h)) : koszul 𝔹 ((part S O U' m).mod (part S O U m)) a = koszul 𝔹 ((U' m).mod (U m)) (a + S.o) :=
  Weak.Cone.koszul_eq (π := (· + S.o)) (fun _ _ => add_right_comm ..) ((zero_add S.o).symm ▸ S.cv) (moved S O U U' m).gap (moved S O U U' m).rank 𝔹 nef cv

theorem image_parts (x : Nef a) (y : Nef g) : Rk (((part S O U' m).row a).map ((placed (R.twist S.cv) h O m).act a (a + g) (𝕐.all.of g s)).hom) ((part S O U m).row _) =
    Rk (((U' m).row (a + S.o)).map ((Q.module h c m).act _ (a + S.o + g) (𝕐.all.of g s)).hom) ((U m).row _) :=
  (range_mod (step_mem ..)).symm.trans ((moved S O U U' m).image x (x.add y) (step_mem ..) (add_right_comm ..))

theorem eventually_onto {α} (x : Nef a) (y : Nef g) (mem : s ∈ 𝕐.all.sec g) (l : Q.length (a + g) < Mx.rk (Q.act a (a + g) fun _ => s) + α) :
    ∀ᶠ m : ℕ in hyperfilter ℕ, Rk ⊤ ((Q.module h c m).act a (a + g) (𝕐.all.of g s)).hom.range ≤ .ofReal α := by
  filter_upwards [(h.tendsto_mat c (Q.isLocal ⟨x, x.add y, fun _ => Model.Over.mem_step mem a⟩)).eventually_const_le (sub_lt_iff_lt_add.2 l)] with m l
  have : ENNReal.ofReal (Mx.rk (Q.on c m a (a + g) fun _ => s)) ≤ Rk ((Q.module h c m).act a (a + g) (𝕐.all.of g s)).hom.range ⊥ := by
    rw [← Weak.Action.rk_map Q.hide, ← Rk.map_eq ((Q.cone h c m).val_injective (x.add y)), Submodule.map_bot, ← Mx.Rk_img]
    exact Rk.mono_left (img_le (Q.cone h c m) x y mem)
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top ((add_le_add le_rfl this).trans (le_trans ?_ ENNReal.ofReal_add_le))
  rw [Rk.add_of_le le_top bot_le, len_cone _ (x.add y)]
  exact ENNReal.ofReal_le_ofReal (((Weak.Action.rk_map Q.hide _).trans (rk_one Q c h m (x.add y))).trans_le (sub_le_iff_le_add'.1 l))

theorem along_le {φ : Deg H → ℝ≥0∞} (k : ∀ a, Nef a → φ (a + Θ.Φ) ≤ φ a) (j m : ℕ) : φ (j • Θ.D.h m) ≤ φ (j • Θ.𝔹.h) := by
  rw [Θ.on.degree, smul_add, ← mul_smul]
  induction j * (N * (Θ.β * (m + 1))) with
  | zero => rw [zero_smul, add_zero]
  | succ i l => rw [succ_nsmul, ← add_assoc]; exact (k _ (Nef.add (nef Θ j) (.times Θ.cvx i))).trans l

theorem fine_step {k N₀ v} (step : Θ.𝔹.h = (k + (d + 2)) • v) (eN : N = (k + (d + 2)) * N₀) (m) : Weak.ample H v ∧ Θ.D.h m = (k + (d + 2)) • (v + (N₀ * (Θ.β * (m + 1))) • Θ.Φ) :=
  ⟨(show ((k + (d + 2) : ℕ) : ℝ)⁻¹ • Θ.𝔹.h = v by rw [step]; match_scalars; field_simp) ▸ Transport.IsAmple.smul (A := 𝕐.all.rich H) Θ.ample.1 (by positivity),
    by rw [Θ.on.degree, step, smul_add, ← mul_smul, ← mul_assoc _ N₀, ← eN]⟩

theorem IsTiny.ray {n} (k : IsTiny Θ.𝔹.h n g) (m) : IsTiny (Θ.D.h m) n g := ⟨k.1, Θ.on.degree m ▸ (k.2.add (.times Θ.cvx (N * (Θ.β * (m + 1))))).of⟩

include S in
theorem tendsto_poles : Tendsto (fun m => N * (Θ.β * (m + 1))) Θ.D.𝒰 atTop := Θ.on.filter ▸ tendsto_atTop_mono (fun m => m.le_succ.trans
  ((Nat.le_mul_of_pos_left _ S.ready.suit.choose_spec.pos).trans (Nat.le_mul_of_pos_left _ (NeZero.pos N)))) Nat.hyperfilter_le_atTop

set_option maxHeartbeats 1600000 in
theorem Sees.rim {k j rim T Z U v x ℓ η δ} (sees : Sees S k j rim Z U v x ℓ η) (spans : Spans R) (edge : HasTinyBoundary 𝕏 Θ.𝔹.h Θ.Φ 2 x) (j0 : 0 < j) (δ0 : 0 < δ) (le : (d + 1) * η ≤ δ) : ∃ g, Nef g ∧
    ∀ᶠ m in Θ.D.𝒰, IsTiny (Θ.D.h m) T g ∧
      SmallSectionAnnihilates (part S O (U · false) m) (part S O (U · true) m) (j • Θ.D.h m) g (Θ.D.h m) ((d + 1) • last d j • Θ.D.h m) x (𝕐.all.cen x 1) (.ofReal δ) := by
  obtain ⟨⟨w, tw, under, neg⟩, firm⟩ := And.intro edge.poles (isFirm O (S.ready.twist S.cv) (spans.twist S.cv))
  obtain ⟨γ, γ0, (round : Nef (Θ.𝔹.h - γ • Tests.Space.polar H))⟩ := show Transport.IsAmple (𝕐.all.rich H) Θ.𝔹.h from Θ.ample.1
  obtain ⟨θ, θ0, small, thin⟩ := (eventually_mem_nhdsWithin.and (((((continuous_const_mul (T + 2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const (u := γ) (by simpa)).and
    (firm.thin (Robustness.Values.ample_nsmul (Y := 𝕐) Θ.ample.1 j0) (ENNReal.ofReal_pos.2 δ0)))).exists
  obtain ⟨i, t, cg, mem, unit, broad⟩ := firm.exists_narrow (sub_nonneg.2 under) neg θ0
  have tiny : ∀ᶠ m in Θ.D.𝒰, IsTiny (Θ.D.h m) (T + 2) (θ • Tests.Space.polar H + i • Θ.Φ) := ((tendsto_poles S).eventually_ge_atTop ((T + 2) * i)).mono fun m late =>
    ⟨cg, Θ.on.degree m ▸ ((round.add (Nef.smul (a := Tests.Space.polar H) H.2 _ (sub_nonneg.2 small))).add (Nef.gap Θ.cvx _ _ late)).of⟩
  specialize thin i t mem unit
  generalize θ • Tests.Space.polar H + i • Θ.Φ = g at cg mem broad tiny thin
  obtain ⟨W', eW⟩ := exists_eq (a' := w + g)
  have cW : Nef W' := eW ▸ tw.1.add cg
  rw [show g - (x - w) = W' - x by rw [eW]; abel] at broad
  have lies : t ∈ 𝕐.all.sec W' := one_mul t ▸ broad.mem cW ((zero_add _).trans_le (sub_le_self _ edge.nef.2)) (𝕐.all.one le_rfl)
  refine ⟨g, cg, ?_⟩
  filter_upwards [sees.dies, thin, tiny] with m dies onto tiny
  have cm : Nef (Θ.D.h m) := (Θ.D.ample m).nef; have ch : Nef Θ.𝔹.h := (tw.gap 0).of
  have room : Nef (Θ.D.h m - W') := eW ▸ (((tw.ray m).2.add (tiny.gap 2)).smul 2⁻¹).of
  have far : j + 1 ≤ (d + 1) * (j + 1) := Nat.le_mul_of_pos_left _ d.succ_pos
  have comm (a g s) := act_central (V := placed (R.twist S.cv) h O m) (b' := a + Θ.Φ + g) Θ.form.cen Θ.form.mem (step_mem a g s) (a' := a + Θ.Φ) rfl
  refine ⟨⟨cg, tiny.gap T⟩, W', room, _, of_mem _ t, _, of_mem _ t, _, of_mem _ 1,
    (of_mul (𝕐.all.one edge.nef.2) mem rfl).symm.trans (of_mul (𝕐.all.one (by rw [eW, add_sub_add_right_eq_sub]; exact sub_nonneg.2 under)) lies (sub_add_cancel (x + g) W')),
    (along_le (φ := fun a => cokernelRank (part S O (U · false) m) a (a + g) (𝕐.all.of g t)) (fun a cv => ?_) j m).trans ((Rk.anti_right le_sup_left).trans onto.2),
    (Vanishes.denominator_nearly_annihilates (η := .ofReal η) (fun b late ρ mem broad => ?_) ⟨cm.times j, cW⟩ ((cm.gap (last d j) (j + 1) (by unfold last; omega)).add room).of lies broad).trans
      (by grw [← le, ENNReal.ofReal_mul (by positivity)]; norm_cast)⟩
  · refine le_trans (Rk.mono (fun z _ => ((((S.weak O).weak m).unit (cv.add cg) Θ.form (.inl rfl) (add_right_comm ..)).2 z).imp fun _ e => ⟨trivial, e⟩) ?_) (Rk.map_le ..)
    rw [Submodule.map_sup]
    exact sup_le_sup (by rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, (comm _ _ _ z).symm⟩) (Submodule.map_le_iff_le_comap.2 (keeps _ Θ.form.mem (add_right_comm ..)))
  refine (along_le (φ := fun a => Rk (((part S O (U · true) m).row a).map ((placed (R.twist S.cv) h O m).act a (a + b) (𝕐.all.of b ρ)).hom) ((part S O (U · false) m).row _))
    (fun a cv => ?_) j m).trans ((image_parts S O (nef Θ j) (late.add (cm.gap (last d j) j (by unfold last; omega))).of).trans_le (dies (((late.add (ch.times ((d + 1) * (j + 1)))).add
      ((Nef.times Θ.cvx (N * (Θ.β * (m + 1)))).gap (last d j) j (by unfold last; omega))).of (by rw [Θ.on.degree, last]; module)) ρ mem broad))
  refine le_trans (Rk.mono ?_ (Submodule.map_le_iff_le_comap.2 (keeps _ Θ.form.mem (add_right_comm ..)))) (Rk.map_le ..)
  rintro _ ⟨_, later, rfl⟩
  obtain ⟨z, early, rfl⟩ := (steady_part S O (along S) (sees.ext · true) m (y := Θ.form) (.inl rfl) cv).ge later
  exact ⟨_, ⟨z, early, rfl⟩, comm _ _ _ z⟩

namespace Sees
variable {S} {k j rim : ℕ} {Z : Bool → c.Sub} {U : ∀ m, Bool → Generic.Part (Q.module h c m)} {v x : Deg H} {ℓ η δ : ℝ} (sees : Sees S k j rim Z U v x ℓ η)
include sees

theorem between {𝔹 : RamanujanBound.Axes _ d} {r} (x : Nef 𝔹.h) (y : Nef (a - 𝔹.h)) (z : 0 ≤ r) (l : ∀ i, koszul 𝔹 ((⊤ : Generic.Part _).mod (U m i)) (a + S.o) ≤ .ofReal r) :
    koszul 𝔹 ((part S O (U · true) m).mod (part S O (U · false) m)) a ≤ .ofReal (r + r) :=
  have up (i : ℕ) : Nef (a + S.o + i • 𝔹.h) := ((y.add S.cv).add (x.times (i + 1))).of
  (koszul_parts S O 𝔹 x y).trans_le ((koszul_between (fun i => Weak.Cone.ne_top _ (up i)) fun i => sees.le m _ (up i)).trans ((add_le_add (l _) (l _)).trans (ENNReal.ofReal_add z z).ge))

theorem part_le (q : Nef a) : (part S O (U · false) m).row a ≤ (part S O (U · true) m).row a := by
  rw [row_part S O q, row_part S O q]; exact Submodule.comap_mono ((Robustness.Values.gc_grow _).monotone_l (Rk.closure_mono (Submodule.map_mono (sees.le m _ (q.add S.cv)))))

set_option maxHeartbeats 800000 in
theorem reads {K τ} (ρ : (S.weak O).FiniteModuleReading K) (few : K ≤ W) (η0 : 0 < η) (rank : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) K τ) :
    ∃ M : Robustness.Values.Ground (fun _ => H) O.𝕋, τ (ρ.mod (S.sub O (Z true)) (S.sub O (Z false))) = τ M ∧ ∀ᶠ m in Θ.D.𝒰,
      Generic.Casts ((part S O (U · true) m).mod (part S O (U · false) m)) ((Transport.Frame.rowModuleFunctor _ _).obj (M m)) (Θ.D.κ m) (Θ.D.h m) K (N * (η + η)) := by
  have steady (i) := steady_part S O (along S) (sees.ext · i); have ch : Nef Θ.𝔹.h := Weak.isConvex_of_ample Θ.ample.1
  obtain ⟨_, -, reads⟩ := ρ.rounds (steady false) (steady true) (add_pos η0 η0)
    (sees.short.mono fun m l j i => sees.between O (𝔹 := Θ.𝔹) (a := j • Θ.𝔹.h) ch (ch.gap j 1 (mem_Icc.1 i).1).of η0.le (l · j i))
  refine ⟨_, eq_of_meets (σ := τ) S O (isRank_scale O rank) ρ (S.steady O _) (S.steady O _) (steady false) (steady true) (.of_forall fun m j i => ?_), reads.mono fun _ => And.left⟩
  have same (b) := row_eq (U := (U · b)) S O (sees.isTrue b) (sees.ext m b) (Icc_subset_Icc_right few i)
  unfold Meets; rw [same, same]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem level {J} (step : Θ.𝔹.h = (k + (d + 2)) • v) (many : k + (d + 2) ∣ N) (far : (J + IsPole.stepCount d) * (k + (d + 2)) = rim) (η0 : 0 < η)
    (less : 2 * (((d + 2) * 2 ^ IsPole.stepCount d : ℕ) * η) ≤ δ) : ∀ᶠ m in Θ.D.𝒰, ∃ u, (∃ i : ℕ, u = v + i • Θ.Φ) ∧ Θ.D.h m = (k + (d + 2)) • u ∧ ∀ y ∈ Set.Icc (k + (d + 2)) (J * (k + (d + 2))),
      Rk ⊤ ((part S O (U · false) m).row (y • u)) ≤ .ofReal ℓ ∧ koszul (Θ.D.ample m).axes ((part S O (U · true) m).mod (part S O (U · false) m)) (y • u) ≤ .ofReal δ ∧
        koszul (Θ.D.ample m).axes (Generic.Part.mod ⊤ (part S O (U · true) m)) (y • u) ≤ .ofReal δ := sees.fine.mono fun m rows => by
  obtain ⟨N₀, eN⟩ := many
  obtain ⟨⟨am, ray⟩, u, eu⟩ := And.intro (fine_step step eN m) (exists_eq (a' := v + (N₀ * (Θ.β * (m + 1))) • Θ.Φ))
  rw [← eu] at ray
  refine ⟨u, ⟨_, eu⟩, ray, fun y l => ?_⟩
  have cv : Nef v := Weak.isConvex_of_ample am; have cu : Nef u := eu ▸ cv.add (.times Θ.cvx _); have cm : Nef (Θ.D.h m) := (Θ.D.ample m).nef
  have pole (i) := (isPole_of (U := (U · i)) (sees.ext m i) S.poles.1).some
  have row : y • v + S.o + (y * (N₀ * (Θ.β * (m + 1)))) • Θ.Φ = y • u + S.o := by rw [eu]; module
  have flaws (i) := ((pole i).nsmul _).koszul_le (𝔸 := Θ.𝔹) (η := η) ((pole i).nsmul _) ((cv.times y).add S.cv) (Weak.isConvex_of_ample Θ.ample.1) (Θ.D.ample m) (Θ.on.degree m).symm row fun t le => by
    rw [show y • v + S.o + t • Θ.𝔹.h = (y + t * (k + (d + 2))) • v + S.o by rw [step]; module]
    exact (rows _ (mem_Icc.2 ⟨l.1.trans le_self_add, by grw [l.2, le, ← add_mul, far]⟩)).1 i
  have late : Nef (y • u - Θ.D.h m) := ray ▸ cu.gap _ _ l.1; have up (i : ℕ) := (cu.times y).add (cm.times i)
  replace less := ENNReal.ofReal_le_ofReal ((two_mul _).ge.trans less)
  refine ⟨?_, (sees.between O (𝔹 := (Θ.D.ample m).axes) cm late (by positivity) flaws).trans less, ?_⟩
  · have := ((moved S O (U · false) ⊤ m).length_mod_obj_twist (cu.times y)).trans (((pole false).nsmul _).length_obj_eq_of_isPole ((cv.times y).add S.cv) row)
    rw [Generic.Part.elen_mod_obj, Generic.Part.elen_mod_obj, gauge_eq, gauge_eq, part_top S O (cu.times y)] at this
    exact this.trans_le ((rows y (mem_Icc.2 ⟨l.1, far ▸ l.2.trans (Nat.mul_le_mul_right _ le_self_add)⟩)).2 ..)
  rw [koszul_rows (𝔸 := (Θ.D.ample m).axes) (X' := part S O (U · true) m) (Y' := part S O ⊤ m) (fun i => Weak.Cone.ne_top _ (up i)) fun i _ => ⟨rfl, (part_top S O (up i)).symm⟩,
    koszul_parts S O (Θ.D.ample m).axes cm late]
  exact (flaws true).trans ((ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))).trans less)

end Sees
end FormsAsCovers.Summit.Prime.Rays.Edge
