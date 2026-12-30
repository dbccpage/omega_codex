import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.ModuloTorsion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Compare (hit table Mimics IsGuided)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Summit.Model.Over (mem_step)

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) {b u : Deg H}

section

variable {K : Type} [OpField K] {V V' : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem rk_mod (X Y : Generic.Part V) (a) : Rk (⊤ : Submodule Kᵐᵒᵖ ((Y.mod X).obj a)) ⊥ = Rk (Y.row a) (X.row a) :=
  (Rk.top_bot_subtype _).trans ((Rk.map_left ..).trans (congrArg (Rk _) (Submodule.ker_mkQ _)))

theorem rk_table (s) : Rk (table a b V fun _ _ : Unit => s).range ⊥ = Rk (hit V a b s).range ⊥ :=
  (Robustness.Link.gauge_le Rk (.proj ()) (by rintro _ ⟨v, rfl⟩; exact ⟨⟨v (), by simp [Robustness.Compare.table_apply]⟩, fun z => funext fun _ => z⟩)).antisymm
    (Robustness.Link.gauge_le Rk (.pi fun _ => .id) (by rintro _ ⟨v, rfl⟩; exact ⟨⟨fun _ => v, funext fun _ => by simp [Robustness.Compare.table_apply]⟩, fun z => congrFun (show _ = _ from z) ()⟩))

theorem mimics_of_ranks (fin : Rk (⊤ : Submodule Kᵐᵒᵖ (V.obj a)) ⊥ ≠ ⊤) (size : Rk (⊤ : Submodule Kᵐᵒᵖ (V.obj a)) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ (V'.obj a)) ⊥)
    (rank : ∀ {α β : Type} [Fintype α] [Fintype β] (s : α → β → _), (∀ i j, s i j ∈ 𝕐.all.sec ↑(b - a)) → Rk (table a b V s).range ⊥ = Rk (table a b V' s).range ⊥) :
    Mimics a b 0 V V' := fun {α β} _ _ s m => by
  have sum (V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : Rk (table a b V s).range ⊥ + Rk (table a b V s).ker ⊥ = ∑ _ : α, Rk (⊤ : Submodule Kᵐᵒᵖ (V.obj a)) ⊥ := by
    rw [Rk.range_add_ker, ← Rk.pi, Submodule.pi_top, Submodule.pi_univ_bot]
  simp only [mul_zero, add_zero]
  exact ⟨(rank s m).ge, ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => fin) (le_self_add.trans (sum V).le)) (by rw [sum, rank s m, sum, size])⟩

theorem mimics_twists {y w} (k : IsInverted u V y) (p : Cvx a) (q : Cvx b) (η) (fin : Rk (⊤ : Submodule Kᵐᵒᵖ (V.obj (a + u))) ⊥ ≠ ⊤)
    (size : Rk (⊤ : Submodule Kᵐᵒᵖ (V.obj (a + u))) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ (V'.obj (a + w))) ⊥)
    (rank : ∀ (α β : Type) [Fintype α] [Fintype β] (s : α → β → _), Rk (table (a + u) (b + u) V s).range ⊥ = Rk (table (a + w) (b + w) V' s).range ⊥) : Mimics a b η V (V'.twist w) :=
  Mimics.trans (M := V.twist u) (Robustness.Compare.mimics_of_square (η := 0) (Q := V.twist u) (Robustness.Compare.twist_comm y k.2.1) (k.2.2 p rfl).le (k.2.2 q rfl).le).1
    (mimics_of_ranks (V := V.twist u) (V' := V'.twist w) (a := a) (b := b) fin size fun s _ => by rw [Robustness.Compare.table_twist, Robustness.Compare.table_twist]; exact rank _ _ s) (by simp)

theorem pow_dvd_ramDeg_down {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ 𝒯 𝓞 n η} {T : Leaf H 𝕋 χ} (all : T.IsTorsionReduced 𝒯 𝓞 b n η) (eq : a + u = b) (pole : u ∈ 𝓞) (ca : Cvx a)
    (inv : ∀ u ∈ 𝓞, ∃ y, IsInverted u (T.Y.mod T.X) y) : T.IsTorsionReduced 𝒯 𝓞 a n η := by
  subst eq
  have cv {u} (k : u ∈ 𝓞) := (inv u k).choose_spec.1
  have more {b} (k : Cvx (n • a - b)) : Cvx (n • (a + u) - b) := (k.add (cv (nsmul_mem pole n))).congr
  refine ⟨fun _ _ _ a b c e => all.calm a (more b) c (more e), fun a b => all.fill a (more b), all.poles, fun o k j l => ?_⟩
  obtain ⟨w, lift⟩ := inv _ (nsmul_mem pole j)
  refine (Rk.triangle ..).trans (add_le_of_le_of_nonpos (le_trans ?_ (all.few o k j l)) ((rk_common (b := j • (a + u) + o) T.Y T.X fun _ : Unit => w.1).trans_eq ?_))
  · exact Robustness.Link.gauge_le Rk (hit T.V _ (j • (a + u) + o) w) fun v i => ⟨(T.torsion 𝒯).keeps (Tests.Filtration.of_mem ..) i, fun z => ⟨i.1, (Submodule.mem_iInf _).2 fun _ => z⟩⟩
  rw [iInf_const]; exact (add_eq_zero.1 (lift.2.2 (Cvx.add (Products.Rough.convex_nsmul ca j) (cv k)) (by module))).1

end

variable (S) in
abbrev termFromRow (t : ℕ) : F.Term p R f Θ 0 := { S with o := t • Θ.𝔹.h + S.o, cv := Limit.Divisors.add_mem (nef Θ t) S.cv, rows := by simp }

variable (S X Y m) in
noncomputable abbrev part := (S.sub O Y m).mod (S.sub O X m)

variable (S X Y m) in
theorem rank_part {α β : Type} [Fintype α] [Fintype β] (s : α → β → 𝕐.Ring) (q : Cvx a) (r : Cvx b) {a' b'} (e : a + S.o = a') (k : b + S.o = b') :
    Rk (table a b (S.part m X Y O) s).range ⊥ = Rk (table a' b' ((F.parts p Y m).mod (F.parts p X m)) s).range ⊥ := by
  subst e k
  have deg i j := Tests.Filtration.of_mem (F := 𝕐.all) (b - a) (s i j)
  simp only [table, hit, add_sub_add_right_eq_sub]
  exact (((S.onto O m).same (X := S.lower O X m) (Y := S.lower O Y m)).rank (a := fun _ => a) (b := fun _ => b) (fun _ => q) (fun _ => r) deg).trans
    (((S.copies O m).same.rank (a := fun _ => a) (b := fun _ => b) (fun _ => q) (fun _ => r) deg).trans (rank_shift (a := fun _ => a) (b := fun _ => b) S.cv (fun _ => q) (fun _ => r) deg))

variable (S X Y m) in
theorem size_part (q : Cvx a) {a'} (e : a + S.o = a') : letI r := Rk (⊤ : Submodule (O.𝕋 m).base.Cᵐᵒᵖ ((S.part m X Y O).obj a)) ⊥
    r = Rk ((F.parts p Y m).row a') ((F.parts p X m).row a') ∧ r ≠ ⊤ := by
  subst e
  have := (rk_mod (S.sub O X m) (S.sub O Y m) a).trans (S.Rk_sub O X Y m q)
  exact ⟨this, this.trans_ne ((Q.cone h c m).ne_top (a := a + S.o) (q.add S.cv) _ _)⟩

variable (S X Y m) in
set_option maxHeartbeats 600000 in
theorem isInverted {y} (k : p.Mem u y) : IsInverted u (S.part m X Y O) y := ⟨p.isConvex k, p.sec k, by
  rintro a _ q rfl
  have r := q.add (p.isConvex k)
  have bij := Poles.bijective (c := c) (m := m) k (a + S.o)
  have pre (Z : c.Sub) : ((F.parts p Z m).row (a + S.o + u)).comap ((Q.cone h c m).step (mem_step (p.sec k) _)) = (F.parts p Z m).row (a + S.o) :=
    Submodule.ext fun v => step_iff (F := F) (e := proj Z m) (a := a + S.o) (v := v) k (q.add S.cv)
  obtain ⟨⟨first, fin⟩, second, -⟩ := And.intro (S.size_part m X Y O q rfl) (S.size_part m X Y O r (add_right_comm ..))
  rw [← Submodule.map_comap_eq_of_surjective bij.2 ((F.parts p Y m).row _), Rk.map_left, pre, pre, ← first] at second
  have rank := S.rank_part m X Y O (fun _ _ : Unit => y.1) q r rfl (add_right_comm ..)
  rw [rk_table, rk_table] at rank
  replace rank : Rk (hit (S.part m X Y O) a (a + u) y).range ⊥ = _ := rank.trans <| .trans (by
    rw [hit, Generic.Part.act_mod (Tests.Filtration.of_mem ..), ← Transport.Seeds.erank_eq_Rk, Generic.Part.erank_step, Transport.Frame.gauge_eq, Rk.map_left, ← pre X]
    exact congrArg (Rk _ <| Submodule.comap · _) (LinearMap.ext fun v => congr($((Q.cone h c m).act_eq (Tests.Filtration.of_mem (a + S.o + u - (a + S.o)) y.1)) v).trans
      (by simp only [Tests.Filtration.value_of (mem_step (p.sec k) (a + S.o))]; rfl))) first.symm
  exact add_eq_zero.2 ⟨(ENNReal.add_right_inj fin).1 (by rw [add_zero]; nth_rw 1 [← rank]; exact Rk.range_add_ker _),
    (ENNReal.add_left_inj fin).1 (by rw [zero_add]; nth_rw 1 [← rank]; exact (Rk.add_of_le le_top bot_le).trans second)⟩⟩

variable (p) in
def _root_.FormsAsCovers.Summit.Prime.Inner.Poles.degrees : AddSubmonoid (Deg H) := ⟨⟨{u | ∃ y, p.Mem u y}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, p.mul a b⟩⟩, 1, p.one⟩

set_option maxHeartbeats 2400000 in
variable (d) in
theorem exists_isTorsionReduced (n : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ L C : ℕ, 1 ≤ t ∧ t + n ≤ L ∧
    ∀ {B : Ground} {P ν : Type} [Limit.Divisors P] {N W K : ℕ} [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν]
    [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h}
    {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c X Y η} (S : F.Term p R f Θ W) (O : CellChoice f c),
    (S.weak O).FiniteModuleReading K → L ≤ K ∧ L ≤ W ∧ N ≤ W → S.tuple.IsTrue c X → S.tuple.IsTrue c Y → ∀ le : X ≤ Y, S.tuple.cellKoszulLength c X Y < η →
    ∀ᶠ m in hyperfilter ℕ, ∃ 𝒯 : Set (Deg H), (∀ b ∈ 𝒯, Cvx (b - n • Θ.𝔹.h)) ∧ ((S.termFromRow t).leaf m O le).IsTorsionReduced 𝒯 p.degrees Θ.𝔹.h n (C * .ofReal (N * η)) := by
  refine (Robustness.Compare.exists_guided d ((d + 2) * n)).mono fun t all => ?_
  obtain ⟨L, C₁, one, guided⟩ := all
  obtain ⟨M, C₂, high, pow_dvd_ramDeg⟩ := exists_pow_dvd_ramDeg d n
  refine ⟨L + t + M + n, C₂ * (C₁ * (d + 2) + 1), one, by omega, ?_⟩
  rintro B P ν _ N W K _ 𝕏 𝕐 H A _ _ 𝔸 R Q h g F p f Θ _ _ c X Y η S O ρ ⟨long, wide, far⟩ x y le lt
  have η0 : 0 < η := (ge_of_tendsto' (Tuple.tendsto_homology h x y le) fun _ => exc_nonneg ..).trans_lt lt
  obtain ⟨E, -, round⟩ := ρ.rounds (S.steady O X) (S.steady O Y) (η := (d + 2) * η) (by positivity) ((flawed (O := O) x y le lt).mono fun _ k j i => k j (Icc_subset_Icc_right far i))
  filter_upwards [round.filter_mono (congrArg _ Θ.on.filter).ge, kos_le (S := S.termFromRow t) O x y le lt] with m ⟨casts, near⟩ flaws
  obtain ⟨u, pole, eq⟩ : ∃ u ∈ p.degrees, Θ.𝔹.h + u = Θ.D.h m := ⟨_, nsmul_mem (show Θ.Φ ∈ p.degrees from ⟨_, S.poles.1⟩) ((S.weak O).w m), (S.weak O).eq m⟩
  have cv {u} (k : u ∈ p.degrees) : Cvx u := p.isConvex k.choose_spec
  have nat (j : ℕ) : Cvx (j • Θ.D.h m) := Products.Rough.convex_nsmul (Θ.D.ample m).nef j
  have inv u (k : u ∈ p.degrees) : ∃ y, IsInverted u ((S.termFromRow t).part m X Y O) y := k.imp fun _ => (S.termFromRow t).isInverted m X Y O
  have ch : Cvx Θ.𝔹.h := Weak.isConvex_of_ample Θ.ample.1
  have guide := (guided (Θ.D.ample m) (by positivity) (by omega) casts near).trans (η := .ofReal (N * η)) (W := (S.termFromRow t).part m X Y O) fun i _ j _ => by
    obtain ⟨z, k⟩ := inv _ (nsmul_mem pole t)
    have row (i : ℕ) : i • Θ.D.h m + t • u + (t • Θ.𝔹.h + S.o) = i • Θ.D.h m + t • Θ.D.h m + S.o := by rw [← eq]; module
    intro α β _ _
    refine mimics_twists (V' := S.part m X Y O) (w := t • Θ.D.h m) k (nat i) (nat j) _ ((S.termFromRow t).size_part m X Y O ((nat i).add k.1) rfl).2
      (((S.termFromRow t).size_part m X Y O ((nat i).add k.1) (row i)).1.trans (S.size_part m X Y O ((nat i).add (nat t)) rfl).1.symm) fun _ _ _ _ s => ?_
    exact ((S.termFromRow t).rank_part m X Y O s ((nat i).add k.1) ((nat j).add k.1) (row i) (row j)).trans (S.rank_part m X Y O s ((nat i).add (nat t)) ((nat j).add (nat t)) rfl rfl).symm
  obtain ⟨z, step⟩ := inv u pole
  have deg i := Tests.Filtration.value_mem (Θ.𝔹.mem i)
  have all := pow_dvd_ramDeg ((S.termFromRow t).leaf m O le) (z := fun i => 𝕐.all.value (Θ.𝔹.x i) * z) (Θ.D.ample m) guide inv (fun i => eq ▸ 𝕐.all.mul (deg i) step.2.1) fun j l => by
    obtain ⟨k, e, axes⟩ := S.rows (j + t) (mem_Icc.2 (by omega))
    have := (Robustness.Compare.socle_le (S.mem k)).2.trans (flaws k (j • Θ.𝔹.h) (nef Θ j) (by rw [axes]; exact ch) (by rw [e]; change _ + (t • Θ.𝔹.h + S.o) = _; module))
    simp only [← S.val k] at this; rw [axes] at this
    replace this := ((inv _ (nsmul_mem pole (j + 1))).choose_spec.common ⟨nef Θ j, ch⟩ deg).trans this
    rw [show j • Θ.𝔹.h + (j + 1) • u = j • Θ.D.h m + u by rw [← eq]; module, show j • Θ.D.h m + u + Θ.𝔹.h = j • Θ.D.h m + Θ.D.h m by rw [← eq]; module] at this
    refine (Robustness.Compare.rk_le_range (hit _ _ (j • Θ.D.h m + u) z) _).trans (add_le_add ((Rk.mono_left ?_).trans (this.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left η0.le (mod_cast NeZero.one_le))))) ((add_eq_zero.1 (step.2.2 (nat j) rfl)).1.trans_le bot_le))
    rintro _ ⟨v, k, rfl⟩
    exact (Submodule.mem_iInf _).2 fun i => (Robustness.Compare.sectionAction_sectionAction (mem_step step.2.1 _) (by rw [← eq]; simpa using deg i) v).trans ((Submodule.mem_iInf _).1 k i)
  rw [show (C₂ : ENNReal) * (.ofReal (N * η) + C₁ * .ofReal (N * ((d + 2) * η))) = (C₂ * (C₁ * (d + 2) + 1) : ℕ) * .ofReal (N * η) by
    rw [mul_left_comm (N : ℝ), ENNReal.ofReal_mul (p := d + 2) (by positivity)]; norm_cast; push_cast; ring] at all
  refine ⟨_, ?_, pow_dvd_ramDeg_down all eq pole ch inv⟩
  rintro _ ⟨o, k, rfl⟩; exact (((cv k).add (cv (nsmul_mem pole M))).add (ch.smul (sub_nonneg.2 (Nat.cast_le.2 high)))).congr (by beta_reduce; rw [← eq]; module)

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
