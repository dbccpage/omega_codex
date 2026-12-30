import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SubBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.DeterminantThetaUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.OpenDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.LargerDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.DeterminantDivisors

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations.Laurent Grand.Variety Filter Topology Model Model.Over Yoneda Yoneda.Sites
open Summit.Main (Given Choices)
open Grand.Limit (Divisors majorant)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Given} {C : Choices G} {s : ℝ} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {π : P → C.T.P} {m : C.T.P → ℝ} {t u v : P → ℝ}

variable (X) in
def Below (t u : P → ℝ) : Prop := ∃ r : ℕ, X.Effective (r • t - u)

theorem Below.add : Below X t u → Below X t v → Below X t (u + v) | ⟨r, a⟩, ⟨s, b⟩ => ⟨r + s, by rw [add_nsmul, add_sub_add_comm]; exact a.add b⟩

theorem Below.mono (h : Below X t u) (pos : 0 ≤ u) (c : ℝ) (le : v ≤ c • u) : Below X t v := h.elim fun r e => ⟨r * ⌈c⌉₊, (Cancel.effective_nsmul e ⌈c⌉₊).mono <| by
  rw [nsmul_sub, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℝ _ u]; exact sub_le_sub_left (le.trans (smul_le_smul_of_nonneg_right (Nat.le_ceil c) pos)) _⟩

theorem Below.trans : Below X t u → Below X u v → Below X t v | ⟨r, a⟩, ⟨s, b⟩ => ⟨r * s, ((Cancel.effective_nsmul a s).add b).mono (by rw [nsmul_sub, mul_nsmul, sub_add_sub_cancel])⟩

theorem Cone.hasWalls (𝒞 : Cone P) {V} (band : -V ∈ 𝒞.1) {good : ∀ H : (convex P).Convex, Deg H → Prop}
    (late : ∀ A ∈ 𝒞.1, ∀ᶠ H in Fibres.polars P, ∀ ⦃Z : Deg H⦄ ⦃c : ℝ⦄, Cvx (c • A - Z.1) → good H Z) : HasWalls 𝒞 V⁺ good := fun K m c c0 => by
  have plus {V} (m : -V ∈ 𝒞.1) : -V + V⁺ ∈ 𝒞.1 := by rw [posPart_def, add_sup, neg_add_cancel, add_zero]; exact 𝒞.sup (zero_mem _) m
  have first := 𝒞.smul (c := c) (plus m); have second := 𝒞.smul (c := c) m
  have each : ∀ u ∈ ({V⁺ ⊓ c • K⁺, c • K⁺, V⁺} : Set _), ∃ A ∈ 𝒞.1, A + u ∈ 𝒞.1 := by
    rintro _ (rfl | rfl | rfl)
    exacts [⟨_, 𝒞.sup (add_mem (plus band) second) (add_mem band first), 𝒞.congr (add_mem (plus band) first) (funext fun _ => by dsimp; clear * -; grind)⟩,
      ⟨_, second, 𝒞.congr first⟩, ⟨_, band, plus band⟩]
  choose! A mem sum using each
  obtain ⟨S, eq⟩ := (Set.toFinite {V⁺ ⊓ c • K⁺, c • K⁺, V⁺}).exists_finset
  have all {T} (sub : T ⊆ S) := 𝒞.1.sum_mem fun u i => add_mem (mem u ((eq u).1 (sub i))) (sum u ((eq u).1 (sub i)))
  classical
  refine ⟨_, fun u i => ?_, fun _ m => late _ (add_mem m (all subset_rfl))⟩
  rw [← Finset.sum_erase_add _ _ ((eq u).2 i)]
  exact ⟨𝒞.nef (𝒞.congr (add_mem (all (S.erase_subset u)) (add_mem (sum u i) (sum u i)))), 𝒞.nef (𝒞.congr (add_mem (all (S.erase_subset u)) (add_mem (mem u i) (mem u i))))⟩

variable (C) in
abbrev Sinks (u : C.T.P → ℝ) : Prop := (C.T.ballBase C.target.square.full).Descends u

section
variable {u v : C.T.P → ℝ}
open Counted.Base

theorem sinks_add (a : Sinks C u) (b : Sinks C v) : Sinks C (u + v) := by
  simpa only [map_add, a.pull_eq, b.pull_eq] using isConvex_iff.1 (Divisors.add_mem a.isConvex b.isConvex)

theorem sinks_plus (a : Sinks C u) : Sinks C (u ⊔ 0) := by
  simpa only [pull_sup, a.pull_eq, map_zero] using isConvex_iff.1 (Divisors.sup_mem (v := 0) a.isConvex Grand.Limit.IsConvex.zero)

theorem IsMajor.sinks (k : IsMajor C m) (mem : u ∈ (basics (C.pr · |>.det) m).1) : Sinks C u := let ⟨t, a⟩ := mem.2.2; let ⟨r, b⟩ := k.le
  ⟨mem.2.1, C.toScene.isLimit_of_basic mem.1, |t| * r, fun p => (a p).trans ((mul_le_mul (le_abs_self t) (b p) (k.nonneg p) (abs_nonneg t)).trans (mul_assoc ..).ge)⟩

end

variable [NeZero d]

variable (X π) in
def ConcaveBand.Suits (b : ConcaveBand C s) {H : (convex P).Convex} (z W Φ : Deg H) : Prop := ∀ {F : Type} [OpField F] {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (ν a)} {𝓑},
  B.Cell tripleUltrafilter → IsBaseLattice R → (Sites.inner R).IsLean 𝓑 → (∀ i, b.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(b.wanted i ∘ π) ⊔ 0 ∈ Deg H → IsPositive N (b.wanted i ∘ π)) →
  Below X (T.deg 1) ((C.fast + C.slow) ∘ π) → ∃ᶠ β in atTop, ∀ ⦃e : Deg H⦄ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → e.1 = x • C.fast ∘ π + y • C.slow ∘ π → IsSuited z W (Φ + e) R β ∧
    ∃ w : Subring.center X.self.Ring, (IsUnit w ∧ w.1 ∈ X.self.all.sec ↑(Φ + e - z)) ∧ ((Sites.inner R).allPoles N.splits).Mem (Φ + e - z) (rooted Y w)

variable (X π) in
def ConcaveBand.HasUniformDepth (b : ConcaveBand C s) {H : (convex P).Convex} (z W Φ : Deg H) : Prop := ∀ᶠ n : ℕ in atTop, ∀ {F : Type} [OpField F] {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F]
  [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (ν a)} {𝓑},
  B.Cell tripleUltrafilter → IsBaseLattice R → (Sites.inner R).IsLean 𝓑 → (∀ i, b.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(b.wanted i ∘ π) ⊔ 0 ∈ Deg H → IsPositive N (b.wanted i ∘ π)) →
  Below X (T.deg 1) ((C.fast + C.slow) ∘ π) → ∀ β > 0, (∀ c m, N.HasPoles c m ((β * (m + 1)) • (b.u ∘ π ⊔ 0))) →
    ∀ ⦃e : Deg H⦄ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → e.1 = x • C.fast ∘ π + y • C.slow ∘ π → IsSuited z W (Φ + e) R (β * n) ∧
    ∃ w : Subring.center X.self.Ring, (IsUnit w ∧ w.1 ∈ X.self.all.sec ↑(Φ + e - z)) ∧ ((Sites.inner R).allPoles N.splits).Mem (Φ + e - z) (rooted Y w)

variable (X π) in
def ConcaveBand.Opens (b : ConcaveBand C s) {H : (convex P).Convex} (z Φ : Deg H) : Prop := ∃ u : Deg H, u.1 = (-(C.bandData.B s ∘ π))⁺ + z.1 ∧ Cvx (Φ - u).1 ∧
  ∀ {F : Type} [OpField F] {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M}
    {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (ν a)} {𝓑}, IsBaseLattice R → (Sites.inner R).IsLean 𝓑 →
    (∀ i, b.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(b.wanted i ∘ π) ⊔ 0 ∈ Deg H → IsPositive N (b.wanted i ∘ π)) → Sites.IsOpen u R

set_option maxHeartbeats 1600000 in
theorem ConcaveBand.eventually_opens (b : ConcaveBand C s) (lift : Fibres.Lifting C.total X π) (fading : Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp fun p => C.pr (π p))) (band : Cvx (-(C.bandData.B s ∘ π))) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z Φ : Deg H⦄, z.1 = C.fast ∘ π → Cvx (Φ.1 - ((-(C.bandData.B s ∘ π))⁺ + z.1)) → b.Opens X π z Φ := by
  have plus {u} (k : u ∈ Grand.Limit.units C.T.P) : Cvx (u ∘ π ⊔ 0) := .max (.of_unit (lift.unit u k)) .zero
  have cv : Cvx (-(C.bandData.B s ∘ π))⁺ := band.max .zero
  have div {D} (c : Cvx D) := Tests.Space.mem_div (Y := FormsAsCovers.Near.Copy.whole P) c
  filter_upwards [eventually_deg cv, eventually_countable_forall.2 fun j : ℕ => eventually_deg (Divisors.sup_mem cv (nsmul_mem (S := (convex P).Convex) (plus b.unit.1) j)),
    eventually_countable_forall.2 fun N => eventually_deg (plus (b.unit.2.2 N)),
    eventually_countable_forall.2 fun i => (eventually_deg (plus (b.wanted_mem i))).and (eventually_deg (plus (neg_mem (b.wanted_mem i))))] with H mZ mS mη inRing large z Φ ez part
  refine ⟨⟨_, mZ⟩ + z, rfl, part, fun {F _ Y B 𝒜 _ _ S T N E L ν o Ω 𝓑} bed lean good => ?_⟩
  replace good (i) := good i (inRing i)
  have zeros : IsPositive N (b.u ∘ π) := good (.inl true)
  have fibre (n) : Sites.IsOpen ⟨_, mη n⟩ Ω := zeros.isOpen_of (η := b.η n ∘ π) bed (fun t p => good (.inr (n, ⟨t, p⟩))) (plus (b.unit.2.2 n)) rfl
  have unit : Sites.IsOpen z Ω := (show (⟨_, mη 0⟩ : Deg H) = z from Subtype.ext (ez ▸ funext fun _ => b.fibre 0 _)) ▸ fibre 0
  obtain ⟨A, loose, eq⟩ : ∃ A : Deg H, Sites.IsOpen A Ω ∧ ∀ p, b.W (π p) = max (b.u (π p) - A.1 p) 0 :=
    ⟨_, ((good (.inl false)).isOpen bed).add ((fibre (C.N * C.tube_family.d)).smul b.pos.le), fun p => by rw [b.eq, inf_eq_sub_posPart_sub, sub_sub, ← neg_sub b.v]; rfl⟩
  refine (Cancel.isOpen_of_hasNarrowDenominator (Z := ⟨_, mZ⟩) bed (Cancel.isLoose (G := fun _ => (z + A).1) lean large fun _ => ⟨_, rfl, unit.add loose⟩) cv (posPart_nonneg _) zeros
    (fun j => (add_mem_cancel_right (mS j)).1 (Set.mem_of_eq_of_mem (inf_add_sup ..) (add_mem mZ (nsmul_mem (inRing (.inl true)).1 j)))) fun δ pos => ?_).add unit
  obtain ⟨c, inside⟩ := b.inside
  obtain ⟨n, eff⟩ := fading ((-(C.bandData.B s ∘ π))⁺ ⊓ (b.u ∘ π - A.1)⁺) ((FormsAsCovers.Near.Copy.whole P).inf_div (div cv) (Tests.Space.sup_div (sub_mem (div (.of_unit (lift.unit _ b.unit.1)))
    (div_of_deg A)) (zero_mem _))) (fun p k => le_antisymm (min_le_iff.2 ((le_total 0 (C.bandData.B s (π p))).imp (fun l => max_le (neg_nonpos.2 l) le_rfl)
      fun l => (eq p).ge.trans ((inside _ k).trans_eq (by rw [posPart_eq_zero.2 l, mul_zero])))) (le_min (le_max_right ..) (le_max_right ..))) δ pos
  refine ⟨0, n + 1, eff.mono (sub_le_sub_left (posPart_mono fun p => ?_) _)⟩
  have key (f u : ℝ) {z a : ℝ} (x : 0 ≤ z) (y : 0 ≤ a) : min f u⁺ - (n + 1) • (z + a) ≤ min f (u - a)⁺ - n • z := by
    have : min f u⁺ ≤ min f (u - a)⁺ + a := by simp only [posPart_def]; clear * - y; grind
    simp only [nsmul_eq_mul]; push_cast; linarith only [this, x, mul_nonneg n.cast_nonneg y]
  rw [← ez]; exact key _ _ (unit.nonneg p) (loose.nonneg p)

theorem ConcaveBand.exists_dominant (b : ConcaveBand C s) : letI A := (b.u - b.v) ⊔ 0 + b.c • (b.η (C.N * C.tube_family.d) ⊔ 0)
    ∃ Φ, Sinks C Φ ∧ Cvx (Φ + b.W) ∧ Cvx (Φ - b.W) ∧ 0 ≤ Φ ∧ b.u ⊔ 0 ≤ b.W + Φ ∧ Φ ≤ A + A + -b.u ⊔ 0 := by
  obtain ⟨⟨φ, eu⟩, ⟨ψ, ev⟩, rest⟩ := b.low
  have unit := (C.T.ballBase C.target.square.full).descends_unit
  have cv := sinks_add (sinks_plus (u := b.u - b.v) (by simpa only [eu, ev, map_sub] using! unit (φ - ψ)))
    ((sinks_plus (u := b.η (C.N * C.tube_family.d)) ((rest _).elim fun χ e => e ▸ unit χ)).smul b.pos.le)
  have pos : 0 ≤ (b.u - b.v) ⊔ 0 + b.c • (b.η (C.N * C.tube_family.d) ⊔ 0) := add_nonneg le_sup_right (smul_nonneg b.pos.le le_sup_right)
  rw [b.eq, inf_eq_sub_posPart_sub, sub_sub, posPart_def]
  generalize (b.u - b.v) ⊔ 0 + b.c • (b.η (C.N * C.tube_family.d) ⊔ 0) = A at cv pos
  have x := sinks_add (v := -b.u) cv (by simpa only [eu, map_neg] using! unit (-φ)); have y := sinks_plus x
  refine ⟨_, sinks_add cv y, ((cv.convex.max (.of_unit b.unit.1)).add y.convex).congr fun p => ?_, (cv.convex.add x.convex).congr fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
    have := pos p <;> dsimp at this ⊢ <;> generalize A p = a, b.u p = u at this <;> clear * - this <;> grind

set_option maxHeartbeats 3200000 in
theorem ConcaveBand.eventually_hasUniformDepth (b : ConcaveBand C s) (major : IsMajor C m) (lift : Fibres.Lifting C.total X π) (fading : Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp fun p => C.pr (π p)))
    (low : Below C.total (C.fast + C.slow) (C.T.ballBase C.target.square.full).size) {A} (mA : A ∈ (basics (C.pr · |>.det) m).1)
    (band : -(C.bandData.B s ∘ π) ∈ ((basics (C.pr · |>.det) m).pull (π := π) fun _ => lift.hom.some.isPull.convex).1) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ π → W.1 = (C.bandData.B s ∘ π)⁺ → ∀ c : ℝ,
      ∃ Φ : Deg H, (∃ u, Sinks C u ∧ Φ.1 = u ∘ π) ∧ Cvx (Φ.1 - c • A ∘ π) ∧ 0 ≤ Φ.1 ∧ b.Opens X π z Φ ∧ b.HasUniformDepth X π z W Φ := by
  obtain ⟨⟨f⟩, ⟨Φ, sinks, dom⟩, Q, mQ, (eQ : Q ∘ π = _)⟩ := And.intro lift.hom (And.intro b.exists_dominant (Cone.convexMajorant_mem _ band))
  have up {u} (k : Cvx u) : Cvx (u ∘ π) := f.isPull.convex k
  have plus {u} (k : u ∈ Grand.Limit.units C.T.P) : Cvx (u ∘ π ⊔ 0) := .max (.of_unit (lift.unit u k)) .zero
  have wall := eQ ▸ (isConvex_roof_and_dominates (Cone.nef _ band)).2
  have fast := mem_basics (u := C.fast) basic_z (leg_le major.unit)
  have slow := mem_basics (m := m) (u := C.slow) basic_mirror (leg_le fun φ => by simpa only [Grand.Chain.mirror_G] using major.unit _)
  have all := add_mem (add_mem (add_mem fast slow) mA) mQ
  obtain ⟨t, le⟩ := all.2.2
  have more := mem_basics (major.basic.smul (abs_nonneg t)) ⟨|t|, fun p => (abs_of_nonneg (mul_nonneg (abs_nonneg t) (major.nonneg p))).le⟩
  obtain ⟨Ψ, eq⟩ : ∃ Ψ, C.fast + C.slow + A + Q + |t| • m = Ψ := ⟨_, rfl⟩
  have mem := eq ▸ add_mem all more; have cΨ := up mem.2.1
  have Ψ0 : 0 ≤ Ψ ∘ π := eq ▸ fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le ((le _).trans (mul_le_mul_of_nonneg_right (le_abs_self t) (major.nonneg (π p)))))
  replace low {u} (k : Sinks C u) : Below X ((C.fast + C.slow) ∘ π) (u ∘ π) := k.bound.elim fun t l =>
    Below.mono (u := (C.T.ballBase C.target.square.full).size ∘ π) (low.imp fun _ e => e.pull f) (fun _ => (C.T.ballBase _).nonneg _) t fun _ => le_of_abs_le (l _)
  have diff {u} (k : u ∈ Grand.Limit.units C.T.P) := Cancel.isDiff_of (.of_unit k)
  filter_upwards [Cancel.eventually_cancels (X₀ := C.total) (Z := Ψ ∘ π) (E := 0) (g := (b.u - b.v) ∘ π ⊔ 0) C.family.dets f rfl ((diff b.unit.1).inf (diff b.unit.2.1)) b.unit.1
    (by rw [inf_eq_sub_posPart_sub, sub_sub_cancel, posPart_eq_self.2 (posPart_nonneg _)]; rfl) (fun j => Cancel.fits_of_basic C.family.dets f (fun p k => b.zone p k.sharp) ⊥
      (.smul j.cast_nonneg (by rw [sub_zero]; exact Summit.Exact.Pulls.basic (fun _ => up) mem.1))) le_rfl (Cancel.fades_of_le (i := 0) (n := 0) (zero_nsmul _).ge) cΨ,
    b.eventually_opens lift fading (Cone.nef _ band), eventually_deg cΨ, eventually_deg (up sinks.convex), eventually_deg (up dom.1), eventually_countable_forall.2 fun N => eventually_deg (plus (b.unit.2.2 N)),
    eventually_countable_forall.2 fun i => (eventually_deg (plus (b.wanted_mem i))).and (eventually_deg (plus (neg_mem (b.wanted_mem i))))]
    with H cancels opens mΨ mΦ mW mη inRing large z W ez eW c
  refine ⟨⟨_, mΦ⟩ + z + (|c| + 1) • ⟨_, mΨ⟩, ⟨_, sinks_add (sinks_add sinks (major.sinks fast)) ((major.sinks mem).smul (c := |c| + 1) (by positivity)), by dsimp; rw [ez]; rfl⟩,
    (up (((sinks.convex.add fast.2.1).add (mA.2.1.const_mul (c := |c| + 1 - c) (by linarith only [le_abs_self c]))).add
      (((fast.2.1.add slow.2.1).add (mQ.2.1.add more.2.1)).const_mul (c := |c| + 1) (by positivity)))).congr fun _ => by dsimp; rw [ez, ← eq]; dsimp; ring,
    add_nonneg (add_nonneg (fun _ => dom.2.2.1 _) (ez ▸ fun _ => Grand.Chain.z_nonneg _)) (smul_nonneg (by positivity) Ψ0), opens large ez ?_, ?_⟩
  · refine ((Cone.nef _ band).add (up (((sinks.convex.add (mem.2.1.const_mul (abs_nonneg c))).add (mA.2.1.add more.2.1)).add (fast.2.1.add slow.2.1)))).congr fun p => ?_
    have := congrFun eQ p; dsimp [convexMajorant] at this ⊢; rw [← eq]; dsimp; linarith only [this]
  obtain ⟨w, narrow⟩ := b.inside
  filter_upwards [(eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop w)]
  intro n late F _ Y B 𝒜 _ _ S T N E L ν o Ω 𝓑 cell bed lean good base β β0 poles e x y x0 y0 ee
  replace good (i) := good i (inRing i)
  have zeros : IsPositive N (b.u ∘ π) := good (.inl true)
  have fibre (n) : Sites.IsOpen ⟨_, mη n⟩ Ω := zeros.isOpen_of (η := b.η n ∘ π) bed (fun t p => good (.inr (n, ⟨t, p⟩))) (plus (b.unit.2.2 n)) rfl
  have unit : Sites.IsOpen z Ω := (show (⟨_, mη 0⟩ : Deg H) = z from Subtype.ext (ez ▸ funext fun _ => b.fibre 0 _)) ▸ fibre 0
  replace mW : b.W ∘ π ∈ Deg H := (add_mem_cancel_left mΦ).1 mW
  obtain ⟨loose, _, suit⟩ := zeros.exists_suited (v := b.v ∘ π) (W := ⟨_, mW⟩) (Φ := ⟨_, mΦ⟩) bed (good (.inl false)) ((fibre (C.N * C.tube_family.d)).smul b.pos.le) unit
    (show Below X (T.deg 1).1 (Φ ∘ π + z.1) from ez ▸ base.trans (low (sinks_add sinks (major.sinks fast)))) (show 0 ≤ b.W ∘ π by rw [b.eq]; exact fun _ => le_max_right ..)
    ⟨up sinks.convex, up dom.1, up dom.2.1, fun _ => dom.2.2.1 _, fun _ => dom.2.2.2.1 _, fun _ => dom.2.2.2.2 _⟩
  replace suit : IsSuited z ⟨_, mW⟩ (⟨_, mΦ⟩ + z) Ω β := by
    refine { suit with pos := β0, kills := fun c m a p q => ?_ }
    specialize poles c m
    generalize β * (m + 1) = j at poles q
    have cu := (convex P).Convex.nsmul_mem (plus b.unit.1) j; have pu := nsmul_nonneg (le_sup_right (a := b.u ∘ π) (b := 0)) j
    exact (loose.nsmul j).kills c m (kills_of (f := j • (⟨_, zeros.mem.1⟩ : Deg H)) bed poles cu pu a p) (joins_one Y p (p.add cu) (le_add_of_nonneg_right pu))
      (joins_one Y p q (le_add_of_nonneg_right (nsmul_nonneg suit.nonneg j)))
      (by rw [add_assoc, ← smul_add]; exact add_le_add le_rfl (nsmul_le_nsmul_right (show b.u ∘ π ⊔ 0 ≤ b.W ∘ π + Φ ∘ π from fun _ => dom.2.2.2.1 _) j))
  have k := Cancel.isLoose (G := (Cancel.fibres ((C.pr · |>.det) ∘ π) · + (b.u - b.v) ∘ π ⊔ 0)) lean large fun n => ⟨_, funext fun p => ?_,
    ((fibre 0).add (fibre n.factorial)).add ((good (.inl false)).isOpen bed)⟩
  swap; · simp [b.fibre, fibreAt, n.factorial_ne_zero, Cancel.fibres, ConcaveBand.wanted]
  obtain ⟨V, eV⟩ : ∃ V : Deg H, (|c| + 1) • ⟨_, mΨ⟩ + e = V := ⟨_, rfl⟩
  have legs := sinks_add ((major.sinks fast).smul x0) ((major.sinks slow).smul y0); have ce : Cvx e.1 := ee ▸ up legs.convex
  have cV : Cvx V.1 ∧ 0 ≤ V.1 := eV ▸ ⟨(cΨ.const_mul (by positivity)).add ce,
    add_nonneg (smul_nonneg (by positivity) Ψ0) (ee ▸ fun _ => add_nonneg (mul_nonneg x0 (Grand.Chain.z_nonneg _)) (mul_nonneg y0 (Grand.Chain.z_nonneg _)))⟩
  have under : Below X (T.deg 1) V := eV ▸ ((base.trans (low (major.sinks mem))).mono Ψ0 _ le_rfl).add (v := e.1) (ee ▸ base.trans (low legs))
  have inert {r : ℝ} (r0 : 0 ≤ r) : Cancel.IsInert (Sites.inner Ω) N.splits (r • V) := (under.mono cV.2 r le_rfl).elim fun _ e =>
    Cancel.isInert bed k ⟨cV.1.const_mul r0, smul_nonneg r0 cV.2⟩ (fun θ z => (Model.Effective.of_nonneg (bed.big.smul z).nonneg).add e) zeros Cancel.hasFurther_bot <|
      (cancels large).mono cΨ (t := r * (|c| + 1 + x + y)) ((up (((((mA.2.1.add more.2.1).add mQ.2.1).const_mul (add_nonneg x0 y0)).add
        ((fast.2.1.const_mul y0).add (slow.2.1.const_mul x0))).const_mul r0)).congr fun _ => by rw [← eV]; dsimp; rw [ee, ← eq]; dsimp; ring)
  have top : (convex P).Dominates (⟨_, mΦ⟩ + z + V).1 W.1 := eW ▸ wall.mono ((ce.add (up (((sinks.convex.add (mem.2.1.const_mul (abs_nonneg c))).add (mA.2.1.add more.2.1)).add
    ((fast.2.1.add fast.2.1).add slow.2.1)))).congr fun _ => by rw [← eV]; dsimp; rw [ez, ← eq]; dsimp; ring)
  rw [add_assoc _ _ e, eV, show ⟨_, mΦ⟩ + z + V - z = ⟨_, mΦ⟩ + V by abel]
  replace suit := suit.add cV (fun r r0 => ((inert r0).exists_root cell lean (cV.1.const_mul r0) .zero).elim fun _ k => ⟨_, k.1.1.map (rooted Y), zero_add (r • V) ▸ k.2⟩) (Below.add suit.base under)
  refine ⟨suit.widen (eW ▸ posPart_nonneg _) ⟨top.1, top.2⟩ late.1 fun δ pos => ?_, (one_smul ℝ V ▸ inert zero_le_one).exists_root cell lean cV.1 loose⟩
  obtain ⟨γ, γ0, large⟩ := large
  obtain ⟨j, eff⟩ := fading (b.W ∘ π - n • W.1)⁺ (Tests.Space.sup_div (div_of_deg (⟨_, mW⟩ - n • W)) (zero_mem _)) (fun p k => max_eq_right (sub_nonpos.2 ((narrow _ k).trans
    (by rw [eW, Pi.smul_apply, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right late.2 (posPart_nonneg _))))) _ (mul_pos pos γ0)
  exact ⟨j, j.cast_nonneg, eff.mono (sub_le_sub (by grw [mul_smul, large]) (posPart_mono (sub_le_sub (le_posPart _) (by rw [Nat.cast_smul_eq_nsmul, ← ez]; rfl))))⟩

theorem ConcaveBand.eventually_suits (b : ConcaveBand C s) (major : IsMajor C m) (lift : Fibres.Lifting C.total X π) (fading : Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp fun p => C.pr (π p)))
    (low : Below C.total (C.fast + C.slow) (C.T.ballBase C.target.square.full).size) {A} (mA : A ∈ (basics (C.pr · |>.det) m).1)
    (band : -(C.bandData.B s ∘ π) ∈ ((basics (C.pr · |>.det) m).pull (π := π) fun _ => lift.hom.some.isPull.convex).1) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ π → W.1 = (C.bandData.B s ∘ π)⁺ → ∀ c : ℝ,
      ∃ Φ : Deg H, (∃ u, Sinks C u ∧ Φ.1 = u ∘ π) ∧ Cvx (Φ.1 - c • A ∘ π) ∧ 0 ≤ Φ.1 ∧ b.Opens X π z Φ ∧ b.Suits X π z W Φ := by
  have plus {u} (k : u ∈ Grand.Limit.units C.T.P) := eventually_deg (Grand.Limit.IsConvex.max (.of_unit (lift.unit u k)) .zero)
  filter_upwards [b.eventually_hasUniformDepth major lift fading low mA band, plus b.unit.1, plus (neg_mem b.unit.1)] with H all zeros poles large z W ez eW c
  refine (all large ez eW c).imp fun Φ ⟨x, y, z, opens, k⟩ => ⟨x, y, z, opens, fun cell bed lean good base => ?_⟩
  obtain ⟨β, pos, deep⟩ := (good (.inl true) ⟨zeros, poles⟩).deep
  exact (tendsto_id.const_mul_atTop' pos).frequently (k.mono fun _ k => k cell bed lean good base β pos deep).frequently

end FormsAsCovers.Summit.Prime.Strong
