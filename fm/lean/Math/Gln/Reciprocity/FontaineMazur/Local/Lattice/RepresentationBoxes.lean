import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.TowerRepresentation
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Main
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Main
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.BarycentreAverager

noncomputable section

open Real NumberField Filter FontaineMazurTheory.Fine FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def levels : Scale ℕ := .littleO atTop (fun k => k) (fun k => k.cast_nonneg) tendsto_natCast_atTop_atTop

class OverLevels (S : Scale ℕ) : Prop where
  small : ∀ {f}, levels.Small f → S.Small f

instance : OverLevels levels := ⟨id⟩

instance {T : Sites K Λ} {q} (s : Situation T q) : OverLevels s.scale := ⟨fun h ε pos => s.le_atTop (h ε pos)⟩

theorem log_card_reg (n M : ℕ) [NeZero M] :
    log (Nat.card (Reg ι (Res B n) M)) = Nat.card ι ^ 2 * (n * B.unit + 2 * log M) := by
  have mat (X : Type) : log (Nat.card (Matrix ι ι X)) = Nat.card ι ^ 2 * log (Nat.card X) := by
    rw [show Nat.card (Matrix ι ι X) = Nat.card (ι → ι → X) from rfl, Nat.card_fun, Nat.card_fun]; simp; ring
  have prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] : log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
    rw [Nat.card_prod, Nat.cast_mul, log_mul (Nat.cast_pos.2 Nat.card_pos).ne' (Nat.cast_pos.2 Nat.card_pos).ne']
  rw [prod, mat, mat, log_card_res, prod, Nat.card_zmod]; ring

variable (B) in
def Readable (real : Prop) (k M : ℕ) : Prop := M = 1 ∨ real ∧ log M ≤ k * B.unit

structure Far (V : Rep T B ι) (σ : InfinitePlace B.E) (real : Prop) where
  Q : Classes K ι
  mem_sub : ∀ k, k ∈ Q.sub ↔ T.gal k ∈ V.sub
  level : ℕ → Level Ω
  level_le : ∀ k, level k ≤ V.level k
  discr_le : ∃ c : ℝ, ∀ k : ℕ, logRootDiscr (level k).Fixed ≤ c * (k + 1)
  bad : Finset ℕ
  traces : V.HasTraces σ bad 0 real
  far : ℕ → ℝ
  small : levels.Small far
  setting : ∀ {k M} [NeZero M], Readable B real k M → Setting T.toSites G Q (Res B k) M
  ρ_eq : ∀ {k M} [NeZero M] (h : Readable B real k M), (setting h).ρ = V.matrix k
  gauge_eq : ∀ {k M} [NeZero M] (h : Readable B real k M), (setting h).gauge = T.gauge (level k) (M - 1)
  bad_eq : ∀ {k M} [NeZero M] (h : Readable B real k M), (setting h).bad = bad
  far_eq : ∀ {k M} [NeZero M] (h : Readable B real k M), (setting h).far = far k
  isRegular : ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ {M} [NeZero M] (h : Readable B real k M) kind κ y,
    T.IsRegular (T.gauge (level k) (M - 1)) 1 (k ^ C) fun x => Registers.Point.filt ((setting h).eta kind κ x y)

variable {V : Rep T B ι} {σ : InfinitePlace B.E} {real : Prop}

private theorem noise_htLE_infoSubWhole_zero_of_finite {A α : Type} [Finite A] [Nonempty A] (f : A → α) : HtLE (G.points.noise f).filt 0 := ((FontaineMazurTheory.Local.Lattice.Grading.htLE_info f).coneAdd (Registers.htLE_point _)).mono (add_zero 0).le

theorem isRegular_of_le {W : Bundle Λ} {g : Gauge K} {ε ε' M} {y : Pt K → RealFiltration W.Sub} (h : T.IsRegular g ε M y) (le : ε ≤ ε') :
    T.IsRegular g ε' M y := by
  obtain ⟨pos, one, a, b, c⟩ := h
  refine ⟨pos.trans_le le, one, ?_, ?_, ?_⟩
  · peel a with _ _ _ _ _ a; exact a.imp_left (·.trans le)
  · peel b with _ _ _ _ _ b; exact b.trans le
  · peel c with _ _ _ _ _ _ _ _ _ _ _ _ c; exact c.trans (by gcongr)

theorem Rep.nonempty_far {bad : Finset ℕ} (conductor : real → T.LogConductor) (traces : V.HasTraces σ bad 0 real)
    (ram : ∀ n, Primes.ramified (V.level n).Fixed ⊆ bad) {d : ℝ} (hd : 0 ≤ d)
    (discr : ∀ n : ℕ, logRootDiscr (V.level n).Fixed ≤ d * (n + 1)) : Nonempty (Far V σ real) := by
  obtain ⟨Q, e, C, C', mem, h⟩ := V.exists_setting
  obtain ⟨c, two, curves⟩ := T.exists_curves
  have unit := B.unit_pos
  have discr' (k : ℕ) : logRootDiscr (V.level (k + e)).Fixed ≤ d * (e + 1) * (k + 1) := by
    grw [discr, mul_assoc]; gcongr; push_cast; nlinarith [show (0 : ℝ) ≤ k * e by positivity]
  obtain ⟨L, one, hc, hι, hb⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (c * (1 + d * (e + 1) + B.unit))).and
    ((eventually_ge_atTop (Nat.card ι ^ 2 * (3 * B.unit))).and ((T.bad ∪ bad).eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ))))).exists
  have each (k M : ℕ) [NeZero M] (ok : Readable B real k M) : ∃ X : Setting T.toSites G Q (Res B k) M, X.ρ = V.matrix k ∧
      X.gauge = T.gauge (V.level (k + e)) (M - 1) ∧ X.bad = T.bad ∪ bad ∧ X.far = C * log (L * (k + 1)) + C' ∧ ∀ kind κ y, ∀ L' ≥ L * (k + 1),
      T.IsRegular (T.gauge (V.level (k + e)) (M - 1)) L'⁻¹ (L' ^ C) fun x => Registers.Point.filt (X.eta kind κ x y) := by
    obtain ⟨𝒞, -, sub, bounded⟩ := curves (V.level (k + e)) (M - 1) (ok.imp (by simp +contextual) (conductor ·.1))
    have hk := k.cast_nonneg (α := ℝ)
    have hM : log M ≤ k * B.unit := ok.elim (fun h => by rw [h, Nat.cast_one, log_one]; positivity) And.right
    have eq : 1 + ((M - 1 : ℝ≥0) : ℝ) = M := by rw [NNReal.coe_sub (Nat.one_le_cast.2 (NeZero.pos M))]; simp
    have small : ∀ p ∈ T.bad ∪ bad, (p : ℝ) ≤ L * (k + 1) := fun p m => by nlinarith [hb p m]
    refine h k M le_rfl eq.ge (bounded _ ?_ fun p m => small p (Finset.mem_union_right _ (ram _ m))) ?_ _
      (sub.trans (Finset.union_subset_union_right (ram _))) small _ le_rfl
    · grw [eq, ← hc, mul_assoc c]; gcongr; linarith [discr' k]
    · grw [log_card_reg, ← hι, mul_assoc]; gcongr; linarith
  choose X hρ gauge hbad far regular using each
  refine ⟨Q, mem, _, fun _ => V.antitone (Nat.le_add_right ..), ⟨_, discr'⟩, T.bad ∪ bad,
    traces.imp fun _ h v hp good => h v hp fun m => good (Finset.mem_union_right _ m), fun k => C * log (L * (k + 1)) + C', ?_,
    @X, @hρ, @gauge, @hbad, @far, 2 * C, ?_⟩
  · exact ((((levels.bounded_size.add (levels.small_const 1).bounded).const_mul L).small_log
      fun k => show 0 ≤ L * ((k : ℝ) + 1) by positivity).const_mul C).add (levels.small_const _)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (L + 1)] with k hk M _ ok kind κ y
    rw [pow_mul]
    exact isRegular_of_le (regular k M ok kind κ y _ (by nlinarith)) (inv_le_one_of_one_le₀ (by nlinarith))

namespace Far

variable (F : Far V σ real) (S : Scale ℕ) [OverLevels S] {M : ℕ → ℕ} [∀ k, NeZero (M k)] (ok : ∀ k, Readable B real k (M k))
  {r r' : ℕ → InfinitePlace B.E → ℝ} (shape : IsShape levels (fun k => k) M r) {x : ℕ → Pt K}

theorem isMild (q : ℕ) : T.IsMild q F.level := by
  obtain ⟨c, h⟩ := F.discr_le
  refine T.isMild_of_logRootDiscr (2 * |c|) 1 ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k hk
  nlinarith [h k, le_abs_self c, abs_nonneg c]

theorem tracesMap {q : ℕ → ℝ} (hr : ∀ w, S.Small fun k => r k w + V.β * q k - r' k w) (eq : ∀ k, M k ≠ 1 → r' k σ = r k σ + V.β * q k) :
    TracesMap S (fun k => F.setting (ok k)) q (fun k => digitSet B σ k (M k) (r k)) fun k => digitSet B σ k (M k) (r' k) :=
  F.traces.tracesMap (fun k => (F.mem_sub k).1) (fun _ => F.ρ_eq _) (fun _ => (F.bad_eq _).ge) (by simpa using S.small_const 0) hr
    fun k ne => ⟨((ok k).resolve_left ne).1, eq k ne⟩

include shape in
theorem admits : Admits S (fun k => F.setting (ok k)) (fun k => digitSet B σ k (M k) (r k)) fun kind k => power B k (cutAt k (M k) (r k) kind) :=
  ⟨by simpa only [F.far_eq] using OverLevels.small (S := S) F.small, (shape.pull (p := fun k => k) OverLevels.small).isDigitSet σ,
    F.tracesMap S ok (fun _ => by simpa using S.small_const 0) (by simp)⟩

def point (k : ℕ) (x : Pt K) : G.points.Point (Reg ι (Res B k) (M k)) :=
  (F.setting (ok k)).eta true (((F.admits levels ok shape).exists_isMarking true).choose k) x 1

theorem isMarking : IsMarking S (fun k => F.setting (ok k)) (fun k => digitSet B σ k (M k) (r k)) true
    ((F.admits levels ok shape).exists_isMarking true).choose :=
  Scale.IsGauge.pull ((F.admits levels ok shape).exists_isMarking true).choose_spec (p := fun j => j) fun ⟨g, h, le⟩ => ⟨g, OverLevels.small h, le⟩

theorem isBox (far : ∀ k, 3 * F.far k ≤ (x k).u) :
    IsBox S (fun k => F.setting (ok k)) (fun k => digitSet B σ k (M k) (r k)) true x (fun _ => 1) fun k => F.point ok shape k (x k) :=
  (F.isMarking S ok shape).isBox (F.admits S ok shape).far (by simpa [F.far_eq] using far)

theorem isCrudeSubgroup (far : ∀ k, 3 * F.far k ≤ (x k).u) : S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun k => F.point ok shape k (x k) :=
  (F.admits S ok shape).isCrudeSubgroup (F.isBox S ok shape far)

theorem isRegularFamily : T.IsRegularFamily F.level (fun k => M k) (F.point ok shape) :=
  let ⟨C, h⟩ := F.isRegular
  .mono (N := F.level) (M := fun k => M k - 1) ⟨1, C, h.mono fun k h => h (ok k) _ _ _⟩ (fun _ => le_rfl) fun _ => tsub_le_self

theorem arrow_flat {g : ℕ → Pt K} (mem : ∀ k, T.gal (g k).sheet ∈ V.sub) (small : S.Small fun k => |(g k).u|)
    (far : ∀ k, 3 * F.far k ≤ (x k).u) (far' : ∀ k, 3 * F.far k ≤ (x k * g k).u) :
    S.Arrow (P := fun _ => G.points) (fun k => act (V.matrix k (g k)) 1) (fun k => F.point ok shape k (x k * g k)) fun k => F.point ok shape k (x k) := by
  refine ((F.admits S ok shape).arrow_move (F.isBox S ok shape far') (g := fun k => (g k)⁻¹) (g' := fun _ => 1)
    ⟨by simpa [F.mem_sub] using mem, by simpa using small⟩ ⟨by simp, by simpa using S.small_const 0⟩
    (by simpa using F.isBox S ok shape far)).congr (by simp [Setting.move, F.ρ_eq])

theorem arrow_scale (shape' : IsShape levels (fun k => k) M r') (far : ∀ k, 3 * F.far k ≤ (x k).u) {a : ℕ → 𝓞 B.E}
    (ha : Sized S (fun k w => r' k w - r k w) fun k (_ : Unit) => B.emb (a k)) :
    S.Arrow (P := fun _ => G.points) (fun k => act (number B σ k (r' k - r k) (a k) • 1) 1) (fun k => F.point ok shape k (x k))
      fun k => F.point ok shape' k (x k) :=
  (F.admits S ok shape).arrow_scale (F.isBox S ok shape far) (F.isBox S ok shape' far) (isApprox_digitSet ..)
    (let ⟨_, h, le⟩ := ha; h.mono fun k => by rw [norm_number, div_le_iff₀ (exp_pos _)]; exact le k () σ)
    (maps_digitSet σ (d := fun _ => 1) (fun _ => one_pos) (mild_const _) ha (by simp [number]) (by simp [number]))

variable {S} [S.Moderate fun k => Reg ι (Res B k) (M k)] {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal]

theorem dim_eq (E : Elements S (P := fun _ => G.points) β) (far : ∀ k, 3 * F.far k ≤ (x k).u) :
    E.dim (E.group fun k => F.point ok shape k (x k)) = E.value fun k => Fintype.card ι ^ 2 * ∑ w, 2 * r k w := by
  have := F.isCrudeSubgroup S ok shape far
  rw [E.dim_group, ← E.value_neg, E.value_const_mul, ← E.value_eq (OverLevels.small (shape.small_log_ncard σ)) fun _ => le_rfl, ← E.value_const_mul]
  exact E.value_eq ((F.admits S ok shape).mass (F.isBox S ok shape far)) fun k => by rw [← abs_neg]; simp [sq, add_comm]

theorem nested (E : Elements S (P := fun _ => G.points) β) (shape' : IsShape levels (fun k => k) M r') (far : ∀ k, 3 * F.far k ≤ (x k).u)
    {q : ℕ → ℝ} (pos : ∀ k, 0 ≤ q k) (hr : ∀ w, S.Small fun k => r k w + V.β * q k - r' k w)
    (eq : ∀ k, M k ≠ 1 → r' k σ = r k σ + V.β * q k) :
    (E.group fun k => F.point ok shape k (x k * .central (q k))) ≤ E.group fun k => F.point ok shape' k (x k) :=
  (F.admits S ok shape).group_le (F.admits S ok shape') (Scale.small_of_nonpos (by simpa using pos)) (F.tracesMap S ok hr eq)
    (F.isBox S ok shape fun k => (far k).trans (by simpa using pos k)) (F.isBox S ok shape' far) E

theorem eq_zero_of_inner {δ : ℕ → Λ} (E : Elements S (P := fun _ => G.points) fun k => G.pairingAt (δ k)) (far : ∀ k, 3 * F.far k ≤ (x k).u)
    (deep : S.Small fun k => (x k).u - log (size (δ k))) {H : ∀ k, AddSubgroup (Reg ι (Res B k) (M k))}
    (generic : S.Small fun k => ⟪G.points.subgroupPointNoise (H k), F.point ok shape k (x k)⟫) {A : ℕ → Type} [∀ k, AddCommGroup (A k)]
    {f : ∀ k, A k →+ Reg ι (Res B k) (M k)} (range : ∀ k a, f k a ∈ H k) {m} (mem : E.map f m ∈ E.group fun k => F.point ok shape k (x k)) :
    E.map f m = 0 := by
  have := F.isCrudeSubgroup S ok shape far
  have small := ((F.admits S ok shape).pair_sub_inner (F.isBox S ok shape far) deep (u := fun k => G.points.subgroupPointNoise (H k))
    (fun _ => noise_htLE_infoSubWhole_zero_of_finite _) ((Scale.represents_subgroupPointNoise (P := fun _ => G.points) H).bounded)).add generic
  simp only [sub_add_cancel] at small
  have zero := (E.dim_group_inf_ker (fun k => F.point ok shape k (x k)) fun k => QuotientAddGroup.mk' (H k)).trans_le (E.value_nonpos small)
  exact ((E.dim_nonpos_iff _).1 zero).le ⟨mem, E.map_map_eq_zero (by simpa using range) m⟩

end Far

end FontaineMazurTheory.Local.Lattice
