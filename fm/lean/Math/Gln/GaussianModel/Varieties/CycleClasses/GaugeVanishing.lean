import Gln.GaussianModel.Varieties.CycleClasses.ModulesWithClass
import Gln.GaussianModel.Varieties.CycleClasses.Smoothing
import Gln.GaussianModel.Varieties.CycleClasses.SubspaceGap
import Gln.GaussianModel.Varieties.Relation.Main

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {γ : Germs F R} [Fintype α]
  {W : Problem S F α} {P : ℕ → Problem S R α} {μ : ℕ → X.Rep R → ℝ} {a₀ G : ℕ}

theorem Follows.shift [DecidableEq α] {g : ℤ} (h : Follows (X := X) γ g W P) (d : S.Divides a₀) (l : a₀ ≤ g) (a : ℕ) (m : Gauge γ μ) :
    limUnder atTop (fun s => value γ (g + a) μ (lifted X γ ((W.shift a).part s))) = value γ g μ (reps X γ P) := by
  have fin (i) : ((P i).shift a).Finite := ((h.finite i).image _).union (Set.finite_range _)
  have eq (j) (k : g ≤ j) := γ.shift_eq (W := W) (W' := W) (g := 0) (a := fun _ => (j : ℝ)) d (fun _ => mod_cast l.trans k) a
  choose N _ u v p q k using fun i => (realises_rep X (S.units (γ.n i)) (h.finite i)).choose_spec.exists_sum (realises_rep X (S.units (γ.n i)) (fin i)).choose_spec
    ((LinearMap.mulRight R (1 ⊗ₜ S.toric (S.units (γ.n i)) (Pi.single 0 a))).compLeft α) (d := S.degree (γ.n i) a)
    (fun f v k => show v k * _ * _ = v k * _ * _ by simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_comm f])
    fun _ v m k _ => Blocks.mul_mem_values 1 (m k trivial) Blocks.toric_mem (by simp)
  replace p (i) := p i (Injective.comp_left ((injective_iff_map_eq_zero (LinearMap.mulRight R _)).2 fun _ => Blocks.eq_zero_of_toric))
  have dims (i j) (le : g ≤ j) : dim (N i) (j • (axesAt X γ id i).deg) = dim (reps X γ P i) (j • (axesAt X γ id i).deg) ∧
      dim (N i) (j • (axesAt X γ id i).deg) = dim (reps X γ (fun i => (P i).shift a) i) ((j + a) • (axesAt X γ id i).deg) := by
    have s := d.sol_shift (P i) a (S.units_pos (γ.pos i)) (g := S.degree (γ.n i) j) fun _ => mul_le_mul_of_nonneg_right (l.trans le) (Int.natCast_nonneg _)
    have z (j : ℤ) : j • (axesAt X γ id i).deg = e.degree (S.degree (γ.n i) j) := (map_zsmul e.degree ..).symm
    rw [add_smul, z, z, ← map_add, (k i _).2, (realises_rep X _ (fin i)).choose_spec.dim, dim, ← linearMapRealRank_of_injective (Rep.part_injective (p i) _), (k i _).1]
    exact ⟨realModuleDim_congr (.ofEq _ _ (sup_eq_left.2 s.le)), realModuleDim_congr (.ofEq _ _ (sup_eq_right.2 s.ge))⟩
  have f : Follows (X := X) γ (g + a) (W.shift a) fun i => (P i).shift a := by
    refine ⟨fin, ?_, (add_right_surjective (a : ℤ)).forall.2 fun j le => ?_, (add_right_surjective (a : ℤ)).forall.2 fun j le => ?_⟩
    · rintro _ (⟨c, m, rfl⟩ | ⟨p, rfl⟩)
      · exact (h.mem c m).imp fun _ => .imp_right (·.mono fun _ m => .inl ⟨_, m, rfl⟩)
      · exact ⟨fun b _ => Pi.single (M := fun _ => R) p.2 1 b, fun b => by by_cases h : b = p.2 <;> simp [h, ← Pi.one_def, ← Pi.zero_def], .of_forall fun _ => .inr ⟨p, by dsimp only; congr!⟩⟩
    · rw [Int.cast_add, Int.cast_natCast, (eq j (by omega)).1]
      exact (h.tendsto j (by omega)).congr fun i => by rw [← (dims i j (by omega)).1, (dims i j (by omega)).2]
    · rw [Int.cast_add, Int.cast_natCast, (eq j (by omega)).2.1, h.defect j (by omega)]
  have a₁ : Fills (nullVolumeOrder S γ) g (axesAt X γ id) (reps X γ P) ⟨N⟩ := fills_of (fun i => ⟨_, p i⟩) fun j l => Order.le _ (Order.zero _) fun i => (sub_eq_zero.2 (dims i j l).1).le
  have a₂ : Fills (nullVolumeOrder S γ) g (axesAt X γ id) ((reps X γ fun i => (P i).shift a).twist (axesAt X γ id) a) ⟨N⟩ :=
    fills_of (fun i => by dsimp only; rw [show (a : ℤ) • (axesAt X γ id i).deg = _ from (map_zsmul e.degree ..).symm]; exact ⟨_, q i⟩) fun j l =>
      Order.le _ (Order.zero _) fun i => (sub_eq_zero.2 ((dims i j l).2.trans (by rw [dim_twist, add_smul]))).le
  have s : SmallFrom (bdd S γ) g (axesAt X γ id) ⟨N⟩ := fun j l => Order.le _ (h.small j l) fun i => (dims i j l).1.le
  rw [(f.tendsto_value m).limUnder_eq]
  refine (tendsto_nhds_unique (m.tendsto f.small) ((((m.tendsto h.small).add (nul_abs_iff_tendsto.1 (m.sub absorbs a₁ (a₁.regular.1 h.regular) s))).sub
    (nul_abs_iff_tendsto.1 (m.sub absorbs a₂ (a₁.regular.1 h.regular) s))).congr fun i => ?_)).trans (by simp)
  simp only [twist_eq, add_smul, id]; ring

variable (γ μ G P) in
def Lost : Prop := ∀ g : ℤ, G ≤ g → value γ g μ (reps X γ P) = 0

theorem Lost.mono (h : Lost γ P μ G) {G'} (l : G ≤ G') : Lost γ P μ G' := fun g _ => h g (by omega)

variable (γ μ G) in
structure Ready : Prop where
  gauge : Gauge γ μ
  divides : ∃ a ≤ G, S.Divides a
  room : S.room ≤ G
  follows : Follows (X := X) γ G (∅ : Problem S F Unit) fun _ => ∅
  lost : Lost γ (fun _ => (∅ : Problem S R Unit)) μ G

theorem Ready.mono (h : Ready γ μ G) {G'} (l : G ≤ G') : Ready γ μ G' :=
  ⟨h.gauge, h.divides.imp fun _ => .imp_left l.trans', h.room.trans l, h.follows.mono (by omega), h.lost.mono l⟩

variable [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections] [DecidableEq α]

theorem exists_smoothed (h : γ.RegularFrom a₀ W) {a g : ℕ} (ha : S.room ≤ a) (hg : a₀ + 2 * S.room ≤ g) {δ : ℕ → ℝ} (m : ∀ j, δ j ∈ Set.Ioc 0 1) (l) :
    ∃ N > 0, ∃ W', γ.IsSmoothed S.room W (steps a g δ l) N W' := by
  have ne (l) : steps a g δ l ≠ [] := List.ne_nil_of_length_eq_add_one (length_steps ..)
  refine h.exists_smoothed (ne l) ?_ ?_
  · induction l with
    | zero => exact show _ ≤ g by omega
    | succ l ih => exact ih.trans_eq (congrArg _ (List.getLast_cons (ne l)).symm)
  · induction l with
    | zero => exact List.forall_mem_singleton.2 ⟨by omega, m _⟩
    | succ l ih => exact List.forall_mem_cons.2 ⟨⟨by omega, m _⟩, ih⟩

theorem Ready.remove (r : Ready γ μ G) (h : γ.RegularFrom a₀ W) (l : a₀ ≤ G) {a : ℕ} (l₁ : a₀ + S.room ≤ a) (l₂ : 2 * S.room ≤ a)
    (H : ∀ δ ∈ Set.Ioc 0 1, ∀ N > 0, ∀ W', γ.IsSmoothed S.room W [(a, δ)] N W' → Lost γ (γ.chosenLift W') μ G) : Lost γ (γ.chosenLift W) μ (G + a) := by
  refine (add_right_surjective (a : ℤ)).forall.2 fun g le => ?_
  obtain ⟨b, _, d⟩ := r.divides
  have := r.room
  obtain ⟨grid, C, t, high⟩ := r.gauge.isTest (g + a)
  choose! N pos W' s using fun δ (m : δ ∈ Set.Ioc 0 1) => h.exists_smoothed (steps := [(a, δ)]) (by simp) l₁ (List.forall_mem_singleton.2 ⟨l₂, m⟩)
  rw [← (((follows_of_regularFrom h).mono (by omega)).tendsto_value r.gauge).limUnder_eq]
  refine tendsto_nhds_unique (h.tendsto_jets l₁ l₂ t (fun b m k => le_trans (mod_cast by omega) (high b m k)) s) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with δ m
  rw [(r.follows.mono (by omega)).shift d (by omega) a r.gauge, ((follows_of_regularFrom (s δ m).1).mono (by omega)).shift d (by omega) a r.gauge, r.lost g (by omega),
    H δ m _ (pos δ m) _ (s δ m) g (by omega)]
  simp

theorem Ready.remove_block (r : Ready γ μ G) (h : γ.RegularFrom a₀ W) (le : a₀ ≤ G) {a g : ℕ} (ha : S.room ≤ a) (hg : a₀ + 2 * S.room ≤ g) (l : ℕ)
    (H : ∀ δ : ℕ → ℝ, (∀ j, δ j ∈ Set.Ioc 0 1) → ∀ N > 0, ∀ W', γ.IsSmoothed S.room W (steps a g δ l) N W' → Lost γ (γ.chosenLift W') μ G) :
    Lost γ (γ.chosenLift W) μ (G + l * (a + a) + g) := by
  induction l generalizing G with
  | zero => exact (r.remove (a := g) h le (by omega) (by omega) fun δ m => H (fun _ => δ) fun _ => m).mono (by omega)
  | succ l ih =>
    refine (ih (r.mono (G.le_add_right (a + a))) (by omega) fun δ m N pos W' s => r.remove s.1 r.room (by omega) (by omega) fun d k N' pos' W'' s' =>
      H (update δ (l + 1) d) (by grind) _ (mul_pos pos pos') W'' ?_).mono (le_of_eq (by ring))
    rw [steps, update_self, steps_congr (δ' := δ) l (by grind)]
    exact s.trans s'

variable [AlgClosed R]

variable (S γ a₀) in
structure Cyc where
  {α : Type}
  [fintype : Fintype α] [dec : DecidableEq α]
  W : Problem S F α
  regular : γ.RegularFrom a₀ W

attribute [instance] Cyc.fintype Cyc.dec

variable (S F) in
private abbrev Choice := Thick × ℕ × ∀ α : Type, Problem S F α

private theorem exists_lost_honest {D : Type 1} (k : ℕ) {D' : Type 1} (π : D → D') (δ : ℕ → D → Choice F S) (onto : ∀ d (t : ℕ → Choice F S), ∃ x, π x = d ∧ ∀ n, δ n x = t n)
    (μ : D' → ℕ → (S.var Qbar).Rep R → ℝ) (r : ∀ d, Ready γ (μ d) G) (W : D' → Cyc S γ a₀)
    (h : VanishesAfterConvolutions γ (μ <| π ·) k (.pi fun _ => nullVolumeOrder S γ) (join fun d => reps _ γ (γ.chosenLift (W (π d)).W))) : ∃ G, ∀ d, Lost γ (γ.chosenLift (W d).W) (μ d) G := by
  induction k generalizing D' δ a₀ with
  | zero =>
    obtain ⟨j, h⟩ := eventually_atTop.1 h
    refine ⟨j.toNat, fun d g l => ?_⟩
    obtain ⟨d, rfl, -⟩ := onto d default
    exact (nul_abs_iff_tendsto.1 (h g (by omega) d)).limUnder_eq
  | succ k ih =>
    obtain ⟨a, ha, H⟩ := ((eventually_ge_atTop S.room).and (eventually_block S γ)).exists
    obtain ⟨l, H⟩ := H.exists
    obtain ⟨B⟩ := H (Prod.snd : D × ℕ → ℕ) (fun x => (δ 0 x.1).1) fun x => (δ 0 x.1).1.2
    have reg {a₀} (W : D → Cyc S γ a₀) : (join fun d => reps (S.var Qbar) γ (γ.chosenLift (W d).W)).Regular (.pi fun _ => nullVolumeOrder S γ) (axesAt _ γ Prod.snd) :=
      eventually_atTop.2 ⟨a₀, fun j l d => (follows_of_regularFrom (W d).regular).regular j l⟩
    have small {a₀} (W : D → Cyc S γ a₀) : (join fun d => reps (S.var Qbar) γ (γ.chosenLift (W d).W)).Small (.pi fun _ => bdd S γ) (axesAt _ γ Prod.snd) :=
      eventually_atTop.2 ⟨a₀, fun j l d => (follows_of_regularFrom (W d).regular).small j l⟩
    have real {a₀} (W : Cyc S γ a₀) (i) : ∃ ι, Realises (reps (S.var Qbar) γ (γ.chosenLift W.W) i) (Omega.Sub.of (γ.n i) (AlgHom.id Qbar R) (γ.chosenLift W.W i)).val ι := by
      rw [show (Omega.Sub.of (γ.n i) (AlgHom.id Qbar R) (γ.chosenLift W.W i)).val = _ from (solutions_eq ..).trans (congrArg _ (Set.image_id _))]
      exact realises_rep _ _ ((γ.lifts_honest_of_countable W.regular.countable).finite i)
    obtain ⟨g, hg, ⟨Z, z, n⟩, dies, r₁, s₁⟩ := ((eventually_ge_atTop (a₀ + 2 * S.room)).and ((B.near_tower (fun x : D × ℕ => real (W (π x.1)) x.2) (reg (W <| π ·))).and
      (tendsto_natCast_atTop_atTop.eventually ((h _ B.swap.kernel).and ((B.swap.kernel.regular (reg (W <| π ·))).and (B.swap.kernel.small_conv (small (W <| π ·)))))))).exists
    have this (x : D' × Choice F S) : ∃ N > 0, ∃ W', γ.IsSmoothed S.room (W x.1).W (steps a g x.2.1 l) N W' ∧
        (0 < x.2.2.1 → γ.IsSmoothed S.room (W x.1).W (steps a g x.2.1 l) x.2.2.1 (x.2.2.2 _) → W' = x.2.2.2 _) := by
      by_cases c : 0 < x.2.2.1 ∧ γ.IsSmoothed S.room (W x.1).W (steps a g x.2.1 l) x.2.2.1 (x.2.2.2 _)
      · exact ⟨_, c.1, _, c.2, fun _ _ => rfl⟩
      · obtain ⟨N, p, W', s⟩ := exists_smoothed (W x.1).regular ha hg x.2.1.2 l
        exact ⟨N, p, W', s, fun a b => (c ⟨a, b⟩).elim⟩
    choose N pos W' s eq using this
    let C (x : D' × Choice F S) : Cyc S γ S.room := ⟨W' x, (s x).1⟩
    suffices h : _ by
      obtain ⟨G', h⟩ := ih (fun d => (π d, δ 0 d)) (δ <| · + 1) (fun d t => (onto d.1 (Nat.rec d.2 fun n _ => t n)).imp fun _ h => ⟨Prod.ext h.1 (h.2 0), fun _ => h.2 _⟩)
        (μ ·.1) (r ·.1) C h
      refine ⟨_, fun d => ((r d).mono (G' := G + G' + a₀) (by omega)).remove_block (W d).regular (by omega) ha hg l fun t m N p V s => ?_⟩
      classical
      have := eq (d, ⟨t, m⟩, N, update (fun _ => ∅) _ V) p
      simp only [update_self] at this
      exact this s ▸ (h _).mono (by omega)
    let ι (x : D × ℕ) : Jets.Idx := .of (Fin (N (π x.1, δ 0 x.1) * S.volume (γ.n x.2) ^ (l + 1)))
    have c (x) : (Fintype.card (ι x) : ℝ) = N (π x.1, δ 0 x.1) * S.volAt (γ.n x.2) ^ (l + 1) := by simp [ι, S.cast_volume, Blocks.volAt]
    have p (x) := pow_pos (γ.volAt_pos S x) (l + 1)
    have q (x) : (0 : ℝ) < Fintype.card (ι x) := c x ▸ mul_pos (Nat.cast_pos.2 (pos _)) (p _)
    have o : (Order.pi fun _ => nullVolumeOrder S γ).times (Fintype.card <| ι ·) = (Order.pi fun _ => nullVolumeOrder S γ).times fun x => S.volAt (γ.n x.2) ^ (l + 1) := Order.ext fun f => by
      rw [Order.times_iff _ q, Order.times_iff _ fun _ => p _]
      refine forall_congr' fun d => ?_
      have : (0 : ℝ) < N (π d, δ 0 d) := Nat.cast_pos.2 (pos _)
      exact ⟨fun h => Order.le _ (Order.mul _ this.le h) fun _ => le_of_eq (by simp only [c]; field),
        fun h => Order.le _ (Order.mul _ (inv_pos.2 this).le h) fun _ => le_of_eq (by simp only [c]; ring)⟩
    refine VanishesAfterConvolutions.of_pow (fun _ => (r _).gauge) ?_ q suits (reg fun d => C (π d, δ 0 d)) (small fun d => C (π d, δ 0 d))
    have this (x) := (s x).2 (.id ..)
    simp only [length_steps] at this
    choose u t using this
    rw [o]
    refine dies.near (fun _ => (r _).gauge) (suits.times fun _ => p _) (n.trans (.symm (near_of_gap (M := Family.pow _ ι)
      (fun x => (real (C (π x.1, δ 0 x.1)) x.2).choose_spec.pow _) z (fun x => (u (π x.1, δ 0 x.1) x.2).map (AlgHom.id Qbar R)) (eventually_atTop.2 ⟨S.room, fun j k => ?_⟩)))) r₁ s₁
    exact (Order.times_iff _ fun _ => p _).2 fun d => (Order.times_iff _ (γ.volAt_pos S)).2 ⟨_, t (π d, δ 0 d) (fun _ => j) fun _ => mod_cast k, fun i =>
      le_of_eq (by beta_reduce; rw [S.cast_volume, pow_succ _ (l + 1), div_div]; rfl)⟩

instance : Spaced (X.O.times R R) := ⟨fun g => have := Module.Finite.iff_fg.2 (X.fg_deg g)
  Rep.Space.congr ⟨inferInstance, inferInstance⟩ ((Rep.powerEquiv R R (X.deg g)).symm ≪≫ₗ X.O.timesPart R R g)⟩

omit [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections] [AlgClosed R] in
variable (X R) in
theorem exists_unit (u) : ∃ f : X.O.times R R ⟶ rep X u (∅ : Problem S R Unit), Bijective f.hom := by
  obtain ⟨Q, _, q, rfl⟩ := exists_realises_top R Unit X
  obtain ⟨u, b⟩ := q.exists_bijective (realises_rep _ u Set.finite_empty).choose_spec (by simp [sols])
  exact ⟨Rep.piLift (fun _ => 𝟙 _) ≫ u, b.comp (Equiv.funUnique Unit _).symm.bijective⟩

theorem exists_lost {D : Type 1} (μ : D → ℕ → (S.var Qbar).Rep R → ℝ) (m : ∀ d, Gauge γ (μ d)) {k}
    (h : ∀ (D' : Type 1) (p : D' → D) o b (E : Family (S.var Qbar) R (D' × ℕ)), Suits S γ o b → E.EventuallyRegularSections (axesAt _ γ Prod.snd) → E.Small b (axesAt _ γ Prod.snd) →
      VanishesAfterConvolutions γ (μ <| p ·) k o E) (line : VanishesAfterConvolutions γ μ 0 (.pi fun _ => nullVolumeOrder S γ) ⟨fun _ => (S.var Qbar).O.times R R⟩) (a₀) : ∃ G, ∀ d (W : Cyc S γ a₀), Lost γ (γ.chosenLift W.W) (μ d) G := by
  let E := reps (S.var Qbar) γ fun _ => (∅ : Problem S R Unit)
  have eq : lifted (S.var Qbar) γ (∅ : Problem S F Unit) = E := by simp only [lifted, Problem.map, Set.image_empty, E]
  choose u b using fun i => exists_unit R (S.var Qbar) (S.units (γ.n i))
  have n : Near (.pi fun _ => nullVolumeOrder S γ) (axesAt _ γ Prod.snd) ⟨fun _ => (S.var Qbar).O.times R R⟩ (join fun _ : D => E) := .of_bijective (u ·.2) (b ·.2)
  have good : E.EventuallyRegularSections (axesAt _ γ id) := .of_cone (s := γ.stages S) ((eventually_good_structureSheaf _ _).mono fun j h i v => (Mod.good_congr (u i).mod (b i)).1 (ClassSpace.Line.good_copies _ (h i v)))
  have dims (j) := eq ▸ tendsto_dim (S.var Qbar) γ (Set.finite_empty (α := S.Mark × (Unit → F))) j
  have lost := line.near m suits n (n.regular.2 (good.regular.mono fun _ h _ => h)) ((n.mono suits.le).small.2 (.of_forall fun j _ => bdd_of (dims j)))
  obtain ⟨G, room, d, H⟩ := ((eventually_ge_atTop S.room).and (S.eventually_divides.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_forall_ge_atTop.2 (lost.and (good.regular (o := nullVolumeOrder S γ))))))).exists
  have ready (x) : Ready γ (μ x) G := ⟨m x, ⟨G, le_rfl, d⟩, room, ⟨fun _ => Set.finite_empty, by simp, fun j _ => dims j, fun j l =>
    tendsto_nhds_unique (eq ▸ tendsto_defect (S.var Qbar) γ (Set.finite_empty (α := S.Mark × (Unit → F))) j) ((nul_iff_tendsto fun _ => defect_nonneg ..).1 (H j l).2)⟩,
    fun g l => (nul_abs_iff_tendsto.1 ((H g l).1 x)).limUnder_eq⟩
  exact (exists_lost_honest (D := (D × Cyc S γ a₀) × (ℕ → Choice F S)) _ Prod.fst (fun n x => x.2 n) (fun d t => ⟨(d, t), by simp⟩) (μ ·.1) (ready ·.1) Prod.snd
    (Regular.vanishesAfterConvolutions_of_regular (fun _ => m _) (h _ _) (eventually_atTop.2 ⟨a₀, fun j l d => (follows_of_regularFrom d.1.2.regular).regular j l⟩) suits
      (eventually_atTop.2 ⟨a₀, fun j l d => (follows_of_regularFrom d.1.2.regular).small j l⟩))).imp fun _ h d W => h (d, W)

end GaussianVarieties.Class
