import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FibreRank
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FieldIndependence

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Jets

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ}

namespace Jets

structure Built (Z : SubsystemClass (Fun K.k)) extends Probe K where
  (F G : Sys (Fun K.k))
  «over» : F.Over K.S.V.const K.S.V.field
  trivial : Trivial K.S.V.const K.S.V.field G
  rank_eq : G.rank = F.rank
  part_eq : sys part kernel = G * Z.whole
  ideal_eq : subsystemClassMk ideal source kernel = Z * full F

theorem Built.source_eq {Z : SubsystemClass (Fun K.k)} (p : Built Z) : sys p.source p.kernel = Z.whole * p.F := by simpa using congrArg whole p.ideal_eq

variable (O B) in
theorem exists_built (m : ℕ) {T : Sys (Fun K.k)} (t : T.Over K.S.V.const K.S.V.field) (F : Sys (Fun K.k)) {Λ : ℝ} (l : 0 < Λ) :
    ∃ p : Built (O.moving B m * full T), p.price = Λ ∧ (F.Over K.S.V.const K.S.V.field → p.F = F) := by
  wlog f : F.Over K.S.V.const K.S.V.field generalizing F
  · exact (this 1 .one).imp fun _ h => ⟨h.1, fun h => (f h).elim⟩
  obtain ⟨H, N, A, S, s, -, h, n, a, e⟩ := (O.moving B m * full T).exists_off Set.countable_empty
  obtain ⟨M, D, U, c, _, m', d, rfl⟩ := F.exists_off s
  obtain ⟨v, -, pos⟩ := O.moving_of_eq B m t e
  obtain ⟨km, fd, p⟩ := Sys.over_sys.1 f
  obtain ⟨C, kc, le, z, -, r⟩ := K.S.V.rich.exists_compl_in (K.S.V.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps fd) km
  have q : (sys C D).rank = exc M D ∧ (sys C D).size = exc M D := by simp [excess_eq_rank_sub_rank_inf₂ C, inf_comm C, z, r, rk_bot]
  obtain ⟨G, kg, le, off, eq⟩ := Petridis.exists_sub_off (Sys.isSub_sys kc le D) s (by sites) (by sites)
  obtain ⟨W, w, g⟩ := exists_on G
  rw [← eq, Sys.rank_sys] at q
  rw [← e]
  refine ⟨⟨⟨S ∪ U ∪ W, (s.union c).union w, H ⊓ M, N ⊓ G, N ⊓ M, A ⊔ D, Λ, by sites, by sites, by sites, by sites, K.S.V.field.inf v.part (K.S.V.le km),
    K.S.V.const.inf v.source kg, K.S.V.const.inf v.source km, Class.sup _ v.kernel fd, inf_le_inf_right _ v.le, inf_le_inf_left _ le, l, ?_⟩, _, sys G D, f,
    ⟨Sys.over_sys.2 ⟨kg, fd, q.1 ▸ p⟩, by rw [Sys.rank_sys, q.1, q.2]⟩, by simp [q], ?_, ?_⟩, rfl, fun _ => rfl⟩
  · rw [excess_inf_sup_of_on_compl₂ n a off (by sites), q.1]; positivity
  · dsimp only; rw [mul_comm, whole_subsystemClassMk, sys_mul n a off (by sites)]
  · rw [full_sys, subsystemClassMk_mul h n a] <;> sites

theorem subsystemClassMk_moving (f : K.Hom L) (m) : f.subsystemClassMap (O.moving B m) = (O.map f).moving B m := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm (Fun.map f.emb (O.prod B.members).source) (Fun.map f.emb (O.prod B.members).kernel)
  rw [← SitedFieldEmbedding.sysMap_sys, Sys.sys_source, ← O.prod_map] at a b
  rw [Origin.moving, Origin.moving, a, b, ← (perm g).map_inf, subsystemClassMk_perm]
  simp

theorem rank_jets_le (p : Probe K) {X : Sys (Fun K.k)} (x : K.S.V.const X.source) :
    (p.jets X).rank ≤ fibre K.S.V.const p.price (subsystemClassMk p.ideal p.source p.kernel * full X) := by
  obtain ⟨N, A, T, -, d, n, a, rfl⟩ := X.exists_off p.countable
  rw [Sys.source_mem_sys] at x
  have n := On.compl n d; have a := On.compl a d
  rw [p.jets_sys x n a, full_sys, subsystemClassMk_mul p.on_ideal p.on_source p.on_kernel n n a, fibre_subsystemClassMk (K.S.V.const.inf p.source_mem x) p.price_pos.le,
    Sys.rank_sys, Probe.value, Hulls.excess_inf_right_of_le₂ inf_le_left]
  exact excess_mono₃ (inf_le_inf_right _ p.part_le) le_rfl

end Jets

namespace Origin.Small
variable {α : Type} [Countable α] (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem exists_built (f : K.Hom L) {X P : α → ℕ → Sys (Fun L.k)} (x : ∀ j, (L.scaled u).Line (X j)) (p : ∀ j, (L.scaled u).Rational (P j))
    (b : ∀ j, ∃ C, ∀ᶠ n in hyperfilter ℕ, (P j n).size ≤ C * (P j n).rank) :
    ∃ (T : (K.scaled u).Frame) (q : ∀ n, Built (O.moving B (u n) * full (T.sys n))), letI V := (O.map f).power B.members u; letI T' := T.map (changes f u)
      (∀ j (m : ℕ), T'.Counts (V ^ m * X j)) ∧ ∀ ε > 0, ∀ s : Finset α, ∀ᶠ n in hyperfilter ℕ,
        dist ((O.spot K.centre B (u n)).share (K.centre.subsystemClassMap (subsystemClassMk (q n).part (q n).source (q n).kernel))) 1 ≤ ε ∧ ∀ j ∈ s,
        letI Z := f.subsystemClassMap (O.moving B (u n) * full (T.sys n) * full (q n).F) * full (X j n * P j n)
        Z.whole.hull L.S.V.const (q n).price / (q n).price ≤ ε ∧ fibre L.S.V.const (q n).price Z ≤ (1 + ε) * O.weight B * T.κ n * Z.whole.rank ∧
          dist ((T'.sys n * (V n * X j n)).hull L.S.V.const (q n).price / T.κ n) ((L.scaled u).vol ((L.scaled u).cls (T'.sys * (V * X j)))) ≤ ε := by
  have (i : ℕ × Finset α) : ∃ F Λ, (K.scaled u).Rational F ∧ 0 < Λ ∧ ∀ j ∈ i.2, Level (O.map f) B u (1 / (i.1 + 1)) Λ (seq f F) (X j) (P j) := by
    obtain ⟨y, pos, l⟩ := ((eventually_gt_atTop 0).and (i.2.eventually_all.2 fun j _ =>
      eventually_level (h.map f) t (changes f u) (x j) (p j) (b j).choose_spec (Nat.one_div_pos_of_nat (n := i.1)))).exists
    obtain ⟨F, box⟩ := (K.scaled u).exists_box fun _ => pos.le
    obtain ⟨S, l⟩ := (i.2.eventually_all.2 fun j m => l j m _ ((changes f u).box box)).exists
    exact ⟨_, _, S.rational.mul box.even.rational, by positivity, seq_mul f _ _ ▸ l⟩
  choose F Λ r pos level using this
  have v := (O.map f).line_power t B.members
  have o (i) : (L.scaled u).Over (seq f (F i)) := (changes f u).over (r i).over
  obtain ⟨T, c⟩ := exists_computes_map (changes f u) (α := α × ℕ × (ℕ × Finset α) × ℕ × ℕ)
    fun i => (v.over.pow i.2.1).mul (((o i.2.2.1).pow i.2.2.2.1).mul ((x i.1).over.mul ((p i.1).over.pow i.2.2.2.2)))
  have κ := T.isPad.unit_pos
  choose q price frame using fun i n => Jets.exists_built O B (u n) (T.over n) (F i n) (mul_pos (pos i) (κ n))
  have share (i) : Tendsto (fun n => (O.spot K.centre B (u n)).share (K.centre.subsystemClassMap (subsystemClassMk (q i n).part (q i n).source (q i n).kernel))) (hyperfilter ℕ) (𝓝 1) := by
    have e := h.tendsto_share K.centre t (.of_forall fun n => (q i n).isOver)
      ((((O.line_power t B.members).mul T.line).rational.mul (r i)).of_eventuallyEq <| (r i).over.mono fun n o => by simp [Built.source_eq, frame i n o])
    rw [tendsto_nhds_unique tendsto_const_nhds (e.congr fun n => show _ = (1 : ℝ) from (div_eq_one_iff_eq (q i n).isOver.whole.pos.ne').2 <| by
      simp only [sub_subsystemClassMk, whole_subsystemClassMk, Built.source_eq, Built.part_eq, Sys.rank_mul, Built.rank_eq, mul_comm (q i n).F.rank])]
    exact O.tendsto_error _ _ _ (.of_forall fun n => by simpa only [SitedFieldEmbedding.subsystemMap_subsys] using! ((q i n).map K.centre.toHom).isOver)
  classical
  obtain ⟨a, lim⟩ := (atTop : Filter (ℕ × Finset α)).exists_seq_tendsto
  obtain ⟨k, top, good⟩ := exists_slow fun m => letI i := a m
    (r i).over.and <| ((share i).eventually (Metric.closedBall_mem_nhds _ (Nat.one_div_pos_of_nat (n := i.1)))).and <| i.2.eventually_all.2 fun j mem =>
      level i j mem _ (by simpa using c (j, 1, i, 0, 0)) (by simpa using c (j, 1, i, 1, 0)) (by simpa using c (j, 1, i, 1, 1))
  refine ⟨T, fun n => q (a (k n)) n, fun j m => Frame.Computes.counts (by simpa using c (j, m, a 0, 0, 0)) ((v.pow m).mul (x j)), fun ε e s => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt e
  filter_upwards [good, (lim.comp top).eventually_ge_atTop (m, s)] with n good ⟨le, sub⟩
  obtain ⟨o, share, good⟩ := good _ le_rfl
  have l : 1 / ((a (k n)).1 + 1) ≤ ε := l.le.trans' (Nat.one_div_le_one_div le)
  refine ⟨l.trans' share, fun j mem => ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := good j (sub mem)
  simp only [price, frame _ n o, map_mul, subsystemClassMk_moving, SitedFieldEmbedding.subsystemMap_full]
  have := h.weight_pos; have := κ n
  exact ⟨g₁.trans l, g₂.trans (mul_le_mul_of_nonneg_right (by rw [h.proper.weight_map, Frame.map_κ]; gcongr) (Sys.rank_nonneg _)), g₃.trans l⟩

theorem exists_movingFatPoint_map (f : K.Hom L) {X P : α → ℕ → Sys (Fun L.k)} (x : ∀ j, (L.scaled u).Line (X j)) (p : ∀ j, (L.scaled u).Rational (P j))
    (b : ∀ j, ∃ C, ∀ᶠ n in hyperfilter ℕ, (P j n).size ≤ C * (P j n).rank) : ∃ T : MovingFatPoint₂ O B u, ∀ j, (T.map f).Line (X j) ∧ (T.map f).Serves (X j * P j) := by
  obtain ⟨S, q, counts, good⟩ := h.exists_built (α := α × ℕ) t f (fun j => x j.1) (fun j => (p j.1).pow j.2) fun j => (b j.1).elim fun C b =>
    ⟨C ^ j.2, b.mono fun _ b => by simpa [mul_pow] using! pow_le_pow_left₀ (rk_nonneg _) b j.2⟩
  have g₀ (n) : Trivial ((K.scaled u).const n) ((K.scaled u).field n) (q n).G := (q n).trivial
  let T : MovingFatPoint₂ O B u := by
    refine ⟨h, t, twist S g₀, fun n => (q n).toProbe, fun n => by simp [Built.part_eq, mul_assoc, mul_comm (S.sys n)], fun z => ?_, fun z => ?_⟩
    · rw [h.error_subsys z t K.centre (.of_forall fun n => (q n).isOver)]
      exact (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (good ε e ∅).mono fun _ => And.left).limUnder_eq
    · have o (n) := (S.over n).mul (q n).over
      simp only [Built.ideal_eq, mul_assoc, ← full_mul, z.freeze_mul_full (O.moving_mem ..) (o _).source, O.freeze_moving]
      rw [O.error_mul_full _ _ _ (.of_forall fun _ => (O.fixed_hamming ..).isOver) (.of_forall fun n => Balls.over_map _ (o n))]
      simpa using h.error_hamming z t le_rfl one_pos
  have serves (j) (m : ℕ) : (T.map f).Serves (X j * P j ^ m) := by
    have r := (x j).rational.mul ((p j).pow m)
    replace good (ε) (e : ε > 0) := (good ε e {(j, m)}).mono fun _ h => h.2 _ (Finset.mem_singleton_self _)
    refine (T.map f).serves_of_le r (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (good ε e).mono fun n g => ?_) fun ε e => ?_
    · have l := ((T.map f).probe n).price_pos.le
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (div_nonneg (Sys.hull_nonneg l) l)]
      simpa only [← Built.ideal_eq, whole_mul, whole_full, SitedFieldEmbedding.subsystemMap_subsys, whole_subsystemClassMk] using! g.1
    · filter_upwards [good ε e, r.over] with n g o
      refine (rank_jets_le _ o.source).trans (le_of_eq_of_le ?_ (g.2.1.trans_eq ?_))
      · rw [← Built.ideal_eq, SitedFieldEmbedding.subsystemMap_subsys]; rfl
      · rw [MovingFatPoint₂.mass_map, MovingFatPoint₂.mass, ← Sys.rank_sys, T.eq]
        simp [T, Built.rank_eq]; ring
  have g : ∀ᶠ n in (L.scaled u).𝒰, Trivial L.S.V.const L.S.V.field (seq f (fun n => (q n).G) n) :=
    .of_forall fun n => ⟨Balls.over_map f (q n).trivial.toOver, by simpa using (q n).trivial.eq⟩
  have e : (T.map f).frame.sys = seq f (fun n => (q n).G) * (S.map (changes f u)).sys := seq_mul ..
  refine ⟨T, fun j => ⟨⟨by simpa using serves j 0, fun m => counts_trivial g e rfl (counts (j, 0) m), Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => ?_⟩,
    by simpa using serves j 1⟩⟩
  have r := ((S.map (changes f u)).line.mul (((O.map f).line_power t B.members).mul (x j))).rational
  filter_upwards [good ε z {(j, 0)}, g, r.over] with n good k o
  rw [MovingFatPoint₂.eq, MovingFatPoint₂.vol, e, mul_assoc (Jets.seq f _), cls_trivial g r, Pi.mul_apply, mul_assoc, mul_assoc]
  exact (k.hull_mul L.S.V.rich o.source (q n).price_pos.le).symm ▸ (good.2 _ (Finset.mem_singleton_self _)).2.2

theorem exists_movingFatPoint {X P : α → ℕ → Sys (Fun K.k)} (x : ∀ j, (K.scaled u).Line (X j)) (p : ∀ j, (K.scaled u).Rational (P j))
    (b : ∀ j, ∃ C, ∀ᶠ n in hyperfilter ℕ, (P j n).size ≤ C * (P j n).rank) : ∃ T : MovingFatPoint₂ O B u, ∀ j, T.Line (X j) ∧ T.Serves (X j * P j) := by
  have e (X) : seq K.id X = X := funext fun n => by rw [Jets.seq, ← (X n).sys_source, SitedFieldEmbedding.sysMap_sys]; simp [Fun.map]
  refine (h.exists_movingFatPoint_map t K.id x p b).imp fun T h j => ?_
  rw [← T.line_map K.id (x j), ← T.serves_map K.id ((x j).over.mul (p j).over), e, e]
  exact h j

end Origin.Small
end RankTwoForms
