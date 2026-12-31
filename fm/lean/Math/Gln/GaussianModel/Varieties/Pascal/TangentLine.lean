import Gln.GaussianModel.Varieties.Pascal.Defs
import Gln.GaussianModel.Varieties.Pascal.Codes
import Gln.GaussianModel.Varieties.Pascal.Tripods
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.Main
import Gln.GaussianModel.Foundations.Moduli.Invariant.Main

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Moduli Filter Topology Real Setting Ground
open GaussianFoundations.Moduli.Tripod hiding Alike
open Maass.Reduction.ValuationRanks.Valuations (ord)
open RankTwoForms.Integers.Pascal hiding Starts step Tangents nonempty_tangents
open RankTwoForms.Integers.Pascal.Matching (Similar close_value close_embed close_of_similar)

instance instNeBotPrimePlaceLikely {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) : (likely D).NeBot :=
  ⟨fun h => by simpa using (exists_of_likely (D := D) (Q := fun _ => False) (by simp [h])).exists⟩

variable [Ground] {ι : Type} [Finite ι] {X : L.Sub ι} {ε q : ℝ}

theorem flow_neutral (t) (h : Neutral X) : flow t X = X := ((flow_spec (constants_le h)).2.2 t).2.1 h
theorem flow_zero (h : Θ.field X) : flow 0 X = X := (flow_spec (galExt.le h)).1
theorem flow_flow (s t) (h : Θ.field X) : flow t (flow s X) = flow (s + t) X := (((flow_spec (galExt.le h)).2.2 s).2.2.1 t).symm

theorem flow_mem (t) (h : Θ.field X) : Θ.field (flow t X) :=
  have k := (flow_spec (galExt.le h)).2.2 t
  galExt.fixed_iff.2 ⟨k.1, fun g => by rw [← k.2.2.2, (galExt.fixed_iff.1 h).2]⟩

theorem eventually_period : ∀ᶠ x in likely Θ.primes, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), Θ.field B → val x.2 (flow (log x.1) B) = val x.2 B :=
  ThetaPeriods.period (Z := .line) ⟨Kbar, ⟨fun z => flow (Flow.line.pos z), constants_le, fun _ _ h => ((flow_spec h).2.2 _).1, fun h => (flow_spec h).1,
    fun _ _ _ h => ((flow_spec h).2.2 _).2.2.1 _, fun h => (flow_spec h).2.1.comp Flow.line.continuous_pos, fun _ _ => flow_neutral _⟩, galExt.le, fun _ => flow_theta _⟩

structure Tangents where
  size : ℕ → ℕ
  V (n) : Rough L (Fin (size n + 1))
  starts (n) : Starts (V n) 0
  mem (n) : (V n).In Θ.field.toClass
  close (ξ) : Same atTop atTop V fun n => ((V n).map (flow ξ ·)).rescale (exp ξ)
  generic (n : ℕ) (t) : ((V n).map (flow t ·)).Near (1 / (n + 1))
  near : ∀ᶠ x in likely Θ.primes, ∀ (n : ℕ) t, ((V n).map fun X => val x.2 (flow t X)).Near (1 / (n + 1))
  moves : ∃ (ι : Type) (_ : Finite ι) (r : InvariantExpression L ι) (s : _), Neutral r.rel ∧ r.p.t = 1 ∧ ¬Neutral (r.shadow (.lim atTop V) s)

private theorem same_trans {I J K : Type} {ι : I → Type} {κ : J → Type} {μ : K → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (μ i)]
    {l l''} {l' : Filter J} [l'.NeBot] {U : ∀ i, Rough L (ι i)} {V : ∀ i, Rough L (κ i)} {W : ∀ i, Rough L (μ i)} (h : Same l l' U V) (k : Same l' l'' V W) :
    Same l l'' U W := fun _ p =>
  let ⟨δ, d, H⟩ := close_trans p
  ((h δ d).curry.prod_mk (k.symm δ d).curry).mono fun _ h => let ⟨_, a, b⟩ := (h.1.and h.2).exists; H a b.symm

theorem nonempty_tangents : Nonempty Tangents := by
  obtain ⟨c, code⟩ := Ground.exists_curve
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : Θ.field X :=
    c.alg_le Θ.field.closed (fun _ _ _ k => Θ.constants_le (c.C.neutral k)) (fun g z => Θ.field.perm_mem g (code z ▸ Θ.mem _)) a
  have raw {ι : Type} [Finite ι] {X : L.Sub ι} (t) (a : c.Alg X) : flow t X = c.flow t X := by
    refine c.alg_ext ((flow t).toPartialRankEmbedding.restrict fun _ _ _ a => galExt.le (mem a)) _
      (fun X k => (flow_neutral _ (c.C.neutral k)).trans (c.tr_const k).symm) (fun g z => show flow t _ = _ from ?_) a
    rw [Curve.tr_perm, Curve.tr_code, code, code, (flow t).map_perm g (galExt.le (Θ.mem _)), flow_theta]; rfl
  have pos (n : ℕ) : 0 < 1 / (n + 1 : ℝ) := by positivity
  have tr {ι : Type} [Finite ι] {V : Rough L ι} (h : V.In c.Alg) ξ : V.map (flow ξ ·) = V.map (c.flow ξ ·) := h.map_congr fun _ => raw ξ
  choose N V starts alg near close using fun n => Tangent.exists_starts c (pos n)
  have same : Same atTop c.stages V (c.tripod · c.self) := fun ε p => by
    obtain ⟨δ, d, trans⟩ := close_trans p
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d).prod_mk ((Tangent.moved_self c).cauchy δ d).curry).mono fun n h => ?_
    obtain ⟨_, a, b⟩ := ((close n.1).and h.2).exists
    exact trans (a.mono (pos _) h.1) b.symm
  refine ⟨N, V, fun n => have s := starts n; ⟨s.1, s.2, s.3⟩, fun n => (alg n).map (f := id) fun _ => mem, fun ξ => ?_, 
    fun n t => tr (alg n) t ▸ near n L _ ((Tangent.moved_self c).shift t), ?_, ?_⟩
  · refine same_trans (same_trans same (sameTangent_iff_same.1 ((Tangent.moved_self c).sameTangent_shift ξ))) (Same.rescale (.symm ?_) (exp_pos ξ))
    convert same.map_of_in (F := c.field) alg c.alg_tripod (c.translation ξ) using 2
    exacts [tr (alg _) ξ, c.tripod_eq_map_tripod_self _ _ (c.flow ξ) fun _ _ => rfl]
  · obtain ⟨s, t, ne⟩ := Θ.exists_ne
    filter_upwards [(ThetaPeriods.unramified Θ (Θ.mem s) (Θ.mem t)).eventually_const_lt (dist_pos.2 ne)] with x ne n ξ
    have moves : Moved c (c.place x.2) := .of_ne_top (c.isRegular_place _) fun h => by
      have : val x.2 (c.tr _ _) = val x.2 _ := h.ge (Subgroup.mem_top (Flow.line.real (s - t))) (c.A (Flow.line.real t)) (c.alg_code _)
      rw [Curve.tr_code, code, code] at this; simp_all
    rw [← Rough.map_map (flow ξ ·) (val x.2 ·), tr (alg n)]; exact near n _ _ (moves.shift ξ)
  obtain ⟨_, _, X, ξ, m, ne⟩ := c.flowing_moduli.moves
  contrapose! ne
  rw [← raw _ (c.moduli_le m), flow_neutral _ (TripodRankType.field_le (k := c.consts) (M := constants L) (fun _ _ _ => c.C.neutral) (fun ι _ r k s => ?_) m)]
  have a := c.moduli_le (TripodRankType.shadow_mem r k s)
  have n : Neutral (flow (-log r.p.t) (r.shadow (c.tangentType c.self) s)) := by
    rw [raw _ a, c.flow_shadow r k]; rw [same.lim_eq] at ne
    exact ne ι _ _ s (c.C.neutral k) (by simp [exp_log r.p.pos, r.p.pos.ne'])
  exact ((flow _).eq_iff (constants_le n) (galExt.le (mem a))).1 (flow_neutral _ n) ▸ n

def pascal (l : ℝ) (n : ℕ) : Rough L (Fin (n + 1)) := Matching.line _ ((levels matrices).frame l) 1

omit [Ground] in
theorem eventually_unit (e : 0 < ε) (o : 0 < q) : ∀ᶠ n : ℕ in atTop, q ∈ Set.Ioc 0 (ε * Nat.card (Fin (n + 1))) := by
  simpa [o] using ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop e).eventually_ge_atTop q

theorem pascal_close (o : 0 < q) (e : 0 < ε) : ∀ᶠ n : ℕ × ℕ in atTop ×ˢ atTop, ∀ p v, 0 < ord (matrices.splitting.div p) v →
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib v) Ω), ∀ l > 0,
      ((pascal l n.1).map fun X => j (val v X)).Close ε (((pascal (q * l) n.2).map fun X => j (val v X)).rescale q) := by
  obtain ⟨δ, d, value⟩ := close_value L e
  obtain ⟨η, p, close⟩ := (Matching.isLine matrices.primes fun _ => rfl).close δ d
  have h {q} (o : 0 < q) := (eventually_unit d o).and (eventually_unit (ε := η) p o)
  filter_upwards [(h one_pos).prod_mk (h (one_div_pos.2 o))] with n ⟨a, b⟩ _ v u Ω _ _ j l pos
  have s := (levels matrices).scale_width pos; have s' := (levels matrices).scale_width (mul_pos o pos)
  rw [← Rough.map_rescale, show (pascal (q * l) n.2).rescale q = Matching.line _ ((levels matrices).frame (q * l)) (1 / q) by
    simp only [pascal, Matching.line, Rough.rescale, mul_div_assoc', div_mul_eq_mul_div _ q]]
  exact value (j.toPoint.comp (point v)) (close _ _ _ _ (by rwa [s]) (by rw [s']; positivity) a.2 b.2 (by rw [s, s']; field_simp; simp [p.le]))
    ((near_val _ u d a.1).map j.toEmb) ((near_val _ u d b.1).map j.toEmb)

namespace Tangents
variable (T : Tangents)

def Good (v : L.Place) : Prop := ∀ (n : ℕ) t, ((T.V n).map fun X => val v (flow t X)).Near (1 / (n + 1))

theorem close_val (s) (e : 0 < ε) : ∀ᶠ n : ℕ × ℕ in atTop ×ˢ atTop, ∀ v, T.Good v → ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib v) Ω) (t),
    ((T.V n.1).map fun X => j (val v (flow t X))).Close ε (((T.V n.2).map fun X => j (val v (flow (s + t) X))).rescale (exp s)) := by
  obtain ⟨δ, d, value⟩ := close_value L e
  obtain ⟨η, p, embed⟩ := close_embed Θ.field d
  have o : 0 < min (δ * exp s) (δ / exp s) := by positivity
  have small {ε : ℝ} (p : 0 < ε) := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p
  filter_upwards [T.close s η p, (small d).prod_mk (small o)] with n c l v near Ω _ _ j t
  have c := embed ((flow t).restrict galExt.le) (T.mem _) (((T.mem _).map fun _ => flow_mem s).rescale _) c
  simp only [PartialFieldEmb.restrict_apply] at c
  rw [Rough.map_rescale, Rough.map_map, (T.mem n.2).map_congr fun _ => flow_flow s t] at c
  exact value (j.toPoint.comp (point v)) c (((near _ t).of_le (by positivity) l.1).map j.toEmb)
    ((((near _ (s + t)).of_le (by positivity) l.2).rescale o (exp_pos s) (by simp [div_le_iff₀, exp_pos]) ((le_div_iff₀ (exp_pos s)).1 (by simp))).map j.toEmb)

theorem exists_shift (e : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ x in likely Θ.primes, T.Good x.2 → 0 < ord (matrices.splitting.div x.1) x.2 →
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding (Fib x.2) Ω), ∃ ω, ∀ a,
      ((pascal (exp a) n).map fun X => j (val x.2 X)).Close ε ((T.V n).map fun X => j (val x.2 (flow (ω + a) X))) := by
  obtain ⟨δ, d, H⟩ := close_of_similar e
  obtain ⟨N, late⟩ := eventually_atTop_prod_self.1 (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ (pascal_close one_pos d).and (T.close_val 0 d))
  filter_upwards [eventually_ge_atTop N] with n large
  filter_upwards [eventually_period] with ⟨p, v⟩ period u o Ω _ _ j
  have pack : (⊤ : SubField Ω).HasPackings := Matching.hasPackings_of (j := j) fun ι _ _ => let ⟨_, h, n⟩ := World.exists_packing (L := L) ι
    ⟨_, GaussianFoundations.PPoint.isPacking (C := Neutral) (P := ⊤)
      ⟨fun X => val v X, le_top, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _, fun f _ => val_map v f⟩ n h, trivial⟩
  let U (l n) := (pascal l n).map fun X => j (val v X)
  let V (t n) := (T.V n).map fun X => j (val v (flow t X))
  have a {q l} (h : 0 < q) (k : 0 < l) : Same atTop atTop (U l) fun n => (U (q * l) n).rescale q := fun _ e => (pascal_close h e).mono fun _ c => c p v o j l k
  have b (s t) : Same atTop atTop (V t) fun n => (V (s + t) n).rescale (exp s) := fun _ e => (T.close_val s e).mono fun _ c => c _ u j t
  replace a {q l} (h : 0 < q) (k : 0 < l) : Similar q (U l) (U (q * l)) := ⟨h, by simpa using a one_pos k, by simpa using a one_pos (mul_pos h k), a h k⟩
  replace b (s t) : Similar (exp s) (V t) (V (s + t)) := ⟨exp_pos s, by simpa using b 0 t, by simpa using b 0 (s + t), b s t⟩
  have per : V (log p + 0) = V 0 := funext fun n => (T.mem n).map_congr fun X m => by rw [add_zero, period _ _ m, flow_zero m]
  obtain ⟨q, s⟩ := Similar.exists_of_char (U := U 1) (V := V 0) pack p.2
    (by convert a (prime_pos p) one_pos using 1; funext n; exact (congrArg (Rough.map · (j ·)) (val_line o _ one_pos)).symm)
    (by simpa only [per, exp_log (prime_pos p)] using b (log p) 0)
  refine ⟨-log q, fun t => H (U := U (exp t)) (V := V (-log q + t)) n pack ?_ fun m h =>
    have c := late n m large (large.trans h); ⟨by simpa using c.1 p v o j _ (exp_pos t), by simpa only [exp_zero, zero_add, Rough.rescale_one] using c.2 _ u j _⟩⟩
  convert ((a (inv_pos.2 (exp_pos t)) (exp_pos t)).trans pack (by rwa [inv_mul_cancel₀ (exp_ne_zero t)])).trans pack (b (-log q + t) 0) using 1
  · have := s.1; rw [exp_add, exp_neg, exp_log this]; field_simp
  · rw [add_zero]

def line (n : ℕ) (ξ : ℝ) (m : Mark) : L.Sub Unit := flow ξ (first (T.V n) 0 m)

theorem first_mem (n m) : Θ.field (first (T.V n) 0 m) := Class.comap _ (stepOf_mem (T.mem n) m)

theorem first_flow (n ξ) : first ((T.V n).map (flow ξ ·)) 0 = T.line n ξ := funext (first_map (T.mem n) ((flow ξ).restrict galExt.le).toPHom)

theorem starts_flow (n ξ) : Starts ((T.V n).map (flow ξ ·)) 0 :=
  have s := T.starts n; ⟨by simp [Rough.map, s.zero], s.unit, by simp [Rough.map, s.one]⟩

theorem cauchy (ξ) (pos : 0 < ε) : ∀ᶠ n : ℕ × ℕ in atTop ×ˢ atTop, Alike ε (T.line n.1 ξ) (T.line n.2 ξ) := by
  obtain ⟨δ, d, H⟩ := alike_of_close pos
  refine ((same_trans (T.close 0) (T.close 0).symm).map_of_in T.mem T.mem ((flow ξ).restrict galExt.le) δ d).mono fun n h => ?_
  simpa only [first_flow] using H (T.starts_flow _ ξ) (T.starts_flow _ ξ) h

theorem alike_val (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ x in likely Θ.primes, ∃ ω, ∀ a, Alike ε (fun m => val x.2 (Pascal.line matrices a (fold m))) (val x.2 <| T.line n (ω + a) ·) := by
  obtain ⟨δ, d, H⟩ := alike_of_close (half_pos pos)
  filter_upwards [T.exists_shift d, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (u := ε / 8) (by positivity)] with n shift small
  have above : ∀ᶠ x in likely Θ.primes, 0 < ord (matrices.splitting.div x.1) x.2 := by
    rw [primes_eq]; exact likely_order_pos.mp (likely_of_ae (.of_forall fun p =>
      (MeasureTheory.withDensity_absolutelyContinuous ..).ae_le ((RankTwoForms.ae_ord_eq_order (matrices.splitting.div p)).mono fun _ e h => e.ge.trans_lt' h)))
  filter_upwards [shift, T.near, above] with ⟨p, v⟩ shift near o
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Tripod.exists_complete (Fib v)
  refine (shift near o j).imp fun ω close a => ?_
  obtain ⟨i, s, e⟩ := exists_first (κ := Fin (n + 1)) ((levels matrices).frame (exp a))
  have like : Alike (ε / 2) (first ((pascal (exp a) n).map (val v ·)) i) (first (((T.V n).map (flow (ω + a) ·)).map (val v ·)) 0) := by
    have e {κ : Type} [Finite κ] (V : Rough (Fib v) κ) i m : first (V.map (j.toSpec ·)) i m = j (first V i m) := by simp [first, stepOf_map]
    have := H (starts_map (starts_map s (val v)) j.toSpec) (starts_map (starts_map (T.starts_flow n _) (val v)) j.toSpec) (close a)
    exact ⟨fun _ _ m k K => by simpa only [e, meet_emb] using! this.1 m k (j K), fun _ _ m k K => by simpa only [e, meet_emb] using! this.2 m k (j K)⟩
  have unit : 1 / (n + 1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by positivity, div_le_self zero_le_one (by simp)⟩
  have fit : (1 : ℝ) ∈ Set.Ioc 0 (1 / (n + 1 : ℝ) * Nat.card (Fin (n + 1))) := by simp [n.cast_add_one_ne_zero]
  have left := dist_first s (val v) (Matching.near_line _ unit.1 fit) (near_val _ o unit.1 fit) unit
  have right := dist_first (T.starts_flow n (ω + a)) (val v) (T.generic n _) (near n _) unit
  simp only [e, first_flow] at left right
  exact (((Alike.of_dist left).trans like).trans (Alike.of_dist right).symm).mono (by linarith)

end Tangents

theorem meet_map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {N : SubField Ω} (σ : PartialFieldEmb N Ω') {l : ι → Site} {A K} (a : ∀ i, N (A i)) (k : N K) : meet l (σ <| A ·) (σ K) = meet l A K := by
  choose A e using fun i => N.exists_incl (a i); obtain ⟨K, rfl⟩ := N.exists_incl k
  rw [← funext e, meet_emb]; exact meet_emb σ.toSitedFieldEmbedding

theorem Tangents.tendsto_meet (T : Tangents) (l : ι → Site) (ξ : Site → ℝ) (m : ι → Mark) {K} (k : Neutral K) :
    Tendsto (fun n => meet l (fun a => T.line n (ξ (l a)) (m a)) K) atTop (𝓝 (meet l (fun a => Pascal.line matrices (ξ (l a)) (fold (m a))) K)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (Nat.card ι)
  filter_upwards [T.alike_val d] with n like
  have mem t a : Θ.field (T.line n t (m a)) := flow_mem _ (T.first_mem n _)
  have a := tendsto_loss matrices l ξ (fold <| m ·) k
  rw [← primes_eq] at a
  have b : Tendsto (fun x : PrimePlace L => loss (val x.2) l (fun a => T.line n (ξ (l a)) (m a)) K) (likely Θ.primes) (𝓝 0) := by
    simpa only [loss_eq_dist, sub_self, zero_div] using ((ThetaPeriods.unramified Θ (box_mem fun a => (along_mem (e := part (l a))).2 (mem (ξ (l a)) a))
      ((along_mem (e := part none)).2 (Θ.constants_le k))).const_sub (dist (Sheaf.box fun a => leg (l a) (T.line n (ξ (l a)) (m a))) (base K))).div_const 2
  obtain ⟨⟨p, v⟩, ⟨ω, like⟩, a, b⟩ := (like.and ((a.eventually_lt_const (half_pos pos)).and (b.eventually_lt_const (half_pos pos)))).exists
  have value A := meet_point (l := l) (A := A) (K := K) (point v)
  have le A := meet_le_point (l := l) (A := A) (K := K) (point v)
  simp only [point_apply] at value le; rw [loss, ← value] at a b
  have up := (abs_le.1 (Alike.lines (A := fun j m => val v (Pascal.line matrices (ξ j) (fold m))) (B := fun j m => val v (T.line n (ω + ξ j) m))
    l m (fun j => (like (ξ j)).comp _) (val v K))).1
  have down := (abs_le.1 (Alike.lines (A := fun j m => val v (Pascal.line matrices (ξ j + -ω) (fold m))) (B := fun j m => val v (T.line n (ω + (ξ j + -ω)) m))
    l m (fun j => (like (ξ j + -ω)).comp _) (val v K))).2
  have flowed := meet_map (flow ω) (l := l) (fun a => galExt.le (mem (ξ (l a)) a)) (constants_le k)
  have e t a : flow ω (T.line n t (m a)) = T.line n (ω + t) (m a) := by rw [Tangents.line, flow_flow _ _ (T.first_mem n _), add_comm]; rfl
  simp only [e, flow_neutral _ k, add_add_neg_cancel'_right] at flowed down
  have same := meet_moved matrices l ξ (fold <| m ·) k (-ω) 1
  unfold moved at same; simp only [conj_one] at same
  exact abs_lt.2 ⟨by linarith [le fun a => Pascal.line matrices (ξ (l a) + -ω) (fold (m a))], by linarith [le fun a => T.line n (ω + ξ (l a)) (m a)]⟩

end GaussianVarieties.Pascal
