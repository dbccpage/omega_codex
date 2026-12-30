import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.HeightScalingEmbedding
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AlmostScalarMatrix
import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Main
import Gln.GaussianModel.AllRanks.Heights.ScalarMatrices

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places Graphs Grand MeasureTheory Filter Topology Real
open Maass (tiltHt)
noncomputable section

variable {L : Lin} [World L] {ι : Type} [Finite ι] {x : Auto L} {V E E' : L.Div} {ε s t : ℝ} {X : L.Sub ι}

theorem corank_map₂ [Sheaves L] (b : Bdl X) (f : Mat ι Unit) : sheafCorank ((sheaf X).map f) = 1 - rk (X.map f) := by rw [sheafCorank_unit, Hom.map_map, sat_sheaf b]

theorem HasZeros.median [Sheaves L] [Places L] (h : HasZeros ε V x) (p : 0 ≤ V) (small : ε ≤ 1 / 16) {A} (a : Bdl A) (d : dist A x.1.graph ≤ ε) :
    sheafCorank ((sheaf A).map .snd) < 1 / 2 ∧ ∫ v, |quantile ((sheaf A).map .snd) (1 / 2) v - order V v| ≤ 36 * ε * ddeg V := by
  obtain ⟨B, b, l, d'⟩ := h.size
  have c : sheafCorank ((sheaf A).map .snd) < 1 / 2 := by rw [corank_map₂ a]; linarith [le_rk_map d]
  refine ⟨c, (integral_median_le (F := (sheaf B).map .snd) (integrable_order V) (order_nonneg V) ?_ c fun v u => ?_).trans ?_⟩
  · rw [Hom.map_map, sat_sheaf b]; linarith [le_rk_map d']
  · rw [← tailOf_eq _ a, ← tailOf_eq _ b]
    linarith [(le_abs_self _).trans (abs_tailOf_sub_le .snd A B v u), dist_triangle_right A B x.1.graph]
  rw [← lenAt_eq_lenMod _ p a, ← lenAt_eq_lenMod _ p b, Hom.map_map, sat_sheaf b, integral_order p, height_map_sheaf _ b]
  nlinarith [lenAt_le_of_dist .snd p d, lenAt_le_of_dist .snd p d', h.le, le_rk_map d', divisor_degree_nonneg p,
    ht_nonneg (X := B ⊓ ker .snd) (Bdl.inf b (Bdl.comap Bdl.bot))]

variable [Arith L]

theorem exists_subbundle_dist_lt (m : intClosure L X) (p : 0 < ε) : ∃ B, (intClosure L B ∧ Bdl B) ∧ dist X B < ε := by
  obtain ⟨Z, N, m⟩ := exists_cover_of_mem m
  obtain ⟨A, a, ⟨_, fin⟩, -, gen⟩ := N.exists_generator
  let K : SubField L := ⟨((intClosure L).toClass ⊓ Bdl).closure, Class.closed_closure _, fun g _ h => by
    obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 h
    exact Class.closure_iff_seq.2 ⟨_, fun n => ⟨(intClosure L).perm_mem g (b n).1, by simpa using (b n).2⟩, ((perm g).continuous.tendsto _).comp t⟩⟩
  exact Metric.mem_closure_iff.1 ((Integers.fieldOf_le (F := K)).2 ⟨fun _ _ _ n => subset_closure ⟨intField_le_closure L ((thetaCode L).constants_le n), Neutral.bdl n⟩,
    fun z => subset_closure ⟨(exists_act_frob N 0).1 (N.act.mem z a), (fin z).1⟩⟩ (gen.ge m)) ε p

variable (L) in
def stretch (t : ℝ) : PartialRankEmbedding ((intClosure L).toClass ⊓ Bdl) L := (frob L t).toPartialRankEmbedding.restrict inf_le_left

theorem stretches (t : ℝ) : Stretches (stretch L t) (exp t) where
  bdl h := h.2
  isBundleCondition h := (bdl_frob_and_ht_frob_eq h.1 h.2 t).1
  copy g _ h := ⟨⟨(intClosure L).perm_mem g h.1, by simpa using h.2⟩, (frob L t).map_perm g h.1⟩
  packing ι _ _ := (World.exists_packing (L := L) ι).imp fun _ h =>
    ⟨h.1, h.2, ⟨intField_le_closure L ((thetaCode L).constants_le h.2), h.2.1⟩, (closedFlow L).neutral t h.2⟩
  pos := exp_pos t
  ht_eq h := (bdl_frob_and_ht_frob_eq h.1 h.2 t).2

def flow (t : ℝ) (x : Auto L) : Auto L := Auto.map (frob L t).toPHom x

section
variable (m : intClosure L x.1.graph)
include m

theorem graph_flow (t) : (flow t x).1.graph = frob L t x.1.graph := Auto.graph_map _ m
theorem flow_mem (t) : intClosure L (flow t x).1.graph := graph_flow m t ▸ (closedFlow L).mem t m
theorem flow_inv (t) : flow t x⁻¹ = (flow t x)⁻¹ := Auto.map_inv _ m
theorem flow_zero : flow 0 x = x := Auto.graph_inj.1 ((graph_flow m 0).trans ((closedFlow L).zero m))

theorem flow_flow (s t) : flow s (flow t x) = flow (s + t) x :=
  Auto.graph_inj.1 (by rw [graph_flow (flow_mem m t), graph_flow m, graph_flow m]; exact ((closedFlow L).add s t m).symm)
end

theorem lenAt_smul (p : 0 ≤ V) (n : 0 ≤ s) (b : Bdl X) (f : Mat ι Unit) : lenAt (s • V) f X = lenMod (fun v => s * order V v) ((sheaf X).map f) :=
  (lenAt_eq_lenMod f (smul_div_nonneg n p) b).trans (lenMod_congr (order_smul p n) _)

def IsFixed (V : L.Div) : Prop :=
  ∀ t, ∀ ε > 0, ∃ᶠ r : ℝ in atTop, ∃ x : Auto L, intClosure L x.1.graph ∧ HasZeros ε (r • V) x ∧ HasZeros ε ((exp t * r) • V) (flow t x)

namespace IsFixed
variable (h : IsFixed V) (p : 0 ≤ V)
include h p

theorem integral_min (pos : 0 < s) {A A'} (a : Moves (stretch L t) A A') :
    ∫ v, min (exp t * (s * order V v)) (A' v) = exp t * ∫ v, min (s * order V v) (A v) := by
  have n := divisor_degree_nonneg p; have i : Integrable (order V) := integrable_order V
  refine (stretches t).integral_min_of_near (i.const_mul s) a fun ε e => ?_
  obtain ⟨δ, δ0, small, l⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 16 by simp)).and
    (ContinuousAt.eventually_lt (f := fun δ => 144 * δ * s * ddeg V) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨r, ⟨x, m, z, z'⟩, big, big'⟩ := ((h t δ δ0).and_eventually ((eventually_ge_atTop s).and (eventually_ge_atTop (s * (4 * s * ddeg V / ε))))).exists
  obtain ⟨B, b, d⟩ := exists_subbundle_dist_lt m δ0
  have r0 := pos.trans_le big
  obtain ⟨k, one, k₁, k₂⟩ : ∃ k : ℕ, (1 : ℝ) ≤ k ∧ k * s ≤ r ∧ r ≤ (k + 1) * s := ⟨⌊r / s⌋₊, mod_cast Nat.floor_pos.2 ((one_le_div pos).2 big),
    (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le⟩
  have key {c : ℝ} (c0 : 0 < c) {F : L.Sheaf Unit}
      (q : sheafCorank F < 1 / 2 ∧ ∫ v, |quantile F (1 / 2) v - order ((c * r) • V) v| ≤ 36 * δ * ddeg ((c * r) • V)) :
      ∫ v, |quantile F (1 / 2) v - k * (c * (s * order V v))| ≤ k * (c * ε) := by
    have := integrable_quantile q.1; have : Integrable (order ((c * r) • V)) := integrable_order _
    calc _ ≤ ∫ v, |quantile F (1 / 2) v - order ((c * r) • V) v| + c * s * order V v :=
          integral_mono_ae (by fun_prop) (by fun_prop) ((order_smul p (mul_pos c0 r0).le).mono fun v o => by
            have := mul_nonneg c0.le (order_nonneg V v)
            refine (abs_sub_le _ (order ((c * r) • V) v) _).trans (add_le_add le_rfl ?_)
            rw [o, abs_le]; constructor <;> nlinarith)
      _ ≤ c * (36 * δ * r * ddeg V + s * ddeg V) := by
        grw [integral_add (by fun_prop) (by fun_prop), q.2, integral_const_mul, integral_order p, map_smul, smul_eq_mul]; linarith
      _ ≤ _ := by
        have two : r ≤ s * (2 * k) := by nlinarith
        have := (div_le_iff₀ e).1 (le_of_mul_le_mul_left (big'.trans two) pos)
        rw [mul_left_comm (k : ℝ)]; gcongr; grw [two]; nlinarith
  have q := z.median (smul_div_nonneg r0.le p) small b.2 ((dist_comm ..).trans_le d.le)
  have q' := z'.median (smul_div_nonneg (by positivity) p) small (bdl_frob_and_ht_frob_eq b.1 b.2 t).1 (by
    rw [graph_flow m, (frob L t).dist_eq b.1 m, dist_comm]; exact d.le)
  exact ⟨k, _, _, mod_cast one, (stretches t).quantile ((twin_sheaf b).map .snd) q.1 q'.1, by simpa using key one_pos (by simpa using q), key (exp_pos t) q'⟩

theorem lenAt_le (pos : 0 < s) (m : intClosure L X) (f : Mat ι Unit) {η} (e : 0 < η) :
    lenAt ((exp t * s) • V) f (frob L t X) ≤ exp t * (η * (s * ddeg V) + lenAt (s • V) f X / η) := by
  have n := divisor_degree_nonneg p; have i : Integrable (order V) := integrable_order V
  have q : 0 ≤ exp t * s := by positivity
  have key {B : L.Sub ι} (b : intClosure L B ∧ Bdl B) : lenAt ((exp t * s) • V) f (frob L t B) ≤ exp t * (η * (s * ddeg V) + lenAt (s • V) f B / η) := by
    have b' := (bdl_frob_and_ht_frob_eq b.1 b.2 t).1
    have r : rk ((frob L t B).map f) = rk (B.map f) := by rw [← (frob L t).map_map f b.1, (frob L t).rk_eq (Class.map _ b.1)]
    rw [lenAt_smul p q b', lenAt_smul p pos.le b.2]
    obtain l | l := le_or_gt (rk (B.map f)) η
    · grw [lenMod_le_rk (i.const_mul _) (.of_forall fun v => mul_nonneg q (order_nonneg V v)), Hom.map_map, sat_sheaf b', r, integral_const_mul, integral_order p, l,
        ← lenMod_nonneg]
      simp; linarith
    simpa only [mul_assoc, integral_const_mul, integral_order p] using (stretches t).lenMod_le (i.const_mul s) (fun v => mul_nonneg pos.le (order_nonneg V v))
      (fun _ _ => h.integral_min p pos) (F' := (sheaf (frob L t B)).map f) ((twin_sheaf b).map f) e (by rw [corank_map₂ b.2]; linarith) (by rw [corank_map₂ b']; linarith)
  have lim : ContinuousAt (fun δ => exp t * (η * (s * ddeg V) + (lenAt (s • V) f X + δ * ddeg (s • V)) / η) + δ * ddeg ((exp t * s) • V)) 0 := by fun_prop
  refine (ge_of_tendsto (lim.continuousWithinAt (s := .Ioi 0)) (eventually_mem_nhdsWithin.mono fun δ z => ?_)).trans_eq (by simp)
  obtain ⟨B, b, d⟩ := exists_subbundle_dist_lt m z
  grw [lenAt_le_of_dist f (smul_div_nonneg q p) (((frob L t).dist_eq m b.1).trans_le d.le), key b,
    lenAt_le_of_dist f (smul_div_nonneg pos.le p) ((dist_comm ..).trans_le d.le)]

end IsFixed

variable {z : ℝ → Auto L}

def NearAt (z : ℝ → Auto L) (ε r t : ℝ) (x : Auto L) : Prop := HasSize ((z (exp t * r))⁻¹ * flow t x).1.graph (ε * (exp t * r)) ε

theorem NearAt.inv {r} (h : NearAt z ε r t x) (o : On ∅ (z (exp t * r)).1.graph) (m : intClosure L x.1.graph) : NearAt (fun r => (z r)⁻¹) ε r t x⁻¹ := by
  have := HasSize.relSymm h
  rwa [← Auto.graph_inv, (Auto.commute_of_scalar (Auto.inv_mem o) (flow t x)).eq, mul_inv_rev, ← flow_inv m] at this

theorem NearAt.hasZeros {r δ} (h : NearAt z δ r t x) (pos : 0 < r) (k : ∀ r > 0, HasDivisor (z r) (r • E) (r • E')) (l : δ ≤ min ε (ε * ddeg E)) :
    HasZeros (7 * ε) ((exp t * r) • E) (flow t x) :=
  (k _ (by positivity)).hasZeros (HasSize.mono h (by grw [l, min_le_right, map_smul, smul_eq_mul]; linarith) (l.trans (min_le_left ..)))

theorem exists_nearAt {K : SubField L} (le : K ≤ intClosure L) (k : ∀ r > 0, HasDivisor (z r) (r • E) (r • E'))
    (h : ∀ t, ∀ ε > 0, ∃ᶠ r in atTop, ∃ x : Auto L, K x.1.graph ∧ NearAt z ε r 0 x ∧ NearAt z ε r t x) (e : 0 < ε) :
    ∃ r > 0, ∃ x : Auto L, K x.1.graph ∧ ∀ t, NearAt z ε r t x := by
  have one := k 1 one_pos; rw [one_smul, one_smul] at one
  obtain d | d := (divisor_degree_nonneg one.nonneg).eq_or_lt
  · refine ⟨1, one_pos, 1, Auto.one_mem _, fun t => ?_⟩
    rw [NearAt, flow, Auto.map_one, mul_one, mul_one]
    exact (k _ (exp_pos t)).inv.size.mono (by rw [map_smul, one.deg_eq, ← d, smul_zero]; positivity) e.le
  obtain ⟨η, η0, η1, η2⟩ := ((eventually_le_nhds (zero_lt_one' ℝ)).and
    (ContinuousAt.eventually_lt (f := fun η => 4 * η + 24 * η * ddeg E) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  have key {z : ℝ → Auto L} {V V' : L.Div} (eq : ddeg V = ddeg E) (k : ∀ r > 0, HasDivisor (z r) (r • V) (r • V'))
      (h : ∀ t, ∀ ε > 0, ∃ᶠ r in atTop, ∃ x : Auto L, K x.1.graph ∧ NearAt z ε r 0 x ∧ NearAt z ε r t x) {r x} (pos : 0 < r) (m : intClosure L (x : Auto L).1.graph)
      (near : NearAt z (min (η ^ 2 / 7) (η ^ 2 / 7 * ddeg E)) r 0 x) t : HasZeros (4 * η) ((exp t * r) • V) (flow t x) := by
    rw [← eq] at d near
    have fixed : IsFixed V := fun t ε e => ((h t (min (ε / 7) (ε / 7 * ddeg V)) (by positivity)).and_eventually (eventually_gt_atTop 0)).mono
      fun r ⟨⟨x, m, a, b⟩, pos⟩ => ⟨x, le m, by simpa [flow_zero (le m), mul_div_cancel₀] using a.hasZeros pos k le_rfl, by
        simpa [mul_div_cancel₀] using b.hasZeros pos k le_rfl⟩
    have a : HasZeros (η ^ 2) (r • V) x := by simpa [flow_zero m, mul_div_cancel₀] using near.hasZeros pos k le_rfl
    have := exp_pos t
    constructor <;> rw [graph_flow m, map_smul, smul_eq_mul]
    · have Λ : 0 < r * ddeg V / η := by positivity
      have b : tiltHt (exp t * (r * ddeg V / η)) (frob L t x.1.graph) ≤ (1 + η ^ 2 + η) * (exp t * r * ddeg V) := by
        grw [tiltHt_frob m Λ.le, a.size.tiltHt_le Λ.le, map_smul, smul_eq_mul]; exact le_of_eq (by field)
      exact (hasSize_tiltHt (by positivity) b).mono (by gcongr ?_ * _; nlinarith) (by field_simp; nlinarith)
    grw [fixed.lenAt_le (by simpa using (k 1 one_pos).nonneg) pos m _ η0, a.le, map_smul, smul_eq_mul]
    field_simp; norm_num
  obtain ⟨r, ⟨x, m, a, -⟩, pos⟩ := ((h 0 (min (η ^ 2 / 7) (η ^ 2 / 7 * ddeg E)) (by positivity)).and_eventually (eventually_gt_atTop 0)).exists
  have o {r} (pos : 0 < r) t := (k (exp t * r) (by positivity)).scalar
  refine ⟨r, pos, x, m, fun t => ?_⟩
  have b := key (z := fun r => (z r)⁻¹) one.deg_eq (fun r p => (k r p).inv) (fun t ε e => ((h t ε e).and_eventually (eventually_gt_atTop 0)).mono
    fun r ⟨⟨x, m, a, b⟩, pos⟩ => ⟨x⁻¹, Auto.inv_mem m, a.inv (o pos _) (le m), b.inv (o pos _) (le m)⟩) pos (Auto.inv_mem (le m)) (a.inv (o pos _) (le m)) t
  rw [flow_inv (le m)] at b
  have p : 0 < exp t * r := by positivity
  refine ((k _ p).size_of_zeros (key rfl k h pos (le m) a t) b).mono ?_ (by nlinarith)
  rw [map_smul, smul_eq_mul]; nlinarith

end
end FormsAsCovers.Graph.Base
