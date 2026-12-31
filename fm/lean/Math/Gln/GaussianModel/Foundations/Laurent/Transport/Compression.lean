import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Poles
import Gln.GaussianModel.Foundations.Laurent.Series.SmithForm

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory Label Ser
variable {R F : Type} [OpField R] [OpField F] {T V W γ : Type*} [MeasurableSpace T] [MeasurableSpace V] [MeasurableSpace W] [MulAction Sym γ] {z : γ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {a b c d : Frame} {D D' ε : ℝ} {n : ℕ}

def Compressed (X E : Ser F) (z : γ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ A B : Fin n → Ser F, (∀ i, A i ⫫ z ∧ B i ⫫ z ∧ A i ∈ Val 0 ∧ B i ∈ Val 0) ∧ ‖X - ∑ i, A i * E * B i‖ ≤ ε

theorem compressed_of {X E e : Ser F} (i : e * e = e) (h : e ⫫ z) (k : e ⫫ X) (l : 1 ≤ n * ‖e‖) (s : n * ‖(X - E) * e‖ ≤ ε) : Compressed X E z n ε := by
  obtain ⟨A, B, o, a, b, v, w, -⟩ := exists_compress_rk (a := 1) (n := n) (apart_prod.2 ⟨h, k⟩) (by rwa [rk_idem i one_pos])
  simp only [apart_prod] at a b
  refine ⟨A, (e * B ·), fun i => ⟨(a i).1, h.mul (b i).1, v i, w i⟩, le_trans ?_ s⟩
  nth_rw 1 [← mul_one X, ← o, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun j _ => le_of_eq_of_le ?_ (rank_mul_le_mid (A j) ((X - E) * e) (B j))).trans (by simp)
  simp [← mul_assoc, mul_sub, sub_mul, (a j).2.commute.eq]

theorem Compressed.rk_le {X E : Ser F} (h : Compressed X E z n ε) (r : ℝ) : Ser.rk r X ≤ n * Ser.rk r E + ε := by
  obtain ⟨A, B, v, l⟩ := h
  refine (rk_le_add_rank ..).trans (add_le_add ((rk_sum_le ..).trans ?_) l)
  exact (Finset.sum_le_sum fun i _ => (rk_mul_val (a := r) (v i).2.2.2).trans (rk_val_mul (b := r) (v i).2.2.1)).trans (by simp)

theorem mem_of_compressed {X : Ser F} {w : Label (Ser F) W} {S : AddSubgroup (Ser F)} (cl : IsClosed (S : Set (Ser F)))
    (k : ∀ A A', A ⫫ z → A' ⫫ z → A ∈ Val 0 → A' ∈ Val 0 → ∀ B, A * w B * A' ∈ S) (h : ∀ ε > 0, ∃ n B, Compressed X (w B) z n ε) : X ∈ S :=
  cl.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨n, B, A, A', v, l⟩ := h _ (half_pos p)
    exact ⟨_, S.sum_mem (t := .univ) fun i _ => k _ _ (v i).1 (v i).2.1 (v i).2.2.1 (v i).2.2.2 B, by rw [dist_eq_norm]; linarith⟩

def Localises (μ : Measure T) (ν : Measure V) (f : W × V → T) (B : Set T) (B' : Set W) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ N L, MeasurableSet B ∧ MeasurableSet B' ∧ MeasurableSet N ∧ MeasurableSet L ∧ 1 ≤ n * ν.real N ∧ n * (μ.real L * ν.real N) ≤ ε ∧
    ∀ x ∈ N, ∀ y, f (y, x) ∉ L → (f (y, x) ∈ B ↔ y ∈ B')

theorem Localises.compressed {P : Label (Ser F) (W × V)} {f m u v w B B'} (h : Localises (T := T) (Label.law u) (Label.law v) f B B' n ε)
    (eu : P.map f m = u) (ev : P.map Prod.snd = v) (ew : P.map Prod.fst = w) (uv : u ⫫ v) (vz : v ⫫ z) : Compressed (u B) (w B') z n ε := by
  obtain ⟨N, L, b, b', mn, ml, one, le, e⟩ := h
  refine compressed_of (v.idem N) (by apart) (by apart) (by rwa [v.rank mn]) (le_trans ?_ le)
  rw [← u.rank ml, ← v.rank mn, ← Apart.rank_mul (by apart)]; gcongr
  subst eu ev ew
  have s : MeasurableSet (Prod.snd ⁻¹' N : Set (W × V)) := measurable_snd mn
  simp only [map_apply, b, b', mn, ml, sub_mul]
  rw [P.mul (m b) s, P.mul (measurable_fst b') s, P.mul (m ml) s, P.rank ((m ml).inter s), P.rank_sub ((m b).inter s) ((measurable_fst b').inter s)]
  exact measureReal_mono fun ⟨y, x⟩ => by have := (e x · y); simp only [mem_symmDiff, mem_inter_iff, mem_preimage]; tauto

theorem exists_localises [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] [TopologicalSpace V] [SecondCountableTopology V]
    [OpensMeasurableSpace V] [TopologicalSpace W] [CompactSpace W] [OpensMeasurableSpace W] (μ : Measure T) (ν : Measure V) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : W × V → T} (co : Continuous f) {B} (b : MeasurableSet B) (p : 0 < ε) : ∃ n B', Localises μ ν f B B' n ε := by
  have q : ENNReal.ofReal (ε / 4) ≠ 0 := by positivity
  obtain ⟨O, bo, op, -, lo⟩ := b.exists_isOpen_sdiff_lt (measure_ne_top μ _) q
  obtain ⟨K, kb, cl, lk⟩ := b.exists_isClosed_sdiff_lt (measure_ne_top μ _) q
  obtain ⟨M, om, km, mo⟩ := normal_exists_closure_subset cl op (kb.trans bo)
  obtain ⟨o, s⟩ := ν.nonempty_support (NeZero.ne _)
  have : ∀ᶠ x in 𝓝 o, ∀ y ∈ univ, (f (y, x) ∉ K ∨ f (y, o) ∈ M) ∧ (f (y, o) ∉ closure M ∨ f (y, x) ∈ O) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => IsOpen.mem_nhds ?_ (by grind)
    have i : Continuous fun p : V × W => f (p.2, p.1) := by fun_prop
    have j : Continuous fun p : V × W => f (p.2, o) := by fun_prop
    exact ((cl.isOpen_compl.preimage i).union (om.preimage j)).inter ((isClosed_closure.isOpen_compl.preimage j).union (op.preimage i))
  obtain ⟨N, h, oN, m⟩ := eventually_nhds_iff.1 this
  have r : 0 < ν.real N := ENNReal.toReal_pos ((ν.mem_support_iff_forall o).1 s N (oN.mem_nhds m)).ne' (by simp)
  have one := (div_le_iff₀ r).1 (Nat.le_ceil (1 / ν.real N))
  have two := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (one_div_pos.2 r).le) r
  rw [add_mul, div_mul_cancel₀ _ r.ne'] at two
  have l : μ.real (O \ B ∪ B \ K) ≤ ε / 4 + ε / 4 :=
    (measureReal_union_le ..).trans (add_le_add (ENNReal.toReal_lt_of_lt_ofReal lo).le (ENNReal.toReal_lt_of_lt_ofReal lk).le)
  refine ⟨_, (f ⟨·, o⟩) ⁻¹' M, N, O \ B ∪ B \ K, b, (om.preimage (by fun_prop)).measurableSet, oN.measurableSet,
    (op.measurableSet.diff b).union (b.diff cl.measurableSet), one, ?_, fun x m y => ?_⟩
  · grw [l]; nlinarith [measureReal_le_one (μ := ν) (s := N)]
  · have := h x m y trivial; have := @subset_closure _ _ M (f (y, o)); simp only [mem_union, Set.mem_sdiff, mem_preimage]; tauto

namespace Cover.IsIso
variable (ab : a ⫫ b) (ac : a ⫫ c) (ad : a ⫫ d) (bc : b ⫫ c) (bd : b ⫫ d) (cd : c ⫫ d)

include ab ac ad bc bd cd in
theorem exists_triple {Y Y' : Cover R G} {m} (h : Y.IsIso Y' m) : ∃ P : Label R ((G × G) × G),
    P.map (·.1.1) = Y a c ∧ P.map (·.2) = m c d ∧ P.map (·.1.2) = Y' d b ∧ P.map (fun p => p.1.1 * (p.2 * p.1.2)) = m a b := by
  have r := h.right cd bc.symm bd.symm
  obtain ⟨P, x, y, z⟩ := Label.exists_triple (h.left ac ad cd).commute (Apart.labels (by apart)) r.commute
  exact ⟨P.map fun p => ((p.1, p.2.2), p.2.1), by simp [← (h.left ac ab bc.symm).eq, ← r.eq, ← x, ← y, ← z]⟩

variable {Y Y' : Cover (Ser F) G} {m : Link (Ser F) G} (h : Y.IsIso Y' m)
include h

include ab ac ad bc bd cd in
theorem compressed (cz : c ⫫ z) (dz : d ⫫ z) {B B'}
    (l : Localises (m a b).law (m c d).law (fun p : (G × G) × G => p.1.1 * (p.2 * p.1.2)) B B' n ε) :
    Compressed (m a b B) ((Y a c).pair (Y' d b) B') z n ε := by
  obtain ⟨P, x, y, w, e⟩ := h.exists_triple ab ac ad bc bd cd
  exact l.compressed e y (by simp [← x, ← w]) (by apart) (by apart)

include ab ac ad bc bd cd in
theorem in_of_compress (cz : c ⫫ z) (dz : d ⫫ z) {S : AddSubgroup (Ser F)} (cl : IsClosed (S : Set (Ser F)))
    (k : ∀ A A', A ⫫ z → A' ⫫ z → A ∈ Val 0 → A' ∈ Val 0 → ∀ B B', A * (Y a c B * Y' d b B') * A' ∈ S) : (m a b).In S := by
  refine in_of_measurable fun B me => mem_of_compressed (z := z) (w := (Y a c).pair (Y' d b)) cl (fun A A' p q v w => ?_) fun ε p => ?_
  · exact in_pair (S := S.comap ((AddMonoidHom.mulRight A').comp (.mulLeft A))) (cl.preimage (f := (A * · * A')) (by fun_prop)) (k A A' p q v w)
  · exact (exists_localises _ _ (by fun_prop) me p).imp fun _ => .imp fun _ => h.compressed ab ac ad bc bd cd cz dz

theorem poles (p : Y.Poles D) (q : Y'.Poles D') : m.Poles (D + D') := by
  obtain ⟨x, s, -⟩ := Frame.exists_family (Fin 4) (default : Frame)
  have s (i j) (h : i ≠ j := by decide) : x i ⫫ x j := s h
  exact Link.poles_of (s 0 1) (h.in_of_compress (s 0 1) (s 0 2) (s 0 3) (s 1 2) (s 1 3) (s 2 3) (s 2 0) (s 3 0) (isClosed_val _) (by intros; val))

theorem poles_zero (p : Y.Poles 0) (q : Y'.Poles 0) : m.Poles 0 := by simpa using h.poles p q
theorem meromorphic : Y.Meromorphic → Y'.Meromorphic → m.Meromorphic := fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, h.poles p q⟩

end Cover.IsIso

variable {Y : Cover (Ser F) G}

theorem Cover.IsSection.poles [TopologicalSpace T] [PolishSpace T] [BorelSpace T] [MulAction G T] [ContinuousSMul G T]
    {s : Frame →[Sym] Label (Ser F) T} (h : Y.IsSection s) (p : Y.Poles D) (a) : (s a).Poles D := by
  obtain ⟨b, f⟩ := Frame.exists_fresh a
  obtain ⟨c, e⟩ := h f.symm
  refine in_of_measurable fun B m => mem_of_compressed (z := a) (w := Y a b) (isClosed_val _) (by intros; val) fun ε q => ?_
  exact (exists_localises (s a).law (s b).law (continuous_smul (M := G)) m q).imp fun _ => .imp fun _ l =>
    l.compressed e c.pair_snd c.pair_fst (by apart) (by apart)

theorem Cover.Solves.poles {u} (h : Y.Solves u) (p : Y.Poles D) (a) : (u a).Poles D :=
  IsSection.poles (fun _ _ e => ⟨(h.isMul e).1, (h.isMul e).2⟩) p a

end GaussianFoundations.Laurent
