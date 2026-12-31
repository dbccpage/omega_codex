import Gln.GaussianModel.SteinbergForms.Legs.Values.CodeLimit
import Gln.GaussianModel.SteinbergForms.Legs.Values.CoordinateHeights
import Gln.GaussianModel.SteinbergForms.Legs.Germs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.TwoLegs

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology Lin.Sub MeasureTheory
open GaussianFoundations.Ideles (pnorm primeClass)
open Maass.Legs (Cl fine eventually_primesAbove)
open Maass.Legs.Square
open SteinbergRankThree (Origin)

section
variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {I : Type} {l : Filter I} [l.NeBot] {z : I → Z} {A : I → L.Sub Unit}
  (far : Tendsto z l (remote Z))
include far

theorem exists_tends (h : ∀ ε > 0, ∃ A' B, Tends (N := N) l z A' B ∧ ∀ᶠ i in l, dist (A i) (A' i) ≤ ε) : ∃ B, Tends (N := N) l z A B := by
  choose X B t d using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n))
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have le n m (k : n ≤ m) : dist (B n) (B m) ≤ 2 * (1 / (n + 1)) := le_of_tendsto ((t n).tendsto_dist (t m) far) <| by
    filter_upwards [d n, d m] with i a b
    linarith [dist_triangle_left (X n i) (X m i) (A i), Nat.one_div_le_one_div (α := ℝ) k]
  obtain ⟨Y, y⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ le (by simpa only [mul_zero] using zero.const_mul 2))
  refine ⟨Y, .of_near fun ε e => ?_⟩
  obtain ⟨n, a, b⟩ := ((Metric.tendsto_nhds.1 y ε e).and (zero.eventually_lt_const e)).exists
  exact ⟨_, _, t n, by rwa [dist_comm], (d n).mono fun _ h => h.trans_lt b⟩

theorem exists_tends_of_jets {R : Set Site} (r : R.Countable) (on : ∀ i, On R (A i)) (h : ∀ ε > 0, ∃ S K, N.field S ∧ N.field K ∧ rk K < 1 ∧ On Rᶜ K ∧
    ∀ᶠ i in l, dist (S ⊔ N.act (z i) K) (A i ⊔ N.act (z i) K) ≤ ε * (1 - rk K)) : ∃ B, Tends (N := N) l z A B := exists_tends far fun ε e => by
  obtain ⟨t, small, pos⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (4 * (t + 1))
  obtain ⟨S, K, s, k, one, ⟨U, sub, u, fix⟩, d⟩ := h δ p
  have μ := sub_pos.2 one
  have key (m : ℕ) : ∃ X B, Tends (N := N) l z X B ∧ HasLim X ∧
      ∀ᶠ i in l, exc (A i) (X i) ≤ m * (δ * (1 - rk K)) ∧ exc (X i) (A i) ≤ rk K ^ m + m * (δ * (1 - rk K)) := by
    induction m with
    | zero => exact ⟨_, _, .fst far N.field.top, inferInstance, .of_forall fun i => by
        simpa [excess_eq_zero₂.2 (le_top (a := A i))] using (excess_le_rk₂ ⊤ (A i)).trans (rk_le_one _)⟩
    | succ m ih =>
      obtain ⟨X, B, t, _, b⟩ := ih
      obtain ⟨T, c, o⟩ := HasLim.exists_on X
      obtain ⟨g, f, e⟩ := exists_perm_disjoint r u (c.mono Set.sdiff_subset) (Set.disjoint_sdiff_left (t := T))
      have k' := N.field.perm_mem g k
      have off i : On (R ∪ T)ᶜ (N.act (z i) (perm g K)) := N.act.on _ k' <| On.mono (On.image ⟨U, le_rfl, u, fix⟩ g) <| by
        rintro _ ⟨s, m, rfl⟩ t
        have (r : g s ∈ R) := sub m (g.injective (f _ r) ▸ r)
        exact e.notMem_of_mem_left ⟨t.resolve_left this, this⟩ ⟨s, m, rfl⟩
      have := PartialFieldEmb.hasLim (fun i => N.act (z i)) k'
      refine ⟨_, _, t.inf far (.tends_of_ultralimit far (A := fun i => perm g S ⊔ N.act (z i) (perm g K)) (B := (legs N).fst (perm g S) ⊔ (legs N).snd (perm g K))
        fun 𝒰 h _ => by rw [Hom.map_sup, emb_fst _ (N.field.perm_mem g s), emb_snd _ k', ultralimit_sup]; rfl), inferInstance, ?_⟩
      filter_upwards [b, d] with i b d
      obtain ⟨W, w, -, e⟩ := on i
      rw [← (perm g).dist_eq, Hom.map_sup, Hom.map_sup, e g fun s m => f s (w m), ← PartialFieldEmb.map_perm _ _ k, sup_comm (A i)] at d
      have h := excess_inf_sup_le_of_indep₂ (On.indep_compl (On.mono (o i) Set.subset_union_right) (off i)).symm (On.indep_compl (On.mono (on i) Set.subset_union_left) (off i)).symm
      rw [(N.act _).rk_eq k', Emb.rk_eq] at h
      generalize N.act (z i) (perm g K) = Y at d h; generalize perm g S ⊔ Y = J at d
      push_cast
      constructor
      · grw [excess_inf_le₂, excess_mono₃ (le_sup_right (a := Y)) (le_refl J), excess_le_dist₂ _ J, dist_comm]; linarith
      · grw [excess_triangle₄ _ (X i ⊓ (Y ⊔ A i)), excess_inf_inf, excess_self₃, excess_le_dist₂ J, pow_succ]
        nlinarith [rk_nonneg K, show 0 ≤ (1 - rk K) * (m * (δ * (1 - rk K))) by positivity]
  obtain ⟨X, B, h, -, b⟩ := key ⌈t / (1 - rk K)⌉₊
  have lo := (div_le_iff₀ μ).1 (Nat.le_ceil (t / (1 - rk K)))
  have hi := (lt_div_iff₀ μ).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos pos μ).le))
  generalize ⌈t / (1 - rk K)⌉₊ = m at b lo hi
  have : rk K ^ m ≤ Real.exp (-t) := (pow_le_pow_left₀ (rk_nonneg K) (by linarith [Real.add_one_le_exp (rk K - 1)] : _ ≤ Real.exp (rk K - 1)) m).trans (by
    rw [← Real.exp_nat_mul]; gcongr; linarith)
  exact ⟨X, B, h, b.mono fun i b => by rw [dist_eq_excess_add_excess]; nlinarith [rk_nonneg K]⟩
end

variable {O : Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {K : Type} [Field K] [NumberField K] {i : K →+* Qbar} {V : Cl K → ℝ → O.L.Sub Unit}
  {R : Set Site} {ε r : ℝ} (b : IsBox (RayClassTheory.primeDiv O.W i) V) (mem : ∀ c t, C.N.field (V c t)) (on : ∀ c, On R (V c 0))
include b mem on

theorem IsBox.exists_low (n : ℕ) (e : 0 < ε) : ∃ F ∈ fine K, ∀ {α : Type} (T : Finset α) (c : α → Cl K) {Y : α → O.L.Sub Unit}, (∀ a, C.N.field (Y a)) →
    (∀ a, On Rᶜ (Y a)) → T.card ≤ n → (∀ a, c a ∈ F) →
      ∃ᶠ y in ends (C.W.artin i), rk (T.inf fun a => V (c a * y.2) 0 ⊔ C.N.act y.1 (Y a)) ≤ rk (T.inf fun a => V (c a) 0 ⊔ Y a) + ε := by
  have h := O.codes.factors i
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨η, pη, ltη⟩ := exists_pos_mul_lt e (2 * n + 1)
  obtain ⟨δ, pδ, ltδ⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / Module.finrank ℚ K / 2 by positivity) n
  obtain ⟨t, pt, S, s, cong⟩ := b.congruent (δ * η) (by positivity)
  obtain ⟨U, u, near⟩ := b.near η pη
  obtain ⟨M, m, sub⟩ := Ideles.exists_U_subset u
  obtain ⟨t₀, -, near⟩ := (atTop_basis.comap _).eventually_iff.1 near
  refine ⟨_, cong.and (tendsto_comap.eventually_ge_atTop t₀), fun {α} T c Y y o card fin no => ?_⟩
  obtain ⟨B, -, no⟩ := (atTop_basis.comap _).eventually_iff.1 ((eventually_ends _).1 no)
  have ex := (h.exists_selects (C.N.exists_period.and (((C.isTrue i).frobenius m).and
    ((tendsto_excess_value T fun a => Class.sup _ (mem (c a) 0) (y a)).eventually_le_const pη)))).and ((eventually_primesAbove.2 s).and (tendsto_log_prime.eventually_ge_atTop B))
  obtain ⟨E, hE, all⟩ := ex.exists_mem
  obtain ⟨_, ⟨p, _⟩, 𝔭, inE, ⟨deg, above, -⟩, -⟩ := (hecke h (most_le_likely (likely_of_ae (Q := (·.1 ∈ E))
    (Eventually.mono hE fun _ k => .of_forall fun _ => k))) one_pos).exists
  obtain ⟨ex, s, large⟩ := all p inE
  obtain ⟨w, good, sel, ⟨u, per, pos⟩, frob, unr⟩ := ex 𝔭 above _ <| (measure_biUnion_finset_le T _).trans <| (T.sum_le_card_nsmul _ _ fun a _ =>
    (h.markov_val _ _ (by positivity) pη p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pη).2 ((fin a).1 0 𝔭 (s 𝔭 above) (deg ▸ p.2))))).trans (by
      rw [← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_le_ofReal (by grw [nsmul_eq_mul, card]; exact mod_cast ltδ.le))
  obtain ⟨k, unit, rel⟩ := frob 𝔭 sel u per (deg ▸ pos)
  replace good a (m : a ∈ T) : dist (val w (V (c a * (primeClass 𝔭 * k)) 0)) (val w (V (c a) 0)) ≤ 2 * η := by
    grw [dist_triangle _ (val w (V (c a * primeClass 𝔭) 0)), Spec.dist_le, ← mul_assoc, near (by simp; linarith [(fin a).2, Real.log_natCast_nonneg (pnorm 𝔭)]) k (sub unit), two_mul]
    exact add_le_add le_rfl (le_of_not_ge fun l => good (Set.mem_biUnion m ⟨sel, l⟩))
  refine no (large.trans_eq pos.symm) _ rel ?_
  have cn : (T.card : ℝ) ≤ n := mod_cast card
  set P := T.inf fun a => V (c a * (primeClass 𝔭 * k)) 0 ⊔ C.N.act u (Y a)
  have sup c {Y : O.L.Sub Unit} (o : On Rᶜ Y) : val w (V c 0 ⊔ Y) = val w (V c 0) ⊔ val w Y := by simpa using val_sup_pow (v := w) (On.indep_compl (on c) o)
  have := (excess_finsetInf_subspace_le (val w P) T fun a => val w (V (c a) 0 ⊔ Y a)).trans <| T.sum_le_card_nsmul _ (2 * η) fun a m => by
    refine (excess_mono₃ (Lax.mono _ (Finset.inf_le m)) le_rfl).trans ?_
    rw [sup _ (o a), sup _ (C.N.act.on _ (y a) (o a)), per _ _ (y a)]
    exact (excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans (good a m))
  have l := rk_le_rk_add_excess (val w P) (val w (T.inf fun a => V (c a) 0 ⊔ Y a))
  simp only [Spec.rk_eq, nsmul_eq_mul] at l this
  nlinarith [(excess_triangle₄ ..).trans (add_le_add this unr)]

theorem IsBox.exists_tends [C.Large] (cR : R.Countable) (flow : ∀ c s, C.N.act (C.Z.real s) (V c 0) = V c s) (rank : Tendsto (fun c => rk (V c 0)) (fine K) (𝓝 r))
    (lim : ∀ {α : Type} (T : Finset α) (c : α → Cl K) {Y : α → O.L.Sub Unit}, (∀ a, C.N.field (Y a)) →
      ∃ r, Tendsto (fun y => rk (T.inf fun a => V (c a * y.2) 0 ⊔ C.N.act y.1 (Y a))) (ends (C.W.artin i)) (𝓝 r)) :
    ∃ B, Tends (N := C.N) (ends (C.W.artin i)) Prod.fst (fun y => V y.2 0) B := by
  choose π rel using fun m : ℕ => (SteinbergRankThree.Artin.mem_group _).1 (C.real_mem_group i m)
  have along : Tendsto (fun m : ℕ => (C.Z.real m, π m)) (hyperfilter ℕ) (ends (C.W.artin i)) := tendsto_inf.2
    ⟨tendsto_comap_iff.2 (((tendsto_real_remote _).comp tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop), tendsto_principal.2 (.of_forall rel)⟩
  have far := (tendsto_ends (C.W.artin i) 1).congr one_mul
  obtain ⟨Y, y, kernels⟩ := exists_seq_kernels C.N
  obtain ⟨A, a, rk_eq, type⟩ := b.exists_code (O.codes.factors i) Nat.hyperfilter_le_atTop (π := π) (far.snd.comp along) fun n => C.N.act.continuous (y n)
  obtain rfl : rk (A 1) = r := tendsto_nhds_unique (rk_eq 1) ((rank.comp (far.snd.comp along)).congr fun m => by rw [← flow _ (-_), PartialRankEmbedding.rk_eq _ (mem ..), one_mul]; rfl)
  refine exists_tends_of_jets far.fst cR (fun _ => on _) fun ε e => ?_
  obtain ⟨δ, p, one, lt⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / 7 := ⟨min 1 (ε / 7), by positivity, by simp⟩
  obtain ⟨j, g, k, o, s⟩ := kernels _ (a.mem C 1) R cR (δ ^ 2 / 2) (by positivity)
  replace type := @type j g
  simp only [← PartialFieldEmb.map_perm _ _ (y j)] at type
  generalize perm g (Y j) = X at k o s type
  have μ := sub_pos.2 k.rk_lt
  obtain ⟨n, big⟩ := exists_lt_nsmul (show 0 < δ ^ 2 * (1 - rk X) by positivity) 1
  obtain ⟨F, f, low⟩ := b.exists_low mem on n (ε := δ ^ 2 / 2) (by positivity)
  let α := {p : C.Z × Cl K // p ∈ (C.W.artin i).rel ∧ p.2 ∈ F}
  have : Consistent X (δ ^ 2) (rk (A 1)) fun p : α => V p.1.2 0 ⊔ C.N.act p.1.1 X := fun T => by
    obtain l | l := le_total T.card n
    · have m (p : α) := C.N.act.mem p.1.1 k.mem
      obtain ⟨r, t⟩ := lim T (·.1.2) m
      have x := s.consistent k.mem (a.mem C 1) (fun p : α => p.1.1) T
      have y := isClosed_Iic.mem_of_frequently_of_tendsto (low T (·.1.2) m (fun _ => C.N.act.on _ k.mem o) l (·.2.2)) t
      have z := tendsto_nhds_unique (type T (·.1.2) (·.1.1)) ((t.comp along).congr fun n => by
        have d (p : α) (_ : p ∈ T) := C.N.field.sup (mem (p.1.2 * π n) 0) (C.N.act.mem (C.Z.real n) (m p))
        refine ((C.N.act (C.Z.real (-n))).rk_eq (Class.finsetInf _ d)).symm.trans ?_
        simp only [PHom.map_finsetInf _ d, PHom.map_sup _ (mem ..) (C.N.act.mem _ (m _)), flow]
        simp [k.mem, mul_assoc, ← C.Z.real_add, ← SteinbergRankThree.Artin.pos_eq _ (rel n)])
      simp only [fun p : α => a.act_of_mem C (a.mem C) p.2.1 1, one_mul] at x
      linarith [show 0 ≤ T.card * (δ ^ 2 * (1 - rk X)) by positivity, y.out]
    · refine le_trans ?_ (rk_nonneg _)
      grw [nsmul_eq_mul, l] at big
      linarith [rk_le_one (A 1), sq_nonneg δ]
  obtain ⟨S, t, mS, d⟩ := this.interpolate (k.mono (half_le_self (by positivity))) o (fun p => mem ..) p one
  refine ⟨S, X, mS, k.mem, k.rk_lt, o, ?_⟩
  filter_upwards [mem_ends _, far.snd.eventually_mem f, (tendsto_comap.comp far.fst).eventually_ge_atTop t,
    (rank.comp far.snd).eventually_le_const (lt_add_of_pos_right _ p)] with y r m l s
  exact (d ⟨y, r, m⟩ l (on _) s).trans (by nlinarith)

end SteinbergForms.Legs
