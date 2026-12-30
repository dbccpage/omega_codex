import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.LongRangeOrder
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Grading
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open Galois GaussianFoundations.Flag Finset Equiv Filter Topology MeasureTheory
open scoped BigOperators

variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {P : Spins} {α β δ w : ℝ} {N m : ℕ} {Y : ℕ → L.Sub Unit}

def stack (w : ℝ) (Y : ℕ → L.Sub Unit) : ℕ → RankOneConstantFlag L
  | 0 => 0
  | k + 1 => stack w Y k + w • ind (Y k)

theorem img_stack (φ : Emb L Ω) (N) : img φ (stack w Y N) = stack w (fun k => φ (Y k)) N := by
  induction N <;> simp_all [stack, (Map.isEmb_ofEmb φ).map_add]

theorem on_stack {S} (o : ∀ k, On S (Y k)) : ∀ N, (stack w Y N).In (On S ·)
  | 0 => (isLat_class _).zero
  | k + 1 => (on_stack o k).add (((isLat_class _).ind (o k)).smul (isLat_class _) w) (isLat_class _) (On.closed S _)

theorem lawSupportedIn_stack (w0 : 0 ≤ w) (Y : ℕ → L.Sub Unit) (N : ℕ) : (stack w Y N).LawSupportedIn (.Icc 0 (0 + N * w)) := by
  induction N with
  | zero => rw [lawSupportedIn_Icc_iff]; simp +contextual [stack, Flag.zero_apply]
  | succ k h =>
    have s : (w • ind (Y k)).LawSupportedIn (.Icc 0 w) := smul_eq (ind (Y k)) w0 ▸
      (Shadow.lawSupportedIn_ind _).comp _ measurableSet_Icc fun _ m => ⟨mul_nonneg w0 m.1, mul_le_of_le_one_right w0 m.2⟩
    rw [stack, LawSupportedIn, law_add]; refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
    filter_upwards [ae_fst _ _ h, ae_snd _ _ s] with p a b using ⟨add_nonneg a.1 b.1, by push_cast; linarith [a.2, b.2]⟩

theorem le_pair_stack (w0 : 0 ≤ w) (ρ : RankOneConstantFlag L) (Y N) : w * ∑ k ∈ range N, ρ.meanOn (Y k) ≤ pair ρ (stack w Y N) := by
  induction N with
  | zero => simp [stack]
  | succ k h => grw [stack, ← le_pair_add_right, ← h, pair_smul_right _ _ w0, pair_ind, sum_range_succ, mul_add]

theorem stack_le {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] (u : Label L T) {d : T → ℝ}
    (c : Continuous d) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (N : ℕ) :
    stack (β * δ) (fun k => u {t | d t ≤ k * δ}) N ≤ flagOf u fun t => β * max (N * δ - d t) 0 := by
  induction N with
  | zero => rw [stack, ← const_zero, ← flagOf_const u]; exact flagOf_mono u (.const 0) .of_continuous fun _ => by positivity
  | succ k h =>
    have m : MeasurableSet {t | d t ≤ k * δ} := c.measurable measurableSet_Iic
    have o : Observable fun t => if d t ≤ k * δ then (1 : ℝ) else 0 := ⟨.ite m measurable_const measurable_const, 1, by grind⟩
    have e : ind (u {t | d t ≤ k * δ}) = flagOf u fun t => if d t ≤ k * δ then 1 else 0 := Flag.ext fun s => by
      rw [flagOf_apply u o, ind_apply, ← u.univ, ← u.empty]; split_ifs <;> congr 1 <;> grind
    grw [stack, h, e, smul_flagOf u o (by positivity), flagOf_add u .of_continuous (.mul (.const _) o)]
    refine flagOf_mono u (.add .of_continuous (.mul (.const _) o)) .of_continuous fun t => ?_
    rw [mul_assoc, ← mul_add, Nat.cast_succ, add_mul]; exact mul_le_mul_of_nonneg_left (by rw [mul_boole]; grind) β0

theorem expect_pairs (two : 2 ≤ m) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ (range m).offDiag, f p.1 p.2 = ∑ _p ∈ (range m).offDiag, 𝔼 π : Perm (Fin m), f (Spins.ofFin π 0) (Spins.ofFin π 1) := by
  trans 𝔼 π : Perm (Fin m), ∑ p ∈ (range m).offDiag, f (Spins.ofFin π p.1) (Spins.ofFin π p.2)
  · exact (Fintype.expect_const (ι := Perm (Fin m)) _).symm.trans (expect_congr rfl fun π _ =>
      (sum_equiv ((Spins.ofFin π).prodCongr (Spins.ofFin π)) (by simp) (by simp)).symm)
  rw [expect_sum_comm]; refine sum_congr rfl fun p h => ?_
  obtain ⟨π, a, b, k⟩ := exists_perm_pair zero_ne_one (mem_offDiag.1 h).2.2
  obtain ⟨π, rfl⟩ := Spins.exists_ofFin (π := π) (m := m) (by grind)
  exact Fintype.expect_equiv (.mulRight π) _ _ fun _ => by simp [Spins.ofFin_mul, a, b]

theorem Ordered.le_freeEnergy {Z : ℕ → ℕ → ℕ → L.Sub Unit} (h : Ordered β δ N Z α (range m)) (z : Edges P Z) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (two : 2 ≤ m) :
    N * (β * δ) - α ≤ P.freeEnergy (stack (β * δ) (Z 0 1) N) m := by
  obtain ⟨σ, g⟩ := z.exists_gibbs (A := range m) β0 δ0 N (by simpa)
  refine le_trans ?_ (P.Φs_le_freeEnergy (lawSupportedIn_stack (by positivity) _ N) (.id L) (σ := σ) ⟨by simpa using g.on, g.mass, g.mean⟩)
  replace h := h.le g
  rw [Ψ_eq, expect_pairs two fun v w => cost δ N (Z v w) σ.meanOn ⊤, mean_offDiag (by simpa), card_range, expect_mul] at h
  have k (π : Perm (Fin m)) : N * (β * δ) - cost δ N (Z (Spins.ofFin π 0) (Spins.ofFin π 1)) σ.meanOn ⊤ * β ≤
      pair σ (img (P.shuffle π) (img (SitedFieldEmbedding.id L).toEmb (stack (β * δ) (Z 0 1) N))) := by
    grw [img_stack, img_stack, ← le_pair_stack (by positivity)]
    simp only [cost, SitedFieldEmbedding.id_apply, z.move, meanOn_top, g.mean, top_inf_eq, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  grw [le_div_iff₀ (by positivity), Spins.Φs, ← expect_le_expect fun π _ => k π, expect_sub_distrib, Fintype.expect_const]; linarith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : MatrixGroup G} {y : ℕ → Label L G} {c : Label L G} {S : Set Site} {g : Perm Site}

omit [Complete L] in
theorem Mass.pair_mono {ρ C D : RankOneConstantFlag L} (h : Mass ρ) (l : C ≤ D) : pair ρ C ≤ pair ρ D :=
  (ρ.integrates_pair C).le (ρ.integrates_pair D) fun t => sub_le_sub_right (h.mono (l t)) _

theorem IsSpin.norm_le {j : SitedFieldEmbedding L Ω} {x ρ} (s : IsSpin P y j x) (r : IsState (P.sites {0}) ρ) (β0 : 0 < β) (δ0 : 0 ≤ δ)
    (diam : ∀ g h, ‖M g - M h‖ ^ 2 ≤ N * δ) (l : N * (β * δ) - α * β ≤ pair (P.statePower ρ 2) (img j.toEmb (stack (β * δ) (near M y δ 0 1) N)))
    {τ : Emb Ω Ω} {h : G} (fix : img τ ρ = ρ) (move : x.image τ = x.map (· * h⁻¹)) : ‖M h - 1‖ ^ 2 ≤ 4 * α := by
  obtain ⟨w, e, e'⟩ := (commute_copies s.on s.on (.refl x) 0 1).exists_joint
  have n k : j (near M y δ 0 1 k) = w {t | ‖M t.1 - M t.2‖ ^ 2 ≤ k * δ} := by rw [near, ← Label.image_apply, s.eq, ← e, ← e', near_eq]
  simp only [img_stack, n] at l
  replace l := l.trans (Mass.pair_mono (P.isWeight_statePower r.bounded 2) (stack_le w (by fun_prop) β0.le δ0 N))
  rw [P.statePower_succ, P.statePower_one r.bounded] at l
  replace e : w.map Prod.fst = x := e.trans (Label.ext fun _ _ => P.copy_zero _)
  obtain ⟨ν, _, k, -⟩ := Lemma72.out (ρ' := img (P.copy 1) ρ) w r ⟨fun t => P.on_compl (P.on_copy (r.on t) 1), IsWeight.map r.bounded _,
    ((Map.isEmb_ofEmb _).mean _).trans r.mean⟩ (e ▸ s.on) (e' ▸ fun V => P.on_compl (P.on_copy (s.on V) 1))
  simp only [max_eq_left (sub_nonneg.2 (diam ..))] at l
  obtain ⟨c, k⟩ := k (fun t => β * (N * δ - ‖M t.1 - M t.2‖ ^ 2)) (by fun_prop)
  obtain ⟨g, a⟩ := exists_integral_le (integrable_cont (ν := ν) c)
  replace a := l.trans (k.trans a)
  simp only [e'] at a
  rw [← img_flagOf, (Map.isEmb_ofEmb _).pair] at a
  have b := a
  rw [← (Map.isEmb_ofEmb τ).pair, ← img, ← img, fix, img_flagOf, move, flagOf_map .of_continuous] at b
  have sum := (add_le_add a b).trans ((le_pair_flagOf_add x .of_continuous .of_continuous ρ).trans (Mass.pair_mono r.bounded
    (flagOf_mono x .of_continuous (.const (β * (2 * N * δ - ‖M h - 1‖ ^ 2 / 2))) fun t => by
      have : ‖M h - 1‖ ^ 2 ≤ (‖M g - M t‖ + ‖M g - M (t * h⁻¹)‖) ^ 2 := by
        grw [norm_sub_rev (M g), ← norm_sub_le_norm_sub_add_norm_sub, ← M.norm_sub_left (h * t⁻¹)]; simp [mul_assoc]
      linear_combination β / 2 * (this + sq_nonneg (‖M g - M t‖ - ‖M g - M (t * h⁻¹)‖)))))
  rw [flagOf_const, pair_const_right, r.mean] at sum
  exact le_of_mul_le_mul_left (by linarith) β0

theorem exists_solution_of_small (p : (⊤ : SubField L).HasPackings) (h : c.IsCocycle S g) {V : Set G} (v : ∀ H : Subgroup G, ↑H ⊆ V → H = ⊥)
    (small : ∀ (E : Extension L) (u : Label E.Ω G) (τ : Emb E.Ω E.Ω) (h), u.Solves (c.image E.j.toEmb) S g → (∀ X : L.Sub Unit, τ (E.j X) = E.j X) →
      u.image τ = u.map (· * h⁻¹) → h ∈ V) : ∃ u : Label L G, u.Solves c S g := by
  obtain ⟨Ω, _, _, j, u, s⟩ := h.exists_solution p
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := s.isGaloisExt (K := j.range) h.countable h.disjoint (p.image j) fun _ => j.range_self _
  have m : u.In (j.range ⊔ u.field).toClass := Label.field_le.1 le_sup_right
  generalize j.range ⊔ u.field = N at E m
  obtain ⟨i, e⟩ := N.incl.exists_lift j fun _ _ X => by simpa using E.le (j.range_self X)
  obtain ⟨u, rfl⟩ := Label.exists_image N.incl.toEmb fun V => N.exists_incl (m V)
  replace s : u.Solves (c.image i.toEmb) S g := .of_image N.incl (by convert s using 1; exact Label.ext fun _ _ => e _)
  have fix : E.action.fixed = i.range := by rw [E.fixed_action]; ext; simp [← e]
  obtain ⟨f, -, k⟩ := s.exists_hom h.countable h.disjoint E.action (fix ▸ p.image i) (fix ▸ fun _ => i.range_self _)
  obtain rfl := MonoidHom.range_eq_bot_iff.1 (v f.range fun _ ⟨a, q⟩ =>
    q ▸ small ⟨_, i⟩ u _ _ s (fun X => E.action.fixed_apply.1 (fix ▸ i.range_self X) a) (k a))
  obtain ⟨u, rfl⟩ := Label.exists_image (u := u) i.toEmb fun V => i.range_apply.1 (fix ▸ E.action.fixed_apply.2 fun a => by
    rw [← Label.image_apply, k]; simp)
  exact ⟨u, s.of_image i⟩

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [FlatTheory]

theorem exists_root [∀ i, ComplementedLattice ((K i).Sub Unit)] (H : FlatVariationalPrinciple) (lie : NoSmallSubgroups G) (rich : ∀ i, Rich (K i))
    (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise] (h : c.IsCocycle S g) :
    ∃ (E : ∀ i, Extension (K i)) (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (Λ' : SitedUltraproduct 𝒰 (fun i => (E i).Ω) Ω) (_ : Λ'.Termwise)
      (u : Label Ω G), (∀ i, FlatExt (E i).j) ∧ u.Solves (c.image (Λ.fEmb Λ' fun i => (E i).j).toEmb) S g := by
  obtain ⟨M⟩ := MatrixGroup.nonempty lie
  obtain ⟨V, n, v⟩ := lie
  rw [M.isClosedEmbedding.nhds_eq_comap, (Metric.nhds_basis_ball.comap _).mem_iff] at n
  obtain ⟨ε, ε0, ball⟩ := n
  obtain ⟨α, α0, gap, small⟩ : ∃ α > 0, (price M + 1) * α < 1 ∧ 4 * α < ε ^ 2 := by
    refine Eventually.exists_gt (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [ε0])
  obtain ⟨A, net⟩ : ∃ A : Finset G, ∀ g, ∃ a ∈ A, ‖M g - M a‖ < α := by
    simpa [Set.eq_univ_iff_forall] using isCompact_univ.elim_finite_subcover (fun a => {g | ‖M g - M a‖ < α})
      (fun _ => isOpen_lt (by fun_prop) (by fun_prop)) fun g _ => Set.mem_iUnion.2 ⟨g, by simpa⟩
  have a0 : A.Nonempty := (net 1).imp fun _ h => h.1
  have pack := (FlatTheory.rich Λ rich).packings
  obtain ⟨P, y, d, law, spin⟩ := exists_dials pack h (PMF.uniformOfFinset A a0).toMeasure
  obtain ⟨N, n⟩ := exists_lt_nsmul (pow_pos α0 2) ((‖(1 : M.E)‖ + ‖(1 : M.E)‖) ^ 2)
  obtain ⟨l, l1⟩ := exists_lt_nsmul α0 1
  rw [nsmul_eq_mul] at n l1
  have ch : Choices M y α N (l + 2) A (#A : ℝ)⁻¹ := ⟨α0, fun g h => by grw [norm_sub_le, M.norm_apply, M.norm_apply, n], by simp, by push_cast; linarith,
    fun g => (net g).imp fun _ h => ⟨h.1, h.2.le⟩, by positivity, fun a m => by
      rw [Label.rk_eq _ (.singleton a), law, Measure.real, PMF.toMeasure_apply_singleton _ _ (.singleton a)]; simp [m]⟩
  choose Y p o e using fun k => Λ.exists_lim_on_sites (X := near M y (α ^ 2) 0 1 k) (d.on_pair 0 1 _)
  choose Z z eZ using fun i => exists_edges (o · i)
  obtain ⟨β, β0, ord⟩ := ((eventually_gt_atTop 0).and (eventually_ordered Λ z d ch (fun v w k n => by
    obtain ⟨π, rfl, rfl, -⟩ := exists_perm_pair zero_ne_one n
    simp only [← (z _).move, eZ]; rw [Λ.lim_perm _ (p k), e, near, ← Label.image_apply, d.copy, near]) (by nlinarith))).exists
  have w0 : 0 ≤ β * α ^ 2 := by positivity
  choose E ρ flat max bound t using fun i => H (K i) (rich i) P 2 (stack (β * α ^ 2) (Y · i) N) _ _
    ⟨on_stack (fun k => P.on_compl (o k i)) N, _, _, lawSupportedIn_stack w0 _ N⟩ (lawSupportedIn_stack w0 _ N)
  obtain ⟨Ω, _, _, Λ', _⟩ := exists_fUltra 𝒰 fun i => (E i).Ω
  obtain ⟨ρ', lim⟩ := Λ'.exists_flagLim (P.countable_sites _) (fun i => (max i).1.on) bound
  have r := lim.isState fun i => (max i).1
  have J N : Λ.FlagLim (fun i => stack (β * α ^ 2) (Y · i) N) (stack (β * α ^ 2) (near M y (α ^ 2) 0 1) N) := by
    induction N with
    | zero => exact Λ.flagLim_const 0
    | succ k h => exact h.add (e k ▸ (Λ.flagLim_ind (p k)).smul _)
  have le := ge_of_tendsto (b := N * (β * α ^ 2) - α * β) ((lim.statePower P (fun i => ⟨_, bound i⟩) 2).pair ((J N).fEmb Λ' fun i => (E i).j)) <|
    ord.mono fun i ord => le_trans (ge_of_tendsto (t i) ((eventually_ge_atTop _).mono fun m l =>
      eZ i ▸ (ord m l).le_freeEnergy (z i) β0.le (sq_nonneg α) (by omega))) (add_le_of_nonpos_left (Mass.entropy_nonpos ⟨_, bound i⟩ (max i).1.mean))
  set j := Λ.fEmb Λ' fun i => (E i).j
  suffices ∃ u : Label Ω G, u.Solves (c.image j.toEmb) S g from let ⟨u, s⟩ := this; ⟨E, Ω, _, ‹_›, Λ', ‹_›, u, fun i => (flat i).1, s⟩
  refine exists_solution_of_small ((pack.image j).mono le_top) (h.image j) v fun F u τ k s fix move => ball ?_
  obtain ⟨com, s⟩ := spin (F.j.comp j) s
  refine mem_ball_iff_norm.2 (M.map_one ▸ lt_of_pow_lt_pow_left₀ 2 ε0.le (small.trans_le' (s.norm_le (ρ := img F.j.toEmb ρ') (τ := τ)
    ⟨fun t => F.j.on (r.on t), IsWeight.map r.bounded _, ((Map.isEmb_ofEmb _).mean _).trans r.mean⟩ β0 (sq_nonneg α) ch.diam ?_ (Flag.ext fun _ => fix _) ?_)))
  · rw [← P.img_statePower r.bounded]; exact le.trans ((Map.isEmb_ofEmb F.j.toEmb).pair _ _).ge
  obtain ⟨w, e, rfl⟩ := com.exists_joint
  rw [Label.image_mul, move, show ((y 0).image (F.j.comp j).toEmb).image τ = (y 0).image (F.j.comp j).toEmb from Label.ext fun _ _ => fix _, ← e]
  simp [mul_assoc]

theorem prop84_of (H : FlatVariationalPrinciple) : Prop84 := by
  intro G _ _ _ _ _ _ _ _ lie I 𝒰 _ K _ _ rich L _ _ Λ _ c S g h
  choose K' _ _ Γ _ using fun i => exists_fUltra (hyperfilter ℕ) fun _ => K i
  have (i : I) : ComplementedLattice ((K' i).Sub Unit) := ⟨(FlatTheory.generic (Γ i) fun _ => rich i).complement⟩
  obtain ⟨L', _, _, Λ₁, _⟩ := exists_fUltra 𝒰 K'
  obtain ⟨E, Ω, _, _, Λ', _, u, f, s⟩ := exists_root H lie (fun i => FlatTheory.rich (Γ i) fun _ => rich i) Λ₁ (h.image (Λ.fEmb Λ₁ fun i => (Γ i).diagonal))
  refine ⟨fun i => ⟨(E i).Ω, (E i).j.comp (Γ i).diagonal⟩, Ω, _, ‹_›, Λ', ‹_›, u,
    fun i => FlatTheory.trans (FlatTheory.ultra (Γ i) fun _ => FlatTheory.refl _) (f i), ?_⟩
  convert s using 1; refine Label.ext fun V _ => ?_
  obtain ⟨X, p, e⟩ := Λ.surjective (c V)
  simp only [Label.image_apply, ← e, Λ.fEmb_lim _ _ p, Λ₁.fEmb_lim _ _ (supported_fEmb _ p)]; rfl

end GaussianFoundations.Nullstellensatz.Cavity
