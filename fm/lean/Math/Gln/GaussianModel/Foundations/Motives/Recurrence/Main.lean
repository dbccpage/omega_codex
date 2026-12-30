import Gln.GaussianModel.Foundations.Motives.Recurrence.Roots
import Gln.GaussianModel.Foundations.Motives.Recurrence.MeanInterpolation
import Gln.GaussianModel.Foundations.Motives.Recurrence.LowPointRecurrence

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Galois Integers Integers.Interpolation Metric Recurrence
open _root_.GaussianFoundations.Flow (line)
variable {L M : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [Tensor M] [Complete M] {Θ : Theta L} {A : ℝ → L.Sub Unit} {ξ : ℝ}

theorem Recurrence.isGaloisExt_of_le {K F N : SubField M} (h : IsGaloisExt K N) (rich : K.Rich) (l : K ≤ F) (l' : F ≤ N) : IsGaloisExt F N := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  let H : Subgroup G := E.action.fixing (F.preimage N.incl)
  have mem {g} : g ∈ H ↔ ∀ (ι : Type) [Finite ι] (X : M.Sub ι), F X → E g X = X :=
    ⟨fun h _ _ X m => by obtain ⟨X, rfl⟩ := N.exists_incl (l' m); rw [← E.incl_action, h m],
      fun h _ _ X m => N.incl.eq_iff.1 ((E.incl_action ..).trans (h _ _ m))⟩
  have e : fixedBy E H = F := SubField.ext fun _ _ X => (fixedBy_apply ..).trans
    ⟨fun h => ((Theory.out M).facts E rich).intermediate l l' h.1 fun g k => h.2 g (mem.2 k), fun m => ⟨l' m, fun _ h => mem.1 h _ _ m⟩⟩
  exact ⟨H, _, _, inferInstance, isCompact_iff_compactSpace.1 (E.action.isClosed_fixing _).isCompact, inferInstance, ⟨e ▸ subExt E H⟩⟩

namespace Recurrent
variable (r : Recurrent Θ.primes A)
include r

theorem interpolates (F : Above Θ line) (mem : ∀ ξ, F.field (A ξ)) (act : ∀ u ξ, F.act u (A ξ) = A (ξ + line.pos u))
    (cheap : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → SubspaceFamilyCondition (F.act · X)) (i : SitedFieldEmbedding M L) (le : Θ.field ≤ i.range) (le' : i.range ≤ F.field)
    {B : M.Sub Unit} (e : i B = A ξ) (lt : rk (A ξ) < 1) :
    Interpolates (Θ.field.preimage i) B 1 1 ∧ ∀ η > 0, ∃ π > 0, Interpolates (Θ.field.preimage i) B η π := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨j, keeps, -, diag⟩ := Λ.exists_ext
  obtain ⟨L', _, _, _, φ, c, keeps', swaps, theta, const⟩ := ThetaIsCurve.out (Θ.map j.weak) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨reg, _, _, _⟩ := CurveGraphs.out c
  have above : c.Alg ≤ (φ.comp j).above Θ.field.toClass := c.alg_le (Ext.closed_above _ Θ.field.closed)
    (fun _ _ _ h => Ext.neutral_le_above _ Θ.constants_le (c.C.neutral h)) fun g z => by
      simpa [theta, j.map_perm, φ.map_perm] using (φ.comp j).above_self (Θ.field.perm_mem g (Θ.mem (line.pos z)))
  rw [i.range_le] at le'
  let Shares (y : c.Point) (ψ : PartialFieldEmb F.field L₁) (η π : ℝ) := ∃ χ Ω, IsProfile χ ∧ 0 < ∫ σ, χ σ ∧ MeasurableSet Ω ∧
    π * ∫ σ, χ σ ≤ ∫ v in Ω, y.graph χ v ∧ ∀ v ∈ Ω, ∀ σ, y.Pure v σ → dist (val v (φ (j (A ξ)))) (val v (φ (ψ (F.act σ (A ξ))))) ≤ η
  let Low (y : c.Point) (ψ : PartialFieldEmb F.field L₁) := (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F.field X → c.C (φ (ψ X))) ∧
    ∀ v σ, y.Pure v σ → ∀ D : L.Sub Unit, Θ.field D → val v (φ (j D)) = val v (φ (ψ (F.act σ D)))
  have key {η π} (p : 0 < π) (h : ∃ᶠ y in c.generic, ∃ ψ, Low y ψ ∧ Shares y ψ η π) : Interpolates (Θ.field.preimage i) B η π := by
    intro X E a τ m t0 bound H
    obtain n | pos := le_or_gt a 0
    · have := bound ⊥ (Class.bot _); simp at this; nlinarith [rk_nonneg E]
    refine interpolate_mean (c := c) (X := φ (j (i X))) (h.mono fun y ⟨ψ, ⟨k, same⟩, χ, Ω, p, mass, meas, share, near⟩ => ?_) pos t0 fun U u => ?_
    · refine ⟨χ, Ω, p, mass, meas, share, fun σ => φ (ψ (F.act σ (i E))), φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ (le' E)) (F.act.continuous (le' E))),
        fun σ => ⟨k (F.act.mem σ (le' E)), by simp [le' E]⟩, fun v m σ u => ?_⟩
      let τ := (φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ
      let w : PartialRankEmbedding (Neutral (L := L')) (Fib v) := ⟨⟨fun X => val v X, val_inf v, fun f _ => val_map v f, fun f _ => val_comap v f⟩, fun _ => (val v).rk_eq _⟩
      rw [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]
      exact sub_le_sub_left (H (Fib v) ⟨⟨(val v).toLax.comp (φ.toLax.comp (j.toLax.comp i.toLax)), by simp⟩, by simp [φ.map_perm, j.map_perm, val_perm]⟩
        ⟨(w.comp τ.toPartialRankEmbedding fun _ _ _ m => c.C.neutral (k (F.act.mem σ m))).compEmb i.toEmb le', fun g X => by simp [w, τ.map_perm g (le' X), val_perm]⟩
        (fun D => same v σ u (i D)) (by simpa [w, τ, e] using near v m σ u)) _
    obtain ⟨V, v, eq, l, -⟩ := (φ.comp j).exists_near (keeps'.comp keeps) swaps (above (reg u)) (i X)
    obtain ⟨V, -, rfl⟩ := le v
    simp only [excess_eq_rank_sub_rank_inf₂, Ext.comp_apply, Emb.rk_eq, ← Hom.map_inf] at eq l
    have := bound V v; rw [inf_comm] at this ⊢; rw [← eq]; linarith
  have low : ∃ᶠ y in c.generic, ∃ ψ, Low y ψ ∧ Shares y ψ 1 1 ∧ ∀ η > 0, ∀ᶠ π in 𝓝[>] 0, Shares y ψ η π := by
    refine ((frequently_limit Λ φ j @diag c theta const).and_eventually c.fine).mono fun y ⟨⟨P, far, point⟩, f⟩ => ?_
    obtain ⟨ψ, k⟩ := exists_emb Λ F.act cheap far
    have lim t : ψ (Θ.A t) = Λ.lim fun n => Θ.A (t + -P n) := by simpa [F.act_theta] using (k (F.le (Θ.mem t))).2.lim_eq.symm
    have pure v σ : y.Pure v σ ↔ ∀ t, val v (φ (j (Θ.A t))) = val v (φ (ψ (F.act σ (Θ.A t)))) :=
      Iff.trans (forall_congr' fun z => by rw [point, theta, F.act_theta, lim]; rfl) (Function.RightInverse.surjective line.pos_real).forall.symm
    have p {ℓ : ℝ} := IsProfile.const (isOpen_ball (x := (1 : line)) (ε := ℓ)).measurableSet isBounded_ball zero_le_one
    have mass {ℓ : ℝ} (l : 0 < ℓ) : 0 < ∫ σ : line, (ball 1 ℓ).indicator (fun _ => (1 : ℝ)) σ := by
      rw [integral_indicator_const _ measurableSet_ball]; exact smul_pos (ENNReal.toReal_pos (measure_ball_pos _ _ l).ne' measure_ball_ne_top) one_pos
    refine ⟨ψ, ⟨fun m => const _ _ (k m).1, fun v σ u D d => ?_⟩, ⟨_, .univ, p, mass one_pos, .univ,
      by rw [one_mul, setIntegral_univ, f.integral_graph p.2.1], fun _ _ _ _ => (Galois.dist_le_card ..).trans (by simp)⟩, fun η o => ?_⟩
    · obtain ⟨ψ', low, t⟩ := exists_low Λ Θ.cover.toAbove (fun _ _ _ => (global Θ.primes one_pos).isCode_of_theta _) j φ @diag const far
      have gen s : φ (ψ' (Θ.cover.act σ (Θ.A s))) = φ (ψ (F.act σ (Θ.A s))) := by rw [F.act_theta, Θ.cover.act_theta, lim, (t _).lim_eq]
      refine (low.val_eq (fun s => ((pure v σ).1 u s).trans (congrArg _ (gen s).symm)) d).trans (congrArg (val v ·) ?_)
      refine fieldOf_ext ((φ.toFieldEmbedding.compPartialFieldEmb ψ').comp (Θ.cover.act σ) fun _ _ _ => Θ.cover.act.mem σ) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ)
        le_rfl F.le (fun {_ _ X} n => ?_) gen d
      rw [PartialFieldEmb.comp_apply, Acts.const _ _ n, low.fix n]
      simpa [n] using (diag X).unique (by simpa [n] using (k (F.act.constants_le n)).2)
    obtain ⟨ε, e, small, room⟩ := ((eventually_le_nhds (show 0 < η / 24 by positivity)).and (eventually_le_nhds (show 0 < (1 - rk (A ξ)) / 9 by linarith))).exists_gt
    obtain ⟨ℓ, l, cont⟩ := Metric.uniformContinuous_iff_le.1 r.uniformContinuous ε e
    obtain ⟨V, v0, hV⟩ := exists_div_le Λ (D := Θ.primes) (ℓ := ℓ) (P := P) (fun _ => sum_primes_nonneg _ _) fun _ => le_rfl
    let Ω := {v : L'.Place | dist (val v (φ (j (A ξ)))) (val v (φ (ψ (A ξ)))) ≤ 22 * ε} ∩ y.offset ⁻¹' closedBall 1 ℓ
    have pos : 0 < ∫ v in Ω, y.graph ((ball 1 (ℓ + 1)).indicator fun _ => 1) v := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (y.graph_nonneg p)) (f.integrable_graph p.2).integrableOn, pos_iff_ne_zero, ← frequently_ae_mem_iff]
      refine (r.frequently_near Λ φ e l (fun t => by simpa [act] using (F.act (line.real (t - ξ))).rk_eq (mem ξ)) (by linarith) cont far v0 hV (diag _)
        (Y := ψ (A ξ)) (by simpa [act] using (k (mem ξ)).2)).mp ?_
      filter_upwards [ae_pure_limit Λ φ j @diag F l far v0 hV fun m => (k m).2, f.ae_unit_pos] with v h unit ⟨n, near⟩
      obtain ⟨σ, m, u⟩ := h n
      rw [← pure] at u; rw [← u.offset_eq] at m
      exact ⟨mul_ne_zero (unit ⟨σ, trivial, u⟩).ne' (by simpa using closedBall_subset_ball (lt_add_one ℓ) m), near, m⟩
    replace mass := mass (add_pos l one_pos)
    filter_upwards [Ioo_mem_nhdsGT (div_pos pos mass)] with π h
    refine ⟨_, Ω, p, mass, (measurableSet_le (continuous_dist_val ..).measurable measurable_const).inter (y.measurable_offset measurableSet_closedBall),
      ((lt_div_iff₀ mass).1 h.2).le, fun v m σ u => ((dist_triangle _ _ _).trans (add_le_add m.1.out (((val v).dist_le ..).trans (c := ε) ?_))).trans
        (show 22 * ε + ε ≤ η by linarith)⟩
    rw [act, φ.dist_eq, ψ.dist_eq (mem _) (mem _)]
    exact cont (by simpa [u.offset_eq, Flow.line.dist_eq] using m.2)
  refine ⟨key one_pos (low.mono fun _ ⟨ψ, l, s, _⟩ => ⟨ψ, l, s⟩), fun η o => ?_⟩
  obtain ⟨π, p, h⟩ := exists_frequently (p := fun y π => ∃ ψ, Low y ψ ∧ Shares y ψ η π) (low.mono fun _ ⟨ψ, l, _, s⟩ => (s η o).mono fun _ s => ⟨ψ, l, s⟩)
  exact ⟨π, p, key p h⟩

theorem mem_closure {Ω : SubField L} (cl : IsClosure Θ.field Ω) (ξ) : Ω (A ξ) := by
  obtain z | pos := (rk_nonneg (A ξ)).eq_or_lt'
  · exact rk_eq_zero.1 z ▸ Ω.bot
  obtain z | lt := (rk_le_one (A ξ)).eq_or_lt
  · exact (rk_eq_card (X := A ξ)).1 (by simpa) ▸ Ω.top
  obtain ⟨F, mem, act, -, cheap⟩ := exists_above r
  obtain ⟨M, _, _, i, B, e, range, gen⟩ := Recurrence.exists_adjoin Θ.field (A ξ)
  have le : Θ.field ≤ i.range := range ▸ le_sup_left
  have im : (Θ.field.preimage i).image i = Θ.field := ((SubField.gc _).l_u_le _).antisymm fun _ _ _ k => by obtain ⟨U, -, rfl⟩ := le k; exact ⟨U, k, rfl⟩
  have rich : (Θ.field.preimage i).Rich := .of_image i (im.symm ▸ rich Θ.constants_le)
  obtain ⟨sep, near⟩ := r.interpolates F mem act cheap i le (range ▸ sup_le F.le (SubField.single_le.2 (mem ξ))) e lt
  obtain ⟨Ω₁, _, _, σ, N, gal, sub⟩ := exists_galois rich gen (by rwa [← i.rk_eq, e]) sep near
  obtain ⟨inv, back⟩ := σ.exists_inverse
  obtain ⟨Ω₂, _, _, j, τ, ext⟩ := (isGaloisExt_of_le gal (rich.image σ) ((SubField.gc σ).monotone_l le_top) sub).extend
    ((SubField.Rich.of_image i (Integers.rich (Θ.constants_le.trans le))).image σ) (i.compPartialFieldEmb inv)
  have same {ι : Type} [Finite ι] (X : M.Sub ι) : τ (σ X) = j (i X) := (ext (σ.range_self X)).trans (congrArg (j <| i ·) (back X))
  have eq : (τ.restrict gal.le).range = ((Θ.field.preimage i).image i).image j := by ext; simp [PartialFieldEmb.range_apply, same]
  simpa [e] using cl.2 _ j τ.range (im ▸ eq ▸ gal.map τ) ⟨_, sub (σ.range_self B), same B⟩

theorem liesAlong {Z : Flow} (N : Cover Θ Z) (m : ∀ ξ, N.field (A ξ)) : LiesAlong N.act A := by
  obtain ⟨F, mem, act, least, -⟩ := exists_above r
  have le := least _ N.le m
  let S : Subgroup Z := ⟨⟨⟨{u | ∀ ξ, N.act u (A ξ) = A (ξ + Z.pos u)}, fun a b ξ => by rw [N.act.mul_apply _ _ (m ξ), a, b, Z.pos_mul, add_assoc]⟩, by simp [m]⟩,
    fun {u} a ξ => by simpa [m] using congrArg (N.act u⁻¹ ·) (a (ξ + Z.pos u⁻¹)).symm⟩
  obtain ⟨Z', i, -, pos, range⟩ := Symmetry.exists_subflow S (by
      show IsClosed {u | ∀ ξ, _}; rw [Set.ofPred_forall]
      exact isClosed_iInter fun ξ => isClosed_eq (N.act.continuous (m ξ)) (r.uniformContinuous.continuous.comp (continuous_const.add Z.continuous_pos))) fun t => by
    obtain ⟨Ω, _, _, j, τ, ext⟩ := (isGaloisExt_of_le N.isGaloisExt (rich Θ.constants_le) F.le le).extend (rich F.act.constants_le) (F.act (line.real t))
    obtain ⟨g, k⟩ := N.galExt.conjugate (j.compPartialFieldEmb (N.act (Z.real t))) τ fun _ _ Y y =>
      (ext (F.le y)).trans (congrArg (j ·) (F.apply_eq N.toAbove (by simp) y))
    refine ⟨g * Z.real t, fun ξ => ?_, by simp [Z.mem_ker.1 g.2]⟩
    simpa [act, m] using (k (m ξ)).symm.trans (ext (mem ξ))
  exact ⟨m 0, fun t => i (Z'.real t), i.continuous.comp Z'.continuous_real, by simp [Z'.real_add], fun ξ =>
    ⟨by simp [pos], by simpa [pos] using (range.le ⟨Z'.real ξ, rfl⟩ 0).symm⟩⟩

theorem exists_tower {F : Frobenii Θ.primes} {Ω : SubField L} (cl : IsClosure Θ.field Ω)
    (h : ∀ X : ℕ → L.Sub Unit, (∀ n, Ω (X n)) → ∃ (Z : Flow) (N : Cover Θ Z), Nonempty (Tower F N.act) ∧ ∀ n, N.field (X n)) :
    ∃ (Z : Flow) (N : Cover Θ Z), Nonempty (Tower F N.act) ∧ LiesAlong N.act A := by
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨Z, N, T, m⟩ := h _ fun n => r.mem_closure cl (u n)
  exact ⟨Z, N, T, r.liesAlong N fun ξ => dense.induction_on ξ ((N.field.closed _).preimage r.uniformContinuous.continuous) m⟩

end Recurrent
end GaussianFoundations.Motives
