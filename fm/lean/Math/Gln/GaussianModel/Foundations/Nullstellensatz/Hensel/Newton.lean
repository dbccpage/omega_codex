import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Cocycle
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Defs

namespace GaussianFoundations.Nullstellensatz.Hensel
open Galois Set Filter Topology Equiv Rough

variable {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {ε : ℝ}

theorem within_self {L : Lin} [Ranked L] {T : Type*} [MetricSpace T] (e : Set T → L.Sub Unit) : Within 0 e e := fun V c => by simp [c.closure_eq]

theorem small (p : 0 < ε) : ∀ᶠ n : ℕ in Ultrafilter.of (atTop : Filter ℕ), 1 / (n + 1 : ℝ) ≤ ε :=
  Ultrafilter.of_le _ (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)

theorem exists_step (h : Prop86) (lie : NoSmallSubgroups G) (p : 0 < ε) : ∃ δ > 0, ∀ (K : Lin) [Tensor K] [Complete K], Rich K →
    ∀ (c : Rough K G) S g, c.IsCocycle δ S g → ∀ δ' > 0, ∃ (c' : Rough K G) (S' g' : _), Maps 1 S g S' g' ∧ c'.IsCocycle δ' S' g' ∧ Within ε c c' := by
  by_contra! no
  choose K _ _ rich c S g x δ q no using fun n : ℕ => no _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨S₁, g₁, n₁, d₁, -, room⟩ := exists_universal (g := 1) countable_empty (by simp)
  choose π _ maps using fun n => room _ _ (x n).countable (x n).disjoint nofun
  replace x n := (x n).maps (maps n) n₁ d₁
  obtain ⟨L, _, _, Λ, _⟩ := exists_fUltra (.of atTop) K
  have y δ (q : 0 < δ) := (small q).mono fun n => (x n).mono
  have r := n₁.union (n₁.image g₁)
  obtain ⟨u, t⟩ := Λ.exists_tends_rough _ (fun V => supported_of_on r fun n => Rough.mem _ (x n).on V) fun δ q => (y δ q).mono fun _ k => k.error
  obtain ⟨n, J, 𝒱, _, K', _, _, Λ', _, w, S', g', ext, z, near⟩ :=
    (h lie rich Λ (t.isCocycle_rough r (fun n => (x n).on) y) t _ (half_pos p)).exists
  obtain ⟨v, t, -, k⟩ := Λ'.exists_rough_cocycle z
  replace near := near.trans (t.within_lim (half_pos (half_pos p))).symm (Rough.unions _) t.agrees.unions
  rw [coe_image] at near
  obtain ⟨j, k, near⟩ := ((k _ (q n)).and (SitedUltraproduct.eventually_within (Λ := Λ') (v := fun _ => (c n).image (perm (π n))) (ε := ε)
    (fun _ => Families.supported_const _) t.supported (fun _ => Rough.unions _) t.unions near (by linarith))).exists
  refine no n ((v j).image (perm (π n)⁻¹)) (π n ⁻¹' S') ((π n)⁻¹ * g' * π n) (fun s m => ?_)
    (k.maps (by simp [Maps]) (z.countable.preimage (π n).injective) ?_) ((within_emb (perm (π n))).1 (by simpa [coe_image] using near))
  · simpa [eq_symm_apply, (maps n s m).2] using ext _ (maps n s m).1
  · exact disjoint_left.2 fun _ a ⟨s, b, e⟩ => disjoint_left.1 z.disjoint a ⟨_, b, by simp [← e]⟩

theorem exists_cocycle (h : Prop86) (lie : NoSmallSubgroups G) (p : 0 < ε) : ∃ δ > 0, ∀ (K : Lin) [Tensor K] [Complete K], Rich K →
    ∀ (c : Rough K G) S g, c.IsCocycle δ S g → ∃ (c' : Label K G) (S' g' : _), Maps 1 S g S' g' ∧ c'.IsCocycle S' g' ∧ Within ε c c' := by
  obtain ⟨e, anti, mem, zero⟩ := exists_seq_strictAnti_tendsto' p
  choose δ q step using fun n : ℕ => exists_step h lie (sub_pos.2 (anti n.lt_succ_self))
  let η n := min (δ n) (1 / (n + 1))
  have pos n : 0 < η n := lt_min (q n) Nat.one_div_pos_of_nat
  refine ⟨_, pos 0, fun K _ _ rich c S g x => ?_⟩
  have : Nonempty (Rough K G) := ⟨c⟩
  choose! F₁ F₂ F₃ f using fun n (a : Rough K G × _ × _) (x : a.1.IsCocycle (η n) a.2.1 a.2.2) =>
    step n K rich _ _ _ (x.mono (min_le_left ..)) _ (pos (n + 1))
  let a n : Rough K G × Set Site × Perm Site := Nat.rec (c, S, g) (fun n a => (F₁ n a, F₂ n a, F₃ n a)) n
  replace x n : (a n).1.IsCocycle (η n) (a n).2.1 (a n).2.2 := Nat.rec x (fun n x => (f n _ x).2.1) n
  obtain ⟨S', g', n', d', maps⟩ := exists_union (fun n => (x n).countable) (fun n => (x n).disjoint) fun n => (f n _ (x n)).1
  have near n : ∀ᶠ m in Ultrafilter.of (atTop : Filter ℕ), Within (e n) (a n).1 (a m).1 := by
    refine Ultrafilter.of_le _ ((eventually_ge_atTop n).mono fun m l => .mono ?_ (Rough.unions _) (Rough.unions _) (sub_le_self _ (mem m).1.le))
    induction m, l using Nat.le_induction with
    | base => simpa using within_self _
    | succ m _ ih => exact sub_add_sub_cancel (e n) (e m) _ ▸ ih.trans (f m _ (x m)).2.2 (Rough.unions _) (Rough.unions _)
  replace x n := ((x n).extend (maps n) n' d').mono (min_le_right ..)
  have y δ (q : 0 < δ) := (small q).mono fun n => (x n).mono
  obtain ⟨L, _, _, Λ, _⟩ := exists_fUltra (.of atTop) fun _ : ℕ => K
  obtain ⟨u, t⟩ := Λ.exists_tends_rough _ (fun _ => Families.supported_of_countable) fun δ q => (y δ q).mono fun _ k => k.error
  obtain ⟨u, rfl⟩ := t.exists_diagonal fun ε p =>
    (zero.eventually_le_const p).exists.imp fun n l => (near n).mono fun _ k => k.mono (Rough.unions _) (Rough.unions _) l
  exact ⟨u, S', g', maps 0, .of_image _ (t.isCocycle_rough (n'.union (n'.image g')) (fun n => (x n).on) y),
    (within_emb _).1 (t.within_diagonal (Rough.unions _) (near 0) (mem 0).2)⟩

variable (G) in
theorem exists_ratio (p : 0 < ε) : ∃ δ > 0, ∀ (K : Lin) [Tensor K] [Complete K] (r : Rough K G) S g (c u : Label K G) S' g',
    Maps 1 S g S' g' → r.In (On (S ∪ g '' S)) → c.IsCocycle S' g' → u.Solves c S' g' → Within δ r c →
      ∃ v : Rough K G, (∀ t, On S (v.part t)) ∧ v.ErrorLe ε ∧ Within ε r (v.ratio g) := by
  by_contra! no
  choose K _ _ r S g c u S' g' maps o x sol near no using fun n : ℕ => no _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨L, _, _, Λ, _⟩ := exists_fUltra (.of atTop) K
  have s {ι : Type} [Finite ι] {X : ∀ n, (K n).Sub ι} : Families.supported K X := Families.supported_of_countable
  have all := countable_iUnion fun n => (x n).countable.union ((x n).countable.image (g' n))
  have oc n := (x n).on.subset (subset_iUnion (fun n => S' n ∪ g' n '' S' n) n)
  obtain ⟨C, tc⟩ := Λ.exists_tends c all oc
  obtain ⟨U, tu⟩ := Λ.exists_tends u all fun n => (sol n).1.subset (subset_iUnion_of_subset n subset_union_left)
  have tr : Λ.Tends (r ·) C := .of_approx (fun _ => s) (fun _ => Rough.unions _) fun δ q =>
    ⟨_, _, tc, (within_self C).mono (unions_label _) (unions_label _) q.le, (small q).mono fun n => (near n).mono (Rough.unions _) (unions_label _)⟩
  obtain ⟨ψ, hψ⟩ := Λ.exists_emb Λ (fun n => perm (g' n)) fun _ => s
  have second {v} (t : Λ.Tends v U) := t.emb (fun n => perm (g' n)) ψ fun _ _ => ⟨s, hψ s⟩
  obtain ⟨comm, mul⟩ := Label.isMul_iff.1 (tc.isMul (b := fun n => (u n).image (perm (g' n))) (second tu) tu all oc
    (fun n => ((sol n).1.copy _).subset (subset_iUnion_of_subset n subset_union_right)) fun n => (sol n).2)
  have sub n : S n ⊆ S' n := fun s m => (maps n s m).1
  have l : U.In (Λ.lying fun n => S n ∪ g' n '' S' n) := mul ▸ .mul (tr.mem SitedUltraproduct.closed_lying fun V => SitedUltraproduct.lying_lim s fun n =>
      Rough.mem _ ((o n).subset (union_subset_union_right _ ((image_congr fun s m => (maps n s m).2).trans_subset (image_mono (sub n))))) V)
    ((second tu).mem SitedUltraproduct.closed_lying fun V => SitedUltraproduct.lying_lim s fun n => On.inr ((sol n).1.copy _ V)) SitedUltraproduct.closed_lying
  obtain ⟨v, tv, ov, err⟩ := SitedUltraproduct.exists_rough (A := S) (fun V => SitedUltraproduct.lying_inter (l V)
    (tu.mem SitedUltraproduct.closed_lying (fun V => SitedUltraproduct.lying_lim s fun n => (sol n).1 V) V)
    fun n _ m => m.1.resolve_right (disjoint_left.1 (x n).disjoint m.2)) (countable_iUnion fun n => (x n).countable.mono (sub n))
  obtain ⟨W, a, b, tw⟩ := tv.prod (v' := fun n => (v n).image (perm (g' n))) (by simpa only [coe_image] using second tv) (fun _ => s) (by
    simp only [fun n => (v n).prod_univ ((v n).image (perm (g' n))) fun s _ t _ => On.indep (On.mono (ov n s) (sub n))
      (On.image (On.mono (ov n t) (sub n)) _) (x n).disjoint, image_apply, Λ.lim_inf s s, tv.top, (second tv).top, inf_idem])
  replace tw := tw.comap (f := fun p => p.1 * p.2⁻¹) (by fun_prop)
  have e : C = W.map fun p => p.1 * p.2⁻¹ := by rw [← comm.mul_inv_cancel_right, mul, ← b, ← a]; simp
  obtain ⟨n, err, k⟩ := ((err ε p).and (tr.eventually_within tw (e ▸ within_self C) p)).exists
  have e : (v n).image (perm (g' n)) = (v n).image (perm (g n)) := by
    simpa [Rough.image, funext_iff] using fun t => On.congr (ov n t) fun s m => (maps n s m).2.symm
  exact no n _ (ov n) err (by rw [e] at k; exact k)

theorem theoremB_of (h : Prop86) : TheoremB := by
  intro G _ _ _ _ _ _ lie ε p
  obtain ⟨η, q, remove⟩ := exists_ratio G p
  obtain ⟨δ, d, correct⟩ := exists_cocycle h lie (lt_min p q)
  refine ⟨δ, d, fun K _ _ rich r S g x => ?_⟩
  obtain ⟨c, S', g', maps, y, near⟩ := correct K rich r S g x
  replace near {δ} := near.mono (ε := δ) (Rough.unions _) (unions_label _)
  refine ⟨?_, c, S', g', maps, y, near (min_le_left ..)⟩
  obtain ⟨Ω, _, _, i, largest, -⟩ := theorem_B rich
  obtain ⟨u, H, sol, closed, ⟨E⟩⟩ := theorem_C rich largest y
  let N := i.range ⊔ u.field
  obtain ⟨j, hj⟩ := N.incl.exists_lift i fun _ _ X => N.range_incl.symm ▸ SubField.sup_left (i.range_self X)
  obtain ⟨u', hu⟩ := Label.exists_image (u := u) N.incl.toEmb fun V => N.exists_incl (Label.field_le.1 le_sup_right V)
  obtain ⟨v, k⟩ := remove N.lin (r.image j.toEmb) S g _ u' S' g' maps (x.image j).on (y.image j)
    (.of_image N.incl (by rw [hu]; convert sol using 1; exact Label.ext fun V _ => hj _)) 
    (by rw [coe_image]; exact (within_emb j.toEmb).2 (near (min_le_right ..)))
  have fix : E.action.fixed = j.range := E.fixed_action.trans (by ext; simp [← hj, N])
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  exact ⟨⟨N.lin, j⟩, H, E.action, v, closed, E.faithful_action, fix, E.action.swaps fix.ge ((rich.image j).swaps.mono le_rfl fix.le), k⟩

end GaussianFoundations.Nullstellensatz.Hensel
