import Gln.GaussianModel.RationalPoints.SharpPoints.ContinuousPoints
import Gln.GaussianModel.RationalPoints.SharpPoints.Limit
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.Defs

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point Limit TopologicalSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {ι : Type} [Finite ι] {β : Type*} {l : Filter β} {X X' : β → ℕ → L.Sub (Fin 4)}

theorem IntTerm.to_eval' {Λ : Power L L'} {X : ℕ → L.Sub (Fin 4)} {Y} (t : Λ.To X Y) (f : IntTerm ι) : Λ.To (fun n => f.eval (X n)) (f.eval Y) := by
  induction f with
  | var => exact t
  | bot => exact Λ.to_bot
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f

theorem slow_tendsto {f : β → ℕ → ℝ} {a} (h : ∀ b, Tendsto (f b) (hyperfilter ℕ) (𝓝 a)) : ∀ᶠ m in slow l, Tendsto (fun n => f (m n) n) (hyperfilter ℕ) (𝓝 a) := by
  simp only [Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff, true_imp_iff] at h ⊢
  exact eventually_countable_forall.2 fun i => eventually_slow (p := fun b n => f b n ∈ Metric.ball a _) (.of_forall fun b => h b i)

theorem slow_point {Λ : Power L L'} {P : β → Point k L'} (t : ∀ b, Λ.Best (X b) (P b line)) {B} (h : ∀ᶠ b in l, (P b).naive < B) :
    ∀ᶠ m in slow l, ∃ Q : Point k L', Λ.To (fun n => X (m n) n) (Q line) ∧ Bdl (Q line) ∧ Q.naive ≤ B := by
  filter_upwards [eventually_slow (h.mono fun b h => (t b).tendsto_ht.eventually_le_const ((div_lt_iff₀ two_pos).1 h)), eventually_countable_forall.2 fun i =>
    slow_tendsto (l := l) fun b => (((lineRule i).lhs.to_eval' (t b).lim).le_iff ((lineRule i).rhs.to_eval' (t b).lim)).1 ((P b).holds i)] with m h r
  obtain ⟨Y, s, y, le⟩ := Λ.exists_lim_of_ht (h.mono fun n h => ⟨(t (m n)).bdl n, (div_one _).ge.trans h⟩)
  obtain ⟨Q, rfl⟩ := (exists_point_iff k).2 fun i => (((lineRule i).lhs.to_eval' s).le_iff ((lineRule i).rhs.to_eval' s)).2 (r i)
  exact ⟨Q, s, y, (div_le_iff₀ two_pos).2 le⟩

namespace Flat
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} (Λ : Flat c L') [c.C.toClass.HasScalars k] [Λ.emb.KeepsScalars k]

variable (k) in
theorem slow_below {Y Y' : β → L'.Sub (Fin 4)} (t : ∀ b, Λ.Optimal (X b) (Y b)) (t' : ∀ b, Λ.Optimal (X' b) (Y' b)) :
    ∀ᶠ m in slow l, ∀ {W W'} (z : Z.Seq), Λ.To (fun n => X (m n) n) W → Λ.To (fun n => X' (m n) n) W' →
      Below k (l ×ˢ comap Flow.Seq.lim (𝓝 z.lim)) (fun p => ![Λ.tr p.2 (Y p.1), Y' p.1]) ![Λ.tr z W, W'] := by
  have := Λ.keepsScalars (k := k)
  have : Countable GaussianInt := Function.Surjective.countable (f := fun p : ℤ × ℤ => ⟨p.1, p.2⟩) fun a => ⟨(a.re, a.im), rfl⟩
  have f (u) {X X' : ℕ → L.Sub (Fin 4)} {W W'} (z : Z.Seq) (t : Λ.To X W) (a : ∀ n, c.Alg (X n)) (t' : Λ.To X' W') :=
    (combFormula k u).to_eval (A := fun n => ![c.tr (z n) (X n), X' n]) (B := ![Λ.tr z W, W']) Λ.to_top (Fin.forall_fin_two.2 ⟨Λ.to_tr z t a, t'⟩)
  have H : ∀ᶠ m in slow l, ∀ u (q : ℚ) (s : countableBasis Z) (i : ℕ), IsCompact (closure s.1) →
      (∀ᶠ b in l, ∀ z : Z.Seq, z.lim ∈ closure s.1 → ht ((combFormula k u).eval ⊤ ![Λ.tr z (Y b), Y' b]) ≤ q) → ∀ᶠ n in hyperfilter ℕ,
        ∀ a ∈ closure s.1, NearHeight (1 / (i + 1)) (q + 1 / (i + 1)) ((combFormula k u).eval ⊤ ![c.tr a (X (m n) n), X' (m n) n]) := by
    simp only [eventually_countable_forall (l := slow l)]
    exact fun u q s i cs h => by
      have := eventually_slow (h.mono fun b h => Flow.Seq.uniformly cs (p := fun n a => NearHeight _ _ ((combFormula k u).eval ⊤ ![c.tr a (X b n), X' b n]))
        fun z m => (ht_le_iff_near (f u z (t b).lim (t b).alg (t' b).lim)).1
          ⟨Formula.mem _ Bdl.top (Fin.forall_fin_two.2 ⟨((t b).tr z).finiteHeight_of_best, (t' b).finiteHeight_of_best⟩), h z m⟩ i)
      exact this
  filter_upwards [H] with m H W W' z w w' u C e
  obtain ⟨p, hp, V, ⟨n, cV⟩, e⟩ : ∃ p ∈ l, ∃ V, (V ∈ 𝓝 z.lim ∧ IsCompact V) ∧ ∀ b ∈ p, ∀ z : Z.Seq, z.lim ∈ V → ht ((combFormula k u).eval ⊤ ![Λ.tr z (Y b), Y' b]) ≤ C :=
    let ⟨x, h, e⟩ := (l.basis_sets.prod ((compact_basis_nhds z.lim).comap Flow.Seq.lim)).eventually_iff.1 e; ⟨_, h.1, _, h.2, fun b p z q => @e (b, z) ⟨p, q⟩⟩
  obtain ⟨s, b, mem, sub⟩ := (isBasis_countableBasis Z).mem_nhds_iff.1 n
  replace sub := closure_minimal sub cV.isClosed
  refine le_of_forall_lt_rat_imp_le fun q lt => ((ht_le_iff_near (f u z w (fun n => (t _).alg n) w')).2 fun i => ?_).2
  filter_upwards [H u q ⟨s, b⟩ i (cV.of_isClosed_subset isClosed_closure sub) (mem_of_superset hp fun b h z m => (e b h z (sub m)).trans lt.le),
    z.tendsto ((isOpen_of_mem_countableBasis b).mem_nhds mem)] with n h m using h _ (subset_closure m)

theorem exists_limits [l.NeBot] {σ : Type} [Countable σ] {P : σ → β → Point k L'} {a : σ → ℝ} (h : ∀ j, Regular l (P j) (a j)) (m : ∀ j b, Λ.K (P j b line))
    [Countable β] : ∃ Q : σ → Point k L', (∀ j, (Q j).Over Λ.K) ∧ (∀ j R, (∀ b, P j b = R) → Q j = R) ∧
      (∀ j B, Tendsto (fun b => (P j b).naive) l (𝓝 B) → (Q j).naive ≤ B) ∧ ∀ i j (z : Z.Seq) x,
      Tendsto (fun p : β × Z.Seq => (Λ.move p.2 (P i p.1)).pairing (P j p.1)) (l ×ˢ comap Flow.Seq.lim (𝓝 z.lim)) (𝓝 x) → (Λ.move z (Q i)).pairing (Q j) = x := by
  have := Λ.keepsScalars (k := k)
  choose! X opt using fun P : Point k L' => Λ.exists_optimal (Y := P line)
  replace opt j b := opt _ (m j b) ((h j).isBundleLineIndex b)
  obtain ⟨S, cS, o⟩ := exists_on_family fun p : σ × β × ℕ => X (P p.1 p.2.1) p.2.2
  obtain ⟨g, d⟩ := Site.exists_disjoint cS cS
  have A j := (h j).bounded.elim fun B b => (slow_point (fun b => (opt j b).1) (b.mono fun _ h => h.trans_lt (lt_add_one B))).mono
    fun _ h => h.imp fun _ h => And.intro h.1 h.2.1
  have B j (q : ℚ) := eventually_imp_distrib_left.2 (slow_point (l := l) (B := q) fun b => (opt j b).1)
  have ev (r : ℕ) {X : ℕ → L.Sub (Fin 4)} {P : Point k L'} (t : Λ.To X (P line)) :
      Λ.To (fun n => (formula fun p : M k => line (2 ^ r • p)).eval ⊤ fun _ => X n) (P fun p => line (2 ^ r • p)) := by
    rw [P.eq_eval]; exact Formula.to_eval _ Λ.to_top fun _ => t
  have F j r := ((h j).limitHeightLowerBound₂ r).slow fun b => ev r (opt j b).lim
  have U i j := Λ.slow_below k (l := l) (opt i) fun b => (opt j b).perm g
  simp only [← eventually_countable_forall (l := slow l)] at A B F U
  obtain ⟨b, A, B, F, U⟩ := (A.and (B.and (F.and U))).exists
  choose Q t q using A
  have ov j : (Q j).Over Λ.K := over_iff.2 ⟨⟨_, t j, fun n => (opt j _).alg n⟩, q j⟩
  have le j : a j ≤ (Q j).canonical := le_canonical (q j) fun r => (F j r).le_ht (ev r (t j)) (mem (q j) _)
  have oP j b := Λ.on_of_to (opt j b).lim fun n => o (j, b, n); have oQ j := Λ.on_of_to (t j) fun n => o (j, _, n)
  have mv j b z := Λ.move_apply (z := z) (over_iff.2 ⟨m j b, (h j).isBundleLineIndex b⟩) line
  refine ⟨Q, ov, fun j R e => Point.ext ((t j).unique (by simpa only [e] using (opt j (b 0)).lim)), fun j C s => le_of_forall_lt_rat_imp_le fun r lt => ?_,
    fun i j z x => (((h i).1.comp tendsto_fst).push (fun p : β × Z.Seq => Λ.dilates p.2) ((Z.continuous_exp.tendsto _).comp (tendsto_comap.comp tendsto_snd))
      fun p => m i p.1).pairing_eq (g := g) ((h j).1.comp tendsto_fst) ⟨(Λ.over_move z (ov i)).bdl, ?_⟩ ⟨q j, le j⟩
      (fun p => mv i p.1 p.2 ▸ On.indep (Λ.on_tr _ (m i _) (oP i _)) (On.image (oP j _) g) d)
      (Λ.move_apply (z := z) (ov i) line ▸ On.indep (Λ.on_tr _ ((ov i).mem _) (oQ i)) (On.image (oQ j) g) d) ?_⟩
  · obtain ⟨R, u, -, le⟩ := B j r (s.eventually_lt_const lt)
    rwa [Point.ext ((t j).unique u)]
  · exact (mul_le_mul_of_nonneg_left (le i) (Z.exp_pos _).le).trans ((Λ.dilates z).canonical ((ov i).mem _) (q i)).ge
  · simpa only [mv, Λ.move_apply (ov i)] using U i j z (t i) (Λ.to_perm g (t j))

end Flat
end GaussianFoundations.Points
