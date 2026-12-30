import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

variable {Ω Ω' K K' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor K] [Tensor K'] {P P' G G' ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {k : SubField Ω}
  {l : Filter P} {j : PartialFieldEmb k K} {x : G → Ω.Sub Unit} {a : P → G → K.Sub Unit} {X Y : Ω.Sub ι} {A B : P → K.Sub ι} {T U : Set Site}

theorem exists_perm_into (c : T.Countable) (u : (U \ T).Infinite) (X : Ω.Sub ι) : ∃ g : Perm Site, (∀ s ∈ T, g s = s) ∧ On (T ∪ U) (perm g X) := by
  classical
  obtain ⟨V, v, d, o⟩ := exists_on_union T X
  obtain ⟨e, i⟩ := Set.countable_iff_exists_injOn.1 v
  have m (n) := (u.natEmbedding _ n).2
  obtain ⟨g, h⟩ := Site.exists_extend (c.union v) (f := fun s => if s ∈ T then s else u.natEmbedding _ (e s)) fun s a t b h => by
    dsimp only at h
    split_ifs at h with p q q
    exacts [h, ((m _).2 (h ▸ p)).elim, ((m _).2 (h ▸ q)).elim, i (a.resolve_left p) (b.resolve_left q) ((u.natEmbedding _).injective (Subtype.ext h))]
  have f (s) (t : s ∈ T) : g s = s := by simp [h s (.inl t), t]
  refine ⟨g, f, On.mono (On.copy o f) (Set.union_subset_union_right _ ?_)⟩
  rintro _ ⟨s, t, rfl⟩
  simpa [h s (.inr t), Set.disjoint_right.1 d t] using (m _).1

section
variable (h : Tracks l (fun _ => j) a x A X)
include h

theorem _root_.Maass.Tracks.of_dist (d : Tendsto (fun z => dist (B z) (A z)) l (𝓝 0)) : Tracks l (fun _ => j) a x B X :=
  .of_near fun _ e => ⟨X, A, h, by simpa, d.eventually_lt_const e⟩

theorem _root_.Maass.Tracks.of_le {l' : Filter P} (le : l' ≤ l) : Tracks l' (fun _ => j) a x A X := fun ε e => (h ε e).imp fun _ h => ⟨h.1, le h.2⟩

theorem _root_.Maass.Tracks.image {R : Ω.Sub (ι ⊕ κ)} {C} (r : Tracks l (fun _ => j) a x C R) :
    Tracks l (fun _ => j) a x (fun z => (C z).relImage (A z)) (R.relImage X) := ((h.comap _).inf r).map _

theorem _root_.Maass.Tracks.preimage {R : Ω.Sub (κ ⊕ ι)} {C} (r : Tracks l (fun _ => j) a x C R) :
    Tracks l (fun _ => j) a x (fun z => (C z).relPreimage (A z)) (R.relPreimage X) := ((h.comap _).inf r).map _

theorem _root_.Maass.Tracks.transport {k' : SubField Ω'} {l' : Filter P'} {j' : PartialFieldEmb k' K'} {x' : G' → Ω'.Sub Unit} {a' : P' → G' → K'.Sub Unit}
    (σ : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding K K') {e : P' → P} (t : Tendsto e l' l)
    (const : ∀ {ι : Type} [Finite ι] (C : Ω.Sub ι), k C → Tracks l' (fun _ => j') a' x' (fun _ => τ (j C)) (σ C))
    (gen : ∀ g, Tracks l' (fun _ => j') a' x' (fun z => τ (a (e z) g)) (σ (x g))) : Tracks l' (fun _ => j') a' x' (fun z => τ (A (e z))) (σ X) :=
  .of_near fun ε pos => by
    obtain ⟨r, p, q⟩ := h ε pos
    refine ⟨σ (r.eval (.id _) (allCopies x)), fun z => τ (r.eval j.toPHom (allCopies (a (e z)))), ?_, by simpa, by simpa using t.eventually q⟩
    simpa [Expr.eval, allCopies] using (Tracks.sigma fun i => (gen (r.g i).2).copy (r.g i).1).image (const _ r.const)

end

variable (h : TendsToType l (fun _ => j) a x)
include h

theorem _root_.Maass.TendsToType.tendsto_excess (p : Tracks l (fun _ => j) a x A X) (q : Tracks l (fun _ => j) a x B Y) :
    Tendsto (fun z => exc (A z) (B z)) l (𝓝 (exc X Y)) := (h.tendsto_rk (p.sup q)).sub (h.tendsto_rk q)

variable [Complete K]

theorem _root_.Maass.TendsToType.exists_values (m : k.adjoin x X) : ∃ A, Tracks l (fun _ => j) a x A X := by
  have (n : ℕ) : ∃ Y B, Tracks l (fun _ => j) a x B Y ∧ dist X Y < (1 / 2) ^ n := by
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 (SubField.adjoin_iff_span.1 m) ((1 / 2) ^ n) (by positivity)
    obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 y
    exact ⟨_, fun z => e.eval j.toPHom (allCopies (a z)), fun ε p => ⟨e, by simp [p.lt]⟩, d⟩
  choose Y B t d using this
  let C (z) : ℕ → K.Sub ι := Nat.rec (B 0 z) fun n D => if dist D (B (n + 1) z) < 2 * (1 / 2) ^ n then B (n + 1) z else D
  have s (z n) : C z (n + 1) = if dist (C z n) (B (n + 1) z) < 2 * (1 / 2) ^ n then B (n + 1) z else C z n := rfl
  have e (n) : ∀ᶠ z in l, C z n = B n z := by
    induction n with
    | zero => exact .of_forall fun _ => rfl
    | succ n ih =>
      have : dist (Y n) (Y (n + 1)) < 2 * (1 / 2) ^ n := by
        linarith [dist_triangle_left (Y n) (Y (n + 1)) X, d n, d (n + 1), pow_succ (1 / 2 : ℝ) n, pow_pos (one_half_pos (α := ℝ)) n]
      filter_upwards [ih, (h.tendsto_dist (t n) (t (n + 1))).eventually_lt_const this] with z p q
      simp only [s, p, q, ↓reduceIte]
  choose A _ near using fun z => exists_tendsto_of_geometric (X := C z) (C := 2) one_half_lt_one fun n => by
    rw [s]; split_ifs with p; exacts [p.le, by simp]
  refine ⟨A, .of_near fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) (one_half_lt_one (α := ℝ))
  exact ⟨_, _, t n, by linarith [d n], (e n).mono fun z e => by rw [← e, dist_comm]; exact (near z n).trans_lt ((div_lt_iff₀ (by norm_num)).2 (by linarith))⟩

theorem _root_.Maass.TendsToType.exists_values_on [∀ g, HasLim (a · g)] (t : Tracks l (fun _ => j) a x A X) (c : T.Countable) (o : On T X) :
    ∃ B, Tracks l (fun _ => j) a x B X ∧ ∀ z, On T (B z) := by
  choose B _ b d using fun z => (⊤ : SubField K).exists_on_dist_le_distOver c (X := A z) trivial
  refine ⟨B, .of_near fun ε pos => ⟨X, A, t, by simpa, ?_⟩, b⟩
  obtain ⟨e, -, near⟩ := t (ε / 5) (by positivity)
  have : HasLim fun z => e.eval j.toPHom (allCopies (a z)) := by unfold Expr.eval allCopies relImage; infer_instance
  obtain ⟨C, ⟨U, u, on⟩, near⟩ : ∃ C : P → K.Sub ι, (∃ U : Set Site, U.Countable ∧ ∀ z, On U (C z)) ∧ ∀ᶠ z in l, dist (A z) (C z) < ε / 5 := ⟨_, this.out, near⟩
  obtain ⟨g, fix, dis⟩ := exists_copy (T := U \ T) c (u.mono Set.sdiff_subset) u Set.disjoint_sdiff_right
  have lim := h.tendsto_dist t (t.copy g)
  rw [On.fixed o fix, dist_self] at lim
  filter_upwards [near, lim.eventually_lt_const (show 0 < ε / 5 by positivity)] with z p q
  have := distOver_eq c fix (X := C z) (Y := C z) ⟨U, On.inr (on z),
    On.mono (On.copy (T := U \ T) (On.mono (on z) (by simp)) fix) (Set.union_subset_union_right _ dis.subset_compl_left)⟩
  linarith [d z, distOver_le_add c (A z) (A z) (C z) (C z), dist_comm (A z) (C z), dist_triangle4 (C z) (A z) (perm g (A z)) (perm g (C z)),
    (perm g).dist_eq (A z) (C z)]

theorem _root_.Maass.TendsToType.exists_values_rk [IsRich K] [∀ g, HasLim (a · g)] (t : Tracks l (fun _ => j) a x A X) {M N : Ω.Sub ι} (m : k M) (n : k N)
    (lo : M ≤ X) (hi : X ≤ N) (c : T.Countable) (u : (U \ T).Infinite) (o : On T X) (oM : On T M) (oN : On T N) :
    ∃ B, Tracks l (fun _ => j) a x B X ∧ ∀ z, On (T ∪ U) (B z) ∧ j M ≤ B z ∧ B z ≤ j N ∧ rk (B z) = rk X := by
  obtain ⟨A, t, on⟩ := h.exists_values_on t c o
  have le : j M ≤ j N := j.mono m n (lo.trans hi)
  have t := (Tracks.const m).sup (t.inf (.const n))
  rw [inf_of_le_left hi, sup_of_le_right lo] at t
  have key (A : K.Sub ι) (on : On T A) (p : j M ≤ A) (q : A ≤ j N) : ∃ B, (On (T ∪ U) B ∧ j M ≤ B ∧ B ≤ j N ∧ rk B = rk X) ∧ dist B A = dist (rk A) (rk X) := by
    obtain ⟨B, b₁, b₂, r, d⟩ : ∃ B, j M ≤ B ∧ B ≤ j N ∧ rk B = rk X ∧ dist B A = dist (rk A) (rk X) := by
      obtain s | s := le_total (rk A) (rk X)
      · obtain ⟨B, -, b₁, b₂, r⟩ := rich_top.exists_between trivial trivial q s ((rk_mono hi).trans (j.rk_eq n).ge)
        exact ⟨B, p.trans b₁, b₂, r, by rw [dist_comm, dist_of_le b₁, r, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]⟩
      · obtain ⟨B, -, b₁, b₂, r⟩ := rich_top.exists_between trivial trivial p ((j.rk_eq m).le.trans (rk_mono lo)) s
        exact ⟨B, b₁, b₂.trans q, r, by rw [dist_of_le b₂, r, Real.dist_eq, abs_of_nonneg (by linarith)]⟩
    obtain ⟨g, fix, into⟩ := exists_perm_into c u B
    refine ⟨perm g B, ⟨into, ?_, ?_, by simpa⟩, ?_⟩
    · exact On.fixed (j.on m oM) fix ▸ (perm g).mono b₁
    · exact On.fixed (j.on n oN) fix ▸ (perm g).mono b₂
    · rw [← d, ← (perm g).dist_eq B, On.fixed on fix]
  choose B b d using fun z => key (j M ⊔ A z ⊓ j N) (Class.sup _ (j.on m oM) (Class.inf _ (on z) (j.on n oN))) le_sup_left (sup_le le inf_le_right)
  exact ⟨B, t.of_dist (by simpa only [d] using tendsto_iff_dist_tendsto_zero.1 (h.tendsto_rk t)), b⟩

end RankTwoForms.Points
