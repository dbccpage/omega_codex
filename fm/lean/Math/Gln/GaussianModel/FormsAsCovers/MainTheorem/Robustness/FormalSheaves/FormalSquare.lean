import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalModuleIdentification
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.DirectImagesAgree

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (berth relationSites)
open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ : Type} [Ring Λ] {k : ℕ} {a T : ℚ} {D E : ℚ × ℚ} {f : c.square.R}

set_option maxHeartbeats 600000

variable (c) in
abbrev onX : c.R → c.square.R := fun s => c.square.snd s

theorem moveHom_onX (J) (s : c.R) : moveHom J (onX c s) = onX c (moveHom J s) := (QuaternionForms.map_move J _ (map_smul c.square.snd) s).symm

theorem lies_onX {S} {s : c.R} (l : Lies S s) : Lies S (onX c s) := c.square.snd.lies_iff.2 l

variable (c) in
structure HasRows (M : Presentation c.R Λ k) (a : ℚ) (𝓢 : Graded (ℚ × ℚ) c.square.R) : Prop where
  gen : onX c (c.Θ a) ∈ 𝓢.sec (0, a)
  rel (r i : Fin k) : moveHom relationSites (onX c (M.q r i)) ∈ 𝓢.sec (0, M.deg r)

theorem eventually_hasRows (M : Presentation c.R Λ k) (pos : 0 ≤ a) : ∀ᶠ 𝓢 in c.square.graded.large, HasRows c M a 𝓢 :=
  ((Graded.eventually_mem (Setup.snd_mem (c.Θ_mem pos))).and (eventually_all.2 fun r => eventually_all.2 fun i =>
    Graded.eventually_mem (Layer.graded_move relationSites (Setup.snd_mem (c := c) (a := M.deg r) (M.mem r i))))).mono fun _ h => ⟨h.1, h.2⟩

theorem direct_const (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ) {s} (m : s ∈ (sections c.R).sec a) (k : onX c s ∈ 𝓢.sec (0, a)) : Φ ((0, T) - (0, a)) (0, T) (onX c s) ∈ consts c.R := by
  obtain ⟨π, -, e⟩ := h.exists_model (𝓡 := .closure {(a, s)}) (Graded.closure_le.2 (singleton_subset_iff.2 m)) (image_subset_iff.2 fun p m =>
    (Graded.mem_of_le ((Graded.closure_le (F := {(a, s)}) (𝓡 := 𝓢.comap (.inr ℚ ℚ) c.square.snd.toRingHom)).2 (singleton_subset_iff.2 k)) (a := p.1) (s := p.2) m :))
  rw [Prod.mk_sub_mk, sub_self]
  exact mem_of_eq_of_mem (e (T - a) T 0 s (Graded.mem_sub (Graded.subset_closure (mem_singleton (a, s))) T)) (π ..).2

theorem berth_direct (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (m : f ∈ 𝓢.sec (E - D)) (l : Lies (range Layer.spare)ᶜ f) : moveHom berth (Φ D E f) = ev (Φ D E f) := by
  obtain ⟨T, -, lies⟩ := h.lies
  refine Mirror.move_congr (lies m (l.mono Layer.relationSites_subset)) fun _ m => Layer.berth_eq ?_
  obtain ⟨v, n, rfl⟩ | ⟨v, -, rfl⟩ := m
  exacts [by simpa using n, by simp]

theorem evenSiteEmbedding_direct (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ) (m : f ∈ 𝓢.sec (E - D)) (l : Lies (range evenSpareSiteEmbedding)ᶜ f) :
    moveHom evenSiteEmbedding (Φ D E f) = od (moveHom paritySiteEmbedding (moveHom berth (Φ ((0, E.2) - (E - D)) (0, E.2) f))) := by
  obtain ⟨T, -, lies⟩ := h.lies
  rw [← h.shift (a := D) (b := E) (a' := (0, E.2) - (E - D)) (b' := (0, E.2)) m (by rwa [sub_sub_cancel]) (by simp [first]) rfl]
  refine (Mirror.move_congr (J' := (berth.trans paritySiteEmbedding).trans odd) (lies m l) fun _ m => evenSiteEmbedding_eq ?_).trans (by simp only [od, QuaternionForms.moveHom_apply, Variety.move_move'])
  obtain ⟨v, n, rfl⟩ | ⟨v, -, rfl⟩ := m
  exacts [by simpa using n, by simp]

theorem sees_of_mirror {M : Presentation c.R Λ k} (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false ν τ 𝓢 Φ') (has : HasRows c M a 𝓢) (top : T + a ≤ τ) (pos : 0 ≤ τ)
    {μ : ScaledLengthModel c.M.X} (maps : 𝓢.Maps μ.𝓡 Prod.snd Φ) (mθ : c.Θ a ∈ μ.𝓡.sec a) (mq : ∀ r i, M.q r i ∈ μ.𝓡.sec (M.deg r))
    {κ : ℚ × ℚ → (consts c.M.X.Lim)ˣ} (off : ∀ D, Lies unshared (κ D).1.1) (e : ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → b ≤ (τ, τ) →
      (κ b).1 * μ.π a.2 b.2 (moveHom berth (Φ a b f)) = μ.π a.1 b.1 (moveHom evenSiteEmbedding (Φ' a b f)) * (κ a).1) :
    Sees (onX c) 𝓢 Φ Φ' M a (c.Θ a) T τ (ν * τ ^ (2 * frank n - 2)) μ fun t => κ (t, T + a) := by
  have const {s : c.R} (m : s ∈ consts c.R) : moveHom paritySiteEmbedding (moveHom berth s) ∈ consts c.R := (moveConsts paritySiteEmbedding (moveConsts berth ⟨s, m⟩)).2
  have other {t u v s} (m : onX c s ∈ 𝓢.sec ((t, v) - (t, u))) : Φ (t, u) (t, v) (onX c s) = ev s * Φ (t, T) (t, T) 1 :=
    (h.other (s := s) m rfl).trans (congrArg (ev s * ·) (h.shift (𝓢.one_mem' _) (𝓢.one_mem' _) rfl rfl))
  have rep := μ.is.isRep
  refine ⟨maps, mθ, forall_mem_range.2 fun r _ => mq r, ?_, fun {t} l => ⟨?_, ?_⟩, fun {t p} l m lies => ⟨κ ((t, T) - p.1), ?_⟩,
    fun {t} l r => ⟨κ (t, T + a - M.deg r), off _, fun i => ?_⟩, fun _ => off _, ?_⟩
  · rintro _ (rfl | ⟨r, rfl⟩ | ⟨_, ⟨⟩, _⟩) i <;> apply const
    · exact direct_const h' (μ.is.le _ mθ) has.gen
    · dsimp only; rw [moveHom_onX]; exact direct_const h' (full_sections.move relationSites (M.mem r i)) (moveHom_onX relationSites (M.q r i) ▸ has.rel r i)
  · obtain ⟨e, m, k⟩ := h.one_eq (t, T); exact k ▸ (moveConsts odd ⟨e, m⟩).2
  · have := h.comes.pos
    rw [h.rank (a := (t, T)) l]; gcongr; exact max_le (Rat.cast_le.2 l) (Rat.cast_nonneg.2 pos)
  · have x : onX c (c.Θ a) ∈ 𝓢.sec ((t, T + a) - (t, T)) := by simpa only [Prod.mk_sub_mk, sub_self, add_sub_cancel_left] using has.gen
    have y := Graded.mem_sub m (t, T)
    have z := Graded.mul_mem' x y
    have scalar := c.Θ_scalar a
    replace lies := lies_both (lies_onX (.of_fixed scalar.fixed)) lies
    have key := e z ⟨l, top⟩
    rw [berth_direct h z lies, evenSiteEmbedding_direct h' z (lies.mono (compl_subset_compl.2 (range_subset_iff.2 fun _ => ⟨_, rfl⟩))), h.isRep.mul x y, other x, mul_assoc,
      h.isRep.one_mul y, scalar.ev_eq, (scalar.commute _).eq, map_mul, scalar.ev_eq,
      show (t, T + a) - ((t, T) - p.1) = (0, a) + p.1 by ext <;> dsimp <;> ring] at key
    rwa [scalar.odd_eq_self, ← rep.mul (a := T - p.1.2) (b := T - p.1.2 + a) (c := T + a) (s := ev (Φ ((t, T) - p.1) (t, T) p.2)) (s' := c.Θ a)
      (μ.full.move even (by rw [add_sub_add_right_eq_sub]; exact maps.mem y)) (by rwa [add_sub_cancel_left])]
  · have d : (t, T + a) - (t, T + a - M.deg r) = (0, M.deg r) := by simp
    have x := d ▸ has.rel r i
    have key := e x ⟨l, top⟩
    obtain ⟨u, -, one⟩ := h.one_eq (t, T)
    have : moveHom berth (Φ (t, T + a - M.deg r) (t, T + a) (moveHom relationSites (onX c (M.q r i)))) = ev (Φ (t, T) (t, T) 1) * od (M.q r i) := by
      rw [moveHom_onX] at x ⊢
      rw [other x, one, (Variety.commute_evenEmbedding_oddEmbedding ..).eq, ← one, map_mul, berth_direct h (𝓢.one_mem' _) (.of_fixed smul_one)]
      simp only [ev, od, QuaternionForms.moveHom_apply, Variety.move_move']
      congr 2; exact Function.Embedding.ext Layer.berth_relationSites
    rw [this, evenSiteEmbedding_direct h' x ((QuaternionForms.lies_move relationSites (Nominal.lies _)).mono (by rintro _ ⟨s, -, rfl⟩; simp [evenSpareSiteEmbedding, relationSites])), d] at key
    rwa [← rep.mul (a := T + a - M.deg r) (b := T + a) (c := T + a) (s := ev (Φ (t, T) (t, T) 1)) (s' := od (M.q r i))
      (μ.full.move even (by rw [add_sub_add_right_eq_sub]; exact maps.mem (𝓢.one_mem' (t, T)))) (μ.full.move odd (by rw [sub_sub_cancel]; exact mq r i))]
  obtain ⟨u, m, one⟩ := h'.one_eq (0, T + a)
  refine ⟨⟨moveHom paritySiteEmbedding (moveHom berth (Φ' (0, T + a) (0, T + a) 1)), const (one ▸ (moveConsts odd ⟨u, m⟩).2)⟩, fun t l => ?_⟩
  have key := e (𝓢.one_mem' (t, T + a)) ⟨l, top⟩
  rwa [berth_direct h (𝓢.one_mem' _) (.of_fixed smul_one), h.shift (𝓢.one_mem' (t, T + a)) (𝓢.one_mem' (t, T)) rfl rfl, evenSiteEmbedding_direct h' (𝓢.one_mem' _) (.of_fixed smul_one),
    sub_self, sub_zero] at key

theorem eventually_sees (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (count : 𝓢.all.Countable) (pos : 0 ≤ τ) (small : ν * τ ^ (2 * frank n - 2) < 1) (M : Presentation c.R Λ k) (pa : 0 ≤ a)
    (top : T + a ≤ τ) : ∀ᶠ 𝓢' in c.square.graded.large, ∀ Φ', IsDirect c.Q c.mem false ν τ 𝓢' Φ' →
      ∀ᶠ μ in scaledLengthModels c.M.X, ∃ κ, Sees (onX c) 𝓢 Φ Φ' M a (c.Θ a) T τ (ν * τ ^ (2 * frank n - 2)) μ κ := by
  obtain ⟨F, sub, cF, all⟩ := Graded.eventually_large.1 ((eventually_hasRows M pa).and (Graded.eventually_subset (Graded.le_iff.1 h.le) count))
  obtain ⟨has, le⟩ := all _ Graded.subset_closure
  obtain ⟨Ψ, k, same⟩ := h.extend sub cF
  replace k := k.mono (𝓢' := .closure F) (Graded.closure_mono fun _ m => .inl (.inr m))
  refine (Graded.eventually_subset sub cF).mono fun 𝓢' big Φ' h' => ?_
  replace h' := h'.mono (Graded.closure_le.2 big); replace cF := Graded.countable_closure cF
  filter_upwards [eventually_mirror k h' cF pos small, scaledLengthModels_ring ((large_maps h count).and ((large_maps k cF).and (
    ((Graded.eventually_mem (c.Θ_mem pa)).and (eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (𝓐 := sections c.R) (a := M.deg r) (M.mem r i))))))]
    with μ ⟨κ, off, e⟩ ⟨old, maps, mθ, mq⟩
  exact ⟨_, (sees_of_mirror k h' has top pos maps mθ mq off e).restrict old le same⟩

variable {M : Presentation c.R Λ k} (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ)
include h

theorem direct_mem {x y} (m : f ∈ 𝓢.sec (x, y)) : Φ ((0, T) - (x, y)) (0, T) f ∈ (sections c.R).sec x := by
  have := h.mem_sec (a := (0, T) - (x, y)) (b := (0, T)) (f := f) (by rwa [sub_sub_cancel])
  rwa [show second false (0, T) - second false ((0, T) - (x, y)) = x by simp [second]] at this

theorem direct_mul {g} (m : f ∈ 𝓢.sec D) (k : g ∈ 𝓢.sec E) : Φ ((0, T) - (D + E)) (0, T) (f * g) = Φ ((0, T) - D) (0, T) f * Φ ((0, T - D.2) - E) (0, T - D.2) g := by
  rw [← sub_sub, h.isRep.mul (Graded.mem_sub (p := (D, f)) m _) (Graded.mem_sub (p := (E, g)) k _)]
  exact congrArg (_ * ·) (h.shift (Graded.mem_sub (p := (E, g)) k _) (Graded.mem_sub (p := (E, g)) k _) rfl rfl)

theorem direct_in {src} {q : Fin k → _} (m : ∀ i, q i ∈ 𝓢.sec D) : (Row.direct Φ T src D q).In (sections c.R) :=
  fun _ i => full_sections.move paritySiteEmbedding (full_sections.move berth (direct_mem (T := T) (x := D.1) (y := D.2) h (m i) :))

theorem HasRows.seed (has : HasRows c M a 𝓢) (T) : Rows {seed k (onX c) Φ a (c.Θ a) T} := rows_singleton.2 ⟨le_rfl, direct_in h fun _ => has.gen⟩

theorem HasRows.rows (has : HasRows c M a 𝓢) (T) {E : Set _} (fin : E.Finite) (sub : ∀ p ∈ E, p ∈ 𝓢.all ∧ 0 ≤ p.1.1) : Rows (blurRows (onX c) Φ M a (c.Θ a) T E) :=
  rows_union.2 ⟨⟨finite_range _, forall_mem_range.2 fun r => ⟨le_rfl, direct_in h (has.rel r)⟩⟩, fin.image _,
    forall_mem_image.2 fun p m => ⟨add_nonneg le_rfl (sub p m).2, direct_in h fun _ => 𝓢.mul_mem has.gen (sub p m).1⟩⟩

end FormsAsCovers.Summit.Robustness
