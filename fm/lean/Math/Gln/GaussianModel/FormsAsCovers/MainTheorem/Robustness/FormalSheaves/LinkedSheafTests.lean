import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.MirrorConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.InteriorLengthFormula

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (berth relationSites lift)

set_option maxHeartbeats 800000

theorem Mirror.exists_source {R : Type} [Sections R] {J : Site ↪ Site} {z : consts R} (l : Lies (range J) z.1) : ∃ q, moveConsts J q = z := by
  obtain ⟨S, sub, count, l⟩ := l.exists_countable
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (count.preimage J.injective) J.injective.injOn
  refine ⟨⟨_, QuaternionForms.CField.smul_const g⁻¹ z.2⟩, Subtype.ext ((QuaternionForms.move_eq J ((l.image g⁻¹).mono ?_) e).trans (smul_inv_smul g z.1))⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨s, rfl⟩ := sub m
  rw [← e s m]; simpa

theorem Mirror.follow {R : Type} [Sections R] {z : consts R} (l : Lies pads z.1) : ∃ x : consts R, Lies (even '' (even '' range relationSites) ∪ range odd) x.1 ∧ moveConsts (lift berth) x = z := by
  obtain ⟨g, e, -⟩ := FormsAsCovers.Blur.True.exists_swap odd (relationSites.trans even) (by simp)
  have cases {s} (m : s ∈ pads) : (∃ u, even (odd u) = s) ∨ ∃ u, odd u = s := by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; swap; simp
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; exacts [(m ⟨s, rfl⟩).elim, by simp]
  refine ⟨moveConsts (lift g.toEmbedding) z, (QuaternionForms.lies_move _ l).mono (image_subset_iff.2 fun s m => ?_),
    Subtype.ext ((Grand.Variety.move_move' ..).trans (QuaternionForms.move_eq_self _ l fun s m => ?_))⟩ <;> obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := cases m <;> simp [e, Layer.berth_relationSites]

theorem Mirror.arrive {R : Type} [Sections R] {z : consts R} (l : Lies (even '' (even '' range relationSites ∪ range odd)) z.1) : ∃ q, moveConsts even (moveConsts odd q) = moveConsts (lift evenSiteEmbedding) z := by
  refine (exists_source (J := odd.trans even) (z := moveConsts (lift evenSiteEmbedding) z) ((QuaternionForms.lies_move _ l).mono ?_)).imp fun q e => Subtype.ext ((Grand.Variety.move_move' odd even q.1).trans (congrArg Subtype.val e))
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  rw [Layer.lift_even, evenSiteEmbedding_eq]; exact ⟨_, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨s, rfl⟩ := m <;> simp [evenSpareSiteEmbedding, relationSites]

open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ ι : Type} [Ring Λ] [Countable ι] {k : ℕ} {a T : ℚ} {G : Gauge Λ}

theorem fine_mirror {𝓡 π} (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false ν τ 𝓢 Φ') (k : IsModel c.M.X ν τ 𝓡 π) (count : 𝓢.all.Countable)
    (maps : 𝓢.Maps 𝓡 Prod.snd Φ) (maps' : 𝓢.Maps 𝓡 Prod.fst Φ') (z : ι → consts c.M.X.Lim) : ∃ u : ℚ × ℚ → (consts c.M.X.Lim)ˣ, (∀ D, Lies Mirror.pads (u D).1.1) ∧
      (∀ i T S, Lies (even '' (even '' S) ∪ range odd) (z i).1 → ∃ x : consts c.M.X.Lim, Lies (even '' (even '' S ∪ range odd)) x.1 ∧ ∀ t, (u (t, T)).1 * z i = x * (u (t, T)).1) ∧
        ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → (u b).1 * π a.2 b.2 (Φ a b f) = π a.1 b.1 (Φ' a b f) * (u a).1 := by
  obtain ⟨u, off, keeps, eq⟩ := Models.Comes.fine_mirror h.comes h'.comes (Models.plain c.Q true) (Models.plain c.Q false) rfl rfl k.comes k.comes
    (fun _ _ _ m => ⟨maps.mem m, maps'.mem m⟩) subset_rfl count (fun _ _ _ m => Models.sends true (h.le _ m)) (value c.M.X <| z ·)
  have lies {S x} : Lies S ((value c.M.X).symm x).1 ↔ Lies S x := OpHom.lies_iff _
  refine ⟨(Models.units c.M.X <| u ·), fun a => lies.2 (off a), fun i T S l => ?_, fun a b f i => ?_⟩
  · obtain ⟨x, l, e⟩ := keeps i T S (lies.1 (by rwa [RingEquiv.symm_apply_apply]))
    exact ⟨_, lies.2 l, fun t => by simpa only [map_mul, RingEquiv.symm_apply_apply] using! congrArg (value c.M.X).symm (e t)⟩
  by_cases! l : τ < a.1 ∨ τ < b.1
  · rw [k.zero (maps'.mem i) l, h.zero i l, k.isRep.zero, mul_zero, zero_mul]
  by_cases! l' : τ < a.2 ∨ τ < b.2
  · rw [k.zero (maps.mem i) l', h'.zero i l', k.isRep.zero, mul_zero, zero_mul]
  simpa only [map_mul, RingEquiv.symm_apply_apply] using! congrArg (value c.M.X).symm (eq (a := a) (b := b) (f := f) i ⟨l.1, l'.1⟩ ⟨l.2, l'.2⟩)

theorem exists_mirror {μ : ScaledLengthModel c.M.X} (h : IsDirect c.Q c.mem true μ.ν μ.τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false μ.ν μ.τ 𝓢 Φ') (count : 𝓢.all.Countable)
    (maps : 𝓢.Maps μ.𝓡 Prod.snd Φ) (maps' : 𝓢.Maps μ.𝓡 Prod.fst Φ') (z : ι → consts c.M.X.Lim) (off : ∀ i, Lies Mirror.pads (z i).1) (T) :
    ∃ κ : ℚ × ℚ → (consts c.M.X.Lim)ˣ, (∀ D, Lies unshared (κ D).1.1) ∧ (∀ i, ∃ q, ∀ t, (κ (t, T)).1 * z i = moveConsts even (moveConsts odd q) * (κ (t, T)).1) ∧
      ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → (κ b).1 * μ.π a.2 b.2 (moveHom berth (Φ a b f)) = μ.π a.1 b.1 (moveHom evenSiteEmbedding (Φ' a b f)) * (κ a).1 := by
  choose x lx ex using fun i => Mirror.follow (off i)
  obtain ⟨u, lu, keeps, eu⟩ := fine_mirror h h' μ.is count maps maps' x
  choose y ly ey using fun i => keeps i T _ (lx i)
  have few (D) : Countable (𝓢.sec D) := (count.preimage (Prod.mk_right_injective D)).to_subtype
  obtain ⟨κ, l, e⟩ := Mirror.reindexSites u lu (Sum.elim y fun i : (a : ℚ × ℚ) × (b : ℚ × ℚ) × 𝓢.sec (b - a) => μ.π i.1.1 i.2.1.1 (Φ' i.1 i.2.1 i.2.2.1))
  refine ⟨κ, l, fun i => (Mirror.arrive (ly i)).imp fun q eq t => by rw [eq, ← ex]; exact e (.inl i) (ey i t), fun a b f k => ?_⟩
  rw [Layer.model_move (a := a.2) (b := b.2) μ.is μ.full _ (maps.mem k), Layer.model_move (a := a.1) (b := b.1) μ.is μ.full _ (maps'.mem k)]
  exact e (.inr ⟨a, b, f, k⟩) (eu k)

abbrev withScalar {R : Type} (F : Set (Letter R)) (a : ℚ) (θ : R) : Set (Letter R) := F ∪ (fun p => ⟨p.tgt, p.tgt + a, θ⟩) '' F

theorem Joint.Links.taut [NeZero k] {J : Joint c.R Λ k} {F δ N 𝓓 w σ} {E : Fin N → Set _} {φ : c.Direct} (links : J.Links G (withScalar F a (c.Θ a)) φ.ν δ)
    (h : IsDirect c.Q c.mem false φ.ν φ.τ 𝓢 Φ) (count : 𝓢.all.Countable) (le : φ.𝓢.all ⊆ 𝓢.all) (has : ∀ j, HasRows c (J.side j) a 𝓢) (small : φ.ν * φ.τ ^ (2 * frank n - 2) < 1)
    (taut : IsTaut (J.side true) G 𝓓 w σ) (fin : G (⊤ : Submodule Λ J.W) ⊥ ≠ ∞) (pw : 0 ≤ w) (pδ : 0 ≤ δ) (pa : 0 ≤ a) (mT : T ∈ Icc 0 τ) (top : τ + a ≤ φ.τ) (low : ∀ t ∈ 𝓓, t ≤ φ.τ)
    (sub : ∀ i, ∀ p ∈ E i, p ∈ φ.𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) (fits : ∀ j, (firstBlur c Φ (J.side j) a T E).Fits (sections _) w) (finite : F.Finite)
    (deg : ∀ p ∈ F, p.src ≤ τ ∧ p.tgt ≤ τ) (f : ℚ → Formula c.R) (mem : ∀ t ∈ 𝓓, ⟨T, (f t).tgt, (f t).L⟩ ∈ F ∧ ⟨(f t).src, (f t).tgt, (f t).E⟩ ∈ F)
    (near : ∀ t ∈ 𝓓, ∀ j, ∀ᶠ μ in largeModelsFilter c.M.X (τ + a), let N := inside (J.side j) a (c.Θ a) μ.π
      G ((N.box φ.Φ).part (t, T) ⊓ ⨅ i, ((N.box φ.Φ).cut (E i)).bot (t, T)) ((f t).val N T) ≤ 0 ∧ miss G N φ.Φ E (f t) t T ≤ .ofReal (μ.ν * δ)) :
    |σ (firstBlur c Φ (J.side true) a T E) - σ (firstBlur c Φ (J.side false) a T E)| ≤ 𝓓.card * (12 * (6 * δ)) := by
  obtain ⟨Ψ, is, same⟩ := φ.is.extend (Graded.le_iff.1 h.le) count
  replace is := is.mono (𝓢' := 𝓢) (Graded.le_closure fun _ m => .inl (.inr m))
  have pτ : 0 ≤ φ.τ := by linarith only [mT.1, mT.2, pa, top]
  replace links := links.eventually (τ := τ + a) (finite.union (finite.image _)) (by
    rintro p (m | ⟨p, m, rfl⟩) <;> constructor <;> (try dsimp only) <;> linarith only [(deg _ m).1, (deg _ m).2, pa])
  obtain ⟨μ, ⟨links, near, rows, old, maps, maps', mθ, mq⟩, eν, eτ⟩ := exists_of_eventually_largeModelsFilter (links.and <| (𝓓.eventually_all.2 fun t m => eventually_all.2 (near t m)).and <|
    (eventually_all.2 fun j => (fits j).gen.eventually_in_largeModelsFilter.and (fits j).rel.eventually_in_largeModelsFilter).and <| eventually_ring_of_large <| (large_maps φ.is (count.mono le)).and <| (large_maps is count).and <| (large_maps h count).and <|
      (Graded.eventually_mem (c.Θ_mem pa)).and <| eventually_all.2 fun j => eventually_all.2 fun r => eventually_all.2 fun i =>
        Graded.eventually_mem (𝓐 := sections c.R) (a := J.deg r) (J.mem j r i)) top φ.is.comes.pos pτ small
  obtain ⟨m, r, z, off, links⟩ := links eν
  have scalar := c.Θ_scalar a
  have mθ' : od (c.Θ a) ∈ μ.𝓡.sec (T + a - T) := by rwa [scalar.odd_eq_self, add_sub_cancel_left]
  obtain ⟨_, -, lies⟩ := μ.is.lies
  replace off (i l) : Lies Mirror.pads (μ.π T (T + a) (od (c.Θ a)) * z T i l).1 :=
    lies_both ((lies mθ' (Variety.lies_range_odd_oddEmbedding _)).mono (by rintro _ (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨s, -, rfl⟩) <;> simp)) (off T i l)
  rw [← eν, ← eτ] at is h; rw [← eτ] at top low pτ
  obtain ⟨κ, l, keeps, e⟩ := exists_mirror is h count maps maps' _ (fun p : Fin m × Fin k => off p.1 p.2) (T + a)
  have sees (j) := (sees_of_mirror (T := T) is h (has j) (by linarith only [mT.2, top]) pτ maps mθ (mq j) l fun _ _ _ m _ => e m).restrict old le same
  obtain ⟨A, inA, zero, eq⟩ := (sees true).exists_rows (r T) (fun i l => ⟨off i l, by rw [← mul_assoc, μ.is.isRep.one_mul mθ']⟩) fun i l => keeps (i, l)
  rw [show flatSpan (J.side true) (r T) (fun i l => μ.π T (T + a) (od (c.Θ a)) * z T i l) =
    (flatSpan (J.side true) (r T) (z T)).map (entrywise Unit (J.side true) (μ.π T (T + a) (od (c.Θ a)))) by simp only [flatSpan, Submodule.map_iSup, map_lin]] at eq
  exact (Sees.taut sees taut fin pw pδ low le_rfl sub ⟨(fits true).gen, (rows true).1⟩ (fun j => ⟨(fits j).rel, (rows j).2⟩) inA zero eq (Submodule.map_mono le_top) f
    (fun t m => link_inside (f := f t) (Rel := fun t => flatSpan (J.side true) (r t) (z t)) (scalar.odd_eq_self.trans scalar.ev_eq.symm) mθ (sees · |>.rows)
      ⟨(links _ (.inl (mem t m).1)).1, (links _ (.inl (mem t m).2)).1⟩ fun p k => (links p (by
        obtain rfl | rfl | rfl := k; exacts [.inl (mem t m).1, .inl (mem t m).2, .inr ⟨_, (mem t m).1, rfl⟩])).2) near :)

end FormsAsCovers.Summit.Robustness
