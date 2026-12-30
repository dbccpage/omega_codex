import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LengthIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.SiteConjugation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (berth relationSites lift)

def evenSpareSiteEmbedding : Site ↪ Site := even.trans Layer.spare

theorem exists_evenSiteEmbedding : ∃ χ : Site ↪ Site, (∀ s, χ (even (evenSpareSiteEmbedding s)) = even s) ∧ ∀ s, (∀ t, even (evenSpareSiteEmbedding t) ≠ s) → χ s = odd (paritySiteEmbedding (berth s)) := by
  let J := (berth.trans paritySiteEmbedding).trans odd
  obtain ⟨g, a, -, c⟩ := FormsAsCovers.Blur.True.exists_swap (evenSpareSiteEmbedding.trans (even.trans J)) even (by simp [J])
  exact ⟨J.trans g.toEmbedding, a, fun s n => c _ (fun t e => n t (J.injective e)) (by simp [J])⟩

def evenSiteEmbedding : Site ↪ Site := exists_evenSiteEmbedding.choose

theorem evenSiteEmbedding_even (s) : evenSiteEmbedding (even (evenSpareSiteEmbedding s)) = even s := exists_evenSiteEmbedding.choose_spec.1 s

theorem evenSiteEmbedding_eq {s} (h : ∀ t, even (evenSpareSiteEmbedding t) ≠ s) : evenSiteEmbedding s = odd (paritySiteEmbedding (berth s)) := exists_evenSiteEmbedding.choose_spec.2 s h

namespace Mirror

variable {R ι 𝔻 : Type} [Sections R] [Countable ι]

theorem move_congr {S} {x : R} {J J' : Site ↪ Site} (l : Lies S x) (e : ∀ s ∈ S, J s = J' s) : moveHom J x = moveHom J' x := by
  obtain ⟨Z, sub, count, k⟩ := l.exists_countable
  obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend count J.injective.injOn
  exact (QuaternionForms.move_eq J k h).trans (QuaternionForms.move_eq J' k fun s m => (h s m).trans (e s (sub m))).symm

abbrev pads : Set Site := (range fun s => even (even s))ᶜ

theorem reindexSites (u : 𝔻 → (consts R)ˣ) (off : ∀ D, Lies pads (u D).1.1) (z : ι → consts R) : ∃ κ : 𝔻 → (consts R)ˣ, (∀ D, Lies unshared (κ D).1.1) ∧
    ∀ i {D E x}, u D * x = z i * u E → κ D * moveConsts (lift berth) x = moveConsts (lift evenSiteEmbedding) (z i) * κ E := by
  obtain ⟨θ, l, e⟩ := exists_reindexSites (Z := unshared) odd (lift berth) (lift evenSiteEmbedding) (by simp [unshared]) (fun s => by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; swap; simp
    by_cases! n : ∃ t, even (evenSpareSiteEmbedding t) = s
    · obtain ⟨t, rfl⟩ := n
      simp [evenSiteEmbedding_even, unshared, Layer.berth_eq (s := even (evenSpareSiteEmbedding t)) (by simp [evenSpareSiteEmbedding, relationSites])]
    simp only [Layer.lift_even, evenSiteEmbedding_eq n]
    obtain ⟨t, e⟩ | ⟨t, e⟩ := TestsBoundedBy.even_or_odd (berth s); simp [← e, unshared]
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [← e, unshared]) (z · |>.1)
  refine ⟨fun D => θ * Units.map (moveConsts (lift berth)).toMonoidHom (u D), fun D => lies_both l ((QuaternionForms.lies_move _ (off D)).mono ?_), fun i D E x h => ?_⟩
  · rintro _ ⟨v, n, rfl⟩
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := TestsBoundedBy.even_or_odd v; swap; simp [unshared]
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := TestsBoundedBy.even_or_odd v
    exacts [(n ⟨v, rfl⟩).elim, by simp [unshared, Layer.berth_eq]]
  change θ.1 * moveConsts _ (u D).1 * _ = _ * (θ.1 * moveConsts _ (u E).1)
  rw [mul_assoc, ← map_mul, h, map_mul, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (Subtype.ext (e i))

set_option maxHeartbeats 800000

theorem corner {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν τ 𝓡 π} (h : IsModel X ν τ 𝓡 π) (full : HasConsts 𝓡) (μ : ScaledLengthModel X) (le : 𝓡 ≤ μ.𝓡)
    (small : μ.ν ≤ ν) (top : τ ≤ μ.τ) {T : Set Site} (count : T.Countable) (a b : ι → ℚ) (s : ι → X.Lim) (mem : ∀ i, s i ∈ 𝓡.sec (b i - a i)) :
    ∃ p ∈ consts X.Lim, p * p = p ∧ p ≠ 0 ∧ Lies Tᶜ p ∧ ‖p‖ * ν = μ.ν ∧ ∃ u : ℚ → (consts X.Lim)ˣ, (∀ t, Lies pads (u t).1.1) ∧
      ∀ i, b i ≤ τ → u (b i) * π (a i) (b i) (od p * s i) = μ.π (a i) (b i) (s i) * u (a i) := by
  obtain ⟨T₁, c₁, corner⟩ := h.corner
  obtain ⟨T₂, c₂, lies⟩ := exists_lies fun i => (π (a i) (b i) (s i)).1
  obtain ⟨j, off⟩ := QuaternionForms.exists_sites_embedding ((count.union c₁).union ((c₂.preimage odd.injective).union (c₂.preimage (odd.trans even).injective)))
  let J := (Function.Embedding.sectR 0 Site).trans j
  have pos := h.comes.pos
  obtain ⟨q, idem, norm⟩ := exists_idempotent (R := UltraPower K Grand.Variety.late) (div_pos μ.pos pos).le ((div_le_one pos).2 small)
  let ψ := (moveConsts J).comp (value X).symm.toRingHom
  replace norm : ‖(ψ q).1‖ * ν = μ.ν := (eq_div_iff pos.ne').1 ((Diagonal.norm_ringHom ((consts X.Lim).subtype.comp ψ) q).trans norm)
  replace idem : ψ q * ψ q = ψ q := by rw [← map_mul, idem]
  have on : Lies (T ∪ T₁)ᶜ (ψ q).1 := (QuaternionForms.lies_move J (Nominal.lies _)).mono (by rintro _ ⟨u, -, rfl⟩ m; exact off _ (.inl m))
  have free (s) : odd (J s) ∈ pads ∩ T₂ᶜ := ⟨by simp, fun m => off _ (.inr (.inl m))⟩
  obtain ⟨θ, l, e⟩ := exists_reindexSites (J.trans odd) ((J.trans odd).trans even) (J.trans odd) free (fun s => .inr ⟨⟨by simp, fun m => off _ (.inr (.inr m))⟩, free s⟩)
    fun _ : Unit => ((value X).symm q).1
  replace e : θ.1.1 * ev (od (ψ q).1) = od (ψ q).1 * θ.1.1 := by simpa only [QuaternionForms.moveHom_apply, ← Grand.Variety.move_move'] using! e ()
  generalize ψ q = p at norm idem on e
  have ne : p ≠ 0 := fun e => by simp [e, μ.pos.ne] at norm
  have h' := (corner p (moveConsts odd p) idem ne (on.mono (by simp)) rfl).1
  rw [norm] at h'
  obtain ⟨u, conj⟩ := h'.unique ((μ.is.mono le).truncate top)
  refine ⟨p, p.2, congrArg Subtype.val idem, by simpa, on.mono (by simp), norm, fun t => Units.map (moveConsts odd).toMonoidHom (u t) * θ,
    fun t => lies_both ((Grand.Variety.lies_range_odd_oddEmbedding _).mono (by rintro _ ⟨s, rfl⟩; simp)) (l.mono inter_subset_left), fun i low => Subtype.ext ?_⟩
  have := conj (mem i)
  simp only [low, ↓reduceIte] at this
  have m : od p.1 ∈ 𝓡.sec 0 := full _ (moveConsts odd p).2
  change od (u _).1.1 * θ.1.1 * (π _ _ _).1 = (μ.π _ _ _).1 * (od (u _).1.1 * θ.1.1)
  rw [h.isRep.mul (b := b i) (by simpa) (mem i), Subring.coe_mul, h.const (s := od p.1) (moveConsts odd p).2 m, mul_assoc (ev _), ← Subring.coe_mul, h.isRep.one_mul (mem i),
    ← mul_assoc (μ.π _ _ _).1, ← this, mul_assoc, ← mul_assoc θ.1.1, e, mul_assoc, (l.apart (lies.apply i) (disjoint_left.2 fun _ => And.right)).comm.eq]
  simp only [Subring.coe_mul, mul_assoc]; rfl

end Mirror

open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}

set_option maxHeartbeats 800000

theorem large_maps {y} (h : IsDirect c.Q c.mem y ν τ 𝓢 Φ) (count : 𝓢.all.Countable) : ∀ᶠ 𝓡 in (sections c.R).large, 𝓢.Maps 𝓡 (second y) Φ :=
  (eventually_countable_forall.2 fun D => (eventually_countable_ball count).2 fun _ m => Graded.eventually_mem (h.mem_sec (Graded.mem_sub m D))).mono fun _ k =>
    ⟨h.isRep, fun {a b f} m => by simpa only [sub_sub_cancel] using k b (b - a, f) m⟩

theorem eventually_mirror (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false ν τ 𝓢 Φ') (count : 𝓢.all.Countable) (pos : 0 ≤ τ)
    (small : ν * τ ^ (2 * frank n - 2) < 1) : ∀ᶠ μ in scaledLengthModels c.M.X, ∃ κ : ℚ × ℚ → (consts c.M.X.Lim)ˣ, (∀ D, Lies unshared (κ D).1.1) ∧ ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → b ≤ (τ, τ) →
      (κ b).1 * μ.π a.2 b.2 (moveHom berth (Φ a b f)) = μ.π a.1 b.1 (moveHom evenSiteEmbedding (Φ' a b f)) * (κ a).1 := by
  obtain ⟨F, sub, cF, maps⟩ := Graded.eventually_large.1 ((large_maps h count).and (large_maps h' count))
  replace maps := maps _ subset_generatedRing
  obtain ⟨π, model⟩ := exists_model (X := c.M.X) h.comes.pos pos small sub cF
  obtain ⟨T, cT, corner⟩ := h'.corner
  let ι := (a : ℚ × ℚ) × (b : ℚ × ℚ) × 𝓢.sec (b - a)
  have few (D) : Countable (𝓢.sec D) := (count.preimage (Prod.mk_right_injective D)).to_subtype
  filter_upwards [scaledLengthModels_ring (Graded.eventually_subset sub cF), scaledLengthModels_small h.comes.pos, scaledLengthModels_top τ] with μ le low top
  replace le := generatedRing_le le μ.full
  obtain ⟨p, m, idem, ne, off, norm, v, lv, ev⟩ := Mirror.corner (ι := ι) model (fun _ => const_mem_generatedRing) μ le low top cT (·.1.1) (·.2.1.1) (fun i => Φ' i.1 i.2.1 i.2.2.1)
    fun i => maps.2.mem i.2.2.2
  replace corner := (corner p m idem ne off).1
  rw [norm] at corner
  obtain ⟨u, lu, eu⟩ := h.mirror corner ((μ.is.mono le).truncate top) model (fun _ _ _ k => ⟨maps.1.mem k,
    by simpa only [zero_add] using! Graded.mul_mem _ (const_mem_generatedRing (moveConsts odd ⟨p, m⟩).2) (maps.2.mem k)⟩) subset_rfl count
  obtain ⟨κ, l, e⟩ := Mirror.reindexSites (fun D => v D.1 * u D) (fun D => lies_both (lv _) (lu D)) fun i : ι => μ.π i.1.1 i.2.1.1 (Φ' i.1 i.2.1 i.2.2.1)
  refine ⟨κ, l, fun a b f k low => ?_⟩
  rw [Layer.model_move (a := a.2) (b := b.2) μ.is μ.full _ (le _ (maps.1.mem k)), Layer.model_move (a := a.1) (b := b.1) μ.is μ.full _ (le _ (maps.2.mem k))]
  refine e ⟨a, b, f, k⟩ ?_
  have x := eu (a := a) (b := b) (f := f) k; have y := ev ⟨a, b, f, k⟩ low.1
  simp only [show b.2 ≤ τ from low.2, ↓reduceIte, Units.val_mul] at x y ⊢
  rw [mul_assoc, x, ← mul_assoc, y, mul_assoc]

end FormsAsCovers.Summit.Robustness
