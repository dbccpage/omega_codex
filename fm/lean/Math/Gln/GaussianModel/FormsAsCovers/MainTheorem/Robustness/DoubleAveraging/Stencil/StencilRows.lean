import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.CokernelRelation

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (lift berth relationSites spare)

set_option maxHeartbeats 800000

abbrev tripleEvenEmbedding : Site ↪ Site := (even.trans even).trans even

theorem exists_sectionSiteEmbedding : ∃ J : Site ↪ Site, even.trans J = tripleEvenEmbedding ∧ odd.trans J = relationSites :=
  ⟨TestsBoundedBy.halves.symm.toEmbedding.trans ⟨Sum.elim tripleEvenEmbedding relationSites, tripleEvenEmbedding.injective.sumElim relationSites.injective (by simp [relationSites, spare])⟩, by constructor <;> ext <;> simp [even, odd]⟩

def sectionSiteEmbedding : Site ↪ Site := exists_sectionSiteEmbedding.choose

@[simp] theorem sectionSiteEmbedding_even (s) : sectionSiteEmbedding (even s) = tripleEvenEmbedding s := DFunLike.congr_fun exists_sectionSiteEmbedding.choose_spec.1 s
@[simp] theorem sectionSiteEmbedding_odd (s) : sectionSiteEmbedding (odd s) = relationSites s := DFunLike.congr_fun exists_sectionSiteEmbedding.choose_spec.2 s

abbrev oddLiftEmbedding : Site ↪ Site := lift (berth.trans (paritySiteEmbedding.trans odd))

abbrev xSites : Site ↪ Site := ((lift sectionSiteEmbedding).trans even).trans oddLiftEmbedding
abbrev ySites : Site ↪ Site := (lift (even.trans even)).trans oddLiftEmbedding

theorem xSites_shared (s) : xSites (even (odd (even s))) = even (odd (even s)) := by simp [Layer.berth_relationSites]

theorem sites_meet {a b} (e : xSites a = ySites b) : ∃ s, even (even s) = a ∧ tripleEvenEmbedding s = b := by
  replace e := oddLiftEmbedding.injective e
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := TestsBoundedBy.even_or_odd b; swap; simp at e
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := TestsBoundedBy.even_or_odd a; swap; simp at e
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := TestsBoundedBy.even_or_odd a; exacts [⟨a, rfl, by simpa using e⟩, by simp [relationSites, spare] at e]

section
variable {R : Type} [Sections R]

theorem sites_commute {x y : consts R} {S T} (a : Lies S x.1) (b : Lies T y.1) (h : ∀ s, even (even s) ∈ S → tripleEvenEmbedding s ∉ T) : Commute (moveConsts xSites x) (moveConsts ySites y) :=
  Subtype.ext ((QuaternionForms.lies_move xSites a).apart (QuaternionForms.lies_move ySites b) (disjoint_left.2 (by
    rintro _ ⟨a, m, rfl⟩ ⟨b, k, e⟩; obtain ⟨s, rfl, rfl⟩ := sites_meet e.symm; exact h s m k))).commute

theorem ySites_off (y : consts R) : Lies unshared (moveConsts ySites y).1 := (QuaternionForms.lies_move ySites (Nominal.lies y.1)).mono <| by
  rintro _ ⟨b, -, rfl⟩ ⟨a, e⟩; simpa using sites_meet ((xSites_shared a).trans e)

end

variable {K Λ Ω R₂ ι κ : Type} [OpField K] [OpField R₂] [Ring Λ] [Fintype Ω] [Fintype κ] {G : Gauge Λ} {d k : ℕ} [NeZero d] {X : Polarised K Unit d} (M : Presentation X.Lim Λ k)
  {A : Set (Row X.Lim k Ω)} {𝔞 : Set (ℚ × X.Lim)} {t T D : ℚ}

abbrev flat (src : Option (Fin k)) (z : Ω → Fin k → consts X.Lim) : Submodule Λ (Ω → M.W) := (src.elim ⊤ (coeffs M)).map (.pi fun ω => lin M.const (z ω))

omit [NeZero d] [Fintype Ω] in
theorem flat_stable (src) {z : Ω → Fin k → _} {c} (l : Lies unshared c.1) (h : ∀ ω i, Commute (z ω i) c) : flat M src z ≤ (flat M src z).comap (entrywise Ω M c) := by
  rintro _ ⟨ξ, m, rfl⟩
  exact ⟨_, isShut_const_elim M src l ξ m, funext fun ω => (Layer.lin_right ..).symm.trans (.trans (by simp only [(h _ _).eq]) (Layer.lin_left ..).symm)⟩

abbrev placed (μ : ScaledLengthModel X) : Rep X.Lim := fun a b s => moveConsts xSites (μ.π a b s)

theorem exists_placed (μ μ₁ : ScaledLengthModel X) (same : μ.ν = μ₁.ν) (count : 𝔞.Countable) (sub : 𝔞 ⊆ μ.𝓡.all) (sub₁ : 𝔞 ⊆ μ₁.𝓡.all) (l : T ≤ μ.τ) (l₁ : T ≤ μ₁.τ)
    {U : Submodule Λ (Ω → M.W)} (h : IsFlat M U) : ∃ u : ℚ → (consts X.Lim)ˣ, (∀ t, Lies unshared (u t).1.1) ∧
      (∀ p ∈ 𝔞, ∀ t ≤ T, (u t).1 * μ.π (t - p.1) t p.2 = placed μ₁ (t - p.1) t p.2 * (u (t - p.1)).1) ∧
      ∃ (ι : Type) (_ : Fintype ι) (src : ι → _) (z : ι → Ω → Fin k → _), U.map (entrywise Ω M (u T)) = ⨆ n, flat M (src n) fun ω i => moveConsts xSites (z n ω i) := by
  have a := (μ.is.truncate l).mono (Graded.closure_le.2 sub)
  obtain ⟨v, conj⟩ := (same ▸ a).unique ((μ₁.is.truncate l₁).mono (Graded.closure_le.2 sub₁))
  obtain ⟨ι, _, src, z, rfl⟩ := h
  have := count.to_subtype
  obtain ⟨θ, off, eq⟩ := exists_reindexSites (Z := unshared) odd (.refl _) xSites (by simp [unshared]) (fun s => by
    by_cases m : s ∈ unshared
    · exact .inr ⟨m, fun ⟨t, e⟩ => m ⟨t, xSites.injective ((xSites_shared t).trans e)⟩⟩
    obtain ⟨s, rfl⟩ := not_not.1 m; exact .inl (xSites_shared s).symm)
    (Sum.elim (fun p : 𝔞 × ℚ => (μ₁.π (p.2 - p.1.1.1) p.2 p.1.1.2).1) fun p : ι × Ω × Fin k => (moveConsts odd (v T).1 * z p.1 p.2.1 p.2.2).1)
  simp only [show ∀ x : X.Lim, moveHom (.refl _) x = x from fun x => QuaternionForms.move_eq_self _ (Nominal.lies x) fun _ _ => rfl] at eq
  refine ⟨fun t => θ * (v t).map (moveConsts odd).toMonoidHom, fun t => lies_both off (Layer.lies_odd _), fun p m t le => ?_, ι, ‹_›, src, fun n ω i => moveConsts odd (v T).1 * z n ω i, ?_⟩
  · have one := conj (a := t - p.1) (b := t) (s := p.2) (Graded.subset_closure (by rwa [sub_sub_cancel]))
    simp only [le, ↓reduceIte] at one
    exact Subtype.ext ((mul_assoc ..).trans ((congrArg (θ.1.1 * ·) one).trans ((mul_assoc ..).symm.trans ((congrArg (· * _) (eq (.inl (⟨p, m⟩, t)))).trans (mul_assoc ..)))))
  rw [Submodule.map_iSup]
  refine iSup_congr fun n => (map_lin ..).trans (.trans ?_ (lin_unit M (isShut_const_elim M _) _ off))
  congr! 4 with ω; funext i
  exact (mul_assoc ..).trans (Subtype.ext (eq (.inr (n, ω, i))))

variable (μ : ScaledLengthModel X) {q : κ → X.Lim} (mq : ∀ l, q l ∈ μ.𝓡.sec D)

include mq in
theorem entry_eq (z : κ → consts X.Lim) : letI s := moveHom paritySiteEmbedding (moveHom berth (∑ l, ev (ev (q l)) * moveConsts (lift sectionSiteEmbedding) (z l)))
    s ∈ μ.𝓡.sec D ∧ ∀ t, μ.π (t - D) t (od s) = ∑ l, moveConsts ySites (μ.π (t - D) t (q l)) * moveConsts xSites (z l) := by
  have m (t l) := Graded.mem_sub (p := (D, q l)) (mq l) t
  have sum (t) := model_sum μ (t := t) (a := t - D) (f := fun l => moveHom (even.trans even) (q l)) (fun l => μ.full.move _ (m t l)) fun l => moveConsts (lift sectionSiteEmbedding) (z l)
  simp only [ev, od, move_move]
  refine ⟨μ.full.move _ (by simpa only [sub_sub_cancel] using (sum 0).1), fun t => ?_⟩
  rw [Layer.model_move μ.is μ.full _ (sum t).1, (sum t).2, map_sum]
  simp only [map_mul, fun l => Layer.model_move μ.is μ.full (even.trans even) (m t l), moveC_moveC]; rfl

variable (y x : X.Lim →ₒ R₂)

def eqn (q c : κ → X.Lim) : R₂ := ∑ l, y (ev (q l)) * x (moveHom tripleEvenEmbedding (c l))

omit [NeZero d] in
theorem eqn_even (q c : κ → X.Lim) : eqn y x q c = ev (∑ l, y (q l) * x (ev (ev (c l)))) := by
  simp only [eqn, map_sum, map_mul, ← Grand.Variety.map_ev, ← move_move]; rfl

structure Splits (𝓢 : Graded (ℚ × ℚ) R₂) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim) (μ₁ : ScaledLengthModel X) (𝔞 : Set (ℚ × X.Lim)) : Prop where
  rep : IsRep 𝓢 Φ
  sub : 𝔞 ⊆ μ₁.𝓡.all
  fst {D s} : (D, s) ∈ 𝔞 → y (ev s) ∈ 𝓢.sec (D, 0) ∧ ∀ E, Φ (E - (D, 0)) E (y (ev s)) = ev (ev s) * Φ (E - (D, 0)) (E - (D, 0)) 1
  snd {D s} : (D, s) ∈ 𝔞 → x (moveHom sectionSiteEmbedding s) ∈ 𝓢.sec (0, D) ∧ ∀ E, Φ (E - (0, D)) E (x (moveHom sectionSiteEmbedding s)) = moveConsts (lift sectionSiteEmbedding) (μ₁.π (E.2 - D) E.2 s)

variable {y x} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim} {μ₁ : ScaledLengthModel X} (h : Splits y x 𝓢 Φ μ₁ 𝔞) {c : κ → X.Lim} {D' : ℚ}
  (has : ∀ l, (D, q l) ∈ 𝔞 ∧ (D', ev (c l)) ∈ 𝔞)
include h has

omit [NeZero d] in
theorem Splits.direct {e s} (m : (e, od s) ∈ 𝔞) : Φ ((0, T) - ((0, e) + (D, D'))) (0, T) (moveHom relationSites (x s) * eqn y x q c) =
    ∑ l, ev (ev (q l)) * moveConsts (lift sectionSiteEmbedding) (μ₁.π (T - D') T (ev (c l)) * μ₁.π (T - D' - e) (T - D') (od s)) := by
  have comm : Commute (eqn y x q c) (moveHom relationSites (x s)) := by
    rw [eqn_even, show relationSites = (odd.trans (odd.trans odd)).trans odd from rfl, ← move_move]; exact Grand.Variety.commute_evenEmbedding_oddEmbedding ..
  have mul {E F f g} (a : f ∈ 𝓢.sec E) (b : g ∈ 𝓢.sec F) (B) : Φ (B - (E + F)) B (f * g) = Φ (B - E) B f * Φ (B - E - F) (B - E) g :=
    sub_sub B E F ▸ h.rep.mul (Graded.mem_sub (p := (E, f)) a B) (Graded.mem_sub (p := (F, g)) b _)
  have right (l) := 𝓢.mul_mem (h.snd (has l).2).1 (h.snd m).1
  rw [← comm.eq, eqn, Finset.sum_mul, show moveHom relationSites (x s) = x (moveHom relationSites s) from (QuaternionForms.map_move relationSites x (map_smul x) s).symm, ← show even.trans sectionSiteEmbedding = _ from exists_sectionSiteEmbedding.choose_spec.1,
    ← show odd.trans sectionSiteEmbedding = _ from exists_sectionSiteEmbedding.choose_spec.2, show ((0, e) + (D, D') : ℚ × ℚ) = (D, 0) + ((0, D') + (0, e)) by simp [add_comm]]
  simp only [← move_move, mul_assoc, ← ev.eq_1, ← od.eq_1]
  refine (h.rep.map_sum .univ fun l => Graded.mem_sub (p := (_, _)) (𝓢.mul_mem (h.fst (has l).1).1 (right l)) (0, T)).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [mul (h.fst (has l).1).1 (right l), (h.fst (has l).1).2, mul_assoc, h.rep.one_mul (Graded.mem_sub (p := (_, _)) (right l) _), mul (h.snd (has l).2).1 (h.snd m).1,
    (h.snd (has l).2).2, (h.snd m).2]
  simp

include mq in
theorem Splits.boxed (pD : 0 ≤ D) (fin : A.Finite) (mem : ∀ r ∈ A, ∀ ω i, (r.deg, od (r.q ω i)) ∈ 𝔞) : letI B := boxed x Φ T A {((D, D'), eqn y x q c)}
    RowsIn μ.𝓡 B ∧ ∀ t, spans M μ.π B t = (spans M (placed μ₁) A (T - D')).map
      (∑ l, entrywise Ω M (moveConsts ySites (μ.π (t - D) t (q l))) * entrywise Ω M (placed μ₁ (T - D') T (ev (c l)))) := by
  have entry (r m ω i) := h.direct (T := T) has (mem r m ω i) ▸ entry_eq μ mq fun l => μ₁.π (T - D') T (ev (c l)) * μ₁.π (T - D' - r.deg) (T - D') (od (r.q ω i))
  rw [Second.boxed, image2_singleton_right]
  refine ⟨⟨⟨fin.image _, forall_mem_image.2 fun r m => ⟨pD, fun ω i => Graded.mem_of_le μ.is.le (entry r m ω i).1⟩⟩, forall_mem_image.2 fun r m ω i => (entry r m ω i).1⟩,
    fun t => iSup_image.trans ?_⟩
  simp only [Submodule.map_iSup, ← map_mul (entrywise Ω M), ← map_sum (entrywise Ω M)]
  refine biSup_congr fun r m => .trans ?_ (map_lin ..).symm
  simp only [Row.span, fun ω i => (entry r m ω i).2 t, Finset.sum_mul, mul_assoc, map_mul (moveConsts xSites)]

end FormsAsCovers.Summit.Robustness.Second.Stencils
