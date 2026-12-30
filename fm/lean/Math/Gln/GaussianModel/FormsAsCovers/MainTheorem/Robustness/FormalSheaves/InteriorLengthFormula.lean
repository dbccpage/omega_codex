import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThetaPowerPartition

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (mult gens deg idealInDegree img)

set_option maxHeartbeats 600000

variable {Λ : Type} [Ring Λ] {k : ℕ} {a t T : ℚ} {G : Gauge Λ}

section

variable {R₂ ι K : Type} [Ring R₂] [OpField K] {d : ℕ} {X : Polarised K Unit d} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim}

abbrev miss (G : Gauge Λ) (N : SubquotientModule₂ ℚ X.Lim Λ) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim) (E : ι → Set ((ℚ × ℚ) × R₂)) (f : Formula X.Lim) (t T : ℚ) : ℝ≥0∞ :=
  G ((N.box Φ).part (t, T) ⊓ f.val N T) (⨅ i, ((N.box Φ).cut (E i)).bot (t, T))

theorem len_blur (N : SubquotientModule₂ ℚ X.Lim Λ) {y E E'} (one : y 1 = 1) (sub : E ⊆ E') : (N.blur Φ y E' T).len G t ≤ ((N.box Φ).cut E).len G (t, T) := by
  simp only [SubquotientModule₂.len, SubquotientModule₂.part, one]; exact G.anti_right (sup_le_sup_left (SubquotientModule₂.ideal_mono sub le_rfl) _)

theorem miss_le [Fintype ι] (N : SubquotientModule₂ ℚ X.Lim Λ) (E E' : ι → _) (f) :
    miss G N Φ E' f t T ≤ miss G N Φ E f t T + ∑ i, G ((N.box Φ).ideal (E i) (N.box Φ).top (t, T)) ((N.box Φ).ideal (E' i) (N.box Φ).top (t, T)) :=
  (G.triangle ..).trans (add_le_add le_rfl ((G.iInf_le_sum ..).trans (Finset.sum_le_sum fun i _ => (G.mono_left (iInf_le _ i)).trans ((G.sup_sup ..).trans (by rw [G.self, zero_add])))))

theorem transfer [NeZero d] {M : Presentation X.Lim Λ k} {θ τ} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) {μ μ' : ScaledLengthModel X}
    (h : 𝓢.Maps μ.𝓡 Prod.snd Φ ∧ θ ∈ μ.𝓡.sec a ∧ ∀ x ∈ givenRows M, x.In μ.𝓡) (h' : 𝓢.Maps μ'.𝓡 Prod.snd Φ ∧ θ ∈ μ'.𝓡.sec a ∧ ∀ x ∈ givenRows M, x.In μ'.𝓡)
    (top : τ + a ≤ μ.τ) (top' : τ + a ≤ μ'.τ) (l : T ≤ τ) {E : ι → Set _} (sub : ∀ i, ∀ p ∈ E i, p ∈ 𝓢.all ∧ 0 ≤ p.1.2) :
    (∀ i, ((((inside M a θ μ.π).box Φ).cut (E i)).len G (t, T)).toReal / μ.ν = ((((inside M a θ μ'.π).box Φ).cut (E i)).len G (t, T)).toReal / μ'.ν) ∧
      ∀ f : Formula X.Lim, f.Over μ.𝓡 T → f.Over μ'.𝓡 T → f.src ≤ τ ∧ f.tgt ≤ τ →
        (miss G (inside M a θ μ.π) Φ E f t T).toReal / μ.ν = (miss G (inside M a θ μ'.π) Φ E f t T).toReal / μ'.ν := by
  let 𝓡 := common μ.𝓡 μ'.𝓡
  have full : HasConsts 𝓡 := fun c m => ⟨μ.full c m, μ'.full c m⟩
  let Nat (t) := Natural (entrywise Unit M) 𝓡 (τ + a) (t + a)
  have low {t} (l : t ≤ τ) := add_le_add l (le_refl a)
  have gen {t} (l : t ≤ τ) : Nat t fun π => (inside M a θ π).top t :=
    Natural.map (A := fun _ => ⊤) (fun _ _ _ _ _ => id) (full.move odd (by rw [add_sub_cancel_left]; exact ⟨h.2.1, h'.2.1⟩)) (low l)
  have rel {t} (l : t ≤ τ) : Nat t fun π => (inside M a θ π).bot t := natural_spans full (fun x m ω i => ⟨h.2.2 x m ω i, h'.2.2 x m ω i⟩) (low l)
  have act {t t' s A} (n : Nat t A) (m : s ∈ 𝓡.sec (t' - t)) (l : t' ≤ τ) : Nat t' fun π => (A π).map ((inside M a θ π).act t t' s) :=
    Natural.map n (full.move even (by rwa [add_sub_add_right_eq_sub])) (low l)
  have sup {t A B} (x : Nat t A) (y : Nat t B) : Nat t fun π => A π ⊔ B π := fun π π' κ h =>
    show _ ≤ (A π' ⊔ B π').comap _ from sup_le (fun _ m => Submodule.mem_sup_left (x h _ m)) fun _ m => Submodule.mem_sup_right (y h _ m)
  have maps {D D' f} (m : f ∈ 𝓢.sec (D' - D)) : Φ D D' f ∈ 𝓡.sec (D'.2 - D.2) := ⟨h.1.mem m, h'.1.mem m⟩
  have part : Nat T fun π => ((inside M a θ π).box Φ).part (t, T) := act (gen l) (maps (𝓢.one_mem' (t, T))) l
  have cut (i) : Nat T fun π => (((inside M a θ π).box Φ).cut (E i)).bot (t, T) := sup (rel l) fun π π' κ h =>
    show _ ≤ (((inside M a θ π').box Φ).ideal (E i) ((inside M a θ π').box Φ).top (t, T)).comap _ from iSup₂_le fun p m ξ j =>
      Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem m (act (gen ((sub_le_self T (sub i p m).2).trans l)) (maps (Graded.mem_sub (sub i p m).1 (t, T))) l h ξ j))
  have key {A B} (x : Nat T A) (y : Nat T B) (le : ∀ π, A π ≤ ((inside M a θ π).box Φ).part (t, T)) : (G (A μ.π) (B μ.π)).toReal / μ.ν = (G (A μ'.π) (B μ'.π)).toReal / μ'.ν := by
    have e {μ : ScaledLengthModel X} (h : 𝓢.Maps μ.𝓡 Prod.snd Φ) : (A μ.π).map (entrywise Unit M (μ.π (T + a) (T + a) 1)) = A μ.π := SetLike.coe_injective <| EqOn.image_eq_self fun _ m => by
      obtain ⟨ξ, -, rfl⟩ := le _ m
      exact (entrywise_mul ..).trans (congrArg (entrywise Unit M · ξ) (μ.is.isRep.one_mul (μ.full.move even (by rw [add_sub_add_right_eq_sub]; exact h.mem (𝓢.one_mem' (t, T))))))
    simpa only [e h.1, e h'.1] using Natural.scale (G := G) x y (low l) (gauge_ne_top fin _ _) (μ := μ) (μ' := μ') (fun _ => inf_le_left) (fun _ => inf_le_right) top top'
  refine ⟨fun i => key part (cut i) fun _ => le_rfl, fun f o o' l => key (A := fun π => ((inside M a θ π).box Φ).part (t, T) ⊓ f.val (inside M a θ π) T)
    (B := fun π => ⨅ i, (((inside M a θ π).box Φ).cut (E i)).bot (t, T)) (fun π π' κ h ξ m => ⟨part h ξ m.1, ?_⟩)
    (fun _ _ _ h ξ m => (Submodule.mem_iInf _).2 fun i => cut i h ξ ((Submodule.mem_iInf _).1 m i)) fun _ => inf_le_left⟩
  have := sup (act (gen l.1) ⟨o.2, o'.2⟩ l.2) (rel l.2) h _ m.2
  dsimp only at this
  rwa [entrywise_mul, h.comm (s := ev f.L) (full.move even (by rw [add_sub_add_right_eq_sub]; exact ⟨o.1, o'.1⟩)) (low l.2), ← entrywise_mul] at this

end

open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {M : Presentation c.R Λ k}

abbrev eqns (φ : c.Direct) (U : Set (Diagonal.Label n)) : Set ((ℚ × ℚ) × c.square.R) := {p ∈ mult c.square (c.square.rels U) ∩ φ.𝓢.all | 0 ≤ p.1.2}

theorem eqns_subset (φ : c.Direct) (U) : eqns φ U ⊆ c.square.eqs φ.𝓢 U := fun _ ⟨⟨⟨_, _, m, _, i, e⟩, j⟩, _⟩ => ⟨j, e ▸ m.2.mul_right (c.square.poly_mem i)⟩

theorem directs_spanning (U) : ∀ᶠ 𝓢 in c.square.graded.large, ∀ φ : c.Direct, φ.𝓢 = 𝓢 → Spanning c U (eqns φ U) := (eventually_spanning U).mono <| by
  rintro _ h φ rfl
  refine ⟨fun _ m => m.1.1, fun D => c.square.G.zero_trans (h.zero D) <| c.square.G.eq_zero <| c.square.space₂.ideal_le_iff.2 <| forall_mem_image.2 fun p m ξ i => ?_⟩
  obtain l | l := le_or_gt 0 p.1.2
  · exact c.square.space₂.ideal_le_iff.1 le_rfl _ (mem_image_of_mem _ (show p ∈ eqns φ U from ⟨m, l⟩)) ξ i
  have : p.2 = 0 := Models.graded_eq_zero (y := false) (φ.is.le _ m.2) l
  simp only [Prod.map_snd, id, this, zero_smul, zero_mem]

theorem directs_always {p : ℚ → _ → Prop} (h : ∀ᶠ τ in atTop, ∀ᶠ 𝓢 in c.square.graded.large, p τ 𝓢) : ∀ᶠ φ in c.directs, p φ.τ φ.𝓢 := by
  obtain ⟨τ, h⟩ := eventually_atTop.1 h
  filter_upwards [Setup.directs_top τ, Setup.directs_ring (eventually_countable_forall.2 fun τ => eventually_imp_distrib_left.2 (h τ))] with φ l h using h _ l

theorem tendsto_ideal_subfamily_zero {φ : c.Direct} {U 𝓡 m} {N : SubquotientModule₂ ℚ c.R Λ} (spans : Spanning c U (eqns φ U)) (h : (N.mod N.top ⊥).Thick 𝓡 G c.Y {0} m) (maps : φ.𝓢.Maps 𝓡 Prod.snd φ.Φ) (l : t ≤ φ.τ) :
    Tendsto (fun F => G ((N.box φ.Φ).ideal (c.square.eqs φ.𝓢 U) (N.box φ.Φ).top (t, T)) ((N.box φ.Φ).ideal (finiteEquations (eqns φ U) F) (N.box φ.Φ).top (t, T))) atTop (𝓝 0) := by
  have lim := ENNReal.Tendsto.const_mul (a := m * .ofReal (φ.ν / c.M.X.tower.v)) (ENNReal.tendsto_nhds_zero.2 fun _ => spans.eventually (t, T)) (.inr (by finiteness))
  rw [mul_zero] at lim
  refine tendsto_nhds_bot_mono' lim fun F => ?_
  have sub {A} (a : A ⊆ φ.𝓢.all) : img (Q := c.Q) (mem := c.mem) true φ.Φ t A ⊆ 𝓡.all := image_subset_iff.2 fun p m => by simpa using! maps.mem (Graded.mem_sub (a m) (t, 0))
  have eq {A} (a : A ⊆ φ.𝓢.all) : N.ideal (img (Q := c.Q) (mem := c.mem) true φ.Φ t A) N.top T = (N.box φ.Φ).ideal A (N.box φ.Φ).top (t, T) := by
    rw [SubquotientModule₂.ideal, img, iSup_image]; exact biSup_congr fun p m => by rw [← Layer.img_shift φ.is (a m) t T]; rfl
  have a : c.square.eqs φ.𝓢 U ⊆ φ.𝓢.all := fun _ m => m.1
  have b : finiteEquations (eqns φ U) F ⊆ φ.𝓢.all := fun _ m => m.1.1.1.2
  have := Layer.thick_ideal h (sub a) (sub b) T
  rw [Layer.excess_idealInDegree_image φ.is l a b, eq a, eq b, ← mul_assoc] at this
  exact this.trans (mul_le_mul' le_rfl (c.square.space₂.excess_mono (image_subset_iff.2 fun _ m => ⟨φ.is.le _ m.1, m.2⟩) subset_rfl))

variable (c) in
theorem lower (k₁ : ℚ) {ε : ℝ} (pos : 0 < ε) : ∃ e ∈ Ioc (0 : ℚ) 1, ∃ w > (0 : ℚ), ∀ᶠ κ in c.small, ∀ᶠ b : ℚ in atTop, ∀ t ∈ Icc b (k₁ * b), ∀ T ∈ Icc (5 * b) (6 * b),
    ∀ᶠ φ in c.directs, φ.𝓢.all.Countable → ∀ {Λ : Type} [Ring Λ] {G : Gauge Λ} {k} [NeZero k] {M : Presentation c.R Λ k} {a S}, G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ →
      (interior c M a).Fits (sections _) 0 → 0 < S → (∀ s ∈ Icc (w * b) ((k₁ + 7) * b), (interior c M a).len M G s ≤ S) → ∀ᶠ l in atTop, ∀ᶠ μ in scaledLengthModels c.M.X,
        κ.ρ * φ.ν / c.square.vol * ((interior c M a).len M G (t + T + e * b) - ε * S) ≤
          ∑ i, ((((inside M a (c.Θ a) μ.π).box φ.Φ).cut (eqns φ (κ.𝓒.coset l i))).len G (t, T)).toReal / μ.ν := by
  lift ε to ℝ≥0 using pos.le
  obtain ⟨e, me, w, pw, κ₀, lt, β, near, h⟩ := Formula.lower c.Q c.mem c.𝔎 c.ι ((frank n * frank n : ℕ) + 2) (c := ε) c.monomials k₁ one_pos pos
  refine ⟨e, me, w, pw, ?_⟩
  filter_upwards [mem_inf_of_left ((eventually_ge_nhds lt).comap Setup.Cell.κ), mem_inf_of_right ((eventually_smallSets_subset.2 near).comap _)] with κ l sub
  refine ((h κ.𝓒 κ.isLabelled sub κ.sharp κ.ρ_pos l).and (eventually_ge_atTop 0)).mono fun b ⟨h, pb⟩ t mt T mT => (directs_always (h t mt T mT)).mono fun φ h count Λ _ G k _ M a S fin p pS bound => ?_
  have len (μ : ScaledLengthModel c.M.X) (m : ∀ x ∈ _, Row.In x μ.𝓡) {t} (l : t + a ≤ μ.τ) := Formal.mdl_length_eq (t := t) fin p.finite.countable μ m ((sub_neg_eq_add ..).trans_le l)
  have good := (scaledLengthModels_ring (large_maps φ.is count)).and ((scaledLengthModels_top (T + a)).and (eventually_scaledLengthModels 0 (thick_inside p fin)))
  obtain ⟨μ, ⟨maps, top, mθ, rows, _, -, thick⟩, h, m, l₁, l₂⟩ := (good.and <| (scaledLengthModels_ring (h _ _ φ.is)).and <| (rows_union.2 ⟨p.gen, p.rel⟩).eventually.and <|
    (scaledLengthModels_top ((k₁ + 7) * b + a)).and (scaledLengthModels_top (t + T + e * b + a))).exists
  replace len := @len μ m; rw [image_mdl_eq_inside] at len
  have pν := μ.pos
  have pr : 0 < κ.ρ * φ.ν / c.square.vol := div_pos (mul_pos κ.ρ_pos φ.is.comes.pos) c.square.vol_pos
  refine (h maps thick (by simpa using mul_nonneg pw.le pb) (.ofReal (μ.ν * S)) (by positivity) fun s m => by grw [len (by linarith [m.2]), bound s m]).mono fun l h =>
    good.mono fun μ' ⟨maps', top', mθ', rows', _⟩ => ?_
  simp only [← (transfer (t := t) fin ⟨maps, mθ, rows⟩ ⟨maps', mθ', rows'⟩ top top' le_rfl (E := fun i => eqns φ (κ.𝓒.coset l i)) fun _ _ m => ⟨m.1.2, m.2⟩).1]
  have finite (i) (_ : i ∈ Finset.univ) : (((inside M a (c.Θ a) μ.π).box φ.Φ).cut (eqns φ (κ.𝓒.coset l i))).len G (t, T) ≠ ∞ := gauge_ne_top fin _ _
  replace h := ENNReal.toReal_le_add (h.trans (add_le_add (Finset.sum_le_sum (g := fun i => (((inside M a (c.Θ a) μ.π).box φ.Φ).cut (eqns φ (κ.𝓒.coset l i))).len G (t, T)) fun i _ => 
    (len_blur (G := G) (Φ := φ.Φ) (t := t) (T := T) (inside M a (c.Θ a) μ.π) (y := fun s => c.fst s) (map_one c.fst) (eqns_subset φ (κ.𝓒.coset l i)) :)) le_rfl)) (ENNReal.sum_ne_top.2 finite) (by finiteness)
  rw [len l₂, ENNReal.toReal_sum finite, ENNReal.toReal_ofReal_mul _ _ pr.le, ENNReal.toReal_ofReal_mul _ _ pr.le, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (mul_nonneg pν.le (len_nonneg fin p.gen p.rel)), ENNReal.toReal_ofReal (by positivity)] at h
  rw [← Finset.sum_div, le_div_iff₀ pν]; linear_combination h

theorem coset_mono (κ : c.Cell) {l l'} (le : l ≤ l') (𝓢) (j) : ∃ i, c.square.eqs 𝓢 (κ.𝓒.coset l i) ⊆ c.square.eqs 𝓢 (κ.𝓒.coset l' j) :=
  (Formula.exists_parent le j).imp fun _ sub _ m => ⟨m.1, m.2.subset sub⟩

theorem formulas (κ : c.Cell) {b : ℚ} (pb : 0 < b) (τ) {ε : ℝ} (pos : 0 < ε) : ∃ 𝓤 : Finset ℚ, 𝓤.Nonempty ∧ ↑𝓤 ⊆ Icc (5 * b) (6 * b) ∧ ∀ᶠ φ in c.directs, φ.𝓢.all.Countable →
    ∀ t ∈ Ioc 0 τ, ∃ f : ℚ → Formula c.R, (∀ T ∈ 𝓤, (f T).Over (sections _) T ∧ (f T).src ∈ Ioc 0 (7 * b) ∧ (f T).tgt ∈ Ioc 0 (7 * b)) ∧
      ∀ {Λ : Type} [Ring Λ] {G : Gauge Λ} {k} [NeZero k] {M : Presentation c.R Λ k} {a}, G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ → (interior c M a).Fits (sections _) 0 →
        ∃ e : ℚ → ℝ, 0 ≤ e ∧ ∑ T ∈ 𝓤, e T ≤ 𝓤.card * (ε * φ.ν * (interior c M a).len M G (4 * b)) ∧ ∀ T ∈ 𝓤, ∀ δ > e T, ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ μ in largeModelsFilter c.M.X (7 * b + a),
          let N := inside M a (c.Θ a) μ.π; let E i := finiteEquations (eqns φ (κ.𝓒.coset l i)) F
          G ((N.box φ.Φ).part (t, T) ⊓ ⨅ i, ((N.box φ.Φ).cut (E i)).bot (t, T)) ((f T).val N T) ≤ 0 ∧ miss G N φ.Φ E (f T) t T ≤ .ofReal (μ.ν * δ) := by
  lift ε to ℝ≥0 using pos.le
  obtain ⟨𝓤, ne, range, h⟩ := Formula.exists_formula c.Q c.mem κ.isLabelled pb τ (c := ε) pos
  refine ⟨𝓤, ne, range, ?_⟩
  filter_upwards [directs_always h, Setup.directs_top τ, Setup.directs_ring (eventually_countable_forall.2 fun l => eventually_all.2 fun i => directs_spanning (κ.𝓒.coset l i))]
    with φ h high spans count t ⟨pt, lt⟩
  have pφ := φ.is.comes.pos
  obtain ⟨f, low, mem, h⟩ := h _ _ φ.is t ⟨pt, lt⟩
  refine ⟨f, fun T m => ⟨mem T m, low T m⟩, fun {Λ _ G k _ M a} fin p => ?_⟩
  have good := (eventually_ring_of_large ((large_maps φ.is count).and (h.and (𝓤.eventually_all.2 fun T m => (Graded.eventually_mem (mem T m).1).and (Graded.eventually_mem (mem T m).2))))).and
    ((eventually_le_tau (7 * b + a)).and (thick_inside p fin))
  obtain ⟨μ, ⟨⟨maps, h, o⟩, top, mθ, rows, _, free, thick⟩, m⟩ := ((eventually_scaledLengthModels _ good).and (rows_union.2 ⟨p.gen, p.rel⟩).eventually).exists
  have len := Formal.mdl_length_eq (t := 4 * b) fin p.finite.countable μ m ((sub_neg_eq_add ..).trans_le (by linarith))
  replace h := (h maps thick).2; rw [image_mdl_eq_inside] at len; rw [len] at h
  have pν := μ.pos
  let N := inside M a (c.Θ a) μ.π
  refine ⟨fun T => (G ((N.box φ.Φ).part (t, T) ⊓ (f T).val N T) (κ.𝓒.kernel c.square φ.𝓢 (N.box φ.Φ) (t, T))).toReal / μ.ν, fun _ => by positivity, ?_, fun T mT δ less => ?_⟩
  · rw [← Finset.sum_div, div_le_iff₀ pν, ← ENNReal.toReal_sum fun _ _ => gauge_ne_top fin _ _]
    refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
    rw [ENNReal.toReal_ofReal pφ.le, ENNReal.toReal_ofReal (mul_nonneg pν.le (len_nonneg fin p.gen p.rel))]; ring
  have mono : Monotone (β := Submodule Λ N.V) fun l => ⨅ i, ((N.box φ.Φ).cut (κ.eqs φ l i)).bot (t, T) := fun l l' le => le_iInf fun j =>
    (coset_mono κ le φ.𝓢 j).elim fun i sub => iInf_le_of_le i (sup_le_sup_left (SubquotientModule₂.ideal_mono sub le_rfl) _)
  obtain ⟨l₀, less⟩ := iInf_lt_iff.1 ((G.iSup_right mono.directed_le (i := ⊥) (gauge_ne_top fin _ _)).symm.trans_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (gauge_ne_top fin _ _)).2 ((div_lt_iff₀' pν).1 less)))
  refine (eventually_ge_atTop l₀).mono fun l deep => ?_
  obtain ⟨F₀, less⟩ := (((tendsto_finsetSum .univ fun i _ => tendsto_ideal_subfamily_zero (N := N) (T := T) (spans l i φ rfl) free maps (lt.trans high)).const_add
    (miss G N φ.Φ (κ.eqs φ l) (f T) t T)).eventually_lt_const (u := .ofReal (μ.ν * δ)) (by rw [Finset.sum_const_zero, add_zero]; exact (G.anti_right (mono deep)).trans_lt less)).exists
  replace less := (div_lt_iff₀' pν).2 (ENNReal.toReal_lt_of_lt_ofReal ((miss_le N (κ.eqs φ l) (fun i => finiteEquations (eqns φ (κ.𝓒.coset l i)) F₀) (f T)).trans_lt less))
  refine (eventually_ge_atTop F₀).mono fun F more => good.mono fun μ' ⟨⟨maps', h, o'⟩, top', mθ', rows', _, _, thick⟩ => ⟨le_trans (G.mono_left (inf_le_inf_left _
    (le_iSup_of_le l (iInf_mono fun i => sup_le_sup_left (SubquotientModule₂.ideal_mono (fun _ m => eqns_subset φ _ m.1.1) le_rfl) _)))) ((h maps' thick).1 T mT).le, ?_⟩
  rw [(transfer (t := t) fin ⟨maps, mθ, rows⟩ ⟨maps', mθ', rows'⟩ top top' (T := T) (by linarith [(range mT).2]) (E := fun i => finiteEquations (eqns φ (κ.𝓒.coset l i)) F₀)
    fun _ _ m => ⟨m.1.1.1.2, m.1.1.2⟩).2 (f T) (o T mT) (o' T mT) ((low T mT).imp And.right And.right), div_lt_iff₀' μ'.pos] at less
  exact le_trans (G.anti_right (iInf_mono fun i => sup_le_sup_left (SubquotientModule₂.ideal_mono (show finiteEquations _ F₀ ⊆ finiteEquations _ F from fun _ m => ⟨⟨m.1.1, more m.1.2⟩, m.2⟩) le_rfl) _))
    ((ENNReal.lt_ofReal_iff_toReal_lt (gauge_ne_top fin _ _)).2 less).le

end FormsAsCovers.Summit.Robustness
