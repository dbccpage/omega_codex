import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.Defs
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.SectionLattice
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.FinerBases

noncomputable section
namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Set
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {T U : Set Site} {N N' : E.Sub Unit} {A A' : (Fun E).Sub Unit}

omit [Complete E] [IsRich E] in
theorem sys_const_mul (d : Disjoint T U) (n : On T N) (a : On T A) (n' : On U N') (a' : On U A') :
    sys (Fun.const E (N ⊓ N')) (A ⊔ A') = sys (Fun.const E N) A * sys (Fun.const E N') A' := by
  rw [Hom.map_inf, sys_mul_of_disjoint d ((Fun.const E).on n) a ((Fun.const E).on n') a']

theorem exists_off {X : Sys (Fun E)} (h : X.Over (surface S j).const (surface S j).field) (c : T.Countable) :
    ∃ (N A : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U N ∧ On U A ∧ sys (Fun.const E N) A = X := by
  obtain ⟨N, A, U, c, d, n, a, rfl⟩ := X.exists_off c
  obtain ⟨N, -, rfl⟩ := surface_const S j ▸ (Sys.over_sys.1 h).1
  exact ⟨N, A, U, c, d, (Fun.const E).on_iff.1 n, a, rfl⟩

theorem degrees_const (p : 0 < rk N) : Degrees S j 0 (sys (Fun.const E N) ⊥) := IsScalar.degrees ⟨N, ⊥, by simpa, by rw [Lax.map_bot]⟩

def Linked (σ : 𝓛.Section) (T U : Set Site) (N : E.Sub Unit) (A : (Fun E).Sub Unit) (𝒳 : Set (Complete.Frame 𝓛.K 𝓛.Q.P)) (u : MainLog) (κ H η : ℝ) : Prop :=
  ∀ Q : Set Site, Q.Countable → Disjoint Q (T ∪ U) → ∃ (X Y X' G : Space _ _) (n : ℕ) (R : _), 𝓛.Copy u N A X ∧ 𝓛.Copy u σ.N σ.A Y ∧ Disjoint X.sites Y.sites ∧
    U ⊆ X.sites ∧ T ⊆ Y.sites ∧ Disjoint Q X'.sites ∧ G.IsConst ∧ n * G.rank = 1 ∧ Disjoint (X.sites ∪ Y.sites) G.sites ∧ ⟨X', κ / u.1.exp⟩ ∈ 𝒳 ∧
    𝓛.Multiplier X' (X * .const Y.sites (𝓛.emb u σ.g) * G) R H η (η * H ^ 3 * κ)

variable {𝓛}

theorem exists_unit_fraction {G : Space 𝓛.K 𝓛.Q.P} (g : G.Valid) (c : T.Countable) : ∃ (G' : Space 𝓛.K 𝓛.Q.P) (n : ℕ), G'.IsConst ∧ Disjoint T G'.sites ∧ n * (G * G').rank = 1 := by
  have p := g.rank_pos
  obtain ⟨n, l⟩ := exists_nat_ge (1 / G.rank)
  rw [div_le_iff₀ p] at l
  obtain ⟨Z, -, -, -, r⟩ := rich_top.exists_between (N' := (⊥ : 𝓛.K.Sub Unit)) (N := ⊤) (t := (n * G.rank)⁻¹) trivial trivial le_top (by rw [rk_bot]; positivity)
    ((inv_le_one_of_one_le₀ l).trans (by simp))
  obtain ⟨γ, o⟩ := exists_on_compl c Z
  obtain ⟨U, d, c, o⟩ := On.exists_countable o
  rw [← (perm γ).rk_eq] at r
  exact ⟨_, n, Space.isConst_const c o (by rw [r]; positivity), subset_compl_iff_disjoint_left.1 d,
    by rw [Space.mul_rank, Space.const_rank, r, ← mul_assoc, mul_inv_cancel₀ (by positivity)]⟩

theorem isConst_mul {G G' : Space 𝓛.K 𝓛.Q.P} (g : G.IsConst) (g' : G'.IsConst) (d : Disjoint G.sites G'.sites) : (G * G').IsConst := by
  have := Indep.rk_inf (On.indep_compl g.1.source_on (On.compl g'.1.source_on d))
  refine ⟨g.1.mul g'.1 d, ?_⟩
  rw [g.2, g'.2]; ext : 1 <;> simp [funext_iff, this]

theorem Presents.balancedAt {B κ μ c η H} (h : 𝓛.Presents N B A (exc (Fun.const E N) A) κ μ c η) (l : B ≤ N) (κ0 : 0 < κ) (μ₁ : 1 ≤ μ) (η0 : 0 < η) (ηH : η ≤ H) :
    𝓛.Likely η fun u => ∀ X, 𝓛.Copy u N A X → X.toSample₂.BalancedAt 𝓛.Q.w H η (μ * κ) := h.balanced.mono fun u k X x => by
  have := x.valid.hasLim
  refine (Samp.balancedAt_samp_iff_balanced.2 ?_).mono ηH le_rfl
  rw [Weight.Balanced, span_lat, x.valid.mean_share, x.rank, x.source, Weight.hullAt]
  refine le_trans ?_ ((k _ x.values).trans (div_le_div_of_nonneg_right (𝓛.Q.w.lenHull_mono le_rfl (lat_mono ((𝓛.emb u).mono l)) fun _ => le_rfl) η0.le))
  linarith [mul_le_mul_of_nonneg_right μ₁ (mul_nonneg (mul_pos η0 κ0).le (exc_nonneg (Fun.const E N) A))]

theorem Presents.perm {B ρ κ μ c η} (h : 𝓛.Presents N B A ρ κ μ c η) (g) : 𝓛.Presents (perm g N) (perm g B) (perm g A) ρ κ μ c η where
  le_hull := by simpa using h.le_hull
  hull_le := by simpa using h.hull_le
  relations := let ⟨_, l, c, q⟩ := h.relations; ⟨_, (GaussianFoundations.perm g).mono l, c.perm g, by simpa using q⟩
  balanced := h.balanced.mono fun u k V v => by
    have := k _ (by simpa using v.perm g⁻¹)
    rw [← 𝓛.Q.w.lenHull_move g] at this
    simpa using this

set_option maxHeartbeats 900000 in
theorem exists_frame {𝓢} {𝓕 : Complete.Frames 𝓢} (poles : 𝓛.HasPoles) (mult : 𝓛.HasMultipliers) (bases : 𝓛.HasBases) (exact : 𝓛.HasExactBlocks 𝓕) :
    ∃ K : ℕ, ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Icc 2 η⁻¹, ∀ a₀ ∈ Icc 1 b, ∀ a₁ ∈ Icc 1 (b ^ 2), ∀ H ≥ b ^ 2, ∀ᶠ δ in 𝓝[>] 0, ∀ (σ : 𝓛.Section) (c t Z h) (T T' : Set Site)
      (𝒳 : ℝ → Set _), (∀ i, c i ∈ Icc 0 b) → Plain (η ^ K) δ c t → Degrees S j (fun _ => η ^ K) Z → σ.sys = Z * Heights.prod S j t → (∀ i, 𝓛.HasSize i h σ.sys) →
      T.Countable → T'.Countable → On T σ.N → On T σ.g → On T σ.A → (∀ c > 0, 𝒳 c ∈ 𝓕.frames a₁ c) →
      ∃ (N B A : _) (U : Set Site) (κ ζ μ c' : ℝ), U.Countable ∧ Disjoint (T ∪ T') U ∧ On U N ∧ On U B ∧ On U A ∧ 𝓛.neutral B ∧ B ≤ N ∧ 1 ≤ κ ∧ ζ ∈ Ioc 0 η ∧
        μ ∈ Icc 1 (4 * H ^ 2) ∧ (∀ i, 𝓛.HasSize i (K * Real.log η⁻¹ * b ^ 2 + 1) (sys (Fun.const E N) A)) ∧ Degrees S j (fun _ => b ^ 2 + 3) (sys (Fun.const E N) A) ∧
        𝓛.Presents (N ⊓ σ.g) (B ⊓ σ.g) A (exc (Fun.const E (N ⊓ σ.g)) A) κ (a₀ * a₁) c' ζ ∧
        𝓛.Presents (N ⊓ σ.N) (B ⊓ σ.N) (A ⊔ σ.A) (exc (Fun.const E (N ⊓ σ.N)) (A ⊔ σ.A)) κ μ (K * Real.log η⁻¹ * b ^ 3 * (b + h)) ζ ∧
        𝓛.Likely (3 * η) fun u => ∃ c, |c - a₀ * u.1.exp| ≤ η ∧ 𝓛.Linked σ T U N A (𝒳 c) u κ H η := by
  obtain ⟨C, poles⟩ := poles
  obtain ⟨C', mult, C₁⟩ := (mult.eventually.and (eventually_ge_atTop 1)).exists
  refine ⟨C' * C, fun η hη b hb a₀ h₀ a₁ h₁ H hH => ?_⟩
  have η0 := hη.1
  have ζ0 := pow_pos η0 C'
  have ζη : η ^ C' ≤ η := pow_le_of_le_one η0.le (by linarith [hη.2]) (by omega)
  have eL : ((C' * C : ℕ) : ℝ) * Real.log η⁻¹ = C * Real.log (η ^ C')⁻¹ := by simp; ring
  have bb : 2 * b ≤ b ^ 2 := by nlinarith [hb.1]
  have H₂ : 2 ≤ H := by linarith [hb.1]
  replace mult := mult η hη _ ⟨ζ0, le_rfl⟩ H (by positivity)
  rw [eL, pow_mul]
  generalize η ^ C' = ζ at *
  have ζH := mul_le_mul_of_nonneg_left H₂ ζ0.le
  obtain ⟨z, poles, z0, zζ⟩ := ((poles ζ ⟨ζ0, ζη.trans hη.2⟩ b ⟨by linarith [hb.1], hb.2.trans (by gcongr)⟩ ![a₀, a₁] 1 h₁ h₀).and (Ioc_mem_nhdsGT ζ0)).exists
  obtain ⟨y, y0, fine⟩ := bases.fine z z0
  filter_upwards [poles y y0] with δ poles σ c t Z h T T' 𝒳 hc ht hZ eσ size cT cT' oN' og oA' h𝒳
  obtain ⟨z', ⟨fine, mult⟩, exact, z0'⟩ := ((fine.and mult).and ((exact a₁ (by linarith [h₁.1]) a₀ (by linarith [h₀.1]) 𝒳 h𝒳 ζ ζ0).and self_mem_nhdsWithin)).exists
  obtain ⟨y', y0', _⟩ := bases z' z0' z' z0'
  obtain ⟨D₀, dD₀, fine⟩ := fine y' y0'
  obtain ⟨δ', mult, δ0⟩ := (mult.and self_mem_nhdsWithin).exists
  obtain ⟨s, D, N, B, A, hs, -, dD, sD, eD, nB, lB, -, poles⟩ := poles δ' δ0
  obtain ⟨s', D', hs', dD', exact⟩ := exact y' y0' δ' δ0
  have rg := σ.pos
  have dg := degrees_const (S := S) (j := j) rg
  replace mult := mult ![a₀, a₁] (cond · s s') (cond · (D₀ * D * sys (Fun.const E σ.g) ⊥) D') {1}
    (by simp only [Fin.forall_fin_two, mem_Icc]; simp; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2])
    (Bool.rec (hs'.mono (by linarith)) (hs.mono (by linarith))) (Bool.rec (dD'.mono fun _ => by linarith) (((dD₀.mul dD).mul dg).mono fun _ => by simp; linarith))
  obtain ⟨⟨O, κ⟩, ⟨mult, exact⟩, ⟨⟨p₁, p₂⟩, sO, bO⟩, bO'⟩ := (((mult.filter_mono 𝓛.sizeFilter_le_bases).and exact).and ((fine.eventually
    (((poles 0 0 _ 0 (fun _ => ⟨le_rfl, by simp; linarith [hb.1]⟩) (Plain.zero.mono (by positivity)) (dg.mono fun _ => by simp; positivity)
      (by simpa using fun i => Sizes.HasSize.const (i := i) σ.neutral rg)).and (poles c t Z h hc ht hZ (eσ ▸ size))).and (𝓛.eventually_hasSize.and (𝓛.eventually_isBaseAt ∅)))).and
      (𝓛.eventually_isBaseAt ∅))).exists
  dsimp only at mult exact p₁ p₂ sO bO bO'
  clear poles fine
  obtain ⟨U₀, c₀, o₀⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and (eventually_on A)))
  obtain ⟨g, d₁⟩ := Site.exists_disjoint c₀ (cT.union cT')
  have ⟨oN, oB, oA⟩ := And.intro (On.image o₀.1 g) (And.intro (On.image o₀.2.1 g) (On.image o₀.2.2 g))
  have c₁ := c₀.image g
  have move {X μ c} (p : ∀ T N' A', On T N → On T B → On T A → On Tᶜ N' → On Tᶜ A' → sys (Fun.const E N') A' = X →
      𝓛.Presents (N ⊓ N') (B ⊓ N') (A ⊔ A') (exc (Fun.const E (N ⊓ N')) (A ⊔ A')) κ μ c ζ) {U N' A'} (d : Disjoint (g '' U₀) U) (n : On U N') (a : On U A')
      (e : sys (Fun.const E N') A' = X) : 𝓛.Presents (perm g N ⊓ N') (perm g B ⊓ N') (perm g A ⊔ A') (exc (Fun.const E (perm g N ⊓ N')) (perm g A ⊔ A')) κ μ c ζ := by
    have := (p U₀ (perm g⁻¹ N') (perm g⁻¹ A') o₀.1 o₀.2.1 o₀.2.2 (by simpa [on_perm, Equiv.image_eq_preimage_symm] using On.compl n d)
      (by simpa [on_perm, Equiv.image_eq_preimage_symm] using On.compl a d) (by simpa)).perm g
    rw [← (perm g).excess_hom_eq] at this
    simpa only [Hom.map_inf, Hom.map_sup, ← SitedFieldEmbedding.map_perm, ← perm_mul, mul_inv_cancel, perm_one] using this
  replace p₁ := @move _ _ _ p₁; replace p₂ := @move _ _ _ p₂
  replace nB := 𝓛.neutral.perm_mem g nB; replace lB := (perm g).mono lB
  rw [← sys_perm g, ← SitedFieldEmbedding.map_perm] at eD
  clear move o₀
  generalize perm g N = N₁, perm g B = B₁, perm g A = A₁, g '' U₀ = U₁ at *
  obtain ⟨N₂, A₂, U₂, c₂, d₂, n₂, a₂, rfl⟩ := exists_off dD₀.over ((cT.union cT').union c₁)
  obtain ⟨N₃, A₃, U₃, c₃, d₃, n₃, a₃, rfl⟩ := exists_off bO'.over (((cT.union cT').union c₁).union c₂)
  obtain ⟨d₃₂, d₁₂, d₁₃, dT, dU⟩ : Disjoint U₃ U₂ ∧ Disjoint U₁ U₂ ∧ Disjoint U₁ (U₃ ∪ U₂ ∪ T) ∧ Disjoint (U₃ ∪ U₂) T ∧ Disjoint (T ∪ T') (U₁ ∪ (U₃ ∪ U₂)) := by
    clear * - d₁ d₂ d₃; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> sites
  have n := (On _).inf (On.inl n₃) (On.inr n₂); have a := (On _).sup (On.inl a₃) (On.inr a₂)
  have e₁ := sys_const_mul d₃₂ n₃ a₃ n₂ a₂
  have e₂ := sys_const_mul (d₁₃.mono_right le_sup_left) oN oA n a
  rw [e₁, eD] at e₂
  replace p₁ := p₁ d₁₃ (Class.inf _ (On.inl n) (On.inr og)) (Class.sup _ (On.inl a) (Class.bot _)) (by rw [sys_const_mul dT n a og (Class.bot _), e₁]; simp)
  replace p₂ := p₂ d₁₃ (Class.inf _ (On.inl n) (On.inr oN')) (Class.sup _ (On.inl a) (On.inr oA')) (by rw [sys_const_mul dT n a oN' oA', e₁, ← eσ]; rfl)
  simp only [sup_bot_eq, ← inf_assoc _ (N₃ ⊓ N₂), ← sup_assoc _ (A₃ ⊔ A₂), Pi.zero_apply, add_zero, Matrix.cons_val] at p₁ p₂
  refine ⟨_, _, _, _, κ, ζ, _, _, c₁.union (c₃.union c₂), dU, Class.inf _ (On.inl oN) (On.inr n), Class.inf _ (On.inl oB) (On.inr n), Class.sup _ (On.inl oA) (On.inr a),
    𝓛.neutral.inf nB (Sizes.hasSize_sys.1 (e₁ ▸ sO 0)).1, inf_le_inf_right _ lB, bO.one_le.trans (mul_le_of_le_one_right bO.pos.le (pow_le_one₀ z0.le (by linarith [hη.2]))),
    ⟨ζ0, ζη⟩, ?_, fun i => e₂ ▸ ((sD i).mul (sO i)).mono (by linarith [hη.2]), e₂ ▸ ((dD.mul hs.degrees).mul ⟨bO.over, bO.tilt⟩).mono fun i => ?_, p₁, p₂,
    ((mult.and (exact.and (p₁.balancedAt (inf_le_inf_right _ (inf_le_inf_right _ lB)) bO.pos (one_le_mul_of_one_le_of_one_le h₀.1 h₁.1) ζ0
      (show ζ ≤ H by linarith [hη.2])))).of_le (by linarith)).mono ?_⟩
  · exact ⟨one_le_mul_of_one_le_of_one_le (le_add_of_le_of_nonneg h₀.1 (hc 0).1) (le_add_of_le_of_nonneg h₁.1 (hc 1).1), (mul_le_mul (show _ ≤ 2 * H by linarith [h₀.2, (hc 0).2])
      (show _ ≤ 2 * H by linarith [h₁.2, (hc 1).2]) (by linarith [h₁.1, (hc 1).1]) (by positivity)).trans_eq (by ring)⟩
  · fin_cases i <;> simp <;> linarith [hη.2, h₀.2, h₁.2, hb.1]
  intro u ⟨mult, ⟨c, M', hc, lM', rM', exact⟩, bal⟩
  refine ⟨c, hc.trans ζη, fun Q cQ dQ => ?_⟩
  have oD := (dD₀.mul dD).over; have oO := bO'.over; have oσ := (size 0).isOver; have κ0 := bO.pos
  clear * - bal mult lM' rM' exact cQ dQ oD oO oσ κ0 d₁ d₂ d₃ d₁₂ c₁ c₂ c₃ cT oN oA n₂ a₂ n₃ a₃ oN' oA' og eD dD' rg H₂ ζ0 η0 h₀ h₁
  obtain ⟨Y, y, dY, lY⟩ := 𝓛.exists_copy u oσ (cQ.union (c₁.union (c₃.union c₂))) cT (by clear mult exact bal; sites) oN' oA'
  obtain ⟨O, o, dO, lO⟩ := 𝓛.exists_copy u oO ((cQ.union y.valid.countable).union (c₁.union c₂)) c₃ (by clear mult exact bal; sites) n₃ a₃
  obtain ⟨M, m, -, rM⟩ := 𝓛.exists_holds u oD countable_empty
  obtain ⟨F, f, dF, lF, eF⟩ := 𝓛.exists_copy_of_reduces (N := N₁ ⊓ N₂) (A := A₁ ⊔ A₂) (Y := M.toSample₂ * 𝓛.plain u s) (r := M.rank * 2⁻¹ ^ s.card)
    (by rw [sys_const_mul d₁₂ oN oA n₂ a₂, eD, mul_comm, ← mul_assoc]; exact rM.mul (𝓛.reduces_plain u s)) (by simp [m.valid.rank_toSample]) (mul_pos m.valid.rank_pos (by positivity))
    ((cQ.union y.valid.countable).union o.valid.countable) (c₁.union c₂) (by clear mult exact bal; sites) (Class.inf _ (On.inl oN) (On.inr n₂)) (Class.sup _ (On.inl oA) (On.inr a₂))
  obtain ⟨F', f', dF', -, eF'⟩ := Space.exists_off (X := M' * 𝓛.plain u s') (r := D'.rank * 2⁻¹ ^ s'.card) (by simp [rM']) (mul_pos dD'.over.pos (by positivity))
    ((cQ.union o.valid.countable).union (f.valid.countable.union y.valid.countable))
  have γ : 𝓛.Copy u σ.g ⊥ (.const Y.sites (𝓛.emb u σ.g)) := ⟨(Space.isConst_const y.valid.countable ((𝓛.emb u).on (On.mono og lY)) (by simpa)).1, rfl, .bot⟩
  have dFY : Disjoint F.sites Y.sites := by clear mult exact bal; sites
  obtain ⟨G, A, hG, link, h⟩ := mult (cond · (F * .const Y.sites (𝓛.emb u σ.g)) F') (Bool.rec ⟨f', _, lM', eF'⟩ ⟨f.valid.mul γ.valid dFY, _, (rM.mul γ.reduces).isLattice,
      (Space.toSample_mul f.valid γ.valid dFY).trans (by rw [eF, mul_right_comm]; rfl)⟩) (dF'.mono_left le_sup_right) _ (cQ.union o.valid.countable)
    (Bool.rec (dF'.mono_left le_sup_left) (by clear mult exact bal; change Disjoint _ (F.sites ∪ Y.sites); sites))
  obtain ⟨⟨g₁, e₁⟩, g₀, e₀⟩ := And.intro (hG true) (hG false)
  simp only [Bool.cond_true, Bool.cond_false, Space.mul_sites, Space.const_sites] at e₁ e₀ link
  have late {G : Space 𝓛.K 𝓛.Q.P} (g : G.IsConst) (d : Disjoint (O.sites ∪ F'.sites) G.sites) :=
    have d₁ := d.mono_left le_sup_right
    have d₂ : Disjoint O.sites (F' * G).sites := (dF'.mono_left (le_sup_of_le_left le_sup_right)).union_right (d.mono_left le_sup_left)
    exact _ G (O * (F' * G)) o.reduces g (o.valid.mul (f'.mul g.1 d₁) d₂) (by rw [Space.toSample_mul o.valid (f'.mul g.1 d₁) d₂, Space.toSample_mul f' g.1 d₁, eF', ← mul_assoc])
  have a0 := mul_pos (one_pos.trans_le h₀.1) (one_pos.trans_le h₁.1)
  obtain ⟨R, oR, sR, fill⟩ := h 1 (by simp) 0 O .one (fun _ => by simp; positivity) (by simpa using o.holds) (by simp) (Bool.rec
    (by simpa using (late (G := 1) ⟨.one, by ext : 1 <;> simp [funext_iff]⟩ (by simp)).2.mono (show 1 ≤ H by linarith) le_rfl) (by
      have x := (f.mul o (by clear * - dF; sites)).mul γ (by change Disjoint (F.sites ∪ O.sites) Y.sites; clear * - dF dO; sites)
      rw [sup_bot_eq, inf_assoc N₁, sup_assoc A₁, inf_comm N₂, sup_comm A₂, mul_comm F, mul_assoc] at x
      simpa using bal _ x))
  have m : 𝓛.Multiplier _ _ R H η _ := ⟨by positivity, ⟨_, link.mul o.valid (by simp only [Space.mul_sites, Space.const_sites]; clear * - e₁ dF dO; sites) (by positivity), sR⟩,
    oR, fill true, fill false⟩
  obtain ⟨G', n, g', dG, r⟩ := exists_unit_fraction g₁.1 (cQ.union m.valid.countable)
  have dG' := m.sites_eq ▸ dG
  replace m := (m.mul g'.1 (dG.mono_left le_sup_right).symm).symm
  rw [show rk G'.source = G'.rank from congr($(g'.2).rank).symm, div_self g'.1.rank_pos.ne', one_mul] at m
  simp only [Space.mul_sites, Space.const_sites] at dG dG'
  have x := f.mul o (by clear * - dF; sites)
  rw [inf_assoc N₁, sup_assoc A₁, inf_comm N₂, sup_comm A₂] at x
  refine ⟨_, Y, _, _, n, G'.source ⊓ R, x, y, ?_, ?_, lY, ?_, isConst_mul g₁ g' ?_, r, ?_, (late (isConst_mul g₀ g' ?_) ?_).1, by convert m using 1 <;> ac_rfl⟩ <;>
    clear * - dF dO lF lO dF' e₁ e₀ dG dG' <;> (try simp only [Space.mul_sites]) <;> sites

end RankTwoForms.Heights.Legs
