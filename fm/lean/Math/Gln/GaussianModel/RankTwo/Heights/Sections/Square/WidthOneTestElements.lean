import Gln.GaussianModel.RankTwo.Square.Kernels.ZerosAndPoles

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {η : ℝ} {t : Posn} {U B : L.Sub Unit}

def thinStripFilter : Filter (ℝ × ℝ) := (𝓝[>] 0).curry (𝓝[>] 0)

theorem eventually_thinStripFilter {p : ℝ × ℝ → Prop} : (∀ᶠ x in thinStripFilter, p x) ↔ ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, p (ℓ, h) := .rfl

instance : thinStripFilter.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => ⟨_, (eventually_thinStripFilter.1 m).exists.choose_spec.exists.choose_spec⟩

theorem thinStripFilter_le_nhds : thinStripFilter ≤ 𝓝 (0, 0) := curry_le_prod.trans ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans nhds_prod_eq.ge)

theorem eventually_testElements_lt (f : ℝ × ℝ → ℝ) (c : ℝ) (l : f (0, 0) < c := by simpa) (h : Continuous f := by fun_prop) : ∀ᶠ x in thinStripFilter, f x < c :=
  thinStripFilter_le_nhds (h.continuousAt.eventually_lt_const l)

theorem exists_small (f : ℝ → ℝ) (c : ℝ) (l : f 0 < c := by simpa) (h : Continuous f := by fun_prop) : ∃ η > 0, f η < c :=
  (h.continuousAt.eventually_lt_const l).exists_gt

def area (x : ℝ × ℝ) : ℝ := x.1 * x.2

theorem frequently_dvd (p : 0 < η) : ∃ᶠ x in thinStripFilter, ∃ n : ℕ, n * area x = η := by
  refine frequently_curry_iff _ |>.2 (Eventually.frequently (eventually_nhdsWithin_of_forall fun ℓ (l : 0 < ℓ) => ?_))
  refine (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos l p))).frequently
    ((eventually_gt_atTop 0).mono fun n h => ⟨n, ?_⟩).frequently
  simp only [area, Function.comp]; field_simp

variable (F) in
abbrev probe (x : ℝ × ℝ) (t : Posn) : L.Sub Unit := F.K (strip t x.1 x.2)

variable (F) in
structure Fine (η : ℝ) (x : ℝ × ℝ) : Prop where
  width : F.width = 1
  long : 0 < x.1
  thick : 0 < x.2
  small : area x ≤ 1
  h0_le (t : Posn) : h0 (probe F x t) ⊤ (-exp t.1) ≤ area x * (η * exp t.1)

namespace Fine
variable (f : Fine F η x)
include f

theorem pos : 0 < area x := mul_pos f.long f.thick
theorem profile (t) : Profile (strip t x.1 x.2) := profile_strip f.thick.le
theorem mass_eq (t) : mass (strip t x.1 x.2) = area x := mass_strip f.long.le
theorem testElement_mem_class (t) : Bdl (probe F x t) := F.bundle_K (Q.tame_strip f.thick.le)

theorem rk_eq (t) : rk (probe F x t) = 1 - area x := by
  simpa [f.width, f.mass_eq, f.small] using F.rk_K (f.profile t)

theorem jets_eq (t) (U B : L.Sub Unit) : F.jets (strip t x.1 x.2) U B = exc U (B ⊔ probe F x t) / area x := by
  simp [Factor.jets, f.width, f.mass_eq]

theorem ht_le (t) : ht (probe F x t) ≤ area x * ((1 + η) * exp t.1) := by
  have := (Rules.le_h0' (Class.top _) le_top le_rfl _).trans (f.h0_le t)
  simp [f.rk_eq] at this; linarith

theorem excess_sup_probe_eq_area_mul (u : On F.sitesᶜ U) (b : On F.sitesᶜ B) (t) : exc U (B ⊔ probe F x t) = area x * exc U B := by
  rw [← F.jets_off (f.profile t) (by simp [f.mass_eq, f.pos]) (by simp [f.mass_eq, f.width, f.small]) u b, f.jets_eq, mul_div_cancel₀ _ f.pos.ne']

theorem excess_sup_probe_le (X) (u : On F.sitesᶜ U) (b : On F.sitesᶜ B) (t) : exc X (B ⊔ probe F x t) ≤ exc X (U ⊔ probe F x t) + area x * exc U B := by
  have := F.jets_le_add_excess (f.profile t) X u b
  rwa [f.jets_eq, f.jets_eq, div_le_iff₀' f.pos, mul_add, mul_div_cancel₀ _ f.pos.ne'] at this

theorem ht_sup (b : Bdl B) (o : On F.sitesᶜ B) (t) : ht (B ⊔ probe F x t) ≤ area x * (ht B + (1 - rk B) * ((1 + η) * exp t.1)) := by
  have h := ht_sup_pow b (f.testElement_mem_class t) (F.indep_K o _)
  have : 0 ≤ 1 - rk B := by simpa using rk_le_card B
  simp [f.rk_eq] at h; linear_combination h + (1 - rk B) * f.ht_le t

theorem poles (a : Bdl U) (b : Bdl B) (o : On F.sitesᶜ B) (t u) : ∫ v, colength U (B ⊔ probe F x t) v ≤
    ht U + (exp t.1 + u) * exc U (B ⊔ probe F x t) + area x * (h0 B ⊤ (-u) + η * exp t.1) := by
  have k := Bdl.sup b (f.testElement_mem_class t)
  have h := (Rules.layer (S := F.sites) (T := ⊤) (Y := ⊤) ⟨f.testElement_mem_class t, Class.top _, le_top⟩ ⟨b, Class.top _, le_top⟩ (F.on_K _) (Class.top _) o
    (Class.top _)).2.2.2 (-u) (exp t.1)
  simp [sup_comm _ B, f.rk_eq] at h
  unfold exc
  linarith [integral_colength_le a k, ht_nonneg (Bdl.inf a k), Rules.le_h0' (Bdl.sup a k) le_sup_right le_top (-u - exp t.1), f.h0_le t]

end Fine

theorem fine (w : F.width = 1) (e : 0 < η) : ∀ᶠ x in thinStripFilter, Fine F η x := by
  obtain ⟨δ, d, poles⟩ := Q.poles e
  have h : ∀ᶠ x in thinStripFilter, x.1 ∈ Ioc 0 δ ∧ x.2 ∈ Ioc 0 (δ * x.1) :=
    eventually_thinStripFilter.2 <| Eventually.mono (Ioc_mem_nhdsGT d) fun ℓ l => Eventually.mono (Ioc_mem_nhdsGT (mul_pos d l.1)) fun _ => And.intro l
  filter_upwards [h, eventually_testElements_lt (fun x => x.1 * x.2) 1] with x ⟨l, h⟩ s
  refine ⟨w, l.1, h.1, s.le, fun t => Rules.h0_le' (F.bundle_K (Q.tame_strip h.1.le)) le_top fun X b k _ => ?_⟩
  have := poles Unit F t x.1 x.2 X ⊥ l.1 l.2 h.1 (by simpa [w] using h.2) b (Class.bot _) (Class.bot _)
  have j := F.mass_mul_jets (φ := strip t x.1 x.2) (by simp [mass_strip l.1.le, l.1.ne', h.1.ne']) X ⊥
  simp [w, sup_eq_left.2 k, mass_strip l.1.le, excess_of_ge₂ k] at this j
  unfold area; linear_combination this + exp t.1 * j

end RankTwoForms.Square.Narrow
