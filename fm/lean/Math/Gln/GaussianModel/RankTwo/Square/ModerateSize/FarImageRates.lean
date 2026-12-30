import Gln.GaussianModel.RankTwo.Square.ModerateSize.RegularPlaces
import Gln.GaussianModel.RankTwo.Square.ModerateSize.PolynomialBounds
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets
import Gln.GaussianModel.RankTwo.Square.Kernels.Energy

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Moderate Lin.Sub Filter Topology MeasureTheory Set Real

theorem Moderate.excess_inf_of_le₄ {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {k m : α} (l : k ≤ m) (u : α) :
    exc (u ⊓ m) k = exc u k - exc u m := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, l]

theorem Moderate.excess_sup_eq_add₆ {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (u n k : α) : exc (u ⊔ n) k = exc u (n ⊔ k) + exc n k := by
  simp [exc, sup_assoc]

theorem Moderate.abs_excess_sub_le₅ {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (a b c d : α) : |exc a b - exc c d| ≤ dist a c + dist b d := by
  rw [abs_le, dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  constructor <;> linarith [excess_triangle₄ a c b, excess_triangle₄ c d b, excess_triangle₄ c a d, excess_triangle₄ a b d, exc_nonneg a c, exc_nonneg c a, exc_nonneg b d, exc_nonneg d b]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor)
  {θ ε δ ℓ h k : ℝ} {ξ : Posn} {x : PrimePlace L} {U N : L.Sub ι} {φ ψ : Posn → ℝ}

structure Factor.Strips (δ ℓ θ h : ℝ) : Prop where
  length_pos : 0 < ℓ
  thick_pos : 0 < θ
  thin_pos : 0 < h
  short : ℓ ≤ δ
  thin : h ≤ δ * θ
  fits : ℓ * (θ + h) ≤ F.width

variable {F} in
theorem Factor.Strips.mono (s : F.Strips δ ℓ θ h) (l : δ ≤ ε) : F.Strips ε ℓ θ h :=
  { s with short := s.short.trans l, thin := s.thin.trans (mul_le_mul_of_nonneg_right l s.thick_pos.le) }

theorem Moderate.excess_thicker_strip_le (l : 0 ≤ ℓ) (p : 0 ≤ h) (q : 0 ≤ k) : exc (F.K (strip ξ ℓ h)) (F.K (strip ξ ℓ (h + k))) ≤ ℓ * k / F.width := by
  have := F.width_mul_exc_kernel_le (φ := strip ξ ℓ h) (ψ := strip ξ ℓ (h + k)) (by profile) (by profile)
  rw [sup_eq_right.2 (strip_mono (by linarith)), mass_strip l, mass_strip l] at this
  rw [le_div_iff₀' F.width_pos]; linarith

variable [Q.Crossings]

def Factor.far (x : PrimePlace L) (θ : ℝ) (φ : Posn → ℝ) (U N : L.Sub ι) : ℝ := F.width * Q.reductionRankModulo x θ U (N ⊔ (F.K φ).pow ι) / mass φ

structure Factor.Sharp (θ ε : ℝ) (ψ φ : Posn → ℝ) (U N : L.Sub ι) (x : PrimePlace L) : Prop where
  regular : Q.Regular x
  image : F.jets ψ U N - ε ≤ F.far x θ φ U N
  kernel : F.jets ψ U ⊥ - F.jets ψ U N - ε ≤ F.far x θ φ U ⊥ - F.far x θ φ U N

theorem Factor.far_le_jets (p : Profile φ) (U N : L.Sub ι) : F.far x θ φ U N ≤ F.jets φ U N := by
  have := p.mass_nonneg; have := F.width_pos
  unfold far jets; gcongr; apply reductionRankModulo_le_excess

theorem Factor.red_sup_K (o : On F.sitesᶜ N) (φ) : Q.red x θ (N ⊔ (F.K φ).pow ι) = Q.red x θ N ⊔ (Q.red x θ (F.K φ)).pow ι := by
  rw [← Lax.map_pow, Motives.redAt_sup_iff, Lax.map_pow]; exact Motives.redAt_inf_pow (F.indep_K o φ)

theorem Regular.far_eq (r : Q.Regular x) (t : 0 < θ) (o : On F.sitesᶜ N) (φ U) :
    F.far x θ φ U N = F.width / mass φ * exc (Q.red x θ U) (Q.red x θ N ⊔ (Q.red x θ (F.K φ)).pow ι) := by
  rw [Factor.far, r.reductionRankModulo_eq t, F.red_sup_K o]; ring

theorem Moderate.reductionRankModulo_enlargedScale (u : 0 < Q.unit x) (p : 0 ≤ h) (q : 0 ≤ θ) :
    Q.reductionRankModulo x (θ * exp ξ.1) (F.K (strip ξ ℓ (θ + h))) (F.K (strip (ξ + x.1.frob) ℓ h)) = 0 := by
  have := Crossings.vanishes F (χ := 0) (ψ := strip ξ ℓ (θ + h)) (φ := strip (ξ + x.1.frob) ℓ h) (τ := θ * exp ξ.1) 1 u .zero (by profile) (by profile) le_rfl
    (.of_forall fun σ n => ?_)
  · exact div_eq_zero_iff.2 (.inl (by simpa using this))
  rw [one_smul] at n ⊢
  have m := mem_boxAt_of_strip n
  have m' := add_mem_boxAt.1 m
  rw [strip_of_mem m, strip_of_mem m', min_eq_left (by simpa using (log_prime_pos _).le)]
  grw [m'.1.1.le, mul_assoc, ← exp_add]; simp [add_comm]

variable (Q)

omit [Q.Crossings] in
theorem Moderate.exists_ht_strip [Q.Kernels] : ∃ c > 0, ∀ (F : Q.Factor) (ξ : Posn) ℓ h, 0 ≤ ℓ → ℓ ≤ 1 → 0 ≤ h →
    Bdl (F.K (strip ξ ℓ h)) ∧ ht (F.K (strip ξ ℓ h)) ≤ (exp 1 * h + c * h ^ 2 * F.width⁻¹) * exp ξ.1 := by
  refine (Kernels.strips (Q := Q)).imp fun c ⟨p, k⟩ => ⟨p, fun F ξ ℓ h a b z => ?_⟩
  obtain ⟨t, e⟩ := k ξ ℓ h a b z; have := F.width_pos
  refine ⟨F.bundle_K t, ?_⟩
  grw [F.ht_K_le t, e, comass_strip_le a z, sideOf_le_one b, b, exp_add]; exact le_of_eq (by ring)

variable [Q.FarImages]

theorem save_far : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (U : L.Sub ι) (ξ : Posn) (ℓ θ h H G : ℝ), Bdl U → Nat.card ι + 2 ≤ H →
    F.Strips (H ^ C)⁻¹ ℓ θ h → ht U + F.width + θ + h⁻¹ + ℓ⁻¹ + exp |ξ.1| ≤ G →
    Q.Save (G ^ C * H) fun x => F.jets (strip ξ ℓ θ) U ⊥ - 2 / H ≤ F.far x (θ * exp ξ.1) (strip (ξ + x.1.frob) ℓ h) U ⊥ := by
  refine (FarImages.out (Q := Q)).imp fun C k ι _ F U ξ ℓ θ h H G b n s g => ?_
  have p : 0 < H := lt_of_lt_of_le (by positivity) n
  rw [← inv_pow] at s
  obtain ⟨f, z, i, l, a⟩ := k ι F U ξ ℓ h θ H⁻¹ G b (by positivity) (inv_mul_le_one_of_le₀ n p.le) s.length_pos s.short s.thin_pos s.thin s.fits g
  rw [← div_inv_eq_mul]
  refine .of_loss (.of_forall z) i l (by positivity) (a.mono fun v a q r l => ?_)
  simp only [Factor.far, bot_sup_eq, mass_strip s.length_pos.le]
  linarith [a q r.pos, (div_le_iff₀ r.pos).2 l, div_eq_mul_inv 2 H]

variable [Q.Kernels]

theorem save_sharp : ∃ C D : ℕ, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (U N : L.Sub ι) (ξ : Posn) (ℓ θ h H G : ℝ), Bdl U → Bdl N → On F.sitesᶜ N →
    Nat.card ι + 2 ≤ H → F.Strips (H ^ C)⁻¹ ℓ θ h → ht U + ht N + F.width + F.width⁻¹ + θ + h⁻¹ + ℓ⁻¹ + exp |ξ.1| + H ≤ G →
    Q.Save (G ^ D) fun x => F.Sharp (θ * exp ξ.1) (3 / H) (strip ξ ℓ θ) (strip (ξ + x.1.frob) ℓ h) U N x := by
  obtain ⟨C, far⟩ := Q.save_far
  obtain ⟨c, pc, hc⟩ := exists_ht_strip Q
  obtain ⟨D, hD⟩ := exists_pow fun G => G ^ C * G + G ^ 7 + (G + G * ((exp 1 * (G + G) + c * (G + G) ^ 2 * G) * G)) ^ C * G
  refine ⟨C + 2, D, fun ι _ F U N ξ ℓ θ h H G u n o card s g => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) card
  have ⟨l, t, p, short, thin, fits⟩ := s; have w := F.width_pos
  have mono {k} (l : k ≤ C + 2) : F.Strips (H ^ k)⁻¹ ℓ θ h := s.mono (by gcongr; linarith)
  have ⟨l1, h1⟩ : ℓ ≤ 1 ∧ h ≤ θ := by simpa using And.intro (mono (Nat.zero_le _)).short (mono (Nat.zero_le _)).thin
  have ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ : ht U + ht N ≤ G ∧ F.width ≤ G ∧ F.width⁻¹ ≤ G ∧ θ ≤ G ∧ h⁻¹ ≤ G ∧ ℓ⁻¹ ≤ G ∧ exp |ξ.1| ≤ G ∧ H ≤ G := by
    and_intros <;> linarith [ht_nonneg u, ht_nonneg n, inv_pos.2 w, inv_pos.2 p, inv_pos.2 l, exp_pos |ξ.1|]
  have pG : 0 < G := by linarith
  obtain ⟨k, hk⟩ := hc F ξ ℓ (θ + h) l.le l1 (by positivity)
  let V := U ⊓ (N ⊔ (F.K (strip ξ ℓ (θ + h))).pow ι)
  have hV : ht V ≤ ht U + (ht N + G * ((exp 1 * (G + G) + c * (G + G) ^ 2 * G) * G)) := by
    grw [ht_inf_le u (by in_class), ht_sup_le n (by in_class), ht_pow k, hk]
    gcongr <;> linarith [exp_le_exp.2 (le_abs_self ξ.1)]
  have A := far ι F (U ⊔ N) ξ ℓ θ h H G (by in_class) card (mono (by omega)) (by linarith [ht_sup_le u n, inv_pos.2 w])
  have B := far ι F V ξ ℓ θ h H (G + G * ((exp 1 * (G + G) + c * (G + G) ^ 2 * G) * G)) (by unfold V; in_class) card (mono (by omega)) (by linarith [inv_pos.2 w])
  have d : 0 < θ * exp ξ.1 := by positivity
  refine ((A.and (Save.sup (ε := ℓ * h / (F.width * H)) u n d (by positivity))).and B).mono (le_trans ?_ (hD G (by linarith))) fun x r ⟨⟨a, e⟩, b⟩ => ?_
  · gcongr ?_ + ?_ + ?_ <;> try gcongr
    have : exp (-ξ.1) ≤ G := (exp_le_exp.2 (neg_le_abs ξ.1)).trans g7
    have : θ⁻¹ ≤ G := le_trans (by gcongr) g5
    calc _ = (ht U + ht N) * θ⁻¹ * exp (-ξ.1) * ℓ⁻¹ * h⁻¹ * F.width * H := by rw [exp_neg]; field_simp
      _ ≤ G * G * G * G * G * G * G := by gcongr
      _ = _ := by ring
  have bot : On F.sitesᶜ (⊥ : L.Sub ι) := Class.bot _
  have three : 3 / H = 2 / H + H⁻¹ := by ring
  refine ⟨r, ?_, ?_⟩
  · have f := (F.far_le_jets (x := x) (θ := θ * exp ξ.1) (φ := strip (ξ + x.1.frob) ℓ h) (by profile) N ⊥).trans (F.jets_off_le (by profile) o bot)
    rw [F.jets_sup, sup_bot_eq, F.jets_off (by profile) (by rw [mass_strip l.le]; positivity) (by rw [mass_strip l.le]; nlinarith) o bot] at a
    simp only [r.far_eq F d bot, r.far_eq F d o, Lax.map_bot, bot_sup_eq, mass_strip l.le] at a f ⊢
    grw [excess_triangle₄ _ (Q.red x _ U ⊔ Q.red x _ N), e, excess_sup_eq_add₆] at a
    have : F.width / (ℓ * h) * (ℓ * h / (F.width * H)) = H⁻¹ := by field_simp
    linarith
  · have v : Q.red x (θ * exp ξ.1) V ≤ Q.red x _ U ⊓ (Q.red x _ N ⊔ (Q.red x _ (F.K (strip (ξ + x.1.frob) ℓ h))).pow ι) := by
      grw [Lax.inf_le, F.red_sup_K o, excess_eq_zero₂.1 ((r.reductionRankModulo_eq d ..).symm.trans (reductionRankModulo_enlargedScale F r.pos p.le t.le))]
    have j : F.jets (strip ξ ℓ θ) U ⊥ - F.jets (strip ξ ℓ θ) U N ≤ H⁻¹ + F.jets (strip ξ ℓ θ) V ⊥ := by
      simp only [Factor.jets, bot_sup_eq, mass_strip l.le]
      grw [← sub_div, ← mul_sub, ← excess_inf_of_le₄ le_sup_right, excess_triangle₄ _ V, mul_add, add_div]; gcongr
      grw [excess_inf_inf, excess_sup_sup, excess_self₃, excess_self₃, excess_pow, excess_thicker_strip_le F l.le t.le p.le, (mono (k := 2) (by omega)).thin, show Nat.card ι ≤ H by linarith]
      exact le_of_eq (by field_simp; ring)
    simp only [r.far_eq F d bot, r.far_eq F d o, Lax.map_bot, bot_sup_eq, mass_strip l.le] at b ⊢
    grw [v, excess_inf_of_le₄ le_sup_right] at b
    linarith

theorem frequently_sharp [Q.Taylor] : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (U N : L.Sub ι) (ξ : Posn) (ℓ θ h H : ℝ), On F.sitesᶜ N →
    Nat.card ι + 2 ≤ H → F.Strips (H ^ C)⁻¹ ℓ θ h → ∃ᶠ x in Q.huge, F.Sharp (θ * exp ξ.1) (4 / H) (strip ξ ℓ θ) (strip (ξ + x.1.frob) ℓ h) U N x := by
  obtain ⟨C, D, k⟩ := Q.save_sharp
  refine ⟨C, fun ι _ F U N ξ ℓ θ h H o card s => ?_⟩
  have : 0 < H := lt_of_lt_of_le (by positivity) card
  have four : 4 / H = 3 / H + H⁻¹ := by ring
  have ⟨l, t, p, _, _, _⟩ := s; have w := F.width_pos
  obtain ⟨η, n, hn⟩ := exists_pos_mul_lt (a := H⁻¹ / 4) (by positivity) (F.width / (ℓ * θ) + F.width / (ℓ * h))
  obtain ⟨U', u, du⟩ := Degrees.dense.exists_dist_lt U n
  obtain ⟨N', ⟨b, o'⟩, dn⟩ := Metric.mem_closure_iff.1 (Far.of_isClosed_of_bdl_on (p := (· ∈ closure {X | Bdl X ∧ On F.sitesᶜ X})) N o isClosed_closure
    fun _ b o => subset_closure ⟨b, o⟩) η n
  refine (k ι F U' N' ξ ℓ θ h H _ u b o' card s le_rfl).frequently.mono fun x ⟨r, a, b⟩ => ?_
  have key {M M' : L.Sub ι} (d : dist M M' ≤ η) : |F.jets (strip ξ ℓ θ) U M - F.jets (strip ξ ℓ θ) U' M'| ≤ F.width / (ℓ * θ) * (η + η) ∧
      |F.far x (θ * exp ξ.1) (strip (ξ + x.1.frob) ℓ h) U M - F.far x (θ * exp ξ.1) (strip (ξ + x.1.frob) ℓ h) U' M'| ≤ F.width / (ℓ * h) * (η + η) := by
    have m (K) : dist U U' + dist (M ⊔ K) (M' ⊔ K) ≤ η + η := by grw [dist_sup_sup, du, d]; simp
    simp only [Factor.jets, Factor.far, mass_strip l.le, ← div_mul_eq_mul_div, ← mul_sub]
    constructor <;> rw [abs_mul, abs_of_pos (by positivity)] <;> gcongr
    · exact (abs_excess_sub_le₅ ..).trans (m _)
    · exact (Q.abs_reductionRankModulo_sub_le ..).trans (m _)
  have i := key dn.le; have j := key (M := ⊥) (M' := ⊥) (by simpa using n.le)
  simp only [abs_le] at i j
  exact ⟨r, by linarith, by linarith⟩

end RankTwoForms.Square
