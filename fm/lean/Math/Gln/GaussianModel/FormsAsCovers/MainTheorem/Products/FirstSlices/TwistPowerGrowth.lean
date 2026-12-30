import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GeneralCoordinates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GrowthAlongRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.PolynomialPowerBound

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e k : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {ρ s t g : Point} {ε : ℝ} {θ σ : ℚ≥0}
  {Γ : Set Point}

def Generates (S : W.Sub) (Γ : Set Point) (z : Fin (e + 1) → W.Scalar s) : Prop :=
  ∀ g ∈ Γ, ∀ top ≥ e + 1, exc (g + top • s) (principal S) (sweep (product z (top - (e + 1))) (principal S)) = 0

theorem isAmple_deg (Y : X.Over) (p : 0 < g .rest) (n) : Transport.IsAmple (Y.all.rich H) (F.deg g n) := by
  rw [Frame.deg, ← add_sum_erase _ _ (mem_univ .rest)]
  exact .add (.smul (F.ample n) (mod_cast p)) (sum_mem fun i _ => Divisors.smul_mem (by positivity) (F.convex_dir i n))

theorem rank_multiples {G B S K κ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
    {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (N : GradedSubmodules M) {a b h} (e : a + h = b) (z : κ → Subring.center B) :
    Rk (N.1 b) (⨆ i, (N.1 a).map (M.act a b (z i)).hom) = Rk ⊤ (⨆ i, (multiples (GradedSubmodules.mod N) h (z i)).1 b) := by
  rw [← Rk.map_eq (Submodule.injective_subtype _) ⊤, Submodule.map_subtype_top, Submodule.map_iSup]
  refine congrArg _ (iSup_congr fun i => ?_)
  rw [multiples_apply e, ← LinearMap.range_comp]
  exact (LinearMap.range_domRestrict ..).symm

set_option maxHeartbeats 400000 in
theorem exists_generates {π : ∀ n, Shifted (W.M n) 0} (h : IsProj π) (amp : 0 < s .rest)
    (poly : ∀ g ∈ Γ, ∃ p : Polynomial ℝ, p.natDegree ≤ e ∧ ∀ j : ℕ, 0 < j → exc (g + j • s) (principal (summand π)) ⊥ = p.eval ↑j) :
    ∃ z : Fin (e + 1) → W.Scalar s, Generates (summand π) Γ z := by
  let S := summand π
  choose x mem len using fun n => exists_normal (g := (F.deg · n)) (isAmple_deg (F := F) _ amp n) (W.isTame.regular n) (N := GradedSubmodules.mod (S n))
    (fun a => IsLat.of_fg (M := (W.M n).obj a) (Module.Finite.fg_top.map ((π n).app (a - 0) a))) (GradedSubmodules.incl _)
    ⟨fun a => ModuleCat.ofHom (((π n).app a a).codRestrict _ fun v => (summand_apply π n a).ge ⟨v, rfl⟩), fun a b x => by ext v; exact (π n).comm (add_zero a) (add_zero b) x v⟩
    (fun a c v => Subtype.ext (by obtain ⟨w, k⟩ := (summand_apply π n a).le v.2; exact (congrArg _ k.symm).trans ((h n a c w).trans k))) (F.convex_deg · n) (e + 1)
  let z (i) : W.Scalar s := ⟨(x · i), (mem · i)⟩
  refine ⟨z, fun g m top l => ?_⟩
  obtain ⟨p, deg, val⟩ := poly g m
  let gap (j : ℕ) n := (Rk ((S n).1 (F.deg (g + (e + 1 + j + 1) • s) n))
    (⨆ i, ((S n).1 (F.deg (g + (e + 1 + j) • s) n)).map ((W.M n).act _ _ ((W.Y n).all.cen (F.deg s n) (x n i))).hom)).toReal
  have step j : Tendsto (fun n => gap j n / W.unit n) F.𝒰 (𝓝 0) := by
    convert tendsto_finsetSum (range (e + 1 + 1)) fun k _ => (tendsto_excess₂ (g + (j + 1 + k) • s) S ⊥).const_smul ((-1 : ℤ) ^ (e + 1 - k) * (e + 1).choose k) using 2 with n
    · have := len n (g + (j + 1) • s) (F.deg (g + (e + 1 + j + 1) • s) n) (by simp only [F.deg_add, deg_nsmul]; module)
      simp only [term, ← smul_div_assoc, ← sum_div]; congr 1
      refine (congrArg ENNReal.toReal (rank_multiples _ (h := F.deg s n) (by simp only [F.deg_add, deg_nsmul]; module) _)).trans
        (this.trans ((fwdDiff_iter_eq_sum_shift ..).trans (sum_congr rfl fun k _ => ?_)))
      rw [show F.deg (g + (j + 1) • s) n + k • F.deg s n = F.deg (g + (j + 1 + k) • s) n by simp only [F.deg_add, deg_nsmul]; module]
      exact congrArg _ (congrArg ENNReal.toReal (Rk.top_bot_subtype _))
    · refine (congrFun (p.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le deg)) (j + 1)).symm.trans ((fwdDiff_iter_eq_sum_shift ..).trans (sum_congr rfl fun k _ => ?_))
      rw [principal_bot, val _ (by omega)]; simp
  have all := (tendsto_finsetSum (range (top - (e + 1))) fun j _ => step j).const_mul (((e + 2) ^ (top - (e + 1)) : ℕ) : ℝ)
  rw [sum_const_zero, mul_zero] at all
  rw [sweep_principal]
  refine tendsto_nhds_unique (tendsto_excess₂ ..) (squeeze_zero (fun n => div_nonneg ENNReal.toReal_nonneg (W.pos n).le) (fun n => ?_) all)
  rw [term, sweep_apply z l, ← sum_div, ← mul_div_assoc]
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  refine div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) (W.pos n).le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Nat.add_sub_cancel_left]
  exact (isRay z g n).spans Rk (N := fun _ => (S n).1 _) fun j l => (ENNReal.ofReal_toReal (Rk_finite _ _)).ge.trans
    (ENNReal.ofReal_le_ofReal (single_le_sum (f := (gap · n)) (fun _ _ => ENNReal.toReal_nonneg) (mem_range.2 l)))

structure Densities (e : ℕ) (ρ g : Point) (S : W.Sub) (B : Finset ℚ≥0) (b₀ b₁ : ℚ≥0) (x : Fin (e + 1) → W.Scalar (σ • ρ))
    (Z : ∀ b, Fin k → W.Scalar ((b - b₀) • ρ)) (ε : ℝ) : Prop where
  dense : ∀ b ∈ insert b₁ B, ∀ I A, exc (g + b • ρ) (principal S) (sweep (Z b) I ⊔ A) / b ^ e ≤ exc (g + b₀ • ρ) (principal S) (I ⊔ A) / b₀ ^ e + ε
  sparse : ∀ b ∈ B, ∀ I A, I ≤ principal S ⊔ A → exc (g + b₁ • ρ) (sweep (Z b₁) I) A / b₁ ^ e ≤ exc (g + b • ρ) (sweep (Z b) I) A / b ^ e + ε
  fault : ∀ b ∈ B, (e + 2) * σ ≤ b → ∀ A, fault x (g + b • ρ) A S ≤ ∑ U : Finset (Fin (e + 1)),
    (exc (g + (b + #U * σ) • ρ) (principal S) (principal A) - (exc (g + b₁ • ρ) (principal S) (principal A) / b₁ ^ e - ε) * (b + #U * σ : ℚ≥0) ^ e)

theorem exists_sweep (z : Fin (e + 1) → W.Scalar s) {m : ℕ} (h : m • s = t) (l : m ≤ k) :
    ∃ Z : Fin #(mons e k) → W.Scalar t, ∀ I, sweep Z I = sweep (product z m) I := by
  subst h
  have : Nonempty (mons e m) := ⟨Pi.single 0 m, by simp⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := mons e m) (β := Fin #(mons e k))
    (by rw [Fintype.card_coe, Fintype.card_fin, card_monomials₂, card_monomials₂]; exact Nat.choose_le_choose _ (by omega))
  exact ⟨product z m ∘ Function.invFun f, fun I => by
    simp only [sweep, sup_univ_eq_iSup]; exact (Function.invFun_surjective f.injective).iSup_comp fun α => (product z m α).endo.map I⟩

theorem exists_grid {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) {B : Finset ℚ≥0} (nonzero : ∀ b ∈ B, 0 < b) : ∃ θ : ℚ≥0, 0 < θ ∧ ∀ b ∈ B, ∃ j, p j ∧ j * θ = b := by
  obtain ⟨M, late⟩ := eventually_atTop.1 h
  have z : 0 < ∏ b ∈ B, b.den := prod_pos fun b _ => b.den_pos
  refine ⟨((M + 1) * ∏ b ∈ B, b.den : ℕ)⁻¹, by positivity, fun b m => ?_⟩
  obtain ⟨c, h⟩ := dvd_prod_of_mem NNRat.den m
  rw [h] at z ⊢
  have := Nat.pos_of_mul_pos_left z
  refine ⟨(M + 1) * (b.num * c), late _ (M.le_succ.trans (Nat.le_mul_of_pos_right _ (mul_pos (NNRat.num_pos.2 (nonzero b m)) this))), .trans ?_ b.num_div_den⟩
  push_cast; field_simp

section

variable {S : W.Sub} {z : Fin (e + 1) → W.Scalar (θ • ρ)} {m u v : ℝ} {i j top : ℕ} {I A : W.Part} (q : 0 < θ)

private theorem row (j : ℕ) : (j * θ) • ρ = j • θ • ρ := by rw [mul_smul, Nat.cast_smul_eq_nsmul]

include q in
private theorem scale (h : u / i ^ e ≤ v / j ^ e + m * θ ^ e) : u / (i * θ : ℚ≥0) ^ e ≤ v / (j * θ : ℚ≥0) ^ e + m := by
  push_cast; rwa [mul_pow, mul_pow, ← div_div, ← div_div, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]

include q in
private theorem scale' {c : ℝ} (h : u ≤ v) (l : c ≤ m * θ ^ e) : (u / (i * θ : ℚ≥0) ^ e - m) * (j * θ : ℚ≥0) ^ e ≤ (v / i ^ e - c) * j ^ e := by
  grw [h, l]; push_cast; rw [mul_pow, mul_pow, ← div_div]; generalize v / i ^ e = w; exact le_of_eq (by field_simp)

include q in
private theorem exists_sweeps (z : Fin (e + 1) → W.Scalar (θ • ρ)) (n top : ℕ) (b : ℚ≥0) :
    ∃ Z : Fin #(mons e top) → W.Scalar ((b - n * θ) • ρ), ∀ j ≤ top, (j : ℕ) * θ = b → ∀ I, sweep Z I = sweep (product z (j - n)) I := by
  obtain ⟨j, l, rfl⟩ | h := em (∃ j ≤ top, (j : ℕ) * θ = b)
  · obtain ⟨Z, h⟩ := exists_sweep z (m := j - n) (t := (j * θ - n * θ) • ρ) (by rw [← row, Nat.cast_tsub, tsub_mul]) ((Nat.sub_le ..).trans l)
    refine ⟨Z, fun i _ k => ?_⟩
    obtain rfl : i = j := Nat.cast_injective (mul_right_cancel₀ q.ne' k)
    exact h
  · exact ⟨fun _ => default, fun j l k => (h ⟨j, l, k⟩).elim⟩

theorem Generates.le (gen : Generates S Γ z) (base : g ∈ Γ) (l : e + 1 ≤ j) (A) :
    exc (g + j • θ • ρ) (principal S) A ≤ exc (g + j • θ • ρ) (sweep (product z (j - (e + 1))) (principal S)) A :=
  (excess_triangle₃ ..).trans_eq (by rw [gen g base j l, zero_add])

include q in
private theorem error (pos : 0 < ε) (size : ∀ b ≥ θ, exc (g + b • ρ) (principal S) ⊥ ≤ m * b ^ e) (p : 0 < j) (l : I ≤ principal S ⊔ A) :
    ε / j ^ e * exc (g + j • θ • ρ) I A ≤ ε * m * θ ^ e := by
  have := ((excess_mono₂ l le_rfl _).trans ((excess_sup_self₂ ..).trans_le (excess_mono₂ le_rfl bot_le _))).trans (size (j * θ) (le_mul_of_one_le_left zero_le (mod_cast p)))
  rw [row] at this
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by push_cast; rw [mul_pow]; field_simp)

end

theorem exists_scales (e : ℕ) {B : Finset ℚ≥0} (nonzero : ∀ b ∈ B, 0 < b) (mem : σ ∈ B) (pos : 0 < ε) :
    ∃ (θ b₀ b₁ : ℚ≥0) (k : ℕ), 0 < θ ∧ 0 < b₀ ∧ (∀ b ∈ B, b₀ ≤ b ∧ b ≤ b₁) ∧ ∀ {W : Stage F} {ρ Γ S} {z : Fin (e + 1) → W.Scalar (θ • ρ)}, Generates S Γ z →
      ∃ x Z, ∀ g ∈ Γ, ∀ m : ℝ, (∀ b ≥ θ, exc (g + b • ρ) (principal S) ⊥ ≤ m * b ^ e) → Densities (σ := σ) (k := k) e ρ g S B b₀ b₁ x Z (ε * m) := by
  have small {j : ℕ} (p : 0 < j) : 0 < ε / j ^ e := by positivity
  obtain ⟨n₀, first, big⟩ := ((growth (F := F) e (e + 1) (small e.add_one_pos)).and (eventually_ge_atTop (e + 1))).exists
  have p₀ : 0 < n₀ := by omega
  obtain ⟨θ, q, grid⟩ := exists_grid (first.and ((growth (F := F) e n₀ (small p₀)).and
    ((fault_le (F := F) e (e + 1) (small e.add_one_pos)).and (eventually_ge_atTop n₀)))) nonzero
  choose! n late eq using grid
  obtain ⟨top, first, last⟩ := (first.and ((eventually_all_finset B).2 fun b m => (late b m).2.1.and ((late b m).2.2.1.and (eventually_ge_atTop (n b))))).exists
  have low b m := (late b m).2.2.2
  have high b m := (last b m).2.2
  have room b (i : b ∈ B) (l : (e + 2) * σ ≤ b) : e + 1 + (e + 1) * n σ ≤ n b := by
    rw [← eq b i, ← eq σ mem, ← mul_assoc] at l
    have := le_of_mul_le_mul_right l q
    norm_cast at this; linarith [low σ mem]
  have add b (i : b ∈ B) (j : ℕ) : b + j * σ = (n b + j * n σ : ℕ) * θ := by push_cast; rw [add_mul, mul_assoc, eq b i, eq σ mem]
  refine ⟨θ, n₀ * θ, top * θ, #(mons e top), q, by positivity, fun b m => by rw [← eq b m]; exact ⟨by gcongr; exact low b m, by gcongr; exact high b m⟩, ?_⟩
  intro W ρ Γ S z gen
  have cast {t} (h : n σ • θ • ρ = t) : ∃ x : Fin (e + 1) → W.Scalar t, ∀ g A Z, fault x g A Z = fault (powers z (n σ)) g A Z := by subst h; exact ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨x, hx⟩ := cast ((row (n σ)).symm.trans (congrArg (· • ρ) (eq σ mem)))
  choose Z hZ using exists_sweeps q z n₀ top
  refine ⟨x, Z, fun g base m size => ⟨fun b i I A => ?_, fun b i I A l => ?_, fun b i l A => ?_⟩⟩
  · obtain ⟨j, h, l, k, rfl⟩ : ∃ j, Grows F e (e + 1) _ n₀ j ∧ n₀ ≤ j ∧ j ≤ top ∧ j * θ = b := (mem_insert.1 i).elim
      (fun h => ⟨top, first, (low σ mem).trans (high σ mem), le_rfl, h.symm⟩) fun i => ⟨n b, (late b i).1, low b i, high b i, eq b i⟩
    rw [hZ _ j k rfl, row, row]
    exact scale q ((div_le_div_of_nonneg_right (gen.le base (big.trans l) _) (by positivity)).trans ((h z g (principal S) I A).trans (add_le_add
      (div_le_div_of_nonneg_right (excess_mono₂ ((sweep_le ..).trans (span_le ..)) le_rfl _) (by positivity)) (error q pos size e.add_one_pos le_sup_left))))
  · have := scale q (((last b i).1 z g I ⊥ A).trans (add_le_add le_rfl (error q pos size p₀ l)))
    rwa [sweep_bot, bot_sup_eq, ← hZ _ top le_rfl rfl, ← hZ b _ (high b i) (eq b i), ← row top, ← row (n b), eq b i] at this
  · have := (last b i).2.1 z g A S (room b i l)
    rw [← hx, ← row (n b), eq b i] at this
    refine this.trans (sum_le_sum fun U _ => ?_)
    rw [add b i, row, row]
    exact sub_le_sub_left (scale' q (gen.le base (big.trans ((low σ mem).trans (high σ mem))) _) (error q pos size e.add_one_pos le_sup_left)) _

end FormsAsCovers.Summit.Products.First
