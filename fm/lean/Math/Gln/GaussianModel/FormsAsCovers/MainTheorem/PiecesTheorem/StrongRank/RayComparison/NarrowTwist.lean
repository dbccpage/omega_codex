import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FineSheaves.FreeThickening

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set Robustness Robustness.Values
open Grand.Limit (Divisors)
open Products.Rough (HasLengths ex dm ex_mono hilbert shift convex_of convex_add convex_smul)
open Summit.Near (EvenSiteBaseChange)
open Transport.Frame (rowModuleFunctor)

local notation "Cvx" => Grand.Limit.IsConvex

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {η : ℝ}

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} (M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) (a b : Deg H)

def equationIsoErrorLeak : ℝ := isoError (M.act a b (Y.all.of (b - a) 1))

def Spreads (η c : ℝ) : Prop := ∀ I : Products.GradedSubmodules ((rowModuleFunctor _ _).obj M), ex ⊤ (I.1 b) ≤ η + c * ex ⊤ (I.1 a)

theorem exists_equation : ∃ f : M.twist a ⟶ M.twist b, ∀ c, isoError (f.app c) = equationIsoErrorLeak M (c + a) (c + b) := by
  refine ⟨GrMod.homMk (fun c => M.act (c + a) (c + b) (Y.all.of (b - a) 1)) fun c e x m => ?_, fun c => by rw [equationIsoErrorLeak, add_sub_add_left_eq_sub]; rfl⟩
  have one (c : Deg H) : Y.all.of (b - a) 1 ∈ Y.all.deg H (c + b - (c + a)) := (add_sub_add_left_eq_sub b a c).symm ▸ Tests.Filtration.of_mem ..
  exact (M.act_comp (by rwa [add_sub_add_right_eq_sub]) _ _).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen (b - a) 1).2 x).symm).trans (M.act_comp (one c) _ _).symm)

theorem leak_ex_top_le_add_ex_top (I : Products.GradedSubmodules ((rowModuleFunctor _ _).obj M)) : ex ⊤ (I.1 b) ≤ equationIsoErrorLeak M a b + ex ⊤ (I.1 a) := by
  refine (Products.Rough.ex_triangle _ (.map (((rowModuleFunctor _ _).obj M).act a b (Y.all.of (b - a) 1)).hom ⊤) _).trans (add_le_add ?_
    ((ex_mono le_rfl (Submodule.map_le_iff_le_comap.2 fun _ m => I.2 _ _ _ m)).trans (Products.Rough.ex_map_le ..)))
  rw [Submodule.map_top]
  exact ENNReal.toReal_le_of_le_ofReal (isoError_nonneg _) (le_of_le_of_eq (le_add_left (by rw [Diagonal.gauge_is_Rk])) Hodge.shiftDefect_rowModule_eq_isoError)

end

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}

variable (N η 𝒰) in
structure IsCoveredAndNearlyGenerated (Λ : ℕ) (g b W : ∀ i, Deg (H i)) (m : ℝ) (Γ : ∀ i, Bed (H i) (𝕋 i)) (M : Ground H 𝕋) : Prop where
  pos : 0 < η
  uniform : IsUniform 𝒰 g N Γ
  le : ∀ᶠ i in 𝒰, ∃ δ > (0 : ℝ), δ • (H i).1 ≤ (g i).1
  covers : ∀ᶠ i in 𝒰, Covers (Γ i) {(W i).1} (g i) N η (M i)
  regularRays : ∀ᶠ i in 𝒰, ∀ x ∈ Icc (0 : ℝ) 1, x ∈ range Rat.cast → IsRegularRay N η ((rowModuleFunctor _ _).obj (M i)) (g i) (x • b i) (W i) ∧
    ∀ n ∈ Icc 1 N, Spreads (M i) (n • g i) (n • g i + x • b i) η (2 ^ Λ) ∧ len ((M i).obj (n • g i + x • b i)) ≤ m

set_option maxHeartbeats 1600000 in
theorem exists_parallel (d k L C Λ : ℕ) [NeZero d] : ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex}
    {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] {g b W η m Γ} {M : Ground H 𝕋}, IsCoveredAndNearlyGenerated N η 𝒰 Λ g b W m Γ M → (∀ i, Cvx (g i + b i).1 ∧ Cvx (Λ • g i - b i).1) →
    ∃ (ω : ℝ) (E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)) (Z : ∀ i, Products.GradedSubmodules (E i).M), ∀ᶠ i in 𝒰, Summit.Model.Over.Kills (E i).M (W i) ∧ ∀ n ≤ C, ∀ γ, g i + (n / C : ℝ) • b i = γ →
      Products.Rough.IsNear (Products.GradedSubmodules.mod (Z i)) (g i) ((· • g i + γ) '' Icc 1 L) (conversionConstantCost d * (A * η)) ∧ Lined (A * η) (g i) γ k L m ((M i).twist ((d + 3) • g i)) (Z i) ω := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, Λ + (k + (d + 3)) + L + margin d + 2 = R := ⟨_, rfl⟩
  obtain ⟨D, -, tame⟩ := Products.Rough.exists_tame d le_rfl
  refine ⟨2 * (1 + 2 ^ Λ * (d + 2) ^ R), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * R + (d + 3))] with N large P ι _ X Y 𝒰 H 𝕋 big g b W η m Γ M ⟨pos, ⟨B, uniform⟩, le, covers, regularRays⟩ wall
  obtain ⟨ω, ω0, main⟩ := exists_conversion_keeping_equation d R B (η := (1 + 2 ^ Λ * (d + 2) ^ R) * η) (by positivity)
  obtain ⟨θ, ⟨x, main⟩, uniform⟩ := (main.and (uniform ω ω0)).exists
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (uniform.and (le.and (covers.and regularRays))).exists_mem
  choose hall le covers regularRays using each
  choose M' _ f of onto using (covers · · |>.onto)
  have top : (d + 2 : ℝ) ≤ N := by norm_cast; omega
  have _ i : Nonempty ((𝕋 i).base.flat.Sheaf (H i)) := ⟨Free.sheaf _ one_pos _⟩
  have long (i u) := zero_smul ℝ (b i) ▸ (regularRays i u 0 (by simp) ⟨0, by simp⟩).1
  choose! E Z kills slim link using fun i u => have am := (long i u).ample; main (W := W i) (f i u) (of i u)
    ⟨am, ample_nsmul am d.succ_pos, le i u, ((covers i u).small _ rfl).1, one_smul ℝ (g i) ▸ ((covers i u).small.dom rfl).of_le am.nef N.cast_inv_le_one,
      fun x m => by convert hall i u (x + (d + 1)) ⟨by linarith [m.1], by linarith [m.2]⟩ using 3 <;> (rw [Nat.succ_eq_add_one]; module)⟩ L
    (Finset.image₂ (fun j n : ℕ => (g i + (n / C : ℝ) • b i + j • g i, g i)) (.Iic R) (.Iic C))
  refine ⟨max x (D * x), E, Z, good.mono fun i u => ⟨kills i u, fun n few γ eq => ?_⟩⟩
  have am := (long i u).ample; have cg : Cvx (g i).1 := am.nef
  have unit : (n / C : ℝ) ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 few) C.cast_nonneg⟩
  replace link {j} (l : j ≤ R) := link i u (c := γ + j • g i) (h := g i) (Finset.mem_image₂.2 ⟨j, Finset.mem_Iic.2 l, n, Finset.mem_Iic.2 few, by rw [eq]⟩)
  obtain ⟨isRegularRay_of_isWide, near⟩ := regularRays i u _ unit ⟨n / C, by simp⟩
  generalize (n / C : ℝ) = y at unit eq isRegularRay_of_isWide near
  have first : ex ⊤ ((Products.GradedSubmodules.map (f i u) (Products.GradedSubmodules.gen (a := (d + 1) • g i) ⊤)).1 ((d + 1) • g i)) ≤ η := (ex_gen ..).trans
    (ENNReal.toReal_le_of_le_ofReal pos.le (onto i u (d + 1) ⟨by omega, by omega⟩))
  have start : Cvx γ.1 := convex_add (convex_smul cg (sub_nonneg.2 unit.2)) (convex_smul (wall i).1 unit.1) (by rw [← eq]; module)
  have below {j c} (l : Λ + j + 1 ≤ R) (e : γ + j • g i = c) : Cvx (R • g i - c).1 := convex_add (convex_smul cg (show 0 ≤ (R - j - 1 - y * Λ : ℝ) by
    rify at l; linarith only [l, mul_le_of_le_one_left Λ.cast_nonneg unit.2])) (convex_smul (wall i).2 unit.1) (by rw [← e, ← eq]; module)
  have small : Cvx (R • g i - g i).1 := convex_of (convex_nsmul cg (R - 1)) (by rw [sub_nsmul _ (by omega)]; module)
  have key {j c} (l : j ≤ k + (d + 2)) (e : c = γ + j • g i) :
      Converts (g i) L (2 * ((1 + 2 ^ Λ * (d + 2) ^ R) * η)) (((rowModuleFunctor _ _).obj ((M i).twist ((d + 3) • g i))).twist c) (Products.Rough.twist (Z i) c) := by
    rw [gradedPoints_obj_twist, twist_eq _ rfl]; subst e
    refine link (j := j) (by omega) ⟨am, convex_add start (convex_nsmul cg j) rfl, fun n _ => below (j := n + j) (by omega) (by module), isRegularRay_of_isWide.flaw.imp fun 𝔸 => .imp_right fun reg n ⟨_, _⟩ a e => ?_⟩ _
      (by rw [Nat.succ_eq_add_one]; module)
    obtain rfl : (n + j + (d + 4)) • g i + y • b i = a := by rw [← e, ← eq, Nat.succ_eq_add_one]; module
    exact ⟨(reg _ ⟨by omega, by omega⟩).trans (le_mul_of_one_le_left pos.le (le_add_of_nonneg_right (by positivity))), ((near _ ⟨by omega, by omega⟩).1 _).trans (by
      rw [one_add_mul, mul_assoc]; gcongr; exact (long i u).fills (n := n + j + 3) (R := R) le_rfl (add_zero _) first (by omega) (by omega) (by module)), (isRegularRay_of_isWide.kill _ ⟨by omega, by omega⟩ · _ rfl)⟩
  simp only [mul_assoc]
  exact ⟨(key (j := 0) (by omega) (by module)).isNear am start, am, convex_add start cg rfl, (slim i u _ cg small).mono (le_max_left ..),
    fun c q e => (tame q (slim i u _ (convex_nsmul cg R) (convex_of (convex_nsmul cg 0) (by module))) (ample_nsmul am (by omega)) cg (by rwa [one_smul])
      (by rw [one_smul]; exact below (by omega) e.symm)).mono (le_max_right ..), key (j := 1) (by omega) (by module), fun _ => key le_rfl,
    fun n ⟨_, _⟩ a e => by rw [← e, ← eq]; exact (congrArg (len <| (M i).obj ·) (by module)).trans_le (near (n + (d + 4)) ⟨by omega, by omega⟩).2⟩

theorem gather_twist {H : (convex P).Convex} {s t : Test H} {x y u v δ ε : ℝ} {e p q : Deg H → ℝ} {a b g : Deg H} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (eq : y • s ∘ₗ shift b = x • t)
    (first : |u - (s ∘ₗ shift a) (shift (g + b) (e - p))| ≤ δ) (second : |v - (t ∘ₗ shift a) (shift g (e - q))| ≤ δ) (move : |(t ∘ₗ shift (a + g)) p - (t ∘ₗ shift (a + g)) q| ≤ ε) :
    |y * u - x * v| ≤ 2 * δ + ε := by
  have twice (a b : Deg H) (p : Deg H → ℝ) : shift a (shift b p) = shift (a + b) p := funext fun _ => congrArg p (add_assoc ..)
  have less {x a δ : ℝ} (m : x ∈ Icc 0 1) (l : |a| ≤ δ) := abs_le.1 (show |x * a| ≤ δ by grw [abs_mul, abs_of_nonneg m.1, m.2, one_mul, l])
  replace eq := congr($eq (shift (a + g) (e - p)))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, twice, add_comm b, add_assoc a] at first second move eq
  simp only [map_sub] at first second eq
  rw [abs_le]; constructor <;> linarith only [eq, (less hy first).1, (less hy first).2, (less hx second).1, (less hx second).2, (less hx move).1, (less hx move).2]

set_option maxHeartbeats 1600000 in
theorem exists_twist (d k n n' Λ : ℕ) [NeZero d] (late : (exists_laws d).choose + (d + 4) ≤ k) : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι}
    {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] {g b W V : ∀ i, Deg (H i)} {η m Γ am s t σ τ x y} {M : Ground H 𝕋}, IsCoveredAndNearlyGenerated N η 𝒰 Λ g b W m Γ M →
    (∀ i, Cvx (g i + b i).1 ∧ Cvx (Λ • g i - b i).1) → x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → Normed X 𝒰 N W t g 1 →
    (∀ᶠ i in 𝒰, (W i).1 ≤ (V i).1 ∧ AreSmall X.self {(V i).1} ((N : ℝ)⁻¹ • g i)) → IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k am (fun i => {(V i).1}) s σ →
    IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n' k am (fun i => {(W i).1}) t τ → (∀ i, y • s i ∘ₗ shift (b i) = x • t i) → |y * σ (fun i => (M i).twist (b i)) - x * τ M| ≤ N * η := by
  obtain ⟨j, late, laws⟩ : ∃ j, j + (d + 4) ≤ k ∧ ∀ K, ∃ C > 0, HasLaws d j K C := ⟨_, late, (exists_laws d).choose_spec⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right late)
  obtain ⟨R, hR⟩ : ∃ R, k + (2 * d + 4) = R := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (R + 1 + Λ : ℕ) := ⟨_, rfl⟩
  have one : 1 ≤ T := hT ▸ Nat.one_le_cast.2 (by omega)
  obtain ⟨⟨C, C0, laws⟩, r, r0, turn⟩ := And.intro (laws T) (Products.Rough.exists_shift d)
  obtain ⟨B, B0, turn⟩ := turn _ one
  have T0 : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x; have sl := Products.Rough.SmallEquations.slack_pos d
  obtain ⟨L, ⟨formula, formula'⟩, L0⟩ := (((eventually_formula d n k).and (eventually_formula d n' k)).and (eventually_gt_atTop (j + R))).exists
  obtain ⟨A, A0, both⟩ := exists_parallel d k L C Λ
  filter_upwards [both, large r⁻¹, large (Products.Rough.SmallEquations.slack d)⁻¹, large L, large (2 * (L * A) + C * (B * (2 * (conversionConstantCost d * A) + 1)))]
    with N both l₁ l₂ l₃ l₄ P ι _ X Y 𝒰 H 𝕋 big g b W V η m Γ am s t σ τ x y M bent wall hx hy norm more fs ft eq
  have pos := bent.pos
  obtain ⟨ω, E, Z, has⟩ := both bent wall
  obtain ⟨⟨σ', fs, es⟩, τ', ft, et⟩ := And.intro (final_add fs) (final_add ft)
  have u := formula (γ := fun i => g i + b i) fs (mul_pos A0 pos)
    (more.mono fun i l => forall_eq.2 ⟨(l.2 _ rfl).1, _, rfl, (l.2.dom rfl).of_le (norm.ample i).nef (inv_anti₀ (Nat.cast_pos.2 L0.pos) l₃)⟩)
    ((has.and more).mono fun i l => ⟨fun _ _ o => l.1.1 _ _ ((add_le_add le_rfl l.2.1).trans o), (l.1.2 C le_rfl _ (by rw [div_self (Nat.cast_pos.2 C0).ne', one_smul])).2⟩)
  have v := formula' (γ := g) ft (mul_pos A0 pos) (norm.le (inv_pos.2 (Nat.cast_pos.2 L0.pos)) (by rwa [inv_inv])) (has.mono fun i l => ⟨l.1, (l.2 0 C0.le _ (by simp)).2⟩)
  obtain ⟨ε, mem, le, -, test⟩ := exists_test norm.deep zero_le_one pos ω 0
  obtain ⟨i, ⟨kills, near⟩, u, v, test, s₁, s₂⟩ := (has.and (u.and (v.and (test.and ((norm.le r0 l₁).and (norm.le sl l₂)))))).exists
  clear both formula formula'
  have cg : Cvx (g i).1 := (am i).nef
  have window {γ : Deg (H i)} (x : Cvx γ.1) (y : Cvx (g i + Λ • g i - γ).1) : Products.Rough.Window X j T (g i) (g i) (γ + R • g i) :=
    ⟨(big i).out, norm.ample i, one, convex_of (convex_smul cg (sub_nonneg.2 one)) (by module), convex_add x (convex_nsmul cg (R - j)) (by rw [sub_nsmul _ (by omega)]; module),
      convex_of y (by rw [hT]; module)⟩
  have move := (laws (Z := Z i) (δ := conversionConstantCost d * (A * η)) (window cg (convex_of (convex_nsmul cg Λ) (by module))) s₂ (near 0 C0.le _ rfl).2.slim fun _ m => m ▸ kills).1
    (window (wall i).1 (convex_of (wall i).2 (by module))) (turn (g := -((d + 4) • g i) + g i) (big i).out s₁ (by simp) (norm.ample i) cg (convex_of (convex_smul cg (sub_nonneg.2 one)) (by module))
      (((dom_nsmul (norm.ample i).nef (d + 3)).2.of_le (norm.ample i).nef (hT ▸ Nat.cast_le.2 (by omega))).congr rfl (by module)) test) fun n l => by
    rintro 𝔸 _ deg _ ⟨z, o, rfl⟩; rw [abs_le] at o
    exact (near n l _ rfl).1 𝔸 deg _ ⟨(R + z).toNat, ⟨by omega, by omega⟩, by beta_reduce; rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]; module⟩
  rw [es, et, show (fun i => ((M i).twist (b i)).twist ((d + 4) • g i)) = fun i => ((M i).twist ((d + 3) • g i)).twist (g i + b i) from
      funext fun _ => (twist_eq _ rfl).trans (twist_eq _ (by module)).symm,
    ← show (fun i => ((M i).twist ((d + 3) • g i)).twist (g i)) = fun i => (M i).twist ((d + 4) • g i) from funext fun _ => twist_eq _ (by module)]
  simp only [hR] at u v
  exact (gather_twist hx hy (eq i) u v move).trans (by grw [← l₄, mul_assoc B ε, le, mem.2]; linarith only)

end FormsAsCovers.Summit.Prime.Rays
