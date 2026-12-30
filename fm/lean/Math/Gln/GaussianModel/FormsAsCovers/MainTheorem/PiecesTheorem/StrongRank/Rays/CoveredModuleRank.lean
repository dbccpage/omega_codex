import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.ConversionSeveralLines

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set Robustness Robustness.Values
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)
open Summit.Model.Over (Kills)
open Summit.Near (EvenSiteBaseChange)
open Transport.Frame (rowModuleFunctor)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}
  {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}

variable (N K η 𝒰) in
structure IsFork (g h W : ∀ i, Deg (H i)) (m : ℝ) (Γ : ∀ i, Bed (H i) (𝕋 i)) (M : Ground H 𝕋) : Prop where
  pos : 0 < η
  uniform : IsUniform 𝒰 g N Γ
  le : ∀ᶠ i in 𝒰, IsConvex (g i - h i).1 ∧ ∃ δ > (0 : ℝ), δ • (H i).1 ≤ (g i).1
  covers : ∀ᶠ i in 𝒰, Covers (Γ i) {(W i).1} (g i) N η (M i)
  regularRays : ∀ᶠ i in 𝒰, IsRegularRay N η ((rowModuleFunctor _ _).obj (M i)) (g i) 0 (W i) ∧ IsRegularRay N η ((rowModuleFunctor _ _).obj (M i)) (h i) (K • g i - (d + 1) • h i) (W i)
  len : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M i).obj (n • g i)) ≤ m ∧ len ((M i).obj (n • h i + K • g i)) ≤ m

theorem IsRegularRay.isRegularRay_shift {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {M h b c W} (r : IsRegularRay (H := H) (𝕋 := 𝕋) N η M h b W) {j} (l : K + j ≤ N) (e : j • h + b = c) : IsRegularRay K η M h c W :=
  ⟨r.ample, r.flaw.imp fun _ => .imp_right fun k n ⟨_, _⟩ => by rw [← e, ← add_assoc, ← add_smul]; exact k _ ⟨by omega, by omega⟩,
    fun n ⟨_, _⟩ _ _ k => r.kill (n + j) ⟨by omega, by omega⟩ _ _ (by rw [← k, ← e]; module)⟩

theorem ex_gen {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] (f : M' ⟶ M) (a) :
    ex ⊤ ((Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := a) ⊤)).1 a) ≤ ex ⊤ (f.app a).hom.range := ex_mono le_rfl <| by
  rintro _ ⟨v, rfl⟩; exact ⟨v, Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (sub_self a ▸ SetLike.one_mem_graded _) ⟨v, trivial, by simp⟩), rfl⟩

theorem gather {H : (convex P).Convex} (t : Test H) {c x y δ ε : ℝ} {e p q : Deg H → ℝ} {a b k k' u v w o : Deg H} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hx : |x - (t ∘ₗ shift a) (shift k (e - p))| ≤ δ)
    (hy : |y - ((c • t ∘ₗ shift u) ∘ₗ shift b) (shift k' (e - q))| ≤ δ) {r} (move : |(t ∘ₗ shift v) r - (t ∘ₗ shift v) q| ≤ ε) (narrow : |(t ∘ₗ shift w) (shift o (p - r))| ≤ ε)
    (e₁ : a + k = v) (e₂ : u + (b + k') = v) (e₃ : w + o = v) : |c * x - y| ≤ 2 * δ + 2 * ε := by
  have twice (a b : Deg H) (p : Deg H → ℝ) : shift a (shift b p) = shift (a + b) p := funext fun _ => congrArg p (add_assoc ..)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, twice, e₁, e₂, e₃] at hx hy move narrow
  simp only [map_sub, abs_le] at hx hy move narrow
  have : |c * (x - (t (shift v e) - t (shift v q)))| ≤ δ + 2 * ε := by grw [abs_mul, abs_of_nonneg c0, c1, one_mul, abs_le]; constructor <;> linarith
  rw [abs_le] at this ⊢; constructor <;> linarith

variable [∀ i, Fact (X.IsBig (H i))] [NeZero d]

theorem final_add {n k j} {g : ∀ i, Deg (H i)} {am D t σ} (f : IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n (k + j) am D t σ) :
    ∃ τ, IsFinal (𝕋 := 𝕋) 𝒰 n k am D (fun i => t i ∘ₗ shift (-(j • g i))) τ ∧ ∀ M, σ M = τ fun i => (M i).twist (j • g i) := by
  obtain ⟨ρ, rank, rows, rfl⟩ := f
  refine ⟨_, ⟨ρ, rank, fun q l p => (rows q l p).mono fun i l => ?_, rfl⟩, fun M => congrArg _ (funext fun i => (twist_eq _ (add_smul ..).symm).symm)⟩
  have e : (t i ∘ₗ shift (-(j • g i))) ∘ₗ shift (-(k • g i)) = t i ∘ₗ shift (-((k + j) • g i)) :=
    LinearMap.ext fun q => congrArg (t i) (funext fun a => congrArg q (show a + -(j • g i) + -(k • g i) = a + -((k + j) • g i) by module))
  beta_reduce; rwa [e]

set_option maxHeartbeats 1600000 in
theorem exists_both (d k L j : ℕ) [NeZero d] : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex}
    {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] {g h W η m Γ} {M : Ground H 𝕋}, IsFork N (d + 3 + j) η 𝒰 g h W m Γ M →
    ∃ (ω : ℝ) (E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)) (Z : ∀ i, Products.GradedSubmodules (E i).M), ∀ᶠ i in 𝒰, Kills (E i).M (W i) ∧
      Products.Rough.IsNear (Products.GradedSubmodules.mod (Z i)) (g i) ((· • g i + 0) '' Icc 1 L) (conversionConstantCost d * (C * η)) ∧
        ∀ p ∈ [g i, h i], ∀ o ≤ (1 : ℕ), Lined (C * η) p (j • g i - o • p) k L m ((M i).twist ((d + 3) • g i)) (Z i) ω := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, j + (k + (d + 2)) + L + margin d + 2 = R := ⟨_, rfl⟩
  obtain ⟨C, -, tame⟩ := Products.Rough.exists_tame d le_rfl
  refine ⟨2 * ((d + 2) ^ R * (d + 2) ^ R), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * R + (d + 3))] with N large P ι _ X Y 𝒰 H 𝕋 big g h W η m Γ M ⟨pos, ⟨B, uniform⟩, le, covers, regularRays, size⟩
  obtain ⟨ω, ω0, main⟩ := exists_conversion_keeping_equation d R B (η := (d + 2) ^ R * ((d + 2) ^ R * η)) (by positivity)
  obtain ⟨θ, ⟨x, main⟩, uniform⟩ := (main.and (uniform ω ω0)).exists
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (uniform.and (le.and (covers.and (regularRays.and size)))).exists_mem
  choose hall le covers regularRays size using each
  choose M' _ f of onto using (covers · · |>.onto)
  have top : (d + 2 : ℝ) ≤ N := by norm_cast; omega
  have _ i : Nonempty ((𝕋 i).base.flat.Sheaf (H i)) := ⟨Free.sheaf _ one_pos _⟩
  choose! E Z kills slim link using fun i u => have am := (regularRays i u).1.ample; main (W := W i) (f i u) (of i u)
    ⟨am, ample_nsmul am d.succ_pos, (le i u).2, ((covers i u).small _ rfl).1, one_smul ℝ (g i) ▸ ((covers i u).small.dom rfl).of_le am.nef N.cast_inv_le_one,
      fun x m => by convert hall i u (x + (d + 1)) ⟨by linarith [m.1], by linarith [m.2]⟩ using 3 <;> (rw [Nat.succ_eq_add_one]; module)⟩ L
    (insert (0, g i) (Finset.image₂ (fun p (n : ℕ) => (j • g i + n • p, p)) [g i, h i].toFinset (.Iic R)))
  refine ⟨max x (C * x), E, Z, good.mono fun i u => ?_⟩
  obtain ⟨long, short⟩ := regularRays i u
  have am := long.ample; have zero : IsConvex (g i - g i).1 := convex_of (convex_nsmul am.nef 0) (by module)
  have first : ex ⊤ ((Products.GradedSubmodules.map (f i u) (Products.GradedSubmodules.gen (a := (d + 1) • g i) ⊤)).1 ((d + 1) • g i)) ≤ η := (ex_gen ..).trans
    (ENNReal.toReal_le_of_le_ofReal pos.le (onto i u (d + 1) ⟨by omega, by omega⟩))
  have ray := long.isRegularRay_shift (K := R + (d + 2)) (j := 0) (c := 0) (by omega) (by module)
  simp only [mul_assoc]
  refine ⟨kills i u, (link i u (Finset.mem_insert_self ..) (ray.track (j := 0) (i := 0) (long.isRegularRay_shift (j := 2) (by omega) (by module)) zero first (by omega) le_rfl (by module)) _ rfl).isNear am
    (convex_of zero (by module)), fun p mem o few => ?_⟩
  have corner := (size i u (d + 3 + j) ⟨by omega, by omega⟩).1
  obtain ⟨isRegularRay_of_isWide, less, size⟩ : IsRegularRay (R + (d + 2)) η ((rowModuleFunctor _ _).obj (M i)) p ((d + 3 + j) • g i - (d + 1) • p) (W i) ∧ IsConvex (g i - p).1 ∧
      ∀ n ∈ Icc 1 R, len ((M i).obj (n • p + (d + 3 + j) • g i)) ≤ m := by
    obtain rfl | rfl := List.mem_pair.1 mem
    exacts [⟨long.isRegularRay_shift (j := j + 2) (by omega) (by module), zero, fun n ⟨_, _⟩ => add_smul n _ (g i) ▸ (size i u _ ⟨by omega, by omega⟩).1⟩,
      ⟨short.isRegularRay_shift (j := 0) (by omega) (by module), (le i u).1, fun n ⟨_, _⟩ => (size i u _ ⟨by omega, by omega⟩).2⟩]
  have cp : IsConvex p.1 := isRegularRay_of_isWide.ample.nef
  have below {a b c} (l : a + b ≤ R) (e : a • g i + b • p = c) : IsConvex (R • g i - c).1 := convex_add (convex_nsmul am.nef (R - (a + b))) (convex_nsmul less b) (by rw [← e, sub_nsmul _ l]; module)
  have small := below (a := 0) (b := 1) (c := p) (by omega) (by module)
  have key {n c} (l : n ≤ k + (d + 2)) (e : c = j • g i + n • p) :
      Converts p L (2 * ((d + 2) ^ R * ((d + 2) ^ R * η))) (((rowModuleFunctor _ _).obj ((M i).twist ((d + 3) • g i))).twist c) (Products.Rough.twist (Z i) c) := by
    rw [gradedPoints_obj_twist, twist_eq _ rfl]; subst e
    exact link i u (Finset.mem_insert_of_mem (Finset.mem_image₂.2 ⟨p, List.mem_toFinset.2 mem, n, Finset.mem_Iic.2 (by omega), rfl⟩)) (ray.track isRegularRay_of_isWide less first (by omega) le_rfl rfl) _
      (by rw [Nat.succ_eq_add_one]; module)
  exact ⟨isRegularRay_of_isWide.ample, convex_add (convex_nsmul am.nef j) (convex_nsmul cp (1 - o)) (by rw [sub_nsmul _ few]; module),
    (slim i u _ cp small).mono (le_max_left ..), fun c q e => (tame q (slim i u _ (convex_nsmul am.nef R) (convex_of zero (by module)))
    (ample_nsmul am (by omega)) cp (by rwa [one_smul]) (by rw [one_smul]; exact below (a := j) (b := k + (d + 2) - o) (by omega) (by rw [e, sub_nsmul _ (by omega)]; module))).mono (le_max_right ..),
    key (n := 1 - o) (by omega) (by rw [sub_nsmul _ few]; module), fun _ e => key (n := k + (d + 2) - o) (by omega) (by rw [e, sub_nsmul _ (by omega)]; module), fun n ⟨_, _⟩ a e => by
      rw [← e]; obtain rfl | _ := eq_or_ne n o
      exacts [(congrArg (len <| (M i).obj ·) (by module)).trans_le corner, (congrArg (len <| (M i).obj ·) (by rw [sub_nsmul _ (by omega)]; module)).trans_le (size (n - o) ⟨by omega, by omega⟩)]⟩

set_option maxHeartbeats 1600000 in
theorem exists_line (d : ℕ) [NeZero d] : ∃ k K, (d < K ∧ (exists_laws d).choose + (d + 4) ≤ k) ∧ ∀ n n', ∀ o ≤ 1, ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex}
    {𝕋 : ι → EvenSiteBaseChange Y} [∀ i, Fact (X.IsBig (H i))] {g h W η m Γ ah ag t σ τ c} {M : Ground H 𝕋}, IsFork N (K + o) η 𝒰 g h W m Γ M → c ∈ Icc (0 : ℝ) 1 →
    Normed X 𝒰 N W t h 1 → Normed X 𝒰 N W t g 1 → IsFinal (𝕋 := 𝕋) (g := h) 𝒰 n k ah (fun i => {(W i).1}) t σ →
    IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n' k ag (fun i => {(W i).1}) (fun i => c • t i ∘ₗ shift ((K + o) • (g i - h i))) τ → |c * σ (fun i => (M i).twist ((K + o) • (g i - h i))) - τ M| ≤ N * η := by
  obtain ⟨k, least, laws⟩ : ∃ k, (exists_laws d).choose = k ∧ ∀ K, ∃ C > 0, HasLaws d k K C := ⟨_, rfl, (exists_laws d).choose_spec⟩
  obtain ⟨R, hR⟩ : ∃ R, k + (2 * d + 4) = R := ⟨_, rfl⟩
  obtain ⟨j, _, B, B1, spread⟩ := Products.Rough.exists_window d (R + k)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (j + (d + 3 + j) + R : ℕ) := ⟨_, rfl⟩
  have one : 1 ≤ T := hT ▸ Nat.one_le_cast.2 (by omega)
  obtain ⟨C, C0, laws⟩ := laws T
  obtain ⟨s, s0, turn⟩ := Products.Rough.exists_shift d
  obtain ⟨b, b0, turn⟩ := turn _ one
  have T0 : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x; have sl := Products.Rough.SmallEquations.slack_pos d
  refine ⟨k + (d + 3 + j), d + 3 + j, by omega, fun n n' o few => ?_⟩
  obtain ⟨L, ⟨formula, formula'⟩, L0⟩ := (((eventually_formula d n k).and (eventually_formula d n' k)).and (eventually_gt_atTop (2 * j + R))).exists
  obtain ⟨A, A0, both⟩ := exists_both d k L (j + o)
  filter_upwards [both, large s⁻¹, large (Products.Rough.SmallEquations.slack d)⁻¹, large L, large (2 * (L * A) + 2 * (C * (b * (2 * (B * (conversionConstantCost d * A)) + 1))))]
    with N both l₁ l₂ l₃ l₄ P ι _ X Y 𝒰 H 𝕋 big g h W η m Γ ah ag t σ τ c M fork ⟨c0, c1⟩ nh ng fh fg
  have pos := fork.pos
  obtain ⟨ω, E, Z, has⟩ := both (add_assoc (d + 3) j o ▸ fork)
  obtain ⟨⟨σ', fh, eh⟩, τ', fg, eg⟩ := And.intro (final_add fh) (final_add fg)
  have x := formula (γ := fun i => (j + o) • g i - o • h i) fh (mul_pos A0 pos) (nh.le (inv_pos.2 (Nat.cast_pos.2 L0.pos)) (by rwa [inv_inv])) (has.mono fun i l => ⟨l.1, l.2.2 (h i) (by simp) o few⟩)
  have y := formula' (γ := (j • g ·)) fg (mul_pos A0 pos) (ng.le (inv_pos.2 (Nat.cast_pos.2 L0.pos)) (by rwa [inv_inv])) (has.mono fun i l => 
    ⟨l.1, by simpa only [add_smul j o, add_sub_cancel_right] using l.2.2 (g i) (by simp) o few⟩)
  obtain ⟨ε, mem, le, -, test⟩ := exists_test nh.deep zero_le_one pos ω 0
  obtain ⟨ε', mem', le', -, test'⟩ := exists_test ng.deep zero_le_one pos ω 0
  obtain ⟨i, ⟨kills, near, lined⟩, x, y, test, test', s₁, s₂, s₃, s₄, less, -⟩ :=
    (has.and (x.and (y.and (test.and (test'.and ((nh.le s0 l₁).and ((nh.le sl l₂).and ((ng.le s0 l₁).and ((ng.le sl l₂).and fork.le))))))))).exists
  clear both formula formula' least
  have arith {ε} (i : ε ∈ Icc (0 : ℝ) 1) (l : ε * ω ≤ η) : C * (b * (1 + ε) * (B * (conversionConstantCost d * (A * η))) + b * ε * ω) ≤ C * (b * (2 * (B * (conversionConstantCost d * A)) + 1)) * η := by
    grw [mul_assoc b ε, l, i.2]; linarith only
  have ch : IsConvex (h i).1 := (ah i).nef; have cg : IsConvex (g i).1 := (ag i).nef
  have cone (x y : ℝ) {a : Deg (H i)} (e : a = x • h i + y • (g i - h i)) (p : 0 ≤ x) (q : 0 ≤ y) : IsConvex a.1 := convex_add (convex_smul ch p) (convex_smul less q) (by rw [e])
  have flat (x : ℝ) (m : x ∈ Icc 0 1) {a} (e : a = j • g i + R • g i - (x * R) • (g i - h i)) :
      Products.Rough.IsNear (Products.GradedSubmodules.mod (Z i)) (g i) (Products.Rough.ray (g i) a k) (B * (conversionConstantCost d * (A * η))) := by
    rintro 𝔸 _ deg _ ⟨n, l, rfl⟩
    obtain ⟨l, l'⟩ : -k ≤ (n : ℝ) ∧ (n : ℝ) ≤ k := mod_cast abs_le.1 l
    have u := mul_le_of_le_one_left R.cast_nonneg m.2; have v := mul_nonneg m.1 R.cast_nonneg
    refine (spread (ag i).axes (c := j • g i + R • g i) (Products.Rough.isSheaf_of (E i)) (ag i) (convex_of (convex_nsmul cg R) (add_sub_cancel_left ..)) ?_ (a := a + n • g i)
      (show Dom _ (_ • g i) _ from ⟨cone (a := ((R + k : ℕ) : ℝ) • g i + (a + n • g i - (j • g i + R • g i))) (R + k + n) (R + k + n - x * R) (by rw [e]; module) (by linarith only [l, u, v]) (by linarith only [l, u]),
        cone (a := ((R + k : ℕ) : ℝ) • g i - (a + n • g i - (j • g i + R • g i))) (R + k - n) (R + k - n + x * R) (by rw [e]; module) (by linarith only [l', u, v]) (by linarith only [l', u, v])⟩)).1 cg
      (convex_of (convex_nsmul cg (R + k - 1)) (show (R + k) • g i - _ = _ by rw [sub_nsmul _ (by omega)]; module)) 𝔸 deg _ rfl
    rintro _ ⟨n, l, rfl⟩; rw [abs_le] at l
    exact Products.Rough.isNear_iff.1 near (ag i).axes rfl _ ⟨(j + R + n).toNat, ⟨by omega, by omega⟩,
      show _ • g i + 0 = _ + n • g i by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]; module⟩
  have window {p : Deg (H i)} (x : IsConvex p.1) (y : IsConvex (g i - p).1) : Products.Rough.Window X k T (g i) (g i) (j • g i + R • p) :=
    ⟨(big i).out, ng.ample i, one, convex_of (convex_smul cg (sub_nonneg.2 one)) (by module), convex_add (convex_nsmul cg (j - k)) (convex_nsmul x R) (by rw [sub_nsmul _ (by omega)]; module),
      convex_add (convex_nsmul cg (d + 3 + j)) (convex_nsmul y R) (by rw [hT]; module)⟩
  have slim := (lined (g i) (by simp) o few).slim
  obtain ⟨z, unit, ez⟩ : ∃ z ∈ Icc (0 : ℝ) 1, (o : ℝ) = R - z * R := have l : (o : ℝ) ≤ R := Nat.cast_le.2 (by omega)
    ⟨(R - o) / R, ⟨div_nonneg (sub_nonneg.2 l) R.cast_nonneg, div_le_one_of_le₀ (by simp) R.cast_nonneg⟩, by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), sub_sub_cancel]⟩
  have last : Products.Rough.Window X k T (g i) (g i) ((j + o) • g i - o • h i + R • h i) := (congrArg _ (by match_scalars <;> linarith only [ez])).mp
    (window (p := g i - z • (g i - h i)) (cone 1 (1 - z) (by module) zero_le_one (sub_nonneg.2 unit.2)) (cone 0 z (by module) le_rfl unit.1))
  have move := ((laws (Z := Z i) (window cg (cone 0 0 (by module) le_rfl le_rfl)) s₄ slim fun _ m => m ▸ kills).1 last
    (turn (big i).out s₃ (by simp) (ng.ample i) cg (convex_of (convex_smul cg (sub_nonneg.2 one)) (by module))
      (show Dom _ _ ((j + o) • g i - (d + 3 + j + o) • h i) from ⟨cone (a := T • g i + ((j + o) • g i - (d + 3 + j + o) • h i)) (2 * j + R) (T + j + o) (by rw [hT]; module) (by positivity) (by positivity),
        cone (a := T • g i - ((j + o) • g i - (d + 3 + j + o) • h i)) (2 * (d + 3 + j) + R) (d + 3 + j + R - o) (by rw [hT]; module) (by positivity) (sub_nonneg.2 (by norm_cast; omega))⟩) test')
    fun n l => flat (n / C * z) ⟨mul_nonneg (by positivity) unit.1, (mul_le_of_le_one_left unit.1 (div_le_one_of_le₀ (Nat.cast_le.2 l) C.cast_nonneg)).trans unit.2⟩
      (by match_scalars <;> rw [ez] <;> ring)).trans (arith mem' le')
  have narrow := ((laws (Z := Z i) last s₄ slim fun _ m => m ▸ kills).2.2 (nh.ample i) s₂ less
    (turn (big i).out s₁ (by simp) (nh.ample i) ch (convex_of (convex_smul ch (sub_nonneg.2 one)) (by module))
      ((dom_nsmul (nh.ample i).nef (d + 3 + j + R)).2.of_le (nh.ample i).nef (hT ▸ Nat.cast_le.2 (by omega))) test) (flat z unit (by match_scalars <;> linarith only [ez]))).trans (arith mem le)
  rw [eh, eg, show (fun i => ((M i).twist ((d + 3 + j + o) • (g i - h i))).twist ((d + 3 + j) • h i)) = fun i => ((M i).twist ((d + 3) • g i)).twist ((j + o) • g i - o • h i) from
      funext fun _ => (twist_eq _ rfl).trans (twist_eq _ (by module)).symm,
    ← show (fun i => ((M i).twist ((d + 3) • g i)).twist (j • g i)) = fun i => (M i).twist ((d + 3 + j) • g i) from funext fun _ => twist_eq _ (by module)]
  simp only [hR] at x y
  exact (gather (t i) c0 c1 x y move narrow (by module) (by module) (by module)).trans (by grw [← l₄]; linarith only)

end FormsAsCovers.Summit.Prime.Rays
