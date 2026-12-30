import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AnnihilatedSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Summit.Model.Over (Kills)
open Ranks (IsRank)

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {c g γ : Deg H} {k L : ℕ} {m : ℝ} {M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (M N η m γ g) in
structure IsLine : Prop where
  ample : IsAmple (Y.all.rich H) g
  start : IsConvex (γ + g).1
  rows : ∀ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ ample.axes M (n • g + γ) ≤ η ∧ len (M.obj (n • g + γ)) ≤ m

variable [Fact (X.IsBig H)] {E : 𝕋.base.flat.Sheaf H} {Z : Products.GradedSubmodules E.M}

variable (M Z k L η m γ g) in
structure Lined (ω : ℝ) : Prop where
  ample : IsAmple (𝕋.base.flat.all.rich H) g
  start : IsConvex (γ + g).1
  slim : IsSlim E.M g 1 ω
  tame : ∀ c p, c = γ + (k + (d + 2)) • g → Products.Rough.IsTame g 1 ω (E.twist c p).cx
  early : Converts g L η (((rowModuleFunctor _ _).obj M).twist (γ + g)) (Products.Rough.twist Z (γ + g))
  late : ∀ c, c = γ + (k + (d + 2)) • g → Converts g L η (((rowModuleFunctor _ _).obj M).twist c) (Products.Rough.twist Z c)
  len : ∀ n ∈ Icc 1 (k + (d + 2) + L), ∀ a, n • g + γ = a → len (M.obj a) ≤ m

theorem Linked.mono {M} {F : 𝕋.base.flat.Mod H} {S : Products.GradedSubmodules F} {ε} : Linked g N η M S → η ≤ ε → Linked g N ε M S
  | ⟨A, Z, R, t⟩, l => ⟨A, Z, R, fun n m => have t := t n m
    ⟨t.old.trans (add_le_add le_rfl l), t.new.trans l, t.top, t.bot, t.single, t.onto.trans l, t.quot,
      fun _ _ k i => (t.sub k i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl l) (by positivity))⟩⟩

theorem Converts.isNear {M} (l : Converts g L η M (Products.Rough.twist Z c)) (am : IsAmple (𝕋.base.flat.all.rich H) g) (p : IsConvex c.1) :
    Products.Rough.IsNear (Products.GradedSubmodules.mod Z) g ((· • g + c) '' Icc 1 L) (conversionConstantCost d * η) := by
  refine ((Products.Rough.isSheaf_of E).isNear_quot am (forall_mem_image.2 fun n _ => convex_add (convex_nsmul am.nef n) p rfl)).1 fun 𝔸 _ e => forall_mem_image.2 fun n m => ?_
  subst e
  have := hasLengths_quot (M := E.M) (S := Z)
  rw [Products.Rough.fault_eq]
  exact (Products.Rough.submoduleKoszulLength_twist (M := Products.GradedSubmodules.quot Z) (Z := ⊤)).ge.trans (l.flaw 𝔸 rfl n m)

theorem Converts.ex_le (l : Converts g L η (((rowModuleFunctor _ _).obj M).twist c) (Products.Rough.twist Z c)) {n} (i : n ∈ Icc 1 L) : ex ⊤ (Z.1 (n • g + c)) ≤ len (M.obj (n • g + c)) + 2 * η :=
  let ⟨_, _, _, t⟩ := l.linked L le_rfl
  have := (t n i).abs_le (F := E.M.twist c) fun a => hasLengths_flat E (a + c)
  Products.Rough.length_top_rowModule M (n • g + c) ▸ sub_le_iff_le_add'.1 (le_of_abs_le this)

theorem Lined.ray [NeZero d] {ω} (l : Lined η g γ k L m M Z ω) (long : 2 * k + (2 * d + 4) ≤ L) : letI Γ := Products.Rough.ray g (γ + (k + (2 * d + 4)) • g) k
    Products.Rough.IsNear (Products.GradedSubmodules.mod Z) g Γ (conversionConstantCost d * η) ∧ ∀ a ∈ Γ, ex ⊤ (Z.1 a) ≤ m + 2 * η := by
  have sub : Products.Rough.ray g (γ + (k + (2 * d + 4)) • g) k ⊆ (· • g + (γ + g)) '' Icc 1 L := by
    rintro _ ⟨j, le, rfl⟩
    rw [abs_le] at le
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n - (k + (2 * d + 3)) := ⟨(j + (k + (2 * d + 3))).toNat, by omega⟩
    exact ⟨n, ⟨by omega, by omega⟩, by dsimp only; module⟩
  refine ⟨(l.early.isNear l.ample l.start).mono sub, fun a mem => ?_⟩
  obtain ⟨n, i, rfl⟩ := sub mem
  exact (l.early.ex_le i).trans (add_le_add_left (l.len (n + 1) ⟨by omega, by have := i.2; omega⟩ _ (by module)) _)

omit [Fact (X.IsBig H)] in
theorem twists_eq : (((rowModuleFunctor _ _).obj ((M.twist γ).twist (k • g))).twist ((d + 1) • g)).twist (1 • g) = ((rowModuleFunctor _ _).obj M).twist (γ + (k + (d + 2)) • g) := by
  rw [twist_eq M rfl, gradedPoints_obj_twist, twist_eq ((rowModuleFunctor _ _).obj M) rfl]; exact twist_eq _ (by module)

theorem Converts.kill_quot {M} {S : Products.GradedSubmodules E.M} (l : Converts g L η M S) (am : IsAmple (Y.all.rich H) g) {W : Deg H} (p : 0 ≤ W.1) (dom : Dom (Y.all.rich H) g W)
    (z : ∀ a b, M.act a b (Y.all.of W 1) = 0) {n a b} (i : n ∈ Icc 2 L) (x : n • g = a) (y : a + W = b) : (Products.GradedSubmodules.quot S).act a b (𝕋.base.flat.all.of W 1) = 0 := by
  subst x y
  have := l.kills (b := n • g + W) (by convert (Weak.ample H).add (v := g + W) (ample_nsmul am (Nat.sub_pos_of_lt i.1)) dom.1 using 1; rw [sub_nsmul _ (one_le_two.trans i.1)]; module)
    n ⟨one_le_two.trans i.1, i.2⟩ (le_add_of_nonneg_right p)
  rw [add_sub_cancel_left] at this
  exact ModuleCat.hom_ext (LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).2 (this (z ..) x)))

@[irreducible] def spanChi [NeZero d] (am : IsAmple (Y.all.rich H) g) (E : Y.Sheaf H) (Z : Products.GradedSubmodules E.M) := (Products.Rough.span am E Z).T.A.obj.chi

omit [Fact (X.IsBig H)] in
theorem hilbert_sheaf [NeZero d] (am : IsAmple (Y.all.rich H) g) (E : Y.Sheaf H) (p : IsConvex (c - g).1) {Z : Products.GradedSubmodules E.M} :
    hilbert g c Z = shift (g - c) (spanChi am (E.twist _ p) (Products.Rough.twist Z _)) := by unfold spanChi; exact Products.Rough.hilbert_eq am (Products.Rough.isSheaf_of E) p Z

omit [Fact (X.IsBig H)] in
theorem sheaf_congr {α : Type} (f : ∀ E : Y.Sheaf H, Products.GradedSubmodules E.M → α) {E₁ E₂ : Y.Sheaf H} {Z₁ Z₂} (e : (⟨E₁.M, Z₁⟩ : Σ M : Y.Mod H, Products.GradedSubmodules M) = ⟨E₂.M, Z₂⟩) : f E₁ Z₁ = f E₂ Z₂ := by
  cases E₁; cases E₂; cases e; rfl

omit [Fact (X.IsBig H)] in
theorem shift_hilbert [NeZero d] {E : Y.Sheaf H} {Z : Products.GradedSubmodules E.M} {a b u : Deg H} (am : IsAmple (Y.all.rich H) g) (p : IsConvex c.1) (q : IsConvex (a - g).1) (x : a + c = b)
    (y : u + -a + c = γ) : shift u (shift (-a) ((E.twist c p).cx.obj.chi - hilbert (M := (E.twist c p).M) g a (Products.Rough.twist Z c))) = shift γ (E.cx.obj.chi - hilbert g b Z) := by
  subst x y
  have r : IsConvex (a + c - g).1 := convex_add q p (by abel)
  rw [hilbert_sheaf am (E.twist c p) q, hilbert_sheaf am E r, sheaf_congr (spanChi am) (E₁ := (E.twist c p).twist _ q) (E₂ := E.twist _ r) (twist_congr (fun M S => (⟨M, S⟩ : Σ M : Y.Mod H, Products.GradedSubmodules M)) Z (sub_add_eq_add_sub a g c))]
  ext v
  have k x : (E.twist c p).cx.obj.chi x = E.cx.obj.chi (x + c) := ((chi_additive _ _ x).iso (Products.Rough.complexTwistIso E p)).symm.trans (Transport.Frame.chi_shift ..)
  simp only [Products.Rough.shift_apply, Pi.sub_apply, k]
  rw [show v + u + -a + c = v + (u + -a + c) by abel, show v + u + -a + (g - a) = v + (u + -a + c) + (g - (a + c)) by abel]

omit [Fact (X.IsBig H)] in
theorem IsClose.size_le {F : Y.Mod H} [HasLengths F] {Q} (l : IsClose g (d + 1) η F Q) (nef : g ∈ (Y.all.rich H).nef) (bdd : ∀ j ≤ d + 1, dm (⊤ : Submodule Y.Cᵐᵒᵖ (F.obj (j • g))) ≤ m) :
    size g Q ≤ cost d (1 : ℕ) * ((d + 1) * (m + 3 * η)) := by
  refine le_of_eq_of_le (by simp only [size_eq_sum, Tests.Mods.row_tw, one_smul, neg_add_cancel_right])
    ((size_tw nef (dom_nsmul nef 1).2 ((tw _ _ g).obj Q)).trans (mul_le_mul_of_nonneg_left ?_ (cost_twist_constant_pos ..).le))
  rw [size_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ (m + 3 * η) fun j i => ?_).trans_eq (by simp [mul_add])
  rw [Tests.Mods.row_tw, ← succ_nsmul]
  exact (l.row_le (Finset.mem_Icc.2 ⟨j.succ_pos, Finset.mem_range.1 i⟩)).trans (add_le_add_left (bdd _ (Finset.mem_range.1 i)) _)

end

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}

variable (𝒰) in
def Under (v g : ∀ i, Deg (H i)) : Prop := ∃ k : ℕ, ∀ᶠ i in 𝒰, IsConvex (k • v i - g i).1

variable (𝒰) in
def IsRooted (v W : ∀ i, Deg (H i)) (M : Ground H 𝕋) : Prop := ∃ B, ∀ᶠ i in 𝒰, IsAmple (Y.all.rich (H i)) (v i) ∧ (∃ δ > (0 : ℝ), δ • (H i).1 ≤ (v i).1) ∧ 0 ≤ (W i).1 ∧
  Dom (Y.all.rich (H i)) (v i) (W i) ∧ Rooted (v i) B ((rowModuleFunctor _ _).obj (M i)) ∧ ∀ a b, (M i).act a b (Y.all.of (W i) 1) = 0

theorem gradedPoints_act_eq_zero {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {M : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces R)} {a b x} (z : M.act a b x = 0) :
    ((rowModuleFunctor _ _).obj M).act a b x = 0 := (Functor.congr_map (ObjectProperty.ι _ ⋙ Transport.Frame.points _) z).trans (Functor.map_zero ..)

variable [∀ i, Fact (X.IsBig (H i))] [NeZero d]

set_option maxHeartbeats 800000 in
theorem IsRooted.exists_lined {v W} {M : Ground H 𝕋} (root : IsRooted 𝒰 v W M) {J : Type} [Fintype J] {γ g : J → ∀ i, Deg (H i)} {m} (k L : ℕ) (long : k + (d + 2) + L + margin d ≤ N)
    (pos : 0 < η) (under : ∀ j, Under 𝒰 v (γ j) ∧ Under 𝒰 v (g j)) (line : ∀ᶠ i in 𝒰, ∀ j, IsLine N η (g j i) (γ j i) m (M i)) :
    ∃ (ω : ℝ) (E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)) (Z : ∀ i, Products.GradedSubmodules (E i).M), ∀ᶠ i in 𝒰, Kills (E i).M (W i) ∧ ∀ j, Lined (2 * η) (g j i) (γ j i) k L m (M i) (Z i) ω := by
  classical
  obtain ⟨B, root⟩ := root
  choose x low using (under · |>.1); choose y step using (under · |>.2)
  obtain ⟨K, top⟩ := Finite.exists_le fun j => x j + N * y j + y j
  obtain ⟨ω, main⟩ := exists_killed d (K + 1) B pos
  obtain ⟨C, -, tame⟩ := Products.Rough.exists_tame d le_rfl
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := (line.and ((eventually_all.2 low).and ((eventually_all.2 step).and root))).exists_mem
  choose line low step am eff W0 dom root kill using each
  have _ i : Nonempty ((𝕋 i).base.flat.Sheaf (H i)) := ⟨Free.sheaf _ one_pos _⟩
  choose! E Z kills slim link using fun i u => main (am i u) (eff i u) (W0 i u) (dom i u) (root i u) (fun _ _ => gradedPoints_act_eq_zero (kill i u ..)) L
    (Finset.image₂ (fun j (n : ℕ) => (γ j i + n • g j i, g j i)) .univ (.Iic N))
  refine ⟨max ω (C * ω), E, Z, good.mono fun i u => ⟨kills i u, fun j => ?_⟩⟩
  have l := line i u j; have cg : IsConvex (g j i).1 := l.ample.nef; have top := top j
  have small : IsConvex ((K + 1) • v i - g j i).1 := convex_add (convex_nsmul (am i u).nef (K + 1 - y j)) (step i u j) (by rw [sub_nsmul _ (by omega)]; module)
  have below {n a} (le : n ≤ N) (e : n • g j i + γ j i = a) : IsConvex ((K + 1) • v i - a).1 := have := Nat.mul_le_mul_right (y j) le
    convex_add (convex_nsmul (am i u).nef (K + 1 - (x j + n * y j))) (convex_add (low i u j) (convex_nsmul (step i u j) n) rfl) (by rw [← e, sub_nsmul _ (by omega)]; module)
  have key {n} (p : 1 ≤ n) (le : n ≤ k + (d + 2)) := link i u (Finset.mem_image₂.2 ⟨j, Finset.mem_univ j, n, Finset.mem_Iic.2 (by omega), rfl⟩) l.ample
    (convex_add l.start (convex_nsmul cg (n - 1)) (by rw [sub_nsmul _ p]; module)) fun a ⟨_, _⟩ => by
      rw [show a • g j i + (γ j i + n • g j i) = (a + n) • g j i + γ j i by module]
      exact ⟨Products.Rough.koszulDefect_top_rowModule.trans_le (l.rows _ ⟨by omega, by omega⟩).1, below (by omega) rfl⟩
  refine ⟨l.ample, l.start, (slim i u _ cg small).mono (le_max_left ..), fun c p e => (tame p (slim i u _ (convex_nsmul (am i u).nef (K + 1)) (by simpa using convex_nsmul cg 0))
    (ample_nsmul (am i u) K.succ_pos) cg (by rwa [one_smul]) (by rw [one_smul]; exact below (n := k + (d + 2)) (by omega) (e ▸ add_comm ..))).mono (le_max_right ..),
    ?_, by rintro _ rfl; exact key (by omega) le_rfl, fun n i a e => e ▸ (l.rows n ⟨i.1, by have := i.2; omega⟩).2⟩
  have := key le_rfl (by omega)
  rwa [one_smul] at this

variable (𝒰) in
def IsFinal (n k : ℕ) {g : ∀ i, Deg (H i)} (am : ∀ i, IsAmple ((𝕋 i).base.flat.all.rich (H i)) (g i)) (D : ι → Set (P → ℝ)) (t : ∀ i, Test (H i)) (σ : Ground H 𝕋 → ℝ) : Prop :=
  ∃ ρ rank, letI μ : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) H := ⟨am, fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩
    (μ.Reads (constants d).C₀ (constants d).o (sharp <| am ·) fun i => t i ∘ₗ shift (-(k • g i))) ∧ σ = fun M => μ.final fun i => (M i).twist (k • g i)

theorem value_shift {H : (convex P).Convex} (t : Test H) (Q : Y.Cx H) (g : Deg H) (a b : ℕ) :
    value (t ∘ₗ shift (-(b • g))) ((tw _ _ (-(a • g))).obj Q) = value t ((tw _ _ (-((a + b) • g))).obj Q) :=
  congrArg t (funext fun _ => by simp only [Products.Rough.shift_apply, Transport.Frame.chi_shift]; congr 1; module)

set_option maxHeartbeats 400000 in
theorem exists_final (d k : ℕ) [NeZero d] : ∀ᶠ n : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}
    [∀ i, Fact (X.IsBig (H i))] {g : ∀ i, Deg (H i)} (am : ∀ i, IsAmple ((𝕋 i).base.flat.all.rich (H i)) (g i)) {D : ι → Set (P → ℝ)} {t},
    (∀ᶠ i in 𝒰, AreSmall Y (D i) ((n : ℝ)⁻¹ • g i)) → Deep X 𝒰 t D g 1 → ∃ σ, IsFinal 𝒰 n k am D t σ := by
  let c := constants d
  filter_upwards [exists_meter c.one.1 c.sum c.all c.o (2 * d + 3 + k) (one_le_two.trans c.two) (Products.Rough.exists_near d (d + 2)).choose c.b c.N c.C]
    with n meter P ι _ X Y 𝒰 H 𝕋 big g am D t small deep
  obtain ⟨ρ, rank, rows⟩ := meter (Y := fun i => (𝕋 i).base.flat) (isSharp_sharp <| am ·) (fun i => c.window (isSharp_sharp (am i))) (small.mono fun i s => ⟨(big i).out, s⟩) deep
  exact ⟨_, ρ, rank, fun q l p => (rows q l p).mono fun i l => by rwa [value_shift], rfl⟩

theorem IsFinal.isRank {n k} {g : ∀ i, Deg (H i)} {am D t σ} (f : IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k am D t σ) (old : ∀ i, IsAmple (Y.all.rich (H i)) (g i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i)))
    (le : last d n + (3 * n ^ 2 + 4 * reward d n) + 1 + (d + 1) + k ≤ N) : IsRank 𝒰 (L := fun i => stage (𝕋 i) (old i) (κ i)) N σ := by
  obtain ⟨ρ, rank, -, rfl⟩ := f
  exact isRank_twist (ModuleRankFunction.isRank_final (𝕋 := 𝕋) ⟨am, fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩ old _ le_rfl) κ k le

omit [∀ i, Fact (X.IsBig (H i))] [NeZero d] in
theorem deeply_of_tame {Y : ι → X.Over} {E : ∀ i, (Y i).Cx (H i)} {g : ∀ i, Deg (H i)} {ω} (t : ∀ᶠ i in 𝒰, Products.Rough.IsTame (g i) 1 ω (E i)) : Hodge.HasDeepSizeBound (Y := Y) 𝒰 g E := fun _ p => by
  filter_upwards [((Products.Rough.tendsto_rpow (κ := 1) (by simp) ω).mono_left nhdsWithin_le_nhds).eventually_le_const p, Ioc_mem_nhdsGT one_pos] with θ l m
  exact t.mono fun _ t => (t θ m).trans l

theorem exists_convex {H : (convex P).Convex} (a : Deg H) : ∃ c : Deg H, IsConvex c.1 ∧ (IsConvex a.1 → c = a) :=
  (em (IsConvex a.1)).elim (⟨a, ·, fun _ => rfl⟩) fun n => ⟨0, (convex P).Convex.zero_mem, (absurd · n)⟩

set_option maxHeartbeats 1000000 in
theorem eventually_formula (d n k : ℕ) [NeZero d] : ∀ᶠ L : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}
    [∀ i, Fact (X.IsBig (H i))] {g γ W : ∀ i, Deg (H i)} {am t σ η m ω} {M : Ground H 𝕋} {E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)} {Z : ∀ i, Products.GradedSubmodules (E i).M},
    IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k am (fun i => {(W i).1}) t σ → 0 < η → (∀ᶠ i in 𝒰, AreSmall Y {(W i).1} ((L : ℝ)⁻¹ • g i)) →
    (∀ᶠ i in 𝒰, Kills (E i).M (W i) ∧ Lined η (g i) (γ i) k L m (M i) (Z i) ω) → ∀ᶠ i in 𝒰, letI c := γ i + (k + (2 * d + 4)) • g i
      |σ (fun i => (M i).twist (γ i)) - t i (shift (γ i) ((E i).cx.obj.chi - hilbert (g i) c (Z i)))| ≤ L * η := by
  obtain ⟨N, main, N0⟩ := ((final_hilbert d n).and (eventually_gt_atTop 0)).exists
  have one : 1 ≤ conversionConstantCost d := le_add_of_nonneg_of_le (by positivity) (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ one_le_two))
  filter_upwards [eventually_ge_atTop (N + last d n), tendsto_natCast_atTop_atTop.eventually_ge_atTop (N * conversionConstantCost d)]
    with L l₀ l₁ P ι _ X Y 𝒰 H 𝕋 _ g γ W am t σ η m ω M E Z f pos small line
  obtain ⟨ρ, rank, rows, rfl⟩ := f
  choose c cv eq using fun i => exists_convex (γ i + (k + (d + 2)) • g i)
  replace line := line.mono fun i l => And.intro l (eq i (convex_add l.2.start (convex_nsmul (am i).nef (k + (d + 1))) (by module)))
  refine ((main (𝕋 := 𝕋) ⟨am, fun i => kind _ (H i) {(W i).1}, n, ρ, rank, fun _ => rfl⟩ (E := fun i => (E i).twist _ (cv i)) (S := fun i => Products.Rough.twist (Z i) (c i)) (m := m)
    (M := fun i => ((M i).twist (γ i)).twist (k • g i)) (η := conversionConstantCost d * η) rfl (fun _ => rfl) rows (by positivity) (deeply_of_tame (line.mono fun i l => l.1.2.tame _ (cv i) l.2)) ?_).and line).mono
    fun i ⟨le, ⟨_, l⟩, e⟩ => le_of_eq_of_le (congrArg (|_ - t i ·|) (Eq.symm ?_)) (le.trans (by grw [← l₁, mul_assoc]))
  · filter_upwards [line, small] with i ⟨⟨kill, l⟩, e⟩ s
    refine ⟨Products.Rough.isSheaf_of _, thick_of_tame (l.tame _ (cv i) e) (am i), small_of_le (Y := (𝕋 i).base.flat) s (am i).nef (inv_anti₀ (Nat.cast_pos.2 N0) (Nat.cast_le.2 (by omega))),
      fun _ m => m ▸ kills_twist kill _, fun j m => Products.Rough.submoduleKoszulLength_twist.trans_le (Products.Rough.isNear_iff.1 ((l.late _ e).isNear (am i) (cv i)) (am i).axes rfl _
        ⟨j, (Finset.mem_Icc.1 m).imp_right (by omega), rfl⟩), ?_, fun j le => l.len (j + (k + (d + 2))) ⟨by omega, by omega⟩ _ (by module)⟩
    rw [twists_eq, ← e]; exact ((l.late _ e).linked _ (by omega)).mono (le_mul_of_one_le_left pos.le one)
  dsimp only
  rw [(Products.Rough.hilbert_ends (am i) _ (convex_of (convex_nsmul (am i).nef (d + 1)) (by module))).2]
  exact shift_hilbert (am i) (cv i) (convex_of (convex_nsmul (am i).nef (d + 1)) (by module)) (by rw [e]; module) (by rw [e]; module)

set_option maxHeartbeats 1600000 in
theorem eventually_edge (d n k : ℕ) [NeZero d] : ∀ᶠ L : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y}
    [∀ i, Fact (X.IsBig (H i))] {g γ : ∀ i, Deg (H i)} {D D' : ι → Set (P → ℝ)} {am t σ η m ω Δ} {M : Ground H 𝕋} {E : ∀ i, (𝕋 i).base.flat.Sheaf (H i)} {Z : ∀ i, Products.GradedSubmodules (E i).M},
    IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k am D t σ → Deep X 𝒰 t D' g Δ → Δ ∈ Icc 0 1 → 0 < η → (∀ᶠ i in 𝒰, D i ⊆ D' i ∧ AreSmall Y (D' i) ((L : ℝ)⁻¹ • g i) ∧
      (∀ W : Deg (H i), W.1 ∈ D' i → ∀ a b, (M i).act a b (Y.all.of W 1) = 0) ∧ Lined η (g i) (γ i) k L m (M i) (Z i) ω) → |σ fun i => (M i).twist (γ i)| ≤ L * (η + Δ * m) := by
  let c := constants d
  obtain ⟨a, same⟩ := Nat.exists_eq_add_of_lt (Products.Rough.exists_near d (d + 2)).choose_spec.1
  obtain ⟨N, round, N0⟩ := ((exists_rounding_isClose (d := d) (C₀ := c.C₀) (Nat.le_add_right d a) c.two c.one.2 c.b c.N (n + (d + 1))).and (eventually_gt_atTop 0)).exists
  obtain ⟨b, b0, bound⟩ := exists_bound c.one.1 c.sum c.all c.o (2 * d + 3 + k)
  have T0 : 0 ≤ conversionConstantCost d := by unfold conversionConstantCost; positivity
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x; have c0 := cost_twist_constant_pos d (1 : ℕ)
  filter_upwards [eventually_ge_atTop (N + last d n + (d + 1)), large (b * (cost d (1 : ℕ) * (d + 1))),
    large (10 * n ^ 2 + 2 * reward d n + (2 * n ^ 2 + n) * (N * conversionConstantCost d) + 2 + b * (cost d (1 : ℕ) * (d + 1)) * (2 + 3 * (N * conversionConstantCost d))), large (Transport.Frame.tiny d c.C₀)⁻¹]
    with L l₀ l₁ l₂ l₃ P ι _ X Y 𝒰 H 𝕋 big g γ D D' am t σ η m ω Δ M E Z f edge ⟨Δ0, Δ1⟩ pos all
  obtain ⟨ρ, rank, rows, rfl⟩ := f
  unfold last at l₀
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := all.exists_mem
  choose sub small kill line using each
  choose e cv eq using fun i => exists_convex (γ i + (k + (d + 2)) • g i)
  replace eq i u := eq i (convex_add (line i u).start (convex_nsmul (am i).nef (k + (d + 1))) (by module))
  have link i u := (line i u).late _ (eq i u)
  have tame i u := (tame_tw ((line i u).tame _ (cv i) (eq i u)) (am i).nef (dom_nsmul (am i).nef (d + 1)).1).iso (Products.Rough.complexTwistIso _ (convex_nsmul (am i).nef (d + 1)))
  choose! Q _ has probe below close _ using fun i u => round (isSharp_sharp (am i)) (same ▸ c.window (isSharp_sharp (am i))) (((E i).twist _ (cv i)).twist _ (convex_nsmul (am i).nef (d + 1)))
    (M := (Products.GradedSubmodules.quot (M := ((E i).twist _ (cv i)).M) (Products.Rough.twist (Z i) (e i))).twist ((d + 1) • g i)) ((GrMod.twistF _ _ _).map (Products.GradedSubmodules.proj _)) (η := conversionConstantCost d * η)
    (fun _ => Submodule.mkQ_surjective _) (thick_of_tame (tame i u) (am i))
    (small_of_le (Y := (𝕋 i).base.flat) (small i u) (am i).nef (inv_anti₀ (Nat.cast_pos.2 N0) (Nat.cast_le.2 (by omega)))) (by positivity) fun j m =>
      have mem : j + (d + 1) ∈ Icc 2 L := by rw [Finset.mem_Icc] at m; constructor <;> omega
      ⟨(Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (add_smul j (d + 1) (g i) ▸ (link i u).flaw (am i).axes rfl _ ⟨one_le_two.trans mem.1, mem.2⟩), fun y m =>
        (link i u).kill_quot (E := (E i).twist _ (cv i)) (am i) (small i u _ m).1 (one_smul ℝ (g i) ▸ ((small i u).dom m).of_le (A := Y.all.rich (H i)) (am i).nef (Nat.cast_inv_le_one L))
          (fun _ _ => gradedPoints_act_eq_zero (kill i u y m ..)) mem (add_smul ..) (add_right_comm ..)⟩
  have deeply := deeply_of_tame (Y := fun i => (𝕋 i).base.flat) (E := Q) (g := g) (ω := 2 * N * (cost d (d + 1 : ℕ) * ω)) (good.mono fun i u x m => by grw [below i u x ⟨m.1.le, m.2⟩, tame i u x m, ← mul_assoc])
  have deep : Ranks.IsDeep 𝒰 (L := fun i => own (am i) (kind _ (H i) (D i))) Q := fun ε p => (deeply ε p).mono fun _ l => (l.and good).mono fun i ⟨l, u⟩ =>
    ⟨⟨(has i u).1, fun y m => (has i u).2 y ⟨sub i u m.1, m.2⟩, fun _ => False.elim⟩, l⟩
  obtain ⟨i, u, near, le⟩ := (good.and ((ModuleRankFunction.final_near (𝕋 := 𝕋) ⟨am, fun i => kind _ (H i) (D i), n, ρ, rank, fun _ => rfl⟩ rows (E := fun i => (E i).twist _ (cv i))
    (S := fun i => Products.Rough.twist (Z i) (e i)) (m := m) (η := η) (M := fun i => ((M i).twist (γ i)).twist (k • g i)) deep pos (good.mono fun i u =>
      ⟨by rw [twists_eq, ← eq i u]; exact (link i u).linked (last d n) (by unfold last; omega), (close i u).mono le_self_add, probe i u,
        fun j (le : j ≤ n + (d + 2)) => (line i u).len (j + (k + (d + 2))) ⟨by omega, by omega⟩ _ (by dsimp only; module)⟩)).and (bound edge Δ0 deep.modulus pos))).exists
  have f := isSharp_sharp (am i)
  replace le := le (big i).out f (small_of_le (Y := (𝕋 i).base.flat) (small i u) (am i).nef (inv_le_of_inv_le₀ (Transport.Frame.tiny_spec f.one_le).1 l₃)) (.zero_id (Limits.isZero_zero _) (Q i))
    (List.forall_mem_cons.2 ⟨⟨.zero (Limits.isZero_zero _), (isClass f _).zero⟩, List.forall_mem_singleton.2 ⟨has i u, probe i u⟩⟩) fun _ _ => le_rfl
  have m0 : 0 ≤ m := (len_nonneg _).trans ((line i u).len 1 ⟨le_rfl, by omega⟩ _ rfl)
  have light : size (g i) (Q i) ≤ cost d (1 : ℕ) * ((d + 1) * (m + 2 * η + 3 * (N * (conversionConstantCost d * η)))) := ((close i u).mono le_add_self).size_le (am i).nef fun j l => by
    have := ((link i u).ex_le (n := j + (d + 1)) ⟨by omega, by omega⟩).trans (add_le_add_left ((line i u).len (j + (d + 1) + (k + (d + 2))) ⟨by omega, by omega⟩ _ (by rw [eq i u]; module)) _)
    rw [add_smul] at this
    exact (congrArg ENNReal.toReal (QuaternionForms.Rk.top_bot_quotient _)).trans_le this
  rw [value_shift] at near
  grw [light] at le
  refine (le_add_of_sub_left_le ((abs_sub_abs_le_abs_sub ..).trans near)).trans ?_
  dsimp only
  linarith only [le, mul_le_mul_of_nonneg_right l₁ (mul_nonneg Δ0 m0), mul_le_mul_of_nonneg_right l₂ pos.le,
    mul_le_of_le_one_left (show 0 ≤ b * (cost d (1 : ℕ) * (d + 1)) * (2 + 3 * (N * conversionConstantCost d)) * η by positivity) Δ1]

end FormsAsCovers.Summit.Robustness.Values
