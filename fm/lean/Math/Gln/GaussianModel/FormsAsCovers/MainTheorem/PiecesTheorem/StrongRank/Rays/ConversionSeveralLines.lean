import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LineRules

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
  {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y}

structure IsSeed (Γ : Bed H 𝕋) (v e₀ W : Deg H) (B θ ω : ℝ) : Prop where
  ample : IsAmple (Y.all.rich H) v
  start : Weak.ample H e₀
  eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ v.1
  pos : 0 ≤ W.1
  dom : Dom (Y.all.rich H) v W
  hall : ∀ x ∈ Icc (1 / 2 : ℝ) 1, Γ.R.dim (x • v + e₀) ≤ B ∧ Hall Γ.R (x • v + e₀) (θ • v) ω

structure IsTrack {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (I : Products.GradedSubmodules M) (v e₀ W : Deg H) (K N : ℕ) (η : ℝ) (c h : Deg H) : Prop where
  ample : IsAmple (Y.all.rich H) h
  start : IsConvex c.1
  top : ∀ n ≤ N + margin d, IsConvex (K • v - (n • h + c)).1
  rows : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ n ∈ Icc 1 (N + margin d), ∀ a, n • h + (c + 2 • v) + e₀ = a →
    submoduleKoszulLength 𝔸.cen h (⊤ : Products.GradedSubmodules M) a ≤ η ∧ ex ⊤ (I.1 a) ≤ η ∧ ∀ b, b + W = a → M.act b a (Y.all.of W 1) = 0

set_option maxHeartbeats 1600000 in
theorem exists_free (d K : ℕ) [NeZero d] (B : ℝ) (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)]
    {Γ : Bed H 𝕋} {v e₀ W : Deg H} {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {ι} (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' ι → IsSeed Γ v e₀ W B θ ω →
    ∀ (N : ℕ) (rays : Finset (Deg H × Deg H)), ∃ (r : ℝ) (r0 : 0 < r) (S : Products.GradedSubmodules (Free.module 𝕋.base r0 H)), r * X.vol v = m ∧ ∀ ⦃c h⦄, (c, h) ∈ rays →
      IsTrack (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := e₀) ⊤)) v e₀ W K N η c h →
      (∀ a b, c + 2 • v + e₀ = a → c + (1 + θ / 2) • v = b → Converts h N (2 * η) (M.twist a) (Products.Rough.twist S b)) ∧
        ∀ n ∈ Icc 1 (N + margin d), ∀ a b, n • h + c + (1 + θ / 2) • v = b → a + W = b → ∀ x, Summit.Model.Over.mul (Free.module 𝕋.base r0 H) a b 1 x ∈ S.1 b := by
  classical
  obtain ⟨ω, ω0, main⟩ := exists_fits d (K + 3) B pos
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with θ ⟨m, _, main⟩ ⟨θ0, θ1⟩
  refine ⟨m, fun {P _ X Y H 𝕋} big Γ v e₀ W M M' _ ι f of ⟨am, start, eff, W0, dom, hall⟩ N rays => ?_⟩
  have cv : IsConvex v.1 := am.nef; have more : IsConvex (v + W).1 := dom.1; have less : IsConvex (v - W).1 := dom.2
  obtain ⟨A, Z, gen, spec⟩ := Γ.exists_space (Γ.good start) (Weak.isConvex_of_ample start) of f
  have k : Z.IsMap := fun _ g => (spec g).imp_right And.left
  have at' x (m : x ∈ Icc (1 / 2 : ℝ) 1) := (spec (ample_of (am.smul (one_half_pos.trans_le m.1)))).2.2.2.imp (·.trans (hall x m).1) fun k => k (convex_smul cv θ0.le) (hall x m).2
  have seed := (at' (1 - θ) ⟨by linarith only [θ1], by linarith only [θ0]⟩).2.2 ω ω0
  rw [add_right_comm, show (1 - θ) • v + θ • v = v by module] at seed
  obtain ⟨r, r0, ρ, rank, fits⟩ := main gen (ample_of am) eff (fun x m => (at' x m).imp_right And.left) ⟨Γ.R.dim_nonneg _, by simpa using (hall 1 (by norm_num)).1⟩ seed
    (Finset.image₂ (fun q (n : ℕ × ℕ) => n.1 • q.2 + (q.1 + 2 • v) - n.2 • W) rays (.Iic (N + margin d, 1)))
  obtain ⟨S, sub⟩ := ρ.exists_sub (Space.keeps_cl (Z.keeps ⊥)).1 ((θ / 2) • v - v)
  refine ⟨r, r0, S, rank, fun c h mem ⟨ah, cc, top, 𝔸, deg, reg⟩ => ?_⟩
  replace fits n (m : n ∈ Icc 1 (N + margin d)) : ρ.Fits ((θ / 2) • v - v) η (n • h + (c + 2 • v)) ∧ ρ.Fits ((θ / 2) • v - v) η (n • h + (c + 2 • v) - W) :=
    have x := convex_add (convex_nsmul ah.nef n) cc rfl
    ⟨fits _ (Finset.mem_image₂.2 ⟨_, mem, (n, 0), Finset.mem_Iic.2 ⟨m.2, zero_le⟩, by simp⟩) (convex_add x cv (by module)) (convex_add (top n m.2) cv (by module)),
      fits _ (Finset.mem_image₂.2 ⟨_, mem, (n, 1), Finset.mem_Iic.2 ⟨m.2, le_rfl⟩, by simp⟩) (convex_add x less (by module)) (convex_add (top n m.2) more (by module))⟩
  have far (n : ℕ) {a u : Deg H} (p : IsConvex u.1) (e : v + (n • h + c + u) = a) : Weak.ample H a :=
    e ▸ (Weak.ample H).add (ample_of am) (convex_add (convex_add (convex_nsmul ah.nef n) cc rfl) p rfl)
  constructor
  · rintro _ b rfl e; subst deg
    rw [← twist_eq M rfl, show b = c + 2 • v + ((θ / 2) • v - v) by rw [← e]; module]
    exact (ρ.converts (N := N) gen k sub (convex_add cc (convex_nsmul cv 2) rfl) 𝔸 (ample_of ah) pos.le fun n m =>
      ⟨⟨((Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans (Products.Rough.submoduleKoszulLength_twist (Z := ⊤))).trans_le (reg n m _ rfl).1,
        (ex_mono le_rfl (spec (a := n • 𝔸.h + (c + 2 • v)) (far n cv (by module))).2.2.1).trans (reg n m _ rfl).2.1⟩, (fits n m).1⟩).1
  rintro n m a _ rfl e x
  have p : Weak.ample H (n • h + (c + 2 • v) - W) := far n less (by module)
  have q : Weak.ample H (n • h + (c + 2 • v)) := far n cv (by module)
  obtain ⟨w, -, rel⟩ := mem_relationPreimage_iff.1 ((fits n m).2.total (x := x.1) (by
    rw [show n • h + (c + 2 • v) - W + ((θ / 2) • v - v) = a by linear_combination (norm := module) -e]; exact x.2))
  refine (sub (c := n • h + c + (1 + θ / 2) • v) q (by module) _).2 (Set.mem_of_eq_of_mem (Free.mul_module (𝕋.base.flat.all.one (by simpa [← e] using W0)) x) ?_)
  exact mem_relationPreimage_iff.2 ⟨_, k.kills p q (sub_le_self _ W0) (by rw [sub_sub_cancel]; exact (reg n m _ rfl).2.2 _ (by module)), ρ.mem q (𝕋.base.flat.all.one (by simpa using W0)) rel⟩

set_option maxHeartbeats 1600000 in
theorem exists_conversion_keeping_equation (d K : ℕ) [NeZero d] (B : ℝ) (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)]
    {Γ : Bed H 𝕋} {v e₀ W : Deg H} {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {ι} (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' ι → IsSeed Γ v e₀ W B θ ω →
    ∀ (N : ℕ) (rays : Finset (Deg H × Deg H)), ∃ (E : 𝕋.base.flat.Sheaf H) (Z : Products.GradedSubmodules E.M), Kills E.M W ∧
      (∀ k : Deg H, IsConvex k.1 → IsConvex (K • v - k).1 → IsSlim E.M k 1 m) ∧ ∀ ⦃c h⦄, (c, h) ∈ rays → IsTrack (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := e₀) ⊤)) v e₀ W K N η c h →
        ∀ a, c + 2 • v + e₀ = a → Converts h N (2 * η) (M.twist a) (Products.Rough.twist Z c) := by
  refine (exists_free d K B pos).imp fun ω => .imp_right fun main => ?_
  filter_upwards [main, Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with θ ⟨m, main⟩ ⟨θ0, θ1⟩
  refine ⟨2 ^ d * ((K + 2) ^ d * m), fun {P _ X Y H 𝕋} big Γ v e₀ W M M' _ ι f of seed N rays => ?_⟩
  obtain ⟨r, r0, S, rfl, link⟩ := main f of seed N rays
  clear main
  have cv : IsConvex v.1 := seed.ample.nef; have less : IsConvex (v - W).1 := seed.dom.2; have W0 := seed.pos
  have cg := convex_smul cv (show 0 ≤ 1 + θ / 2 by positivity)
  obtain ⟨E, π, kills, surj, each⟩ := exists_divided (a := (1 + θ / 2) • v - W) (Free.sheaf 𝕋.base r0 H) r0 (injective_free r0 · isUnit_one) Free.dim_module (kernels_free r0)
    (convex_add (convex_smul cv (half_pos θ0).le) less (by module)) cg (sub_le_self _ W0)
  refine ⟨E, Products.GradedSubmodules.map π (Products.Rough.twist S _), sub_sub_cancel ((1 + θ / 2) • v) W ▸ kills, fun k c l => (each k c).2.mono ?_, fun c h mem track a e => ?_⟩
  · grw [vol_le (b := (K + 2 : ℝ) • v) (convex_add c cg rfl) (convex_add l (convex_smul cv (show 0 ≤ 1 - θ / 2 by linarith only [θ1])) rfl) (by module)]
    erw [X.vol_smul cv (by positivity), mul_left_comm r]
  refine ((link mem track).1 a _ e rfl).divide (Free.sheaf 𝕋.base r0 H) E rfl π surj fun n m => (each (n • h + c) (convex_add (convex_nsmul track.ample.nef n) track.start rfl)).1.trans ?_
  rintro _ ⟨x, rfl⟩
  exact (link mem track).2 n ⟨m.1, by have := m.2; unfold margin; omega⟩ _ _ rfl (by module) x

variable {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {g h b W : Deg H}

variable (M N η W b h) in
structure IsRegularRay : Prop where
  ample : IsAmple (Y.all.rich H) h
  flaw : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ n ∈ Icc 1 N, submoduleKoszulLength 𝔸.cen h (⊤ : Products.GradedSubmodules M) (n • h + b) ≤ η
  kill : ∀ n ∈ Icc 2 N, ∀ a c, n • h + b = c → a + W = c → M.act a c (Y.all.of W 1) = 0

theorem IsRegularRay.fills [HasLengths M] (r : IsRegularRay N η M h b W) {I : Products.GradedSubmodules M} {δ a} (le : η ≤ δ) (e : (d + 1) • h + b = a) (first : ex ⊤ (I.1 a) ≤ δ) {n R : ℕ} (l : n ≤ R)
    (room : R + (d + 2) ≤ N) {c} (eq : n • h + a = c) : ex ⊤ (I.1 c) ≤ (d + 2) ^ R * δ := by
  obtain ⟨𝔸, rfl, reg⟩ := r.flaw
  have δ0 := (Products.Rough.ex_nonneg ..).trans first
  subst e
  rw [← eq, ← add_assoc]
  exact (excess_generated_le_pow_mul 𝔸 (Products.Rough.twist I b) first (fun n m => (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le ((reg n m).trans le)) (n := n) (by omega) (by module)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [d.cast_nonneg (α := ℝ)]) l) δ0)

theorem IsRegularRay.track [HasLengths M] {j i L R : ℕ} (long : IsRegularRay N η M g 0 W) (short : IsRegularRay N η M h ((d + 3 + j) • g - (d + 1) • h) W) (le : IsConvex (g - h).1) {I : Products.GradedSubmodules M}
    (first : ex ⊤ (I.1 ((d + 1) • g)) ≤ η) (l : j + i + L + margin d + 2 ≤ R) (room : R + (d + 2) ≤ N) {c} (e : j • g + i • h = c) :
    IsTrack I g ((d + 1) • g) W R L ((d + 2) ^ R * ((d + 2) ^ R * η)) c h := by
  have η0 := (Products.Rough.ex_nonneg ..).trans first
  have less {x : ℝ} (p : 0 ≤ x) : x ≤ (d + 2) ^ R * x := le_mul_of_one_le_left p (one_le_pow₀ (by linarith [d.cast_nonneg (α := ℝ)]))
  subst e
  refine ⟨short.ample, convex_add (convex_nsmul long.ample.nef j) (convex_nsmul short.ample.nef i) rfl, fun n _ =>
    convex_add (convex_nsmul long.ample.nef (R - (n + i + j))) (convex_nsmul le (n + i)) (by rw [sub_nsmul _ (by omega)]; module), short.flaw.imp fun 𝔸 => .imp_right fun reg n ⟨_, _⟩ a e => ?_⟩
  obtain rfl : (n + i + (d + 1)) • h + ((d + 3 + j) • g - (d + 1) • h) = a := by rw [← e]; module
  exact ⟨(reg _ ⟨by omega, by omega⟩).trans ((less η0).trans (less (by positivity))),
    short.fills (n := n + i) (less η0) rfl (long.fills (n := j + 2) le_rfl (add_zero _) first (by omega) room (by module)) (by omega) room (by module), (short.kill _ ⟨by omega, by omega⟩ · _ rfl)⟩

end FormsAsCovers.Summit.Prime.Rays
