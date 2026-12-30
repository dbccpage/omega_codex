import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.LatticeQuotients

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Values Set
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open Weak (ample)
open Transport (fixed ground IsAmple)
open RamanujanBound (GrMod)
open Link (PolarisationComparisonData)
open Covers (Cvx Respects)
open Products.Rough (ex dm HasLengths twist)
open Robustness.Exact (plan)
open FormsAsCovers.Shear (tw)

variable {P J : Type} [Divisors P] {d L : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {t : Deg H} {η m δ : ℝ} {V : P → ℝ}
  {Δ : Set (Deg H)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M} {W : Bool → GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [∀ j, HasLengths (W j)]

def grid (N : ℕ) : Set ℝ := Icc 1 N ∩ AddSubgroup.zmultiples (N : ℝ)⁻¹

theorem mem_grid {n N : ℕ} (h : n ∈ Icc 1 N) : (n : ℝ) ∈ grid N :=
  ⟨⟨mod_cast h.1, mod_cast h.2⟩, n * N, by simp [show N ≠ 0 by grind]⟩

def offsets (A : PolarisationComparisonData X H V δ) : Set (Deg H) := {u | u = 0 ∨ (∃ a ∈ [A.g, A.g + A.q], ∃ b ∈ Icc (0 : ℝ) 1, u = a + b • A.Z) ∨ ∃ t ∈ (plan d).steps, u = t • A.e}

structure Deck.Aims (A : PolarisationComparisonData X H V δ) (T : Deck L A.k t η m Δ I) (g : ∀ j, M ⟶ W j) (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) (φ : ℝ → J → X.F) (x₀ : ℝ → X.F) (N : ℕ) (C : ℝ) : Prop where
  rows : ∀ u ∈ offsets A, Cvx u ∧ ∀ x ∈ grid N, ∀ n ∈ Icc 1 (1 + margin d), T.IsRow g (A.isAmple Y) A.p (n • A.k + (x • A.k + u))
  size (j : Bool) : ∀ n ∈ Icc 1 N, C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (n • A.k + A.k))) ≤ 1 ∧
    ∀ z : Deg H, z.1 ∈ A.𝒵 → ample H (1 • A.k + z) ∧ (W j).act (n • A.k + A.k) (n • A.k + A.k + z) (Y.all.of z 1) = 0
  scalar : ∀ t ∈ (plan d).steps, ev (x₀ t) = x₀ t ∧ ∀ Y : X.Over, fixed Y (x₀ t) ∈ Subring.center _ ∧ fixed Y (x₀ t) ∈ Y.all.sec ↑(t • A.e) ∧ ∀ i, fixed Y (φ t i * x₀ t) ∈ Y.all.sec ↑(t • A.k)
  onto : ∀ t ∈ (plan d).steps, ∀ j, ∀ n ∈ Icc 1 N, ex ⊤ ((W j).act (n • A.k + A.k) (n • A.k + t • A.e + A.k) (Y.all.of (t • A.e) (fixed Y (x₀ t)))).hom.range ≤ η ∧
    dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (n • A.k + A.k))) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (n • A.k + t • A.e + A.k))) + η
  lies {a : Deg H} : ample H a → LiesOn (TestsBoundedBy.even '' (TestsBoundedBy.even '' .range A.sites))ᶜ (fwd (T.Z.row a) (U a))
  kept : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, letI c := x • A.k + (a + b • A.Z)
    IsNearIsoToQuotients ⊤ (U (c + A.k)) (fun j => ((g j).app _).hom.ker) (.ofReal η) ∧ (∀ j, Rk ⊤ (U (c + A.k) ⊓ I.1 (c + A.k) ⊔ ((g j).app _).hom.ker) ≤ .ofReal η + .ofReal η) ∧
    ∀ t ∈ (plan d).steps, IsSpot (Δ := Δ) (p := A.k) (K := L) (c + t • A.k + A.k) ∧ ∀ i, Bears U A.p A.θ' η (c + A.k) (c + t • A.k + A.k) (φ t i * x₀ t)
  base : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc 0 1, b ≤ b' → ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ f in A.𝓕 (b' - b),
    Bears U A.p θ δ (x • A.k + (a + b • A.Z) + A.k) (x • A.k + (a + b' • A.Z) + A.k) (move A.sites f)
  letters : ∀ x ∈ grid N, ∀ f ∈ A.S, ∀ b ∈ Icc (0 : ℝ) 1, Bears U A.p A.θ' η (x • A.k + (A.g + b • A.Z) + A.k) (x • A.k + (A.g + A.q + b • A.Z) + A.k) (move A.taken f)

set_option maxHeartbeats 600000 in
variable (d) in
theorem exists_bond {C₀ z₀} (frame : Values.Framing d C₀) (sharp : ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : Transport.IsAmple (Y.all.rich H) k),
    Transport.Frame.IsSharp (Y.all.rich H) k C₀ z₀ (Exact.frame Y am)) (K : ℕ) :
    ∃ (o N : ℕ) (c : ℝ), o = frame.o ∧ K ≤ N ∧ 1 ≤ N ∧ ∀ σ > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {ι κ : Type} [Fintype κ] [Nonempty κ] {V : ι → P → ℝ} {chart : ι → ℕ} {ψ : ∀ i, κ → X.E (chart i)},
    (∀ i, Exact.HasCorners (ψ i) (V i)) → ∃ (J : Type) (_ : Fintype J) (φ : ι → ℝ → J → X.F), Exact.AreWords ψ φ ∧
    (∀ i, ∀ t ∈ (plan d).steps, ∀ j, φ i t j ∈ Link.monomials X (t • V i)) ∧ ∀ δ > 0, ∀ᶠ η in 𝓝[>] 0, ∀ i₀ {Y : X.Over} {H} [Fact (X.IsBig H.1)] {𝕋 : EvenSiteBaseChange Y} (A : PolarisationComparisonData X H (V i₀) δ)
      {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M} {L t m Δ} (T : Deck L A.k t η m Δ I) {W : Bool → _} [∀ j, HasLengths (W j)] {g : ∀ j, M ⟶ W j} {U x₀}
      {S : Bool → _} (cv : IsConvex (A.k + t).1), letI E := (Free.sheaf 𝕋.base T.pos H).twist _ cv
      σ ≤ A.s → Cvx (-t) → (∀ j, T.IsKernel g (A.isAmple Y) A.p j (S j)) → T.Aims A g U (φ i₀) x₀ N C → Transport.IsThick E.cx → (∀ θ ∈ Ioc 0 1, C * Hodge.gaugeOf A.k θ E.cx ≤ A.ω θ) →
      A.θ' ∈ Ioc 0 (1 / 2) → Hodge.gaugeOf A.k A.θ' E.cx ≤ η → (d + 3) * A.θ' * (L ^ d * m) ≤ η → Transport.AreSmall 𝕋.base.flat A.𝒵 ((N : ℝ)⁻¹ • A.k) →
      ∃ (Q : Bool → 𝕋.base.flat.Cx H) (π : ∀ j, E.M ⟶ Transport.Frame.rowsOf (Q j)), 
        (∀ j, Exact.IsQuotient (Exact.frame _ (A.isAmple 𝕋.base.flat)) ((tw _ _ (o • A.k)).obj E.cx) ((tw _ _ (o • A.k)).obj (Q j)) ∧
        (kind _ H A.𝒵).Has A.k (Q j) ∧ Transport.Frame.Below (𝕋.base.flat.all.rich H) A.k N 1 (Q j) E.cx ∧
        ∀ x ∈ grid N, x ≤ K → Exact.IsNearAt (twist (S j) (A.k + t)) (π j) (N * (c * η)) (x • A.k + 0)) ∧
        |A.τ ((tw _ _ (o • A.k)).obj (Q true)).obj.chi - A.τ ((tw _ _ (o • A.k)).obj (Q false)).obj.chi| ≤ (∑ t ∈ (plan d).rows, |(plan d).coef t|) * A.α := by
  obtain ⟨o, N, centre, long, one, main⟩ := Link.exists_compare d frame sharp K
  obtain ⟨c, nine, trade⟩ := exists_ge_ge 9 (conversionConstantCost d * 2)
  refine ⟨o, N, c, centre, long, one, fun σ σ0 => ((main σ σ0).and (eventually_ge_atTop 0)).mono fun C ⟨main, C0⟩ P _ X ι κ _ _ V _ ψ poly => ?_⟩
  obtain ⟨J, _, φ, words, mem, main⟩ := main poly
  refine ⟨J, ‹_›, φ, words, mem, fun δ δ0 => ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun η (z : η ∈ Ioi 0) => mul_pos (show 0 < c by linarith only [nine]) z⟩ : Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0)).eventually (main δ δ0), self_mem_nhdsWithin]
    with η main (η0 : 0 < η) i₀ Y H _ 𝕋 A M I L t m Δ T W _ g U x₀ S cv size neg ker aims thick gauge half tiny slim small
  specialize mem i₀; specialize @main i₀
  generalize φ i₀ = φ at mem main aims
  have large : 9 * η ≤ c * η := by gcongr
  have ck : Cvx A.k := (A.isAmple Y).nef
  have low {u x} (i : u ∈ offsets A) (m : x ∈ grid N) : Cvx (x • A.k + u - A.p) :=
    (((ck.smul (sub_nonneg.2 m.1.1)).add (aims.rows u i).1).add (Cvx.of (a := A.k - A.p) (A.dom Y).2)).congr
  have convex {u x} (i : u ∈ offsets A) (m : x ∈ grid N) : Cvx (x • A.k + u) := (ck.smul (zero_le_one.trans m.1.1)).add (aims.rows u i).1
  have row {u x} (i : u ∈ offsets A) (m : x ∈ grid N) {a} (e : x • A.k + u = a) : T.IsRow g (A.isAmple Y) A.p (a + A.k) :=
    (congrArg _ (by rw [e, one_smul, add_comm])).mp ((aims.rows u i).2 x m 1 (by simp))
  have ray {a b} (i : a ∈ [A.g, A.g + A.q]) (m : b ∈ Icc (0 : ℝ) 1) : a + b • A.Z ∈ offsets A := .inr (.inl ⟨a, i, b, m, rfl⟩)
  have flat {u} (i : u ∈ offsets A) j x (m : x ∈ Icc (1 : ℝ) N) (k : x ∈ AddSubgroup.zmultiples (N : ℝ)⁻¹) :=
    ((ker j).irregularity_twist_quotient_le rfl (convex i ⟨m, k⟩) ((aims.rows u i).2 x ⟨m, k⟩) (A.isAmple _)).trans (show _ ≤ c * η by grw [← trade, mul_assoc])
  have letter {u x b f θ ε ε'} (i : u ∈ offsets A) (k : x ∈ grid N) (h : Bears U A.p θ ε (x • A.k + u + A.k) (b + A.k) f) (s : IsSpot (Δ := Δ) (p := A.k) (K := L) (b + A.k)) (z : 0 < ε)
      (l : θ ≤ 1 / 2) (le : ε + (d + 3) * θ * (L ^ d * m) ≤ ε') : Respects (N := (Free.module 𝕋.base T.pos H).twist (A.k + t)) A.p (T.rel U A.k) θ ε' (x • A.k + u) b f := fun _ _ _ r =>
    (Deck.respects h (row i k rfl) s (A.ample Y) z.le l ⟨cv, neg⟩ (low i k).congr r).trans (ENNReal.ofReal_le_ofReal le)
  obtain ⟨y, val⟩ : ∃ y : ℝ → Subring.center 𝕋.base.flat.Ring, ∀ t ∈ (plan d).steps, (y t).1 = fixed _ (x₀ t) := by
    classical exact ⟨fun t => if i : t ∈ (plan d).steps then ⟨_, ((aims.scalar t i).2 _).1⟩ else 0, fun t i => by simp only [i, dite_true]⟩
  specialize @main 𝕋.base.flat H A ((Free.sheaf 𝕋.base T.pos H).twist _ cv) (fun j => twist (S j) (A.k + t)) (T.rel U A.k) y size thick gauge half (tiny.trans (by linarith only [large, η0])) small
  refine (main (fun j n i => ⟨?_, fun z k => ?_⟩) (flat (.inl rfl)) (fun a i b k => flat (ray i k)) (fun s i => ?_) (fun a z on => ?_) fun x i k => ?_).imp fun Q => .imp fun π => .imp_left fun h j =>
    ⟨(h j).1, (h j).2.1, (h j).2.2.1, fun x i l => (h j).2.2.2 0 Cvx.zero (show Cvx _ from ck.congr) (flat (.inl rfl)) x ⟨i.1.1, l⟩ i.2⟩
  all_goals clear main
  · exact (mul_le_mul_of_nonneg_left (sub_nonneg.1 ((ker j).length (a := n • A.k) η0.le (row (.inl rfl) (mem_grid i) (by module))).1) C0).trans (aims.size j n i).1
  · obtain ⟨am, zero⟩ := (aims.size j n i).2 z k
    exact (ker j).kills (a := n • A.k) rfl (ck.smul n.cast_nonneg).congr (fun l k => (congrArg _ (by module)).mp ((aims.rows 0 (.inl rfl)).2 _ (mem_grid i) l k)) (small _ k).1 am zero
  · have off : s • A.e ∈ offsets A := .inr (.inr ⟨s, i, rfl⟩)
    obtain ⟨even, sec⟩ := aims.scalar s i
    rw [val s i]
    refine ⟨(sec _).2.1, flat off, fun j n k => ?_⟩
    have r := row (a := n • A.k) (.inl rfl) (mem_grid k) (by module); have r' := row (a := n • A.k + s • A.e) off (mem_grid k) (by module)
    have old := aims.onto s i j n k
    have new := (ker j).coker η0.le r r' even
    rw [add_sub_cancel_left] at new
    refine ⟨(new (sec Y).2.1 old.1).trans (by linarith only [large, η0]), ?_⟩
    change ex ⊤ ((S j).1 (n • A.k + (A.k + t))) ≤ ex ⊤ ((S j).1 (n • A.k + s • A.e + (A.k + t))) + _
    linarith only [old.2, ((ker j).length η0.le r).1, ((ker j).length η0.le r').2, large, η0]
  · rw [Deck.rel]
    by_cases am : ample H (a + A.k); swap; · rw [iSup_neg am]; rintro _ rfl; exact map_zero _
    rw [iSup_pos am, show Summit.Model.Over.mul ((Free.sheaf 𝕋.base T.pos H).twist _ cv).M a a (𝕋.base.flat.const z) = _ from Covers.mul_twist (Free.module 𝕋.base T.pos H) _]
    exact fun v k => mem_of_eq_of_mem (s := borne t T.Z T.ρ (U (a + A.k))) (Free.mul_module (Summit.Model.Over.const_mem_sub z _) v) (borne_const am (aims.lies am) (UltraPower.lies_mk _ on) k)
  replace k : x ∈ grid N := ⟨i, k⟩
  have two : η + (d + 3) * A.θ' * (L ^ d * m) ≤ c * η := by linarith only [slim, large, η0]
  refine ⟨fun a i b l => ?_, fun a i b l b' l' le ε z => ?_, fun f i b l => letter (ray (.head _) l) k (aims.letters x k f i b l) (row (ray (.tail _ (.head _)) l) k rfl).self η0 half.2 two⟩
  · obtain ⟨ties, full, kept⟩ := aims.kept x k a i b l
    refine ⟨(Deck.IsKernel.isNearIsoToQuotients_rel ker (row (ray i l) k rfl) ties full).mono (ENNReal.ofReal_le_ofReal large), fun s n j => ?_⟩
    have := Link.Obeys.exact (s := fixed _ (φ s j * x₀ s)) (letter (ray i l) k ((kept s n).2 j) (kept s n).1 η0 half.2 two) (Summit.Model.Over.mem_step (((aims.scalar s n).2 _).2.2 j) _)
      (A.ample Y).nef half.1.le
    rwa [Summit.Model.Over.mul, add_sub_cancel_left, show fixed 𝕋.base.flat (φ s j * x₀ s) = fixed _ (φ s j) * fixed _ (x₀ s) from funext fun _ => by simp [fixed], ← val s n] at this
  obtain ⟨θ, h, small, z', l''⟩ := ((aims.base x k a i b l b' l' le _ (half_pos z)).and ((((show Continuous fun θ : ℝ => (d + 3) * θ * (L ^ d * m) by fun_prop).tendsto' 0 0 (by simp)
    |>.mono_left nhdsWithin_le_nhds).eventually_le_const (half_pos z)).and (Ioc_mem_nhdsGT one_half_pos))).exists
  exact ⟨θ, z', h.mono fun f h => letter (ray i l) k h (row (ray i l') k rfl).self (half_pos z) l'' (by linarith only [small])⟩

end FormsAsCovers.Summit.Robustness.Compare
