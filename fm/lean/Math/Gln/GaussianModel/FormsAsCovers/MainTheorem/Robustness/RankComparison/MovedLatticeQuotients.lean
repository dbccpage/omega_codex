import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.FreeSheafConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.LatticeQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SheafQuotientRounding

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open Products.Rough (IsTame)
open scoped NNReal

variable {P P₀ V : Type} [Divisors P] [Divisors P₀] {d : ℕ} [NeZero d] {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} (L : Level X pull U) {𝕋 : EvenSiteBaseChange X.self}
  [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {τ η x B C : ℝ} {b : ℝ≥0}

instance : Fact (X.IsBig L.H) := ⟨L.big⟩

structure Level.IsProper : Prop where
  fibre : 0 ≤ U
  base : 0 ≤ L.Z.1 ∧ IsConvex L.Z.1
  free : Function.Injective L.row
  large : ∃ δ > (0 : ℝ), δ • L.H.1 ≤ L.p.1

variable {L} in
theorem Level.IsProper.row (k : L.IsProper) (s t : ℝ) {a : Deg L.H} (p : 0 ≤ s := by linarith) (q : 0 ≤ t := by linarith)
    (e : s • L.Q + t • L.Z = a := by (try dsimp only [Level.row]); module) : IsConvex a.1 ∧ 0 ≤ a.1 :=
  e ▸ ⟨Divisors.add_mem (Divisors.smul_mem p (L.fixed.symm ▸ L.nef)) (Divisors.smul_mem q k.base.2), add_nonneg (smul_nonneg p (L.fixed.symm ▸ k.fibre)) (smul_nonneg q k.base.1)⟩

variable {L} in
theorem Level.IsProper.convex (k : L.IsProper) (s t : ℝ) {a : Deg L.H} (p : 0 ≤ s := by linarith) (q : 0 ≤ t := by linarith)
    (e : s • L.Q + t • L.Z = a := by (try dsimp only [Level.row]); module) : IsConvex a.1 := (k.row s t p q e).1

variable {L} in
theorem Level.IsProper.le (k : L.IsProper) (s t : ℝ) {a b : Deg L.H} (p : 0 ≤ s := by linarith) (q : 0 ≤ t := by linarith)
    (e : s • L.Q + t • L.Z = b - a := by (try dsimp only [Level.row]); module) : a.1 ≤ b.1 := sub_nonneg.1 (k.row s t p q e).2

variable {L} in
theorem Level.IsProper.pos (k : L.IsProper) (s t : ℝ) {a : Deg L.H} (p : 0 ≤ s := by linarith) (q : 0 ≤ t := by linarith)
    (e : s • L.Q + t • L.Z = a := by (try dsimp only [Level.row]); module) : 0 ≤ a.1 := (k.row s t p q e).2

variable {L} in
theorem Level.IsProper.nonneg (k : L.IsProper) : 0 ≤ L.p.1 := k.pos 1 1

variable {L} in
theorem IsLetter.exists_ratio {g θ A Z v f} : IsLetter U τ g θ A L.Z Z v f →
    ∃ σ ∈ X.self.all.sec ↑(θ • L.p), ∃ q ∈ X.self.all.sec ↑(v.1 • L.Q + v.2 • L.Z + θ • L.p), IsUnit (X.self.fn σ) ∧ ‖f * X.self.fn σ - X.self.fn q‖ < θ := by
  rintro ⟨⟨_, ⟨σ, den, rfl⟩, _, ⟨q, num, rfl⟩, rest⟩, -⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, L.fixed]; exact ⟨σ, den, q, num, rest⟩

variable (τ η b) in
structure Shadows (o : ℕ) (A : Diagonal.Native X) (Z : ℝ × ℝ → A.Sub) {M : GradedRightModule 𝕋.base.C X L.H} (R : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))
    (N : ∀ a, Bool → Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) : Prop where
  ties : ∀ t ∈ Set.Icc (-1 : ℝ) 1, IsNearIsoToQuotients ⊤ (R (t • L.p + (o + (d + 3 / 2) : ℝ) • L.p)) (N _) (.ofReal η)
  letters ⦃n : ℕ⦄ ⦃g θ δ : ℝ⦄ ⦃v : ℝ × ℝ⦄ ⦃f⦄ ⦃a c : ℝ × ℝ⦄ : b < n * δ → (n + 1) * θ ≤ g → θ ∈ Set.Ioc 0 (1 / 2) → IsLetter U τ g θ A L.Z Z v f → 0 ≤ v → (-1, -1) ≤ a →
    a + v + (2 * g, 2 * g) ≤ c → c ≤ (1, 1) → letI e := (o + (d + 3 / 2) : ℝ) • L.p; letI a := L.row a + e; letI a' := a + n • θ • L.p + θ • L.p
      R a ≤ (R a').comap (M.act a a' (X.self.all.of (a' - a) 1)).hom ∧ Takes θ (.ofReal (θ + δ + (θ + θ + θ) * b)) f (R a') (R (L.row c + e))

variable (η B) in
structure IsWeakPair (n : ℕ) {M} {N : Bool → GradedRightModule 𝕋.base.C X L.H} [HasLengths M] [∀ k, HasLengths (N k)] (p : ∀ k, M ⟶ N k) : Prop where
  bed : ∃ (Γ : Bed L.H 𝕋) (M' j : _) (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' j ∧ Γ.IsFree ∧ (∀ a, Function.Surjective (f.app a)) ∧ ∀ x ∈ Set.Icc (1 : ℝ) (d + 2), Γ.R.dim (x • L.p) ≤ B
  onto (k a) : Function.Surjective ((p k).app a)
  small : AreSmall X.self L.D ((n + 1 : ℝ)⁻¹ • L.p)
  kills : ∀ j ∈ Set.Icc 1 n, ∀ g : Deg L.H, g.1 ∈ L.D → ∀ k, (N k).act (j • L.p) (j • L.p + g) (X.self.all.of g 1) = 0
  regular : ∀ x ∈ Set.Icc (1 / 2 : ℝ) n, submoduleKoszulLength L.ample.axes.cen L.p (⊤ : Products.GradedSubmodules M) (x • L.p) ≤ η ∧ ∀ k, submoduleKoszulLength L.ample.axes.cen L.p (⊤ : Products.GradedSubmodules (N k)) (x • L.p) ≤ η

variable {L} {φ : X.self.all.Alg L.H →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {y : X.self.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {m : Mover X} {G : Sub (X.self.all.deg L.H) φ}
  {N : Bool → Sub (X.self.all.deg L.H) φ}

variable (τ η b y G N) in
structure IsFamily (o : ℕ) (Z : ℝ × ℝ → Submodule 𝕋.base.Cᵐᵒᵖ V) : Prop where
  mono : Monotone Z
  full (a) : (native y).Full (Z a)
  le : Z (τ, τ) ≤ G.row ((τ + (τ + 1)) • L.p)
  bound : Rk (G.row ((τ + (τ + 1)) • L.p)) ⊥ ≤ b
  ties : ∀ t ∈ Set.Icc (1 : ℝ) (o + 2 * d + 4), IsNearIsoToQuotients (G.row (t • L.p)) (Z (t, t)) (N · |>.row (t • L.p)) (.ofReal η)

set_option maxHeartbeats 800000 in
theorem IsFamily.shadows {o : ℕ} {Z} (family : IsFamily τ η b y G N o Z) (proper : L.IsProper) (gives : Gives φ y m) (sub : ∀ k, N k ≤ G) {C} (le : ∀ k, C ≤ N k) (far : o + 2 * d + 4 ≤ τ) :
    ∃ R, Shadows L τ η b o (native y) Z (M := (m.obj (G.mod C)).twist (start d L.p)) R fun _ k => ((m.map (project (G := G) (le k))).app _).hom.ker := by
  have d0 := d.cast_nonneg (α := ℝ); have b0 := b.coe_nonneg; have o0 := o.cast_nonneg (α := ℝ)
  obtain ⟨Y, eq⟩ : ∃ Y : Deg L.H → _, ∀ (s t : ℝ) {a}, L.row (s, t) + centre d o L.p = a → Y a = Z (s + (o + 2 * d + 3), t + (o + 2 * d + 3)) :=
    ⟨fun a => Z (L.row.invFun (a + start d L.p)), fun s t a e => congrArg Z (.trans (congrArg _ (by subst e; dsimp only [Level.row]; module)) (Function.leftInverse_invFun proper.free _))⟩
  refine ⟨fun a => shadow (a + start d L.p) m G C (Y a), fun t ⟨p, q⟩ => ?_, ?_⟩
  · have ties := family.ties (t + (o + 2 * d + 3)) ⟨by linarith, by linarith⟩
    rw [← eq t t (a := t • L.p + centre d o L.p) (by dsimp only [Level.row]; module), show (t + (o + 2 * d + 3)) • L.p = t • L.p + centre d o L.p + start d L.p by module] at ties
    exact ties_top_project_of_ties le sub ties
  rintro k g θ δ ⟨v, w⟩ s ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ many narrow small letter ⟨v0, w0⟩ ⟨l₁, l₂⟩ ⟨m₁, m₂⟩ ⟨t₁, t₂⟩
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at v0 w0 l₁ l₂ m₁ m₂ t₁ t₂
  have θ0 := small.1; have kθ : 0 ≤ k * θ := by positivity
  have δ0 : 0 < δ := pos_of_mul_pos_right (many.trans_le' (by positivity)) k.cast_nonneg
  obtain ⟨σ, den, q, num, unit, near⟩ := letter.exists_ratio
  dsimp only at num
  have later := eq (a₁ + (k + 1) * θ) (a₂ + (k + 1) * θ) (a := L.row (a₁, a₂) + centre d o L.p + k • θ • L.p + θ • L.p) (by dsimp only [Level.row]; module)
  rw [later, eq a₁ a₂ rfl, eq b₁ b₂ rfl]
  generalize e₁ : L.row (a₁, a₂) + centre d o L.p = a, e₂ : L.row (b₁, b₂) + centre d o L.p = c
  constructor
  · rw [← add_sub_add_right_eq_sub _ _ (start d L.p)]
    exact gives.mono (a := a + start d L.p) (b := a + k • θ • L.p + θ • L.p + start d L.p) (proper.le ((k + 1) * θ) ((k + 1) * θ)) (family.mono (Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add θ0.le δ0.le, ENNReal.ofReal_mul' b0, ENNReal.ofReal_coe_nnreal]
  have bound := (gauge_eq ..).trans_le family.bound
  have foot := gauge_foot (G := Grand.ParametrisedFamilies.gauge _) (n := k) (ε := .ofReal δ) (U := fun i => C.row (a + k • θ • L.p + θ • L.p + start d L.p + i • θ • L.p))
    (monotone_nat_of_le_succ fun _ => gives.row_le _ (proper.pos θ θ)) (unit.map y) <| by
      rw [Finset.sum_eq_zero fun i _ => QuaternionForms.Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (gives.maps C (a := a + k • θ • L.p + θ • L.p + start d L.p + i • θ • L.p)
        (b := a + k • θ • L.p + θ • L.p + start d L.p + (i + 1) • θ • L.p) den (proper.pos 0 0))), add_zero]
      subst e₁
      refine ((QuaternionForms.Gauge.mono_left _ (((le false).trans (sub _) _).trans (gives.row_le G
        (proper.pos (2 * τ - a₁ - o - 2 * d - 2 - (2 * k + 1) * θ) (2 * τ - a₂ - o - 2 * d - 2 - (2 * k + 1) * θ))))).trans bound).trans_lt ?_
      rwa [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul' δ0.le, ENNReal.coe_lt_ofReal]
  simp only [zero_smul, add_zero] at foot
  have full (a b) : (native y).Full (Z a ⊔ C.row b) := fun c => sup_le ((family.full a c).trans (Submodule.comap_mono le_sup_left)) ((gives.full C b c).trans (Submodule.comap_mono le_sup_right))
  refine gives.takes ((le false).trans (sub _)) (by simp only [List.forall_mem_cons]; exact ⟨full _ _, full _ _, gives.full _ _, nofun⟩)
    (sup_le ((family.mono (Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩)).trans family.le)
      (by subst e₂; exact gives.row_le G (proper.pos (2 * τ - b₁ - o - 2 * d - 2) (2 * τ - b₂ - o - 2 * d - 2)))) bound ?_
  rw [Submodule.map_sup]
  refine Within.sup (letter.takes ?_ ?_ ?_) (within_fraction (A := native y) near.le foot (QuaternionForms.Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (gives.maps _ num ?_))))
  iterate 3 constructor <;> dsimp <;> linarith
  subst e₁ e₂; exact proper.pos (b₁ - a₁ - v - 2 * ((k + 1) * θ)) (b₂ - a₂ - w - 2 * ((k + 1) * θ))

variable (G N B) in
def HasFreeCover : Prop :=
  ∃ (Γ : Bed L.H 𝕋) (M j : _) (f : M ⟶ G.mod (N false ⊓ N true)), Γ.R.IsRowMatrixModel M j ∧ Γ.IsFree ∧ (∀ a, Function.Surjective (f.app a)) ∧ ∀ x ∈ Set.Icc (1 : ℝ) (d + 2), Γ.R.dim (x • L.p) ≤ B

theorem HasFreeCover.mono {N'} (l : N ≤ N') : HasFreeCover B G N → HasFreeCover B G N'
  | ⟨Γ, M, j, f, k, free, onto, bound⟩ => ⟨Γ, M, j, f ≫ project (inf_le_inf (l _) (l _)), k, free, fun a => (Submodule.factor_surjective (Submodule.comap_mono (inf_le_inf (l false a) (l true a)))).comp (onto a), bound⟩

variable (G N η B) in
structure IsReady (n : ℕ) : Prop where
  bed : HasFreeCover B G N
  small : AreSmall X.self L.D ((n + 1 : ℝ)⁻¹ • L.p)
  kills : ∀ j ∈ Set.Icc 1 n, ∀ g : Deg L.H, g.1 ∈ L.D → ∀ k, G.row (j • L.p) ≤ (N k).row (j • L.p + g)
  regular : ∀ x ∈ Set.Icc (1 / 2 : ℝ) n, ∀ S ∈ insert (N false ⊓ N true) (Set.range N), Ranks.koszulHomologyLength₃ L.ample.axes (G.sp S) (x • L.p) ≤ η

abbrev Mover.turn (m : Mover X) (θ : Twister X := .even X) := (m.trans θ.mover).trans (Twister.even X).mover

theorem inf_le_both (k) : N false ⊓ N true ≤ N k := k.rec inf_le_left inf_le_right

set_option maxHeartbeats 800000 in
theorem IsReady.turn {n} [∀ S, HasLengths (G.mod S)] (ready : IsReady η B G N n) (θ : Twister X) (proper : L.IsProper) (gives : Gives φ y m) (sound : m.IsSound)
    (fix : ∀ s : Subring.center X.self.Ring, m.ring s = s) (fin : G.IsFinite) (pos : 0 ≤ η) : IsWeakPair L ((d + 2) * η) B n fun k => (m.turn θ).map (project (G := G) (inf_le_both (N := N) k)) := by
  have turned : Gives φ _ (m.turn θ) := (gives.trans θ).trans (.even X)
  replace sound : (m.turn θ).IsSound := (sound.trans θ.isSound).trans (Twister.even X).isSound
  have reg (x i S j) := (generate L.ample).twist (gives.climbs proper.nonneg G) (gives.climbs proper.nonneg S) θ.isTwist (fun _ => (gauge_eq ..).trans_ne (fin _))
    (gives.regular (c := x) (n := 0) (η := η) L.ample fin fix fun k l => by simpa [Nat.le_zero.1 l] using ready.regular x i S j)
  replace reg (x i S j) := turned.irregularity_lattice_quotient_le (G := G) (N := S) (c := x) L.ample pos (reg x i S j)
  generalize m.turn θ = m at turned sound reg
  obtain ⟨Γ, M, j, f, of, free, onto, bound⟩ := ready.bed
  obtain ⟨j, of⟩ := m.of_rows of
  exact ⟨⟨sound.bed Γ, m.obj M, j, m.map f, of, fun _ _ a b => (sound ⟨Γ.smul, Γ.const⟩).2 (free a b), onto, fun x i => (m.rows_dim _).trans_le (bound x i)⟩, fun _ => project_onto _, ready.small,
    fun j o g p k => turned.kills (ready.small _ p).1 (ready.kills j o g p k), fun x i => ⟨reg x i _ (.inl rfl), fun k => reg x i _ (.inr ⟨k, rfl⟩)⟩⟩

end FormsAsCovers.Summit.Robustness.Compare
